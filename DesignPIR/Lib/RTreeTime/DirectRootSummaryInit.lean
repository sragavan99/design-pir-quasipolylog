import DesignPIR.Lib.RTreeTime.DirectComponentGeometry
import DesignPIR.Lib.RTreeTime.DirectFinalSummary

/-! Initialize the root coordinate bank from the prepared component's retained geometry. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM RAddr RamKit Summaries SummariesAlt TreeBuild TreeMain TreeServers TwoServers

open private rootCoordinateBank rootSharedSources from DesignPIR.Lib.RTreeTime.DirectFinalSummary
open private expanded_shared_word_lt from DesignPIR.Lib.TwoServers.SharedCode

set_option autoImplicit false

private def directRootSummaryAddresses : Code Basis.standard 87 :=
  .seq (.op (.bin .add 0 68 73)) <|
  .seq (.op (.bin .add 0 0 69)) <|
  .seq (.op (.bin .add 0 0 70)) (.op (.bin .add 77 0 71))

private def directRootSummaryLoad (dst base : Fin 87) (offset : ℕ) : Code Basis.standard 87 :=
  .seq (.op (.const 76 offset)) <|
    .seq (.op (.bin .add 76 base 76)) (.op (.load dst 76))

private def directRootSummaryDimensions (jStar : ℕ) : Code Basis.standard 87 :=
  .seq (.op (.const 76 jStar)) <|
  .seq (.op (.bin .sub 76 74 76)) <|
  .seq (.op (.bin .shiftLeft 2 73 76)) <|
  .seq (.op (.const 3 (lagrangeWidth jStar))) (.op (.width 75))

/-- Seed the geometry pointer, load the split shared mask and shared word, and set the
number of terminals, cutoff width and physical word width. -/
def directRootSummaryInitNativeCode (jStar : ℕ) : Code Basis.standard 87 :=
  .seq directRootSummaryAddresses <|
  .seq (directRootSummaryLoad 78 72 1) <|
  .seq (.op (.load 79 77)) <|
  .seq (directRootSummaryLoad 80 77 3) <|
    .seq (directRootSummaryLoad 81 77 4) (directRootSummaryDimensions jStar)

private abbrev directRootSummarySources : Fin 7 → Fin 144 := ![137, 132, 133, 134, 138, 131, 129]
private abbrev directRootSummaryTargets : Fin 7 → Fin 87 := ![68, 69, 70, 71, 72, 73, 74]

/-- Read the decoder's retained layout into the native preparation bank and load its root seeds. -/
def directRootSummaryInitCode {r : ℕ} (native : Fin 87 → Fin r) (decoder : Fin 144 → Fin r)
    (jStar : ℕ) : Code Basis.standard r :=
  .seq (copyBank (decoder ∘ directRootSummarySources) (native ∘ directRootSummaryTargets) (decoder 131))
    ((directRootSummaryInitNativeCode jStar).rename native)

private structure DirectRootSummarySeeds (H J jStar count : ℕ) (x : Data 87) : Prop where
  path : x.regs 68 = prepComponentPathBase H count
  preorder : x.regs 69 = prepComponentPreorderWords J jStar
  stack : x.regs 70 = prepComponentStackWords J jStar
  geometry : x.regs 71 = prepComponentGeometryWords J
  header : x.regs 72 = prepComponentHeaderBase H count
  one : x.regs 73 = 1
  stage : x.regs 74 = J

private theorem direct_root_summary_addresses_exec {W L H J jStar count : ℕ} {x : Data 87}
    (h : DirectRootSummarySeeds H J jStar count x)
    (hFit : Fits W (directRootMaskBase H J jStar count + 5)) :
    ∃ y, ExecBounded W L directRootSummaryAddresses x y 4 ∧
      y.regs 0 = prepComponentGeometryBase H J jStar count 0 ∧
      y.regs 77 = directRootMaskBase H J jStar count ∧ y.mem = x.mem := by
  let path := prepComponentPathBase H count
  let preorder := prepComponentPreorderWords J jStar
  let stack := prepComponentStackWords J jStar
  let geom := prepComponentGeometryBase H J jStar count 0
  let masks := directRootMaskBase H J jStar count
  have hGeom : geom = path + 1 + preorder + stack := by
    simp only [geom, path, preorder, stack, prepComponentGeometryBase, prepComponentStackBase,
      prepComponentCandidateBase, Nat.zero_mul, Nat.add_zero]
  have hMasks : masks = geom + prepComponentGeometryWords J := rfl
  have h0 : Fits W (path + 1) := hFit.of_le (by
    change _ ≤ masks + 5; rw [hMasks, hGeom]; omega)
  have h1 : Fits W (path + 1 + preorder) := hFit.of_le (by
    change _ ≤ masks + 5; rw [hMasks, hGeom]; omega)
  have h2 : Fits W (path + 1 + preorder + stack) := hFit.of_le (by
    change _ ≤ masks + 5; rw [hMasks, hGeom]; omega)
  have h3 : Fits W (path + 1 + preorder + stack + prepComponentGeometryWords J) := hFit.of_le (by
    change _ ≤ masks + 5; rw [hMasks, hGeom]; omega)
  have hRun : ∃ y, Exec W directRootSummaryAddresses x y 4 ∧
      y.regs 0 = geom ∧ y.regs 77 = masks ∧ y.mem = x.mem := by
    unfold directRootSummaryAddresses
    wram_exec [h.path, h.preorder, h.stack, h.geometry, h.one, h0, h1, h2, h3, path, preorder, stack]
    exact ⟨hGeom.symm, (hMasks.trans (congrArg (· + prepComponentGeometryWords J) hGeom)).symm, rfl⟩
  obtain ⟨y, hy, hGeomReg, hMaskReg, hMem⟩ := hRun
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by decide) hy.within, hGeomReg, hMaskReg, hMem⟩

private theorem direct_root_summary_load_exec {W L offset : ℕ} {dst base : Fin 87} {x : Data 87}
    (hBase : base ≠ 76)
    (hFit : Fits W (x.regs base + offset))
    (hBound : x.regs base + offset < L) :
    ∃ y, ExecBounded W L (directRootSummaryLoad dst base offset) x y 3 ∧
      y.regs dst = x.mem (x.regs base + offset) ∧ y.mem = x.mem := by
  let a := x.set 76 offset
  let b := a.set 76 (x.regs base + offset)
  let y := b.set dst (x.mem (x.regs base + offset))
  have ha : ExecBounded (B := Basis.standard) W L (.op (.const 76 offset)) x a 1 :=
    ExecBounded.const (hFit.of_le (Nat.le_add_left _ _))
  have haBase : a.regs base = x.regs base := Data.set_regs_of_ne hBase _
  have haOffset : a.regs 76 = offset := Data.set_regs_self ..
  have hb : ExecBounded W L (.op (.bin .add 76 base 76)) a b 1 := by
    simpa only [BinOp.eval, haBase, haOffset] using
      (ExecBounded.bin (L := L) (x := a) (d := 76) (i := base)
        (j := 76) (f := .add) (by simpa only [BinOp.eval, haBase, haOffset] using hFit))
  have hbAddress : b.regs 76 = x.regs base + offset := Data.set_regs_self ..
  have hy : ExecBounded (B := Basis.standard) W L (.op (.load dst 76)) b y 1 := by
    simpa only [hbAddress, show b.mem = x.mem from rfl] using
      (ExecBounded.load (B := Basis.standard) (w := W) (L := L) (x := b) (d := dst) (a := 76)
        (by rw [hbAddress]; exact hBound))
  exact ⟨y, ha.seq (hb.seq hy), Data.set_regs_self .., rfl⟩

private theorem direct_root_summary_dimensions_exec {W L J jStar : ℕ} {x : Data 87}
    (hOne : x.regs 73 = 1) (hStage : x.regs 74 = J)
    (hCutFit : Fits W jStar) (hWidthFit : Fits W (lagrangeWidth jStar))
    (hCountFit : Fits W (truncationBlocks J jStar)) :
    ∃ y, ExecBounded W L (directRootSummaryDimensions jStar) x y 5 ∧
      y.regs 2 = truncationBlocks J jStar ∧ y.regs 3 = lagrangeWidth jStar ∧
      y.regs 75 = W ∧ y.mem = x.mem := by
  have hDepth : Fits W (J - jStar) := hCountFit.of_le Nat.lt_two_pow_self.le
  have hCount : 1 <<< (J - jStar) = truncationBlocks J jStar := by
    simp only [Nat.shiftLeft_eq, Nat.one_mul, truncationBlocks]
  have hRun : ∃ y, Exec W (directRootSummaryDimensions jStar) x y 5 ∧
      y.regs 2 = truncationBlocks J jStar ∧ y.regs 3 = lagrangeWidth jStar ∧
      y.regs 75 = W ∧ y.mem = x.mem := by
    unfold directRootSummaryDimensions
    wram_exec [hOne, hStage, hCutFit, hWidthFit, hDepth, hCount, hCountFit, Nat.lt_two_pow_self]
    simp +decide [Data.set]
  obtain ⟨y, hy, hyCount, hyWidth, hyPhysical, hyMem⟩ := hRun
  have hReg : IsRegOnlyCode (directRootSummaryDimensions 0) := by decide
  exact ⟨y, ExecBounded.of_execWithin_regOnly hReg hy.within, hyCount, hyWidth, hyPhysical, hyMem⟩

private theorem direct_root_summary_native_exec {W L H J jStar count : ℕ} {x : Data 87}
    (h : DirectRootSummarySeeds H J jStar count x)
    (hHeader : prepComponentHeaderBase H count + 1 < directRootMaskBase H J jStar count + 5)
    (hFit : Fits W (directRootMaskBase H J jStar count + 5))
    (hBound : directRootMaskBase H J jStar count + 5 ≤ L)
    (hCutFit : Fits W jStar) (hWidthFit : Fits W (lagrangeWidth jStar))
    (hCountFit : Fits W (truncationBlocks J jStar)) :
    ∃ y, ExecBounded W L (directRootSummaryInitNativeCode jStar) x y 19 ∧
      y.regs 0 = prepComponentGeometryBase H J jStar count 0 ∧
      y.regs 2 = truncationBlocks J jStar ∧ y.regs 3 = lagrangeWidth jStar ∧
      y.regs 75 = W ∧ y.mem = x.mem ∧
      y.regs 78 = x.mem (prepComponentHeaderBase H count + 1) ∧
      y.regs 79 = x.mem (directRootMaskBase H J jStar count) ∧
      y.regs 80 = x.mem (directRootMaskBase H J jStar count + 3) ∧
      y.regs 81 = x.mem (directRootMaskBase H J jStar count + 4) := by
  let masks := directRootMaskBase H J jStar count
  obtain ⟨a, ha, haGeom, haMask, haMem⟩ := direct_root_summary_addresses_exec (L := L) h hFit
  have haHeader : a.regs 72 = prepComponentHeaderBase H count :=
    (ha.regs_eq (reg := 72) (by decide)).trans h.header
  obtain ⟨b, hb, hbLow, hbMem⟩ := direct_root_summary_load_exec
    (dst := 78) (base := 72) (offset := 1) (x := a) (L := L) (by decide)
    (by rw [haHeader]; exact hFit.of_le hHeader.le)
    (by rw [haHeader]; exact hHeader.trans_le hBound)
  have hbMask : b.regs 77 = masks := (hb.regs_eq (reg := 77) (by decide)).trans haMask
  let c := b.set 79 (b.mem (b.regs 77))
  have hc : ExecBounded (B := Basis.standard) W L (.op (.load 79 77)) b c 1 :=
    ExecBounded.load (by rw [hbMask]; change masks + 5 ≤ L at hBound; omega)
  have hcMask : c.regs 77 = masks := (hc.regs_eq (reg := 77) (by decide)).trans hbMask
  obtain ⟨d, hd, hdLow, hdMem⟩ := direct_root_summary_load_exec
    (dst := 80) (base := 77) (offset := 3) (x := c) (L := L) (by decide)
    (by rw [hcMask]; exact hFit.of_le (by change masks + 3 ≤ masks + 5; omega))
    (by rw [hcMask]; change masks + 5 ≤ L at hBound; omega)
  have hdMask : d.regs 77 = masks := (hd.regs_eq (reg := 77) (by decide)).trans hcMask
  obtain ⟨e, he, heHigh, heMem⟩ := direct_root_summary_load_exec
    (dst := 81) (base := 77) (offset := 4) (x := d) (L := L) (by decide)
    (by rw [hdMask]; exact hFit.of_le (by change masks + 4 ≤ masks + 5; omega))
    (by rw [hdMask]; change masks + 5 ≤ L at hBound; omega)
  have hRead := ha.seq (hb.seq (hc.seq (hd.seq he)))
  obtain ⟨y, hy, hyCount, hyWidth, hyPhysical, hyMem⟩ :=
    direct_root_summary_dimensions_exec (W := W) (L := L) (jStar := jStar)
      ((hRead.regs_eq (reg := 73) (by decide)).trans h.one)
      ((hRead.regs_eq (reg := 74) (by decide)).trans h.stage) hCutFit hWidthFit hCountFit
  have hAll := hb.seq (hc.seq (hd.seq (he.seq hy)))
  have hyKeep (i : Fin 87) (hi : i ∉ ([2, 3, 75, 76] : List (Fin 87))) : y.regs i = e.regs i := by
    have hReg : ∀ k : Fin 87, k ∉ ([2, 3, 75, 76] : List (Fin 87)) →
        (directRootSummaryDimensions 0).Preserves k := by decide
    exact hy.regs_eq (hReg i hi)
  refine ⟨y, ha.seq hAll, ?_, hyCount, hyWidth, hyPhysical,
    hyMem.trans (heMem.trans (hdMem.trans (hbMem.trans haMem))), ?_, ?_, ?_, ?_⟩
  · rw [hyKeep 0 (by decide), (hb.seq (hc.seq (hd.seq he))).regs_eq (reg := 0) (by decide), haGeom]
  · rw [hyKeep 78 (by decide), (hc.seq (hd.seq he)).regs_eq (reg := 78) (by decide), hbLow, haHeader, haMem]
  · rw [hyKeep 79 (by decide), (hd.seq he).regs_eq (reg := 79) (by decide)]
    change b.mem (b.regs 77) = _
    rw [hbMask, hbMem, haMem]
  · rw [hyKeep 80 (by decide), he.regs_eq (reg := 80) (by decide), hdLow, hcMask]
    change b.mem (masks + 3) = _
    rw [hbMem, haMem]
  · rw [hyKeep 81 (by decide), heHigh, hdMask, hdMem]
    change b.mem (masks + 4) = _
    rw [hbMem, haMem]

private theorem split_high_fits {W width value : ℕ} (h : value < 2 ^ width) (hWidth : width ≤ 2 * W) :
    Fits W (value / 2 ^ W) := by
  change value / 2 ^ W < 2 ^ W
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos W)).2
  rw [← pow_add, ← two_mul]
  exact h.trans_le (Nat.pow_le_pow_right two_pos hWidth)

private theorem rootLetterCoord_eq_binaryLetter : rootLetterCoord = TwoBuild.binaryLetter := by
  ext x
  exact Fin.ext rfl

set_option maxHeartbeats 1500000 in
/-- An accepted root component supplies the exact frozen coordinate inputs for its pair.
Every load stays below the prepared workspace endpoint, and the disjoint bank is preserved. -/
theorem direct_root_summary_init_execBounded {r W L n H jStar level slot span : ℕ}
    {decoder : Fin 144 → Fin r} {header : Fin 7 → Fin r} {origin x : Data r}
    (native : Fin 87 → Fin r) (hNative : native.Injective)
    (hSeparate : ∀ i k, decoder i ≠ native k)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation)
    (hStar : 1 ≤ jStar) (hj : jStar < firstTreeStage n)
    (p : TabulationPair F2 ((configuration tower trunc hStar).stage (firstTreeStage n) hj).labels)
    (hDigit : ((configuration tower trunc hStar).pairCoord hj (root n jStar).letterCoord p).val =
      componentPairDigit (firstTreeStage n) jStar (level + 1) slot ⟨0, Nat.succ_pos _⟩)
    (hPrepared : DirectLeafPreparedComponent decoder header W H (firstTreeStage n) jStar level slot span
      trunc hStar origin x)
    (hAccepted : x.regs (decoder 94) = 1)
    (hJ3 : 3 ≤ firstTreeStage n) (hWidth : lagrangeWidth (firstTreeStage n) ≤ 2 * W)
    (hCutWidth : lagrangeWidth jStar ≤ W)
    (hFit : Fits W L) (hWork : prepComponentWorkspaceEnd H (firstTreeStage n) jStar (level + 1) ≤ L) :
    ∃ y, ExecBounded W L (directRootSummaryInitCode native decoder jStar) x y 27 ∧
      DirectRootCoordinateStatic p W (prepComponentGeometryBase H (firstTreeStage n) jStar (level + 1) 0)
        (y.comap native) ∧ y.mem = x.mem ∧ (∀ i, (∀ k, native k ≠ i) → y.regs i = x.regs i) := by
  let J := firstTreeStage n
  let count := level + 1
  let geom := prepComponentGeometryBase H J jStar count 0
  let masks := directRootMaskBase H J jStar count
  let cfg := configuration tower trunc hStar
  let stage := certifiedStage trunc hStar hj
  let path := decodedPathOfTrace (J - jStar) (stage.trace.label p.1).val
  let compact := componentPairDigit J jStar count slot ⟨0, Nat.succ_pos _⟩ % componentSharedRadix J jStar 0
  let expanded := expandedSharedWord path.sharedMask compact (lagrangeWidth J)
  have hRoot := (hPrepared.ancestors.root (Nat.succ_pos _) hAccepted).occupied (root n jStar) tower hj p hDigit
  change DirectRootGeometryAt W H J jStar count compact path x.mem at hRoot
  have hShared := (canonicalComponentPair_split (root n jStar) tower trunc hStar hj p).2
  rw [hDigit] at hShared
  change compact = TwoBuild.listCode (sharedWordCode 1 rootLetterCoord p) at hShared
  have hCompact : compact = (packedSharedCode (m := 1) TwoBuild.binaryLetter
      ((cfg.stage J hj).labels.path p.1).sharedPositions p.2).val := by
    rw [shared_word_code_eq_digits, TwoBuild.listCode_binaryDigits_of_lt
      (packedSharedCode (m := 1) rootLetterCoord _ p.2).isLt, rootLetterCoord_eq_binaryLetter] at hShared
    exact hShared
  have hMask : path.sharedMask = recordPositionMask ((cfg.stage J hj).labels.path p.1).sharedPositions :=
    ((decodedPathOfLabel_geometry stage.trace stage.trace_valid p.1).2.1).trans
      (finset_position_mask_eq_record_position_mask _)
  have hMaskBound : masks + 5 ≤ L := by
    have hModuli : prepComponentCandidateBase H J jStar count 1 ≤ prepComponentModuliBase H J jStar count := by
      unfold prepComponentModuliBase prepComponentCandidateBase
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_pos _)) _
    have hEnd : prepComponentModuliBase H J jStar count ≤ prepComponentWorkspaceEnd H J jStar count := by
      unfold prepComponentWorkspaceEnd prepComponentScalarBase
      omega
    exact (directComponentRootMasks_le_next hJ3).trans (hModuli.trans (hEnd.trans hWork))
  have hMaskFit := hFit.of_le hMaskBound
  have hGeomWords : prepComponentGeometryWords J ≤ masks + 5 := by
    change prepComponentGeometryWords J ≤ geom + prepComponentGeometryWords J + 5
    omega
  have hHeaderBound : prepComponentHeaderBase H count + 1 < masks + 5 := by
    dsimp only [masks, count, directRootMaskBase, prepComponentAncestryBase,
      prepComponentGeometryBase, prepComponentStackBase, prepComponentCandidateBase,
      prepComponentPathBase, prepComponentHeaderBase, Nat.zero_mul, Nat.add_zero]
    omega
  have hStageWords : 2 ^ J ≤ prepComponentGeometryWords J :=
    Nat.pow_le_pow_right two_pos (Nat.le_succ _)
  have hCutFit : Fits W jStar :=
    hMaskFit.of_le ((hj.le.trans Nat.lt_two_pow_self.le).trans (hStageWords.trans hGeomWords))
  have hCountFit : Fits W (truncationBlocks J jStar) :=
    hMaskFit.of_le ((Nat.pow_le_pow_right two_pos (Nat.sub_le ..)).trans (hStageWords.trans hGeomWords))
  obtain ⟨a, ha, haMem, haCopy, haKeep⟩ := copyBank_execBounded (B := Basis.standard)
    (decoder ∘ directRootSummarySources) (native ∘ directRootSummaryTargets) (decoder 131)
    (hNative.comp (by decide)) (fun i k => hSeparate _ _) W L x
  have hLayout := hPrepared.ancestors.layout
  have haSeeds : DirectRootSummarySeeds H J jStar count (a.comap native) := by
    exact ⟨(haCopy 0).trans hLayout.pathBase, (haCopy 1).trans hLayout.preorderWords,
      (haCopy 2).trans hLayout.stackWords, (haCopy 3).trans hLayout.geometryWords,
      (haCopy 4).trans hLayout.headerBase, (haCopy 5).trans hLayout.one, (haCopy 6).trans hLayout.stage⟩
  obtain ⟨y, hy, ⟨hyGeom, hyCount, hyCut, hyWidth, hyMem, hyMLo, hyMHi, hySLo, hySHi⟩, hyKeep⟩ :=
    TreeMain.execBounded_rename_post (x := a) hNative
      (direct_root_summary_native_exec (W := W) (L := L) haSeeds hHeaderBound hMaskFit hMaskBound
        hCutFit (hCutWidth.trans_lt Nat.lt_two_pow_self) hCountFit)
  have hMLo : (y.comap native).regs 78 = path.sharedMask % 2 ^ W := by
    rw [hyMLo, Data.comap_mem, haMem]
    exact hRoot.header.get 1 (by change 1 < 5; decide)
  have hMHi : (y.comap native).regs 79 = path.sharedMask / 2 ^ W := by
    rw [hyMHi, Data.comap_mem, haMem]
    exact hRoot.masks.get 0 (by change 0 < 5; decide)
  have hSLo : (y.comap native).regs 80 = expanded % 2 ^ W := by
    rw [hySLo, Data.comap_mem, haMem]
    exact hRoot.masks.get 3 (by change 3 < 5; decide)
  have hSHi : (y.comap native).regs 81 = expanded / 2 ^ W := by
    rw [hySHi, Data.comap_mem, haMem]
    exact hRoot.masks.get 4 (by change 4 < 5; decide)
  have hMaskSmall : path.sharedMask < 2 ^ lagrangeWidth J := by
    rw [hMask, ← finset_position_mask_eq_record_position_mask]
    exact finsetPositionMask_fits _
  have hExpandedSmall : expanded < 2 ^ lagrangeWidth J := expanded_shared_word_lt ..
  refine ⟨y, ha.seq hy, ⟨hyGeom, hyCount, hyCut, hyWidth, ?_, ?_, ?_⟩, hyMem.trans haMem, ?_⟩
  · intro i
    have hLow (v : ℕ) : Fits W (v % 2 ^ W) := Nat.mod_lt _ (Nat.two_pow_pos W)
    fin_cases i <;> first
    | exact hMLo.symm ▸ hLow _
    | exact hMHi.symm ▸ split_high_fits hMaskSmall hWidth
    | exact hSLo.symm ▸ hLow _
    | exact hSHi.symm ▸ split_high_fits hExpandedSmall hWidth
  · rw [hMLo, hMHi, twoWordValue_split, hMask]
  · rw [hSLo, hSHi, twoWordValue_split]
    change expandedSharedWord path.sharedMask compact (lagrangeWidth J) = _
    rw [hMask, hCompact]
  · intro i hi
    exact (hyKeep i hi).trans (haKeep i (fun k => hi _))

end DesignPIR.Lib.RTreeTime
