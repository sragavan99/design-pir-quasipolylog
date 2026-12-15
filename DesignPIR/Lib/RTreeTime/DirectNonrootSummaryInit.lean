import DesignPIR.Lib.RTreeTime.DirectNonrootCoordinate
import DesignPIR.Lib.RTreeTime.DirectRootSummaryInit

/-! Initialize the nonroot coordinate bank from a retained component row and geometry header. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit Summaries SummariesAlt TreeBuild TreeMain TreeServers TwoServers

open private directRootSummaryLoad direct_root_summary_load_exec
  from DesignPIR.Lib.RTreeTime.DirectRootSummaryInit

set_option autoImplicit false

private def directNonrootSummaryInitNativeCode (jStar i : ℕ) : Code Basis.standard 87 :=
  .seq (directRootSummaryLoad 2 68 (6 * i + 2)) <|
  .seq (directRootSummaryLoad 39 68 (6 * i + 1)) <|
  .seq (directRootSummaryLoad 42 68 (6 * i + 5)) <|
  .seq (directRootSummaryLoad 41 69 (5 * i + 1)) <|
  .seq (directRootSummaryLoad 38 69 (5 * i + 2)) <|
  .seq (directRootSummaryLoad 0 69 (5 * i + 3)) <|
  .seq (.op (.bin .sub 0 0 2)) (.op (.const 3 (lagrangeWidth jStar)))

private abbrev directNonrootSummarySources : Fin 2 → Fin 144 := ![128, 138]
private abbrev directNonrootSummaryTargets : Fin 2 → Fin 87 := ![68, 69]

/-- Load the retained nonroot inputs for row `i` into the coordinate bank.
The caller supplies the record address in native register 56. -/
def directNonrootSummaryInitCode {r : ℕ} (native : Fin 87 → Fin r)
    (decoder : Fin 144 → Fin r) (jStar i : ℕ) : Code Basis.standard r :=
  .seq (copyBank (decoder ∘ directNonrootSummarySources) (native ∘ directNonrootSummaryTargets)
    (decoder 131)) ((directNonrootSummaryInitNativeCode jStar i).rename native)

private structure DirectNonrootSummarySeeds (j jStar m i component header geom sharedMask sharedWord : ℕ)
    (x : Data 87) : Prop where
  componentBase : x.regs 68 = component
  headerBase : x.regs 69 = header
  terminalCount : x.mem (component + (6 * i + 2)) = truncationBlocks j jStar
  letterWidth : x.mem (component + (6 * i + 1)) = m
  sharedWord_eq : x.mem (component + (6 * i + 5)) = sharedWord
  sharedMask_eq : x.mem (header + (5 * i + 1)) = sharedMask
  parentWidth : x.mem (header + (5 * i + 2)) = lagrangeWidth j
  positions : x.mem (header + (5 * i + 3)) = geom + truncationBlocks j jStar

private theorem direct_nonroot_summary_init_native_exec {W L j jStar m i component header geom
    sharedMask sharedWord records : ℕ} {x : Data 87}
    (h : DirectNonrootSummarySeeds j jStar m i component header geom sharedMask sharedWord x)
    (hRecords : x.regs 56 = records) (hFit : Fits W L) (hCutWidth : lagrangeWidth jStar ≤ W)
    (hComponent : component + 6 * i + 6 ≤ L) (hHeader : header + 5 * i + 5 ≤ L)
    (hGeom : geom ≤ L) :
    ∃ y, ExecBounded W L (directNonrootSummaryInitNativeCode jStar i) x y 20 ∧
      DirectNonrootCoordinatePrepareAt j jStar m geom records sharedMask sharedWord y ∧
      y.mem = x.mem := by
  have hCompAddr {k : ℕ} (hk : k < 6) : component + (6 * i + k) < L := by omega
  have hHeaderAddr {k : ℕ} (hk : k < 5) : header + (5 * i + k) < L := by omega
  obtain ⟨a, ha, haCount, haMem⟩ := direct_root_summary_load_exec
    (dst := 2) (base := 68) (offset := 6 * i + 2) (x := x) (L := L) (by decide)
    (by rw [h.componentBase]; exact hFit.of_le (hCompAddr (by decide)).le)
    (by rw [h.componentBase]; exact hCompAddr (by decide))
  have haComp : a.regs 68 = component := (ha.regs_eq (by simp +decide [directRootSummaryLoad, Code.Preserves, Op.dest])).trans h.componentBase
  obtain ⟨b, hb, hbBits, hbMem⟩ := direct_root_summary_load_exec
    (dst := 39) (base := 68) (offset := 6 * i + 1) (x := a) (L := L) (by decide)
    (by rw [haComp]; exact hFit.of_le (hCompAddr (by decide)).le)
    (by rw [haComp]; exact hCompAddr (by decide))
  have hbComp : b.regs 68 = component := (hb.regs_eq (by simp +decide [directRootSummaryLoad, Code.Preserves, Op.dest])).trans haComp
  obtain ⟨c, hc, hcWord, hcMem⟩ := direct_root_summary_load_exec
    (dst := 42) (base := 68) (offset := 6 * i + 5) (x := b) (L := L) (by decide)
    (by rw [hbComp]; exact hFit.of_le (hCompAddr (by decide)).le)
    (by rw [hbComp]; exact hCompAddr (by decide))
  have hcHeader : c.regs 69 = header :=
    ((ha.seq (hb.seq hc)).regs_eq (by simp +decide [directRootSummaryLoad, Code.Preserves, Op.dest])).trans h.headerBase
  obtain ⟨d, hd, hdMask, hdMem⟩ := direct_root_summary_load_exec
    (dst := 41) (base := 69) (offset := 5 * i + 1) (x := c) (L := L) (by decide)
    (by rw [hcHeader]; exact hFit.of_le (hHeaderAddr (by decide)).le)
    (by rw [hcHeader]; exact hHeaderAddr (by decide))
  have hdHeader : d.regs 69 = header := (hd.regs_eq (by simp +decide [directRootSummaryLoad, Code.Preserves, Op.dest])).trans hcHeader
  obtain ⟨e, he, heWidth, heMem⟩ := direct_root_summary_load_exec
    (dst := 38) (base := 69) (offset := 5 * i + 2) (x := d) (L := L) (by decide)
    (by rw [hdHeader]; exact hFit.of_le (hHeaderAddr (by decide)).le)
    (by rw [hdHeader]; exact hHeaderAddr (by decide))
  have heHeader : e.regs 69 = header := (he.regs_eq (by simp +decide [directRootSummaryLoad, Code.Preserves, Op.dest])).trans hdHeader
  obtain ⟨f, hf, hfPositions, hfMem⟩ := direct_root_summary_load_exec
    (dst := 0) (base := 69) (offset := 5 * i + 3) (x := e) (L := L) (by decide)
    (by rw [heHeader]; exact hFit.of_le (hHeaderAddr (by decide)).le)
    (by rw [heHeader]; exact hHeaderAddr (by decide))
  have hfCount : f.regs 2 = truncationBlocks j jStar := by
    rw [(hb.seq (hc.seq (hd.seq (he.seq hf)))).regs_eq (reg := 2) (by simp +decide [directRootSummaryLoad, Code.Preserves, Op.dest]), haCount,
      h.componentBase, h.terminalCount]
  have hfPos : f.regs 0 = geom + truncationBlocks j jStar := by
    rw [hfPositions, heHeader, heMem, hdMem, hcMem, hbMem, haMem, h.positions]
  have hSub : BinOp.sub.eval (f.regs 0) (f.regs 2) = geom := by
    rw [hfPos, hfCount]
    exact Nat.add_sub_cancel _ _
  let g := f.set 0 geom
  have hg : ExecBounded W L (.op (.bin .sub 0 0 2)) f g 1 := by
    simpa only [hSub, g] using
      (ExecBounded.bin (L := L) (x := f) (d := 0) (i := 0) (j := 2) (f := .sub)
        (hSub.symm ▸ hFit.of_le hGeom))
  let y := g.set 3 (lagrangeWidth jStar)
  have hy : ExecBounded (B := Basis.standard) W L (.op (.const 3 (lagrangeWidth jStar))) g y 1 :=
    ExecBounded.const (hCutWidth.trans_lt Nat.lt_two_pow_self)
  have hRun := ha.seq (hb.seq (hc.seq (hd.seq (he.seq (hf.seq (hg.seq hy))))))
  refine ⟨y, hRun, ⟨?_, ?_, Data.set_regs_self .., ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (hy.regs_eq (by simp +decide [Code.Preserves, Op.dest])).trans (Data.set_regs_self ..)
  · exact ((hg.seq hy).regs_eq (by simp +decide [Code.Preserves, Op.dest])).trans hfCount
  · rw [(hf.seq (hg.seq hy)).regs_eq (reg := 38) (by simp +decide [directRootSummaryLoad, Code.Preserves, Op.dest]), heWidth, hdHeader,
      hdMem, hcMem, hbMem, haMem, h.parentWidth]
  · rw [(hc.seq (hd.seq (he.seq (hf.seq (hg.seq hy))))).regs_eq (reg := 39) (by simp +decide [directRootSummaryLoad, Code.Preserves, Op.dest]),
      hbBits, haComp, haMem, h.letterWidth]
  · rw [(he.seq (hf.seq (hg.seq hy))).regs_eq (reg := 41) (by simp +decide [directRootSummaryLoad, Code.Preserves, Op.dest]), hdMask, hcHeader,
      hcMem, hbMem, haMem, h.sharedMask_eq]
  · rw [(hd.seq (he.seq (hf.seq (hg.seq hy)))).regs_eq (reg := 42) (by simp +decide [directRootSummaryLoad, Code.Preserves, Op.dest]),
      hcWord, hbComp, hbMem, haMem, h.sharedWord_eq]
  · exact (hRun.regs_eq (by simp +decide [directRootSummaryLoad, Code.Preserves, Op.dest])).trans hRecords
  · exact hfMem.trans (heMem.trans (hdMem.trans (hcMem.trans (hbMem.trans haMem))))

set_option maxHeartbeats 1000000 in
/-- The accepted nonroot pair and its retained geometry supply the coordinate call's
static inputs. The register frame preserves every bank disjoint from the native bank. -/
theorem direct_nonroot_summary_init_execBounded {r W L n H J j jStar level slot span records : ℕ}
    {decoder : Fin 144 → Fin r} {header : Fin 7 → Fin r} {origin x : Data r}
    (native : Fin 87 → Fin r) (hNative : native.Injective)
    (hSeparate : ∀ i k, decoder i ≠ native k)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation)
    (hStar : 1 ≤ jStar) (hj : jStar < j) (i : Fin (level + 1)) (hi : 0 < i.val)
    (u : TaskAt n J jStar i.val j)
    (p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j hj).labels)
    (hDigit : ((configuration tower trunc hStar).pairCoord hj u.letterCoord p).val =
      componentPairDigit J jStar (level + 1) slot i)
    (hPrepared : DirectLeafPreparedComponent decoder header W H J jStar level slot span trunc hStar origin x)
    (hAccepted : x.regs (decoder 94) = 1) (hRecords : x.regs (native 56) = records)
    (hCutWidth : lagrangeWidth jStar ≤ W)
    (hFit : Fits W L) (hWork : prepComponentWorkspaceEnd H J jStar (level + 1) ≤ L) :
    let cfg := configuration tower trunc hStar
    let geom := prepComponentGeometryBase H J jStar (level + 1) i.val
    let geomEnd := geom + truncationBlocks j jStar + truncationBlocks j jStar * lagrangeWidth jStar
    ∃ y, ExecBounded W L (directNonrootSummaryInitCode native decoder jStar i.val) x y 23 ∧
      DirectNonrootCoordinatePrepareAt j jStar (depirLevelBounds J jStar i.val).alphabetLog geom records
        (recordPositionMask ((cfg.stage j hj).labels.path p.1).sharedPositions)
        (packedSharedCode u.letterCoord ((cfg.stage j hj).labels.path p.1).sharedPositions p.2).val
        (y.comap native) ∧
      Block.HoldsList geom
        ((decodedPathOfTrace (j - jStar) ((certifiedStage trunc hStar hj).trace.label p.1).val).geometryWords jStar)
        y.mem ∧ Fits W geomEnd ∧ geomEnd ≤ L ∧ y.mem = x.mem ∧
      (∀ k, (∀ l, native l ≠ k) → y.regs k = x.regs k) := by
  dsimp only
  let cfg := configuration tower trunc hStar
  let stage := certifiedStage trunc hStar hj
  let path := decodedPathOfTrace (j - jStar) (stage.trace.label p.1).val
  let count := level + 1
  let geom := prepComponentGeometryBase H J jStar count i.val
  let hdBase := prepComponentHeaderBase H count
  let mask := recordPositionMask ((cfg.stage j hj).labels.path p.1).sharedPositions
  let word := (packedSharedCode u.letterCoord ((cfg.stage j hj).labels.path p.1).sharedPositions p.2).val
  let blocks := truncationBlocks j jStar
  have hAncestor := hPrepared.ancestors
  obtain ⟨_, hGeometry, hHeader⟩ := (hAncestor.rows i hi i.isLt hAccepted).occupied u tower hj p hDigit
  have hMask : path.sharedMask = mask :=
    ((decodedPathOfLabel_geometry stage.trace stage.trace_valid p.1).2.1).trans
      (finset_position_mask_eq_record_position_mask _)
  have hShared := (canonicalComponentPair_split u tower trunc hStar hj p).2
  rw [hDigit, shared_word_code_eq_digits,
    TwoBuild.listCode_binaryDigits_of_lt (packedSharedCode u.letterCoord _ p.2).isLt] at hShared
  have hjTop : j ≤ J := u.stage_eq.le.trans (Nat.sub_le ..)
  have hMod : prepComponentModuliBase H J jStar count ≤ L := by
    apply Nat.le_trans _ hWork
    change prepComponentModuliBase H J jStar (level + 1) ≤ _
    unfold prepComponentWorkspaceEnd prepComponentScalarBase
    omega
  have hComponentEnd : H + 6 * i.val + 6 ≤ L := by
    apply Nat.le_trans _ hMod
    unfold prepComponentModuliBase prepComponentCandidateBase prepComponentPathBase
    have := i.isLt
    change _ < count at this
    omega
  have hHeaderEnd : hdBase + 5 * i.val + 5 ≤ L := by
    apply Nat.le_trans _ hMod
    unfold hdBase prepComponentHeaderBase prepComponentModuliBase prepComponentCandidateBase prepComponentPathBase
    have := i.isLt
    change _ < count at this
    omega
  have hGeomEnd : geom + blocks + blocks * lagrangeWidth jStar ≤ L :=
    (prep_component_terminal_geometry_end (H := H) i hjTop hj.le).trans hMod
  obtain ⟨a, ha, haMem, haCopies, haKeep⟩ := copyBank_execBounded (B := Basis.standard)
    (decoder ∘ directNonrootSummarySources) (native ∘ directNonrootSummaryTargets) (decoder 131)
    (hNative.comp (by decide)) (fun k l => hSeparate _ _) W L x
  have haSeeds : DirectNonrootSummarySeeds j jStar (depirLevelBounds J jStar i.val).alphabetLog
      i.val H hdBase geom mask word (a.comap native) := by
    refine ⟨(haCopies 0).trans hAncestor.layout.base, (haCopies 1).trans hAncestor.layout.headerBase,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Data.comap_mem, haMem, ← Nat.add_assoc]
      exact (hAncestor.component i 2).trans (congrArg (truncationBlocks · jStar) u.stage_eq).symm
    · rw [Data.comap_mem, haMem, ← Nat.add_assoc]
      exact (hAncestor.component i 1).trans (alphabet_bits_eq ..).symm
    · rw [Data.comap_mem, haMem, ← Nat.add_assoc]
      exact (hAncestor.component i 5).trans hShared
    · rw [Data.comap_mem, haMem, ← Nat.add_assoc, ← hMask]
      exact hHeader.get 1 (by change 1 < 5; decide)
    · rw [Data.comap_mem, haMem, ← Nat.add_assoc]
      exact (hHeader.get 2 (by change 2 < 5; decide)).trans
        (congrArg lagrangeWidth (Nat.add_sub_of_le hj.le))
    · rw [Data.comap_mem, haMem, ← Nat.add_assoc]
      exact hHeader.get 3 (by change 3 < 5; decide)
  have haRecord : (a.comap native).regs 56 = records := by
    apply Eq.trans _ hRecords
    exact haKeep _ (fun k => hNative.ne (by fin_cases k <;> decide))
  obtain ⟨y, hy, ⟨hyAt, hyMem⟩, hyKeep⟩ := TreeMain.execBounded_rename_post (x := a) hNative
    (direct_nonroot_summary_init_native_exec haSeeds haRecord hFit hCutWidth hComponentEnd hHeaderEnd
      (by omega : geom ≤ L))
  have hMem : y.mem = x.mem := hyMem.trans haMem
  refine ⟨y, ha.seq hy, hyAt, ?_, hFit.of_le hGeomEnd, hGeomEnd, hMem, ?_⟩
  · rw [hMem]
    exact hGeometry
  · intro k hk
    exact (hyKeep k hk).trans (haKeep k (fun l => hk _))

end DesignPIR.Lib.RTreeTime
