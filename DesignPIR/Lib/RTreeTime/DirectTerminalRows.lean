import DesignPIR.Lib.RTreeTime.DirectRecordCanonicalRows
import DesignPIR.Lib.RTreeTime.DirectRootMultiplier
import DesignPIR.Lib.RTreeTime.DirectTerminalMultiplier

/-! Prepare the direct scanner's typed terminal masks and field multipliers. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM RamKit RAddr Summaries SummariesAlt Tables TreeBuild TreeMain TreeServers TwoServers

private def directTerminalKernelSources {r : ℕ} (decoder : Fin 144 → Fin r) : Fin 5 → Fin r :=
  decoder ∘ ![105, 140, 141, 131, 129]

private def directTerminalKernelTargets {r : ℕ} (kernel : Fin 89 → Fin r) : Fin 5 → Fin r :=
  kernel ∘ ![64, 14, 68, 70, 71]

private def directTerminalKernelCode (jStar level : ℕ) : Code Basis.standard 89 :=
  if level = 0 then directLeafRootMultiplierCode jStar else directLeafTerminalMultiplierCode jStar level

private def directTerminalCountCode {r : ℕ} (component out : Fin r) : Code Basis.standard r :=
  ram[out ← #2; out ← component + out; out ← *out]

private def directTerminalPublishSources {r : ℕ} (decoder : Fin 144 → Fin r) : Fin 2 → Fin r :=
  decoder ∘ ![107, 141]

private def directTerminalPublishTargets {r : ℕ} (out : Fin 3 → Fin r) : Fin 2 → Fin r :=
  out ∘ Fin.castAdd 1

private def directTerminalPublishCode {r : ℕ} (decoder : Fin 144 → Fin r) (out : Fin 3 → Fin r) :
    Code Basis.standard r :=
  .seq (copyBank (directTerminalPublishSources decoder) (directTerminalPublishTargets out) (decoder 131)) <|
  directTerminalCountCode (decoder 104) (out 2)

/-- Select the final geometry row, run its root or descendant multiplier, and install
the answer-mask base, multiplier base, and terminal count in the three output registers. -/
def directTerminalRowsCode {r : ℕ} (banks : LeafPreparationBanks r)
    (kernel : Fin 89 → Fin r) (out : Fin 3 → Fin r) (jStar level : ℕ) : Code Basis.standard r :=
  let decoder := leafPreparationDecoderBank banks
  .seq ((prepComponentSelectRowCode level).rename decoder) <|
  .seq (copyBank (directTerminalKernelSources decoder) (directTerminalKernelTargets kernel) (decoder 131)) <|
  .seq ((directTerminalKernelCode jStar level).rename kernel) (directTerminalPublishCode decoder out)

/-- A common bound on both the split-root and narrow terminal routines, including setup. -/
def directTerminalRowsTime (j jStar : ℕ) : ℕ :=
  23 + 2 * (30 + terminalWeightArrayBudget jStar (j - jStar))

/-- The terminal row and scalar law used by the record product. -/
structure DirectTerminalRowsAt {r n J jStar level j : ℕ}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (u : TaskAt n J jStar level j) (h : jStar < j)
    (p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j h).labels)
    (H : ℕ) (out : Fin 3 → Fin r) (x : Data r) : Prop where
  masksBase : x.regs (out 0) = prepComponentGeometryBase H J jStar (level + 1) level
  scalarsBase : x.regs (out 1) = prepComponentScalarBase H J jStar (level + 1)
  count : x.regs (out 2) = truncationBlocks j jStar
  mask : ∀ ν : Fin (truncationBlocks j jStar),
    x.mem (x.regs (out 0) + ν.val) =
      terminalAnswerMask (((configuration tower trunc hStar).stage j h).labels.path p.1
        |>.terminalAnswerSet ν)
  scalar : ∀ ν : Fin (truncationBlocks j jStar),
    x.mem (x.regs (out 1) + ν.val) =
      stageWord jStar (certifiedStageTerminalScalar (certifiedStage trunc hStar h) p.1 ν)
  functional : ∀ ν c, ((configuration tower trunc hStar).stage j h).data.functional p.1 ν c =
    stageProjection jStar (certifiedStageTerminalScalar (certifiedStage trunc hStar h) p.1 ν * c)

private theorem direct_terminal_count_execBounded {r W L : ℕ} {component out : Fin r} {x : Data r}
    (hSep : component ≠ out) (hFit : Fits W (x.regs component + 2))
    (hBound : x.regs component + 2 < L) :
    ∃ y, ExecBounded W L (directTerminalCountCode component out) x y 3 ∧
      y.regs out = x.mem (x.regs component + 2) ∧ y.mem = x.mem ∧
      ∀ k, k ≠ out → y.regs k = x.regs k := by
  let a := x.set out 2
  let b := a.set out (x.regs component + 2)
  let y := b.set out (x.mem (x.regs component + 2))
  have ha : ExecBounded W L (.op (.const out 2) : Code Basis.standard r) x a 1 :=
    ExecBounded.const (hFit.of_le (Nat.le_add_left ..))
  have hb : ExecBounded W L (.op (.bin .add out component out)) a b 1 := by
    have h : BinOp.add.eval (a.regs component) (a.regs out) = x.regs component + 2 := by
      simp [a, Data.set_regs, hSep, BinOp.eval]
    rw [← h] at hFit
    simpa only [b, h] using (ExecBounded.bin (L := L) (x := a) (d := out) (i := component)
      (j := out) hFit)
  have hy : ExecBounded W L (.op (.load out out) : Code Basis.standard r) b y 1 := by
    have hh : b.regs out = x.regs component + 2 := Data.set_regs_self ..
    rw [← hh] at hBound
    simpa only [y, hh, b, a, Data.set_mem] using
      (ExecBounded.load (B := Basis.standard) (w := W) (d := out) (a := out) (x := b) hBound)
  refine ⟨y, ha.seq (hb.seq hy), Data.set_regs_self .., rfl, ?_⟩
  intro k hk
  simp [a, b, y, Data.set_regs, hk]

private theorem direct_terminal_publish_execBounded {r W L : ℕ} {x : Data r}
    (decoder : Fin 144 → Fin r) (out : Fin 3 → Fin r) (hOut : out.Injective)
    (hSeparate : ∀ k i, out k ≠ decoder i)
    (hFit : Fits W (x.regs (decoder 104) + 2)) (hBelow : x.regs (decoder 104) + 2 < L) :
    ∃ y, ExecBounded W L (directTerminalPublishCode decoder out) x y 6 ∧
      y.regs (out 0) = x.regs (decoder 107) ∧ y.regs (out 1) = x.regs (decoder 141) ∧
      y.regs (out 2) = x.mem (x.regs (decoder 104) + 2) ∧ y.mem = x.mem ∧
      ∀ k, (∀ i, out i ≠ k) → y.regs k = x.regs k := by
  obtain ⟨a, ha, haMem, haCopy, haFrame⟩ := copyBank_execBounded (B := Basis.standard)
    (directTerminalPublishSources decoder) (directTerminalPublishTargets out) (decoder 131)
    (hOut.comp (Fin.castAdd_injective 2 1)) (fun i k => (hSeparate _ _).symm) W L x
  have hComp : a.regs (decoder 104) = x.regs (decoder 104) :=
    haFrame _ (fun k => hSeparate (Fin.castAdd 1 k) 104)
  obtain ⟨y, hy, hyCount, hyMem, hyFrame⟩ := direct_terminal_count_execBounded
    (hSeparate 2 104).symm (hComp.symm ▸ hFit) (hComp.symm ▸ hBelow)
  have hn (k : Fin 3) (hk : k ≠ 2) : out k ≠ out 2 := fun he => hk (hOut he)
  refine ⟨y, ha.seq hy, (hyFrame _ (hn 0 (by decide))).trans (haCopy 0),
    (hyFrame _ (hn 1 (by decide))).trans (haCopy 1), ?_, hyMem.trans haMem, ?_⟩
  · rwa [haMem, hComp] at hyCount
  · intro k hk
    exact (hyFrame k (hk 2).symm).trans (haFrame k (fun i => hk (Fin.castAdd 1 i)))

private theorem direct_terminal_select_preserves {r : Fin 144} (i : ℕ)
    (hr : r.val < 104 ∨ 110 ≤ r.val) : (prepComponentSelectRowCode i).Preserves r := by
  have hs : ∀ (k : Fin 144), 104 ≤ k.val → k.val < 110 → some k ≠ some r := by
    intro k hl hh he
    have h := Option.some.inj he
    subst r
    omega
  exact ⟨hs 104 (by decide) (by decide), hs 104 (by decide) (by decide),
    hs 105 (by decide) (by decide), hs 105 (by decide) (by decide),
    hs 105 (by decide) (by decide), hs 106 (by decide) (by decide),
    hs 106 (by decide) (by decide), hs 107 (by decide) (by decide),
    hs 108 (by decide) (by decide), hs 109 (by decide) (by decide),
    hs 109 (by decide) (by decide)⟩


private theorem direct_terminal_kernel_execBounded
    {W L H n J jStar level j slot : ℕ} {origin decoder : Data 144} {x : Data 89}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (u : TaskAt n J jStar level j) (h : jStar < j)
    (p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j h).labels)
    (a : DirectComponentAncestorsResult W H J jStar (level + 1) slot (level + 1)
      (Nat.succ_pos _) trunc hStar origin decoder)
    (hValid : decoder.regs 94 = 1)
    (hDigit : ((configuration tower trunc hStar).pairCoord h u.letterCoord p).val =
      componentPairDigit J jStar (level + 1) slot (Fin.last level))
    (hMem : x.mem = decoder.mem)
    (hCandidate : x.regs 64 = prepComponentCandidateBase H J jStar (level + 1) level)
    (hModReg : x.regs 14 = prepComponentModuliBase H J jStar (level + 1))
    (hOut : x.regs 68 = prepComponentScalarBase H J jStar (level + 1))
    (hOne : x.regs 70 = 1) (hStage : x.regs 71 = J)
    (hMod : DegreeModuliAt (prepComponentModuliBase H J jStar (level + 1)) (stageFieldDegree J) x.mem)
    (hW : 0 < W) (hJFit : Fits W J) (hField : stageFieldDegree J < W)
    (hWide : lagrangeWidth J ≤ 2 * W) (hChild : lagrangeWidth (J - 1) ≤ W)
    (hNarrow : level ≠ 0 → lagrangeWidth j ≤ W)
    (hFit : Fits W L) (hWork : prepComponentWorkspaceEnd H J jStar (level + 1) ≤ L) :
    ∃ y, ExecBounded W L (directTerminalKernelCode jStar level) x y
        (2 * (30 + terminalWeightArrayBudget jStar (j - jStar))) ∧
      (∀ ν : Fin (truncationBlocks j jStar),
        y.mem (prepComponentScalarBase H J jStar (level + 1) + ν.val) =
          stageWord jStar (certifiedStageTerminalScalar (certifiedStage trunc hStar h) p.1 ν)) ∧
      ∀ addr, OutsideWords (prepComponentScalarBase H J jStar (level + 1))
          (truncationBlocks j jStar + terminalMultiplierScratchWords j) addr → y.mem addr = x.mem addr := by
  by_cases hlevel : level = 0
  · subst level
    have hj : j = J := by simpa using u.stage_eq
    subst j
    have hPre := ((a.root (Nat.succ_pos 0) hValid).occupied u tower h p hDigit).preorder
    obtain ⟨y, hy, hyCells, hyFrame⟩ := direct_leaf_root_multiplier_execBounded trunc hStar h p.1
      (hMem.symm ▸ hPre) hCandidate hModReg hOut hOne hStage hMod hW hJFit hField hWide hChild hFit hWork
    exact ⟨y, hy.mono (directLeafRootMultiplierTime_le ..), hyCells, hyFrame⟩
  · have iPos : 0 < (Fin.last level).val := Nat.pos_of_ne_zero hlevel
    obtain ⟨hPre, _, _⟩ := (a.rows (Fin.last level) iPos (Fin.last level).isLt hValid).occupied u tower h p hDigit
    obtain ⟨y, hy, hyCells, hyFrame⟩ := direct_leaf_narrow_multiplier_execBounded u h p
      (hMem.symm ▸ hPre) hCandidate hModReg hOut hOne hStage hMod hW hJFit hField (hNarrow hlevel) hFit hWork
    rw [directTerminalKernelCode, ite_eq_right hlevel]
    exact ⟨y, hy.mono (by omega), hyCells, hyFrame⟩

open private occupied_direct_record_geometry from DesignPIR.Lib.RTreeTime.DirectRecordCanonicalRows
open private direct_descriptor_component_bounds from DesignPIR.Lib.RTreeTime.DirectRecordDescriptors

set_option maxHeartbeats 1000000 in
/-- Run the terminal multiplier from the occupied component prefix. The output masks and
multipliers are ready for the direct record product. The geometry and component digit rows
stay available for the descriptor installer. -/
theorem direct_terminal_rows_execBounded
    {r W L H n J jStar level j slot span : ℕ} {origin x : Data r}
    (banks : LeafPreparationBanks r) (kernel : Fin 89 → Fin r) (out : Fin 3 → Fin r)
    (hKernel : kernel.Injective) (hOut : out.Injective)
    (hKernelSep : ∀ k i, kernel k ≠ leafPreparationDecoderBank banks i)
    (hOutSep : ∀ k i, out k ≠ leafPreparationDecoderBank banks i)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (u : TaskAt n J jStar level j) (h : jStar < j)
    (p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j h).labels)
    (hPrep : DirectLeafPreparedComponent (leafPreparationDecoderBank banks)
      (leafPreparationHeaderBank banks) W H J jStar level slot span trunc hStar origin x)
    (hValid : x.regs (leafPreparationValidityReg banks) = 1)
    (hDigit : ((configuration tower trunc hStar).pairCoord h u.letterCoord p).val =
      componentPairDigit J jStar (level + 1) slot (Fin.last level))
    (hW : 0 < W) (hJ : 3 ≤ J) (hJFit : Fits W J) (hField : stageFieldDegree J < W)
    (hWide : lagrangeWidth J ≤ 2 * W) (hChild : lagrangeWidth (J - 1) ≤ W)
    (hNarrow : level ≠ 0 → lagrangeWidth j ≤ W)
    (hFit : Fits W L) (hWork : prepComponentWorkspaceEnd H J jStar (level + 1) ≤ L) :
    ∃ y, ExecBounded W L (directTerminalRowsCode banks kernel out jStar level) x y (directTerminalRowsTime j jStar) ∧
      DirectTerminalRowsAt tower trunc hStar u h p H out y ∧
      (∀ addr, OutsideWords (prepComponentScalarBase H J jStar (level + 1))
        (truncationBlocks j jStar + terminalMultiplierScratchWords j) addr → y.mem addr = x.mem addr) ∧
      (∀ k : Fin 144, k.val < 104 ∨ 110 ≤ k.val →
        y.regs (leafPreparationDecoderBank banks k) = x.regs (leafPreparationDecoderBank banks k)) ∧
      ∀ k, (∀ i, leafPreparationDecoderBank banks i ≠ k) → (∀ i, kernel i ≠ k) →
        (∀ i, out i ≠ k) → y.regs k = x.regs k := by
  let decoder := leafPreparationDecoderBank banks
  let count := level + 1
  let M := prepComponentModuliBase H J jStar count
  let output := prepComponentScalarBase H J jStar count
  let aBase := prepComponentGeometryBase H J jStar count level
  have hDecoder : decoder.Injective := banks.workInjective.comp (Fin.castAdd_injective 144 22)
  have hMOutput : M ≤ output := Nat.le_add_right ..
  have hOutWork : output ≤ prepComponentWorkspaceEnd H J jStar count := by
    unfold prepComponentWorkspaceEnd output count
    omega
  obtain ⟨a, ha, ⟨haRow, haMem, haPreserve⟩, haFrame⟩ := TreeMain.execBounded_rename_post (L := L) hDecoder
    (c := prepComponentSelectRowCode level)
    (Q := fun a => PrepComponentRowRegisters H J jStar count level a ∧ a.mem = x.mem ∧
      ∀ k : Fin 144, k.val < 104 ∨ 110 ≤ k.val → a.regs k = (x.comap decoder).regs k) (by
      obtain ⟨a, ha, hRow, hm⟩ := prep_component_select_row_code_execWithin hPrep.ancestors.layout
        (Nat.lt_succ_self _) (hFit.of_le (hMOutput.trans (hOutWork.trans hWork)))
      refine ⟨a, ExecBounded.of_execWithin_regOnly ?_ ha, hRow, hm, ?_⟩
      · unfold prepComponentSelectRowCode
        trivial
      · intro k hk
        exact ha.regs_eq (direct_terminal_select_preserves level hk))
  have hStable (k : Fin 144) (hk : k.val < 104 ∨ 110 ≤ k.val) :
      a.regs (decoder k) = x.regs (decoder k) := haPreserve k hk
  have hSeedTargets : (directTerminalKernelTargets kernel).Injective :=
    hKernel.comp (by decide : Function.Injective (show Fin 5 → Fin 89 from ![64, 14, 68, 70, 71]))
  obtain ⟨b, hb, hbMem, hbCopy, hbFrame⟩ := copyBank_execBounded (B := Basis.standard)
    (directTerminalKernelSources decoder) (directTerminalKernelTargets kernel) (decoder 131)
    hSeedTargets (fun i k => (hKernelSep _ _).symm) W L a
  have hInitMem : b.mem = x.mem := hbMem.trans haMem
  have hModMem : DegreeModuliAt M (stageFieldDegree J) b.mem := by
    rw [hInitMem]
    exact (hPrep.modulus hValid).2.1
  have hb64 : (b.comap kernel).regs 64 = prepComponentCandidateBase H J jStar count level :=
    (hbCopy 0).trans haRow.candidate
  have hb14 : (b.comap kernel).regs 14 = M :=
    (hbCopy 1).trans ((hStable 140 (Or.inr (by decide))).trans hPrep.ancestors.layout.moduliBase)
  have hb68 : (b.comap kernel).regs 68 = output :=
    (hbCopy 2).trans ((hStable 141 (Or.inr (by decide))).trans hPrep.ancestors.layout.scalarBase)
  have hb70 : (b.comap kernel).regs 70 = 1 :=
    (hbCopy 3).trans ((hStable 131 (Or.inr (by decide))).trans hPrep.ancestors.layout.one)
  have hb71 : (b.comap kernel).regs 71 = J :=
    (hbCopy 4).trans ((hStable 129 (Or.inr (by decide))).trans hPrep.ancestors.layout.stage)
  obtain ⟨c, hc, ⟨hcScalars, hcMem⟩, hcFrame⟩ := TreeMain.execBounded_rename_post hKernel
    (direct_terminal_kernel_execBounded tower trunc hStar u h p hPrep.ancestors hValid hDigit
      hInitMem hb64 hb14 hb68 hb70 hb71 hModMem hW hJFit hField hWide hChild hNarrow hFit hWork)
  have hcBefore (p : ℕ) (hp : p < output) : c.mem p = x.mem p :=
    (hcMem p (Or.inl hp)).trans (congrFun hInitMem p)
  have hcDecoder (k : Fin 144) : c.regs (decoder k) = a.regs (decoder k) :=
    (hcFrame _ (fun i => hKernelSep i k)).trans (hbFrame _ (fun i => hKernelSep _ k))
  have hcComp : c.regs (decoder 104) = H + 6 * level := (hcDecoder 104).trans haRow.component
  obtain ⟨hComponent, _, _⟩ := direct_descriptor_component_bounds
    (H := H) (J := J) (jStar := jStar) (count := count) (Nat.lt_succ_self level) hJ
  have hRead : c.regs (decoder 104) + 2 < M := by
    rw [hcComp]
    exact Nat.lt_of_lt_of_le (by omega) hComponent
  obtain ⟨y, hy, hyMask, hyScalar, hyCount, hyMem, hyFrame⟩ :=
    direct_terminal_publish_execBounded decoder out hOut hOutSep
      (hFit.of_le (hRead.le.trans (hMOutput.trans (hOutWork.trans hWork))))
      (hRead.trans_le (hMOutput.trans (hOutWork.trans hWork)))
  have hMasks : y.regs (out 0) = aBase := hyMask.trans ((hcDecoder 107).trans haRow.geometry)
  have hScalars : y.regs (out 1) = output :=
    hyScalar.trans ((hcDecoder 141).trans ((hStable 141 (Or.inr (by decide))).trans hPrep.ancestors.layout.scalarBase))
  have hCountWord : x.mem (H + 6 * level + 2) = truncationBlocks j jStar := by
    have hh := hPrep.ancestors.component (Fin.last level) 2
    change x.mem (H + 6 * level + 2) = truncationBlocks (J - level * jStar) jStar at hh
    rwa [← u.stage_eq] at hh
  have hTop : j ≤ J := u.stage_eq.le.trans (Nat.sub_le ..)
  have hMaskEnd : aBase + truncationBlocks j jStar ≤ M :=
    (Nat.le_add_right ..).trans (prep_component_terminal_geometry_end (H := H) (Fin.last level) hTop h.le)
  have ⟨hGeometry, _, _⟩ := occupied_direct_record_geometry (Nat.succ_pos _) trunc hStar tower
    hPrep.ancestors hValid (Fin.last level) u h p hDigit
  have hMasksMem := direct_leaf_terminal_masks_of_geometry u h p hGeometry
  refine ⟨y, (ha.seq (hb.seq (hc.seq hy))).mono ?_, ⟨hMasks, hScalars, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_⟩
  · unfold directTerminalRowsTime
    omega
  · calc
      _ = c.mem (c.regs (decoder 104) + 2) := hyCount
      _ = x.mem (c.regs (decoder 104) + 2) := hcBefore _ (hRead.trans_le hMOutput)
      _ = _ := by rw [hcComp]; exact hCountWord
  · intro ν
    rw [hMasks, hyMem, hcBefore _ ((Nat.add_lt_add_left ν.isLt _).trans_le (hMaskEnd.trans hMOutput))]
    exact hMasksMem ν
  · intro ν
    rw [hScalars, hyMem]
    exact hcScalars ν
  · exact certified_stage_terminal_scalar_eq (certifiedStage trunc hStar h) p.1
  · intro addr hAddr
    exact (congrFun hyMem addr).trans ((hcMem addr hAddr).trans (congrFun hInitMem addr))
  · intro k hk
    exact (hyFrame _ (fun i => hOutSep i k)).trans ((hcDecoder k).trans (hStable k hk))
  · intro k hd hk ho
    exact (hyFrame k ho).trans ((hcFrame k hk).trans ((hbFrame k (fun i => hk _)).trans (haFrame k hd)))


/-- Later calls retain the terminal rows when they keep the three output registers
and the mask and scalar words identified by those registers. -/
theorem DirectTerminalRowsAt.frame {r H n J jStar level j : ℕ}
    {tower : Legacy.Statements.lem_tower} {trunc : Legacy.Statements.prop_truncation} {hStar : 1 ≤ jStar}
    {u : TaskAt n J jStar level j} {h : jStar < j}
    {p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j h).labels}
    {out : Fin 3 → Fin r} {x y : Data r}
    (hx : DirectTerminalRowsAt tower trunc hStar u h p H out x)
    (hRegs : ∀ i, y.regs (out i) = x.regs (out i))
    (hMasks : ∀ k < truncationBlocks j jStar,
      y.mem (x.regs (out 0) + k) = x.mem (x.regs (out 0) + k))
    (hScalars : ∀ k < truncationBlocks j jStar,
      y.mem (x.regs (out 1) + k) = x.mem (x.regs (out 1) + k)) :
    DirectTerminalRowsAt tower trunc hStar u h p H out y := by
  refine ⟨(hRegs 0).trans hx.masksBase, (hRegs 1).trans hx.scalarsBase, (hRegs 2).trans hx.count,
    ?_, ?_, hx.functional⟩
  · intro ν
    rw [hRegs 0, hMasks _ ν.isLt]
    exact hx.mask ν
  · intro ν
    rw [hRegs 1, hScalars _ ν.isLt]
    exact hx.scalar ν

open private direct_leaf_terminal_end_le from DesignPIR.Lib.TreeServers.DirectLeafProbeSetup

/-- Both read-only terminal arrays end inside the first component scratch slice. -/
theorem DirectTerminalRowsAt.bounds {r H n J jStar level j frontier : ℕ}
    {tower : Legacy.Statements.lem_tower} {trunc : Legacy.Statements.prop_truncation} {hStar : 1 ≤ jStar}
    {u : TaskAt n J jStar level j} {h : jStar < j}
    {p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j h).labels}
    {out : Fin 3 → Fin r} {x : Data r}
    (hx : DirectTerminalRowsAt tower trunc hStar u h p H out x)
    (hWork : prepComponentWorkspaceEnd H J jStar (level + 1) ≤ frontier) :
    x.regs (out 0) + truncationBlocks j jStar ≤ frontier ∧
    x.regs (out 1) + truncationBlocks j jStar ≤ frontier := by
  have hTop := u.stage_eq.le.trans (Nat.sub_le ..)
  have hm := prep_component_terminal_geometry_end (H := H) (Fin.last level) hTop h.le
  have hs := direct_leaf_terminal_end_le (H := H) (jStar := jStar) (count := level + 1) hTop
  have hFrame : prepComponentModuliBase H J jStar (level + 1) ≤ prepComponentWorkspaceEnd H J jStar (level + 1) := by
    unfold prepComponentWorkspaceEnd prepComponentScalarBase
    omega
  rw [hx.masksBase, hx.scalarsBase]
  exact ⟨(Nat.le_add_right ..).trans (hm.trans (hFrame.trans hWork)),
    (Nat.le_add_right ..).trans (hs.trans hWork)⟩

/-- The terminal row timing stays within the direct callback's stage-power budget. -/
theorem direct_terminal_rows_time_le {J jStar level : ℕ} (hj : 1 ≤ jStar) (hStage : (level + 1) * jStar ≤ J) :
    (directTerminalRowsTime (J - level * jStar) jStar : ℝ) ≤
      (2 : ℝ) ^ (32 * (J : ℝ) ^ (2 * level + 3)) := by
  have hBase : directTerminalRowsTime (J - level * jStar) jStar ≤
      2 * directLeafProbeSetupTime (J - level * jStar) jStar level := by
    unfold directTerminalRowsTime directLeafProbeSetupTime
    omega
  have hStagePos : 1 ≤ J := (Nat.succ_pos level).trans_le
    ((Nat.le_mul_of_pos_right (level + 1) hj).trans hStage)
  have hJ : (1 : ℝ) ≤ J := by exact_mod_cast hStagePos
  have hPow : 1 ≤ (J : ℝ) ^ (2 * level + 3) := one_le_pow₀ hJ
  have hBound : (directTerminalRowsTime (J - level * jStar) jStar : ℝ) ≤
      (2 : ℝ) * (directLeafProbeSetupTime (J - level * jStar) jStar level : ℝ) := by exact_mod_cast hBase
  calc
    _ ≤ _ := hBound
    _ ≤ 2 * (2 : ℝ) ^ (31 * (J : ℝ) ^ (2 * level + 3)) :=
      mul_le_mul_of_nonneg_left (direct_leaf_probe_setup_stage_bound hj hStage) (by positivity)
    _ = (2 : ℝ) ^ (1 + 31 * (J : ℝ) ^ (2 * level + 3)) := by
      rw [Real.rpow_add (by positivity : 0 < (2 : ℝ)), Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

end DesignPIR.Lib.RTreeTime
