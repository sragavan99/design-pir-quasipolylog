import DesignPIR.Lib.RTreeTime.DirectComponentGeometry
import DesignPIR.Lib.TreeServers.DirectLeafProbeSetup
import DesignPIR.Lib.RTwoTime.DirectTerminalArray
import DesignPIR.Lib.RTwoTime.DirectTerminalWeights

/-! Fill the root leaf's scalar row from the retained two-word preorder. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM RamKit RAddr RTwoTime TreeBuild TreeServers Summaries SummariesAlt TwoServers Tables

open private direct_leaf_terminal_args_execBounded from DesignPIR.Lib.TreeServers.DirectLeafProbeSetup

/-- The root multiplier uses the same seed registers as the descendant multiplier.
It reads the high mask suffix when evaluating the first node. -/
def directLeafRootMultiplierCode (jStar : ℕ) : Code Basis.standard 89 :=
  .seq (directLeafTerminalArgsCode jStar 0) <|
  .seq ((prepTerminalArithmeticCode jStar).rename (Fin.castAdd 15))
    ((directTerminalWeightArrayCode directDecodedTerminalFunctionalCode).rename (Fin.castAdd 17))

/-- Setup and all terminal evaluations for a root component. -/
def directLeafRootMultiplierTime (J jStar : ℕ) : ℕ :=
  28 + directTerminalWeightArrayBudget directDecodedTerminalFunctionalBudget jStar (J - jStar)

/-- The split root needs at most twice the narrow multiplier's stage-dependent allowance. -/
theorem directLeafRootMultiplierTime_le (J jStar : ℕ) :
    directLeafRootMultiplierTime J jStar ≤ 2 * (30 + terminalWeightArrayBudget jStar (J - jStar)) := by
  let depth := J - jStar
  have h := directDecodedTerminalFunctionalBudget_le jStar depth
  have hLoop := Nat.mul_le_mul_left (2 ^ depth)
    (show directDecodedTerminalFunctionalBudget jStar depth + 10 ≤
      2 * (decodedTerminalFunctionalBudget jStar depth + 10) by omega)
  rw [← Nat.mul_left_comm] at hLoop
  change 28 + (2 ^ depth * (directDecodedTerminalFunctionalBudget jStar depth + 10) + 4) ≤
    2 * (30 + (2 ^ depth * (decodedTerminalFunctionalBudget jStar depth + 10) + 4))
  omega

private theorem directRootTerminalEvaluatorReady (W L : ℕ) :
    DirectTerminalEvaluatorReady W L directDecodedTerminalFunctionalCode directDecodedTerminalFunctionalBudget := by
  intro jStar depth stages hstages hnodes trace ν ζ x hSpan hDepth hν hζ hAddr hCount
    hFrontier hModFrontier hScratchFrontier hWords hReady hDegree hModFit hScratchFit hChild
  exact directDecodedTerminalFunctionalCode_execBounded depth hstages hnodes trace ν ζ x
    hSpan hDepth hν hζ hAddr hCount hFrontier hModFrontier hScratchFrontier hWords hReady
    hDegree hModFit hScratchFit hChild

set_option maxHeartbeats 1200000 in
/-- The direct root leaf writes the canonical scalar row using its split preorder
and the retained modulus table. Only the output row and arithmetic scratch change. -/
theorem direct_leaf_root_multiplier_execBounded {J jStar W L H : ℕ}
    (trunc : Legacy.Statements.prop_truncation) (hj : 1 ≤ jStar) (h : jStar < J)
    (η : Fin (certifiedStage trunc hj h).truncation.labels.count)
    {x : Data 89}
    (hPre : let st := certifiedStage trunc hj h
      Block.HoldsList (prepComponentCandidateBase H J jStar 1 0 + 1)
        (wideRootWorkspaceWords W (decodedPathOfTrace (J - jStar) (st.trace.label η).val)) x.mem)
    (hCandidate : x.regs 64 = prepComponentCandidateBase H J jStar 1 0)
    (hMod : x.regs 14 = prepComponentModuliBase H J jStar 1)
    (hOut : x.regs 68 = prepComponentScalarBase H J jStar 1)
    (hOne : x.regs 70 = 1) (hJ : x.regs 71 = J)
    (hModMem : DegreeModuliAt (prepComponentModuliBase H J jStar 1) (stageFieldDegree J) x.mem)
    (hW : 0 < W) (hJFit : Fits W J) (hField : stageFieldDegree J < W)
    (hWidth : lagrangeWidth J ≤ 2 * W) (hChild : lagrangeWidth (J - 1) ≤ W)
    (hFit : Fits W L) (hWork : prepComponentWorkspaceEnd H J jStar 1 ≤ L) :
    let out := prepComponentScalarBase H J jStar 1
    ∃ y, ExecBounded W L (directLeafRootMultiplierCode jStar) x y (directLeafRootMultiplierTime J jStar) ∧
      (∀ ν : Fin (truncationBlocks J jStar), y.mem (out + ν.val) =
        stageWord jStar (certifiedStageTerminalScalar (certifiedStage trunc hj h) η ν)) ∧
      ∀ addr, OutsideWords out (truncationBlocks J jStar + terminalMultiplierScratchWords J) addr →
        y.mem addr = x.mem addr := by
  dsimp only
  let st := certifiedStage trunc hj h
  let trace := (st.trace.label η).val
  let depth := J - jStar
  let d := truncationBlocks J jStar
  let root := prepComponentCandidateBase H J jStar 1 0 + 1
  let buf := prepComponentModuliBase H J jStar 1
  let out := prepComponentScalarBase H J jStar 1
  let span := nodeWorkspaceWords jStar depth + rootMaskSuffixSize jStar depth
  let scratch := out + d
  let finish := scratch + terminalMultiplierScratchWords J
  have hTop : jStar + depth = J := Nat.add_sub_of_le h.le
  have hChild' : lagrangeWidth (jStar + (depth - 1)) ≤ W := by
    rwa [show jStar + (depth - 1) = J - 1 by dsimp [depth]; omega]
  have hEnd : finish ≤ L := hWork
  have hBefore : buf + stageFieldDegree J < out := by
    unfold out prepComponentScalarBase
    omega
  have hStackMod : prepComponentStackBase H J jStar 1 0 ≤ buf := by
    unfold buf prepComponentModuliBase prepComponentStackBase prepComponentCandidateBase prepComponentPathStride
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul]
    omega
  have hRootMod : root + span ≤ buf := by
    have hRoot := (directComponentWidePreorder_le_stack (H := H) (count := 1) h).trans hStackMod
    simpa only [root, span, depth, Nat.add_assoc] using hRoot
  have hRootOut : root + span ≤ out := hRootMod.trans (by omega)
  have hOutBound : out + 2 ^ depth ≤ L :=
    (show scratch ≤ finish from Nat.le_add_right _ _).trans hEnd
  have hPreFit : Fits W (d * (14 + 5 * jStar)) := by
    have hPreorder : d * (14 + 5 * jStar) ≤ prepComponentPreorderWords J jStar := by
      unfold prepComponentPreorderWords
      rw [Nat.mul_comm (14 + 5 * J)]
      exact Nat.mul_le_mul_left d (by omega)
    have hStorage : prepComponentPreorderWords J jStar ≤ buf := by
      unfold buf prepComponentModuliBase prepComponentCandidateBase prepComponentPathStride
      simp only [Nat.one_mul]
      omega
    exact hFit.of_le (hPreorder.trans (hStorage.trans (by omega)))
  have hRootFit : Fits W root := hFit.of_le (by omega)
  have hScratchFit : Fits W scratch := hFit.of_le (by dsimp [finish] at hEnd; omega)
  obtain ⟨a, ha, haRoot, haSpan, haDepth, haCount, haOut, _, haMod, haMem⟩ :=
    direct_leaf_terminal_args_execBounded (jStar := jStar) (level := 0)
      (by simpa using h.le) hCandidate hOut hOne hJ hJFit hRootFit
      (by simpa only [Nat.zero_mul, Nat.sub_zero] using hPreFit)
      (by simpa only [Nat.zero_mul, Nat.sub_zero] using hScratchFit)
  have haRoot' : a.regs 64 = root := haRoot
  have haSpan' : a.regs 65 = nodeWorkspaceWords jStar depth := by
    simpa only [depth, Nat.zero_mul, Nat.sub_zero] using haSpan
  have haDepth' : a.regs 66 = depth := by simpa only [depth, Nat.zero_mul, Nat.sub_zero] using haDepth
  have haCount' : a.regs 67 = d := by simpa only [d, truncationBlocks, Nat.zero_mul, Nat.sub_zero] using haCount
  have haMod' : a.regs 14 = buf := haMod.trans hMod
  have hArithFit : Fits W (out + d + 3 * terminalArithmeticCapacity (jStar + depth) + 2) := by
    rw [hTop]
    exact hFit.of_le hEnd
  let aBank := a.comap (Fin.castAdd 15 : Fin 74 → Fin 89)
  obtain ⟨b, hb', hArithmetic, _⟩ :=
    ExecWithin.rename_post (x := a) (Fin.castAdd_injective 74 15)
      (prep_terminal_arithmetic_code_execWithin (x := aBank) hW haDepth' haCount' haOut hArithFit)
  have hb := ExecBounded.of_execWithin_regOnly (L := L)
    (show IsRegOnlyCode ((prepTerminalArithmeticCode jStar).rename (Fin.castAdd 15)) by
      simp [prepTerminalArithmeticCode, Code.rename, Op.rename, IsRegOnlyCode, IsRegOnlyOp, Op.bin]) hb'
  have hbKeep (i : Fin 74) (h15 : i ≠ 15) (h16 : i ≠ 16) (h17 : i ≠ 17) (h19 : i ≠ 19)
      (h72 : i ≠ 72) (h73 : i ≠ 73) : b.regs (i.castAdd 15) = a.regs (i.castAdd 15) :=
    hArithmetic.registers i h15 h16 h17 h19 h72 h73
  have hb14 : b.regs 14 = buf := (hbKeep 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans haMod'
  have hb64 : b.regs 64 = root := (hbKeep 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans haRoot'
  have hb65 : b.regs 65 = nodeWorkspaceWords jStar depth :=
    (hbKeep 65 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans haSpan'
  have hb66 : b.regs 66 = depth := (hbKeep 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans haDepth'
  have hb67 : b.regs 67 = d := (hbKeep 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans haCount'
  have hb68 : b.regs 68 = out := (hbKeep 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans haOut
  have hb15 : b.regs 15 = scratch := hArithmetic.nodes
  have hMem : b.mem = x.mem := hArithmetic.memory.trans haMem
  have hbEnd : b.regs 17 + (b.regs 19 + 1) = finish := by
    have hBits : b.regs 17 = out + d + terminalArithmeticCapacity (jStar + depth) +
        terminalArithmeticCapacity (jStar + depth) + 1 := hArithmetic.bits
    have hCap : b.regs 19 = terminalArithmeticCapacity (jStar + depth) := hArithmetic.capacity
    rw [hBits, hCap, hTop]
    unfold finish scratch terminalMultiplierScratchWords
    omega
  have haModFit : Fits (2 * W) (aBank.regs 14 + stageFieldDegree (jStar + depth)) := by
    change Fits (2 * W) (a.regs 14 + _)
    rw [haMod', hTop]
    exact (hFit.of_le (by omega)).mono (by omega)
  have haModMem : DegreeModuliAt (aBank.regs 14) (stageFieldDegree (jStar + depth)) aBank.mem := by
    change DegreeModuliAt (a.regs 14) _ a.mem
    rwa [haMod', hTop, haMem]
  let run := b.comap (Fin.castAdd 17 : Fin 72 → Fin 89)
  have hReady : TerminalArithmeticReady (2 * W) (jStar + depth) root span
      ((run.comap terminalArrayBank).comap terminalAuxBank) :=
    prep_terminal_arithmetic_ready hArithmetic (by rw [hTop]; omega) (hTop.symm ▸ hWidth)
      haModFit haModMem (by change a.regs 14 + _ < out; rwa [haMod', hTop])
      hRootOut (hArithFit.mono (by omega))
  have hWords : Block.HoldsList root (wideRootWorkspaceWords W (decodedPathOfTrace depth trace)) run.mem := by
    change Block.HoldsList _ _ b.mem
    rwa [hMem]
  have hLen : (wideRootWorkspaceWords W (decodedPathOfTrace depth trace)).length = span :=
    wideRootWorkspaceWords_length
      (geometryWorkspace_decodedPathOfTrace st.trace_valid.1 trace (st.trace.label η).property)
  obtain ⟨y, hy, ⟨hyWords, _, hyFrame⟩, _⟩ :=
    TreeMain.execBounded_rename_post (x := b) (Fin.castAdd_injective 72 17)
      (directTerminalWeightArrayCode_execBounded_frame (x := run) (directRootTerminalEvaluatorReady W L)
        st.trace_valid.1 st.trace_nodes trace hW hb64 hb65 hb66 hb67 hb68 hScratchFit
        (by simpa only [span, Nat.add_assoc] using hRootOut)
        (by change b.regs 14 + _ < out; rwa [hb14, hTop]) (show scratch ≤ b.regs 15 from hb15.symm ▸ le_rfl)
        hOutBound (by change b.regs 17 + (b.regs 19 + 1) ≤ L; rwa [hbEnd])
        hWords hLen hReady (hTop.symm ▸ hField)
        (by change Fits W (b.regs 17 + (b.regs 19 + 1)); rw [hbEnd]; exact hFit.of_le hEnd) hChild')
  refine ⟨y, ?_, hyWords, ?_⟩
  · simpa only [directLeafRootMultiplierCode, directLeafRootMultiplierTime, depth, ← Nat.add_assoc] using
      ha.seq (hb.seq hy)
  · intro addr hOutside
    have hxEnd : finish = out + (d + terminalMultiplierScratchWords J) := by
      unfold finish scratch
      omega
    have hRow : OutsideWords out d addr :=
      hOutside.imp id (fun hi => (Nat.le_add_right _ _).trans (hxEnd ▸ hi))
    have hArithmeticFrame : addr < b.regs 15 ∨ b.regs 17 + (b.regs 19 + 1) ≤ addr := by
      rw [hb15, hbEnd, hxEnd]
      exact hOutside.imp (fun hi => hi.trans_le (Nat.le_add_right _ _)) id
    exact (hyFrame addr hRow hArithmeticFrame).trans (congrFun hMem addr)

end DesignPIR.Lib.RTreeTime
