import DesignPIR.Lib.RTreeTime.DirectSelectorStagePrepare
import DesignPIR.Lib.RTreeTime.DirectSelectorUnitReady

/-! Restore the native factor's persistent state after writing a genuine coefficient row. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM Finset Summaries SummariesAlt Tables TreeBuild TreeClient TreeMain TreeServers

set_option autoImplicit false

/-- The matching-term and unit invariants preserve the inputs used by the next selected factor.
The caller carries the fixed registers outside those banks and the writer's persistent inputs. -/
theorem DirectSelectorStageFactorReady.finish
    {n W L H J jStar j count d stride termSource ordinal : ℕ}
    {memory : ℕ → ℕ} {x y : Data (DirectStageFactorSize d)}
    (v : TaskAt n J jStar d j) (z : Fin (lagrangeWidth j) → v.Alphabet)
    (path : DecodedPath) (answer : Finset (Fin (lagrangeWidth jStar)))
    (hOrigin : DirectSelectorStageFactorReady W H J jStar count d stride termSource memory x)
    (hFixed : ∀ i, DirectSelectorFactorPersistentReg d i →
      (∀ k, (directStageFactorMatchingBanks d).term k ≠ i) →
      (∀ k, (recursiveSelectorLevelBanks 7 d).factor.writer k ≠ i) → y.regs i = x.regs i)
    (hWriter : ∀ k, DirectSelectorFactorPersistentReg d ((recursiveSelectorLevelBanks 7 d).factor.writer k) →
      SelectorWriterRegister k → y.regs ((recursiveSelectorLevelBanks 7 d).factor.writer k) =
        x.regs ((recursiveSelectorLevelBanks 7 d).factor.writer k)) :
    let A := canonicalSelectorSlice H stride (d + 1)
    let ws := directSelectorUnitWorkspace j jStar (A 0) (A 1) (A 2) stride
    let unitReady := DirectSelectorUnitReady W L H stride v z (A 10) (A 3)
      (canonicalSelectorStackWords jStar (J - (d + 1) * jStar)) (prepComponentCandidateBase H J jStar count d + 1)
      (H + stride) (prepComponentGeometryBase H J jStar count d) ordinal ws path memory
    DirectMatchingTermReady (directStageFactorMatchingBanks d) H stride (d + 1) jStar
      (targetLength J jStar (d + 1)) (A 11) answer unitReady y →
    DirectSelectorStageFactorReady W H J jStar count d stride termSource memory y := by
  intro A ws unitReady hMatching
  have hj := v.stage_eq
  subst j
  have hUnit := hMatching.unit
  refine hOrigin.frame (fun i hi => ?_) (fun a ha =>
    (hUnit.parent.header.memory_eq a ha).trans (hOrigin.retained a ha).symm) hMatching.identity hUnit.stack_fit
  cases hi.classify with
  | fixed i hTerm hWriterOutside => exact hFixed i hi hTerm hWriterOutside
  | writer k hk => exact hWriter k hi hk
  | termInput k => exact (hMatching.inputs k).trans (hOrigin.static.term.inputs k).symm
  | generator k hk hOrdinal hMask =>
    have h2 : k.val ≠ 2 := fun h => hOrdinal (Fin.ext h)
    have h3 : k.val ≠ 3 := fun h => hMask (Fin.ext h)
    have h : k.val = 0 ∨ k.val = 1 ∨ k.val = 4 ∨ k.val = 5 ∨ k.val = 6 ∨ k.val = 7 ∨ k.val = 8 := by omega
    have hGen := hOrigin.static.generator
    rcases h with h | h | h | h | h | h | h
    · have he : k = 0 := Fin.ext h
      subst k
      exact hUnit.inputs.bottom_reg.trans hGen.bottom_reg.symm
    · have he : k = 1 := Fin.ext h
      subst k
      exact hUnit.inputs.top_reg.trans hGen.top_reg.symm
    · have he : k = 4 := Fin.ext h
      subst k
      exact hUnit.inputs.tree_reg.trans hGen.tree_reg.symm
    · have he : k = 5 := Fin.ext h
      subst k
      exact hUnit.inputs.moduli_reg.trans hGen.moduli_reg.symm
    · have he : k = 6 := Fin.ext h
      subst k
      exact hUnit.inputs.descriptors_reg.trans hGen.descriptors_reg.symm
    · have he : k = 7 := Fin.ext h
      subst k
      exact hUnit.inputs.frames_reg.trans hGen.frames_reg.symm
    · have he : k = 8 := Fin.ext h
      subst k
      exact hUnit.inputs.stream_reg.trans hGen.stream_reg.symm
  | stack => exact hUnit.stack_reg.trans hOrigin.static.term.stack.symm
  | parentWidth => exact hUnit.parent.width.trans hOrigin.static.operands.parent_args.1.symm
  | parentCap => exact hUnit.parent.cap.trans hOrigin.static.operands.parent_args.2.symm
  | parentRecord hd =>
    cases d with
    | zero => omega
    | succ d => exact hUnit.parent.record.1.trans hOrigin.static.lift.1.symm
  | parentHeader k => exact (hUnit.parent.header.registers k).trans (hOrigin.static.header k).symm

end DesignPIR.Lib.RTreeTime
