import DesignPIR.Lib.RTreeTime.DirectTreeEntryGenerator
import DesignPIR.Lib.TreeMain.BoundedCalls
import DesignPIR.Lib.TreeServers.LeafTerminalSummaryInit

/-! Install the path and workspace arguments used by the final TREE entry evaluator. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM Summaries TreeMain TreeServers

set_option autoImplicit false

/-- The generator inputs shared across coordinates and the interpreter's stack base. -/
def directFinalGeneratorSetupTargets {r : ℕ} (gen : Fin 64 → Fin r) (stackReg : Fin r) :
    Fin 8 → Fin r :=
  ![gen 0, gen 1, gen 4, gen 5, gen 6, gen 7, gen 8, stackReg]

/-- The initializer's destinations followed by the retained header and row inputs it reads. -/
def directFinalGeneratorSetupBank {r : ℕ} (header : Fin 7 → Fin r) (decoder : Fin 144 → Fin r)
    (gen : Fin 64 → Fin r) (stackReg : Fin r) (i : Fin 13) : Fin r :=
  Fin.addCases (motive := fun _ => Fin r) (directFinalGeneratorSetupTargets gen stackReg)
    ![header 0, header 3, header 4, header 6, decoder 105] i

private def directFinalGeneratorSetupNative (jStar level : ℕ) : Code Basis.standard 13 :=
  .seq (.op (.const 0 jStar)) <|
  .seq (.op (.const 1 (level * jStar))) <|
  .seq (.op (.bin .sub 1 8 1)) <|
  .seq (.op (.const 3 1)) <|
  .seq (.op (.bin .add 2 12 3)) <|
  .seq (.op (.copy 3 11)) <|
  .seq (.op (.const 4 10)) <|
  .seq (.op (.bin .mul 4 4 10)) <|
  .seq (.op (.bin .add 4 9 4)) <|
  .seq (.op (.bin .add 5 4 10)) <|
  .seq (.op (.bin .add 6 5 10)) (.op (.bin .add 7 6 10))

/-- Initialize the final entry code from the prepared component. -/
def directFinalGeneratorSetupCode {r : ℕ} (header : Fin 7 → Fin r) (decoder : Fin 144 → Fin r)
    (gen : Fin 64 → Fin r) (stackReg : Fin r) (jStar level : ℕ) : Code Basis.standard r :=
  (directFinalGeneratorSetupNative jStar level).rename
    (directFinalGeneratorSetupBank header decoder gen stackReg)

/-- The final TREE evaluator uses the terminal summary's addresses and the direct
entry formats for its descriptors and traversal frames. -/
def directFinalGeneratorWorkspace (H J jStar level span : ℕ) : SelectorUnitEntryWorkspace :=
  let ws := leafTerminalSummaryWorkspace H J jStar level span
  directSelectorUnitWorkspace (J - level * jStar) jStar
    ws.generator.descriptors ws.generator.frames ws.generator.stream span

private theorem direct_final_generator_setup_native_exec {W L H J jStar level span candidate : ℕ}
    {x : Data 13} (hJ : x.regs 8 = J) (hH : x.regs 9 = H) (hSpan : x.regs 10 = span)
    (hModuli : x.regs 11 = H + span) (hCandidate : x.regs 12 = candidate)
    (hStage : (level + 1) * jStar ≤ J) (hJFit : Fits W J)
    (hPreorderFit : Fits W (candidate + 1)) (hStackFit : Fits W (H + 13 * span))
    (hSpanPos : 0 < span) :
    ∃ y, ExecBounded W L (directFinalGeneratorSetupNative jStar level) x y 12 ∧
      y.regs 0 = jStar ∧ y.regs 1 = J - level * jStar ∧ y.regs 2 = candidate + 1 ∧
      y.regs 3 = H + span ∧ y.regs 4 = H + 10 * span ∧ y.regs 5 = H + 11 * span ∧
      y.regs 6 = H + 12 * span ∧ y.regs 7 = H + 13 * span ∧ y.mem = x.mem := by
  rw [Nat.add_mul, Nat.one_mul] at hStage
  have hCutoffFit : Fits W jStar := hJFit.of_le (by omega)
  have hLevelFit : Fits W (level * jStar) := hJFit.of_le (by omega)
  have hTopFit : Fits W (J - level * jStar) := hJFit.of_le (Nat.sub_le ..)
  have hOneFit : Fits W 1 := hPreorderFit.of_le (by omega)
  have hSliceFit (k : ℕ) (hk : k ≤ H + 13 * span) : Fits W k := hStackFit.of_le hk
  obtain ⟨y, hy, hPost⟩ :
      ∃ y, Exec W (directFinalGeneratorSetupNative jStar level) x y 12 ∧
        y.regs 0 = jStar ∧ y.regs 1 = J - level * jStar ∧ y.regs 2 = candidate + 1 ∧
        y.regs 3 = H + span ∧ y.regs 4 = H + 10 * span ∧ y.regs 5 = H + 11 * span ∧
        y.regs 6 = H + 12 * span ∧ y.regs 7 = H + 13 * span ∧ y.mem = x.mem := by
    unfold directFinalGeneratorSetupNative
    wram_exec (disch := first | assumption | apply hSliceFit; omega)
      [hJ, hH, hSpan, hModuli, hCandidate]
    simp +decide [Data.set]; omega
  have hReg : IsRegOnlyCode (directFinalGeneratorSetupNative 0 0) := by decide
  exact ⟨y, ExecBounded.of_execWithin_regOnly hReg hy.within, hPost⟩

private theorem direct_final_generator_setup_native_preserves :
    ∀ k : Fin 13, 8 ≤ k.val → (directFinalGeneratorSetupNative 0 0).Preserves k := by decide

/-- Install the prepared path and shared workspace in twelve register operations.
The coordinate ordinal and mask, all other registers, and memory retain their values. -/
theorem direct_final_generator_setup_execBounded {r W L H J jStar level span : ℕ}
    (header : Fin 7 → Fin r) (decoder : Fin 144 → Fin r) (gen : Fin 64 → Fin r) (stackReg : Fin r)
    (hBank : (directFinalGeneratorSetupBank header decoder gen stackReg).Injective)
    (hGen : gen.Injective) (hStack : ∀ k, stackReg ≠ gen k)
    {x : Data r} (hHeader : LeafPreparationHeaderAt header J jStar H span x)
    (hRow : PrepComponentRowRegisters H J jStar (level + 1) level (x.comap decoder))
    (hStage : (level + 1) * jStar ≤ J) (hJFit : Fits W J)
    (hPreorderFit : Fits W (prepComponentCandidateBase H J jStar (level + 1) level + 1))
    (hStackFit : Fits W (H + 13 * span)) (hSpanPos : 0 < span) :
    let ws := leafTerminalSummaryWorkspace H J jStar level span
    ∃ y, ExecBounded W L (directFinalGeneratorSetupCode header decoder gen stackReg jStar level) x y 12 ∧
      DirectTreeEntryInput (J - level * jStar) jStar (x.regs (gen 2)) (x.regs (gen 3))
        ws.preorder ws.moduli (directFinalGeneratorWorkspace H J jStar level span) (y.comap gen) ∧
      y.regs stackReg = ws.stack ∧ y.mem = x.mem ∧
      (∀ i, (∀ k, directFinalGeneratorSetupTargets gen stackReg k ≠ i) → y.regs i = x.regs i) := by
  dsimp only
  let bank := directFinalGeneratorSetupBank header decoder gen stackReg
  obtain ⟨y, hy, ⟨h0, h1, h2, h3, h4, h5, h6, h7, hMem⟩, _⟩ :=
    execBounded_rename_post (L := L) (x := x) hBank
      (direct_final_generator_setup_native_exec (x := x.comap bank)
        hHeader.initialStage hHeader.scratchBase hHeader.sliceWidth hHeader.stageModuliBase
        hRow.candidate hStage hJFit hPreorderFit hStackFit hSpanPos)
  have hKeep (i : Fin r) (hi : ∀ k, directFinalGeneratorSetupTargets gen stackReg k ≠ i) :
      y.regs i = x.regs i := by
    apply hy.regs_eq
    apply Code.preserves_rename_of_forall
    intro k hk
    apply direct_final_generator_setup_native_preserves
    by_contra h
    let k' : Fin 8 := ⟨k.val, by omega⟩
    have hcast : Fin.castAdd 5 k' = k := Fin.ext rfl
    apply hi k'
    change bank k = i at hk
    rw [← hcast] at hk
    simpa only [bank, directFinalGeneratorSetupBank, Fin.addCases_left] using hk
  have hCoord (i : Fin 64) (hOrdinal : i = 2 ∨ i = 3) :
      y.regs (gen i) = x.regs (gen i) := by
    apply hKeep
    intro k
    rcases hOrdinal with rfl | rfl <;> fin_cases k <;>
      first | exact hStack _ | exact fun h => (by decide : _ ≠ _) (hGen h)
  exact ⟨y, hy, ⟨h0, h1, hCoord 2 (Or.inl rfl), hCoord 3 (Or.inr rfl), h2, h3, h4, h5, h6⟩,
    h7, hMem, hKeep⟩

end DesignPIR.Lib.RTreeTime
