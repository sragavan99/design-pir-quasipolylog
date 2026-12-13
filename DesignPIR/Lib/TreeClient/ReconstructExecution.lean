import DesignPIR.Lib.TreeClient.AnswerTraversal
import DesignPIR.Lib.RamKit.Word

namespace DesignPIR.Lib.TreeClient

open Cslib.WordRAM DesignPIR.WordRAM RamKit TreeBuild

private def finishReconstructOutput : Code Basis.standard 36 :=
  .seq (.op (.load 0 31)) <|
    .seq (.op (.load 1 0)) <|
    .seq (.op (.const 2 1)) <|
    .seq (.op (.bin .add 3 29 2)) <|
    .seq (.op (.store 3 1)) <|
    writeListHeaderCode 29 2

private theorem finishReconstructOutput_execWithin {W floor : ℕ} {x : Data 36} (answer : Bits 1)
    (hFit : Fits W (x.regs 29 + 1)) (hAnswer : TargetAt (x.regs 31) floor (x.regs 29) x.mem answer) :
    ∃ y, ExecWithin W finishReconstructOutput x y 6 ∧
      y.mem (y.regs 29) = 1 ∧ Block.HoldsList (y.regs 29 + 1) [(answer (0 : Fin 1)).val] y.mem ∧
      Fits W (y.regs 29 + 1) := by
  obtain ⟨base, hPtr, _, hBase, hBits⟩ := hAnswer
  have hBit := hBits 0
  change x.mem (base + 0) = (answer 0).val at hBit
  rw [Nat.add_zero] at hBit
  have hOne : Fits W 1 := hFit.of_le (by omega)
  have hBitFit : Fits W (answer 0).val := hOne.of_le (by have := ZMod.val_lt (answer 0); omega)
  have hBaseFit : Fits W base := hFit.of_le (by omega)
  apply WP.exists_execWithin
  unfold finishReconstructOutput writeListHeaderCode
  wram_exec [hPtr, hBit, hBitFit, hBaseFit, hOne, hFit]
  wram_simp [hFit]
  intro b
  simp [Block.read]

/-- Starting from the initialized record and input seed, return the single reconstructed bit. -/
def reconstructInitializedCode (T : ServerTree) : Code Basis.standard 36 :=
  .seq (traverseTargetsCode T 0 0) <|
    .seq (traverseAnswersCode T 0 0) finishReconstructOutput

def reconstructInitializedTime (J jStar : ℕ) (T : ServerTree) : ℕ :=
  traverseTargetsTime J jStar T 0 + traverseAnswersTime J jStar T 0 + 6

theorem reconstructInitializedCode_execWithin {W J jStar floor : ℕ} {T : ServerTree}
    (target : Bits (targetLength J jStar 0)) (seed : Bits (seedLength J jStar T 0))
    (answers : Fin T.numLeaves → List F2) (x : Data 36) (hW : 0 < W) (hTree : T ≠ .nil)
    (hTargetDesc : x.regs 27 + descriptorCount T ≤ x.regs 31)
    (hAnswerDesc : x.regs 31 + descriptorCount T ≤ floor)
    (hTable : x.regs 26 + 7 * T.height ≤ x.regs 27)
    (hLevels : ClientLevelsAt J jStar 0 T.height (x.regs 26) x.mem)
    (hTarget : TargetAt (x.regs 27) floor (x.regs 29) x.mem target)
    (hSeedLo : floor ≤ x.regs 28) (hSeedHi : x.regs 28 + seedLength J jStar T 0 ≤ x.regs 29)
    (hSeed : BitsAt (x.regs 28) x.mem seed)
    (hSized : AnswerListsSized J jStar T 0 answers)
    (hInputEnd : x.regs 30 + (packedAnswerLists W answers).length ≤ x.regs 26)
    (hInput : Block.HoldsList (x.regs 30) (packedAnswerLists W answers) x.mem)
    (hFit : Fits W (x.regs 29 + traverseTargetsSpace J jStar T 0 + traverseAnswersSpace J jStar T 0 + 1)) :
    let answer := subtreeAnswer J jStar T 0 target seed answers
    ∃ y, ExecWithin W (reconstructInitializedCode T) x y (reconstructInitializedTime J jStar T) ∧
      y.mem (y.regs 29) = 1 ∧ Block.HoldsList (y.regs 29 + 1) [(answer (0 : Fin 1)).val] y.mem ∧
      Fits W (y.regs 29 + 1) := by
  let ST := traverseTargetsSpace J jStar T 0
  let SA := traverseAnswersSpace J jStar T 0
  obtain ⟨u, hu, hu26, hu27, _, hu29, huTree, huMem, huFrame⟩ :=
    traverseTargetsCode_execWithin (level := 0) (offset := 0) T target seed x hW
      (by simp only [Nat.zero_add]; omega) (by simpa only [Nat.zero_add] using hTable)
      (by simpa only [Nat.zero_add] using hLevels) (by simpa only [Nat.add_zero] using hTarget)
      hSeedLo hSeedHi hSeed (hFit.of_le (by omega))
  change u.regs 29 = x.regs 29 + ST at hu29
  have hu30 := huFrame 30 (by decide)
  have hu31 := huFrame 31 (by decide)
  have huLevels : ClientLevelsAt J jStar 0 T.height (u.regs 26) u.mem := by
    rw [hu26]
    exact hLevels.of_frame le_rfl le_rfl (fun a ha => huMem a (by omega) (Or.inl (by omega)))
  have huLeaf := LeafAnswerLengthsAt.of_levels (T := T) huLevels
    (show u.regs 26 + 7 * T.height ≤ u.regs 27 by omega) (Or.inr ⟨rfl, hTree⟩) (by simp)
  have huInput : Block.HoldsList (u.regs 30) (packedAnswerLists W answers) u.mem := by
    rw [hu30]
    exact hInput.frame (fun a _ ha => huMem a (by omega) (Or.inl (by omega)))
  obtain ⟨v, hv, _, _, hv31, hv29, _, hvAnswer, _⟩ :=
    traverseAnswersCode_execWithin (level := 0) (offset := 0) (floor := floor) T target seed answers u hW
      (by simp only [Nat.zero_add]; omega) (by simp only [Nat.zero_add]; omega)
      (by simp only [Nat.zero_add]; omega) (by omega)
      (by simpa only [Nat.zero_add] using huLevels) huLeaf
      (by rw [hu27]; exact huTree) hSized (by rwa [hu30, hu26]) huInput
      (by change Fits W (u.regs 29 + SA); exact hFit.of_le (by omega))
  change v.regs 29 = u.regs 29 + SA at hv29
  obtain ⟨y, hy, hyHeader, hyWords, hyFit⟩ := finishReconstructOutput_execWithin (x := v) (floor := floor)
    (subtreeAnswer J jStar T 0 target seed answers) (hFit.of_le (by omega))
    (by rw [hv31]; rw [Nat.add_zero] at hvAnswer; exact hvAnswer)
  exact ⟨y, (hu.seq (hv.seq hy)).mono (by simp only [reconstructInitializedTime]; omega),
    hyHeader, hyWords, hyFit⟩

end DesignPIR.Lib.TreeClient
