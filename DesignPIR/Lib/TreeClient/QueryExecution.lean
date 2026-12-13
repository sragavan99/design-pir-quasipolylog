import DesignPIR.Lib.TreeClient.QueryPacking
import DesignPIR.Lib.RamKit.Word

namespace DesignPIR.Lib.TreeClient

open Cslib.WordRAM DesignPIR.WordRAM RamKit TreeBuild

private def startQueryOutput : Code Basis.standard 36 :=
  .seq (.op (.const 22 1)) (.op (.bin .add 30 29 22))

private def finishQueryOutput : Code Basis.standard 36 :=
  .seq (.op (.bin .sub 24 30 29)) <|
    .seq (.op (.const 22 1)) <|
    .seq (.op (.bin .sub 24 24 22)) <|
    writeListHeaderCode 29 24

/-- Starting from the initialized record and seed, produce the packed query list. -/
def queryInitializedCode (T : ServerTree) : Code Basis.standard 36 :=
  .seq (traverseTargetsCode T 0 0) <|
    .seq startQueryOutput <|
    .seq (packTreeQueryCode T 0 0) finishQueryOutput

def queryInitializedTime (J jStar : ℕ) (T : ServerTree) : ℕ :=
  traverseTargetsTime J jStar T 0 + packTreeQueryTime J jStar T 0 + 6

private theorem startQueryOutput_execWithin {W : ℕ} {x : Data 36} (hFit : Fits W (x.regs 29 + 1)) :
    ∃ y, ExecWithin W startQueryOutput x y 2 ∧
      y.regs 26 = x.regs 26 ∧ y.regs 27 = x.regs 27 ∧
      y.regs 29 = x.regs 29 ∧ y.regs 30 = x.regs 29 + 1 ∧ y.mem = x.mem := by
  have hOne := hFit.of_le (show 1 ≤ x.regs 29 + 1 by omega)
  apply WP.exists_execWithin
  unfold startQueryOutput
  wram_exec [hOne, hFit]
  wram_simp

private theorem finishQueryOutput_execWithin {W : ℕ} {x : Data 36} {words : List ℕ}
    (hOut : x.regs 30 = x.regs 29 + 1 + words.length)
    (hFit : Fits W (x.regs 30))
    (hWords : Block.HoldsList (x.regs 29 + 1) words x.mem) :
    ∃ y, ExecWithin W finishQueryOutput x y 4 ∧
      y.regs 29 = x.regs 29 ∧ y.mem (y.regs 29) = words.length ∧
      Block.HoldsList (y.regs 29 + 1) words y.mem := by
  have hOne : Fits W 1 := hFit.of_le (by omega)
  have hGap : x.regs 30 - x.regs 29 = 1 + words.length := by omega
  have hGapFit : Fits W (1 + words.length) := hFit.of_le (by omega)
  have hLenFit : Fits W words.length := hFit.of_le (by omega)
  apply WP.exists_execWithin
  unfold finishQueryOutput writeListHeaderCode
  wram_exec [hOut, hGap, hOne, hGapFit, hLenFit]
  have hLen : x.regs 29 + 1 + words.length - x.regs 29 - 1 = words.length := by omega
  wram_simp [hLen]
  apply hWords.frame
  intro a ha _
  exact Function.update_of_ne (by omega) _ _

theorem queryInitializedCode_execWithin {W J jStar floor : ℕ} {T : ServerTree}
    (target : Bits (targetLength J jStar 0)) (seed : Bits (seedLength J jStar T 0))
    (x : Data 36) (hW : 0 < W) (hTree : T ≠ .nil)
    (hDesc : x.regs 27 + descriptorCount T ≤ floor)
    (hTable : x.regs 26 + 7 * T.height ≤ x.regs 27)
    (hLevels : ClientLevelsAt J jStar 0 T.height (x.regs 26) x.mem)
    (hTarget : TargetAt (x.regs 27) floor (x.regs 29) x.mem target)
    (hSeedLo : floor ≤ x.regs 28) (hSeedHi : x.regs 28 + seedLength J jStar T 0 ≤ x.regs 29)
    (hSeed : BitsAt (x.regs 28) x.mem seed)
    (hFit : Fits W (x.regs 29 + traverseTargetsSpace J jStar T 0 + 1 +
      (packedTreeQuery W J jStar T 0 target seed).length)) :
    ∃ y, ExecWithin W (queryInitializedCode T) x y (queryInitializedTime J jStar T) ∧
      y.mem (y.regs 29) = (packedTreeQuery W J jStar T 0 target seed).length ∧
      Block.HoldsList (y.regs 29 + 1) (packedTreeQuery W J jStar T 0 target seed) y.mem ∧
      Fits W (y.regs 29 + (packedTreeQuery W J jStar T 0 target seed).length) := by
  let words := packedTreeQuery W J jStar T 0 target seed
  let space := traverseTargetsSpace J jStar T 0
  obtain ⟨u, hu, hu26, hu27, _, hu29, huTree, huMem, _⟩ :=
    traverseTargetsCode_execWithin (level := 0) (offset := 0) T target seed x hW
      (by simpa only [Nat.zero_add] using hDesc) (by simpa only [Nat.zero_add] using hTable)
      (by simpa only [Nat.zero_add] using hLevels) (by simpa only [Nat.add_zero] using hTarget)
      hSeedLo hSeedHi hSeed (hFit.of_le (by omega))
  change u.regs 29 = x.regs 29 + space at hu29
  have huLevels : ClientLevelsAt J jStar 0 T.height (u.regs 26) u.mem := by
    rw [hu26]
    exact hLevels.of_frame le_rfl le_rfl (fun a ha => huMem a (by omega) (Or.inl (by omega)))
  obtain ⟨v, hv, hv26, hv27, hv29, hv30, hvMem⟩ :=
    startQueryOutput_execWithin (x := u) (hFit.of_le (by omega))
  have hvLevels : LeafTargetLengthsAt J jStar T 0 (v.regs 26) (v.regs 29) v.mem := by
    rw [hv26, hv29, hvMem]
    exact LeafTargetLengthsAt.of_levels huLevels (by omega) (Or.inr ⟨rfl, hTree⟩) (by simp)
  obtain ⟨w, hw, _, _, hw29, hw30, hwWords, _⟩ :=
    packTreeQueryCode_execWithin (level := 0) (offset := 0) T target seed v hW
      (by rw [Nat.zero_add]; omega) (by omega) hvLevels
      (by rw [hv27, hv29, hvMem, hu27]; exact huTree)
      (by change Fits W (v.regs 30 + words.length); rwa [hv30, hu29])
  change w.regs 30 = v.regs 30 + words.length at hw30
  have hwOut : w.regs 30 = w.regs 29 + 1 + words.length := by omega
  have hwFit : Fits W (w.regs 30) := by rwa [hw30, hv30, hu29]
  obtain ⟨y, hy, hy29, hyHeader, hyWords⟩ :=
    finishQueryOutput_execWithin hwOut hwFit (by rw [hw29, hv29, ← hv30]; exact hwWords)
  have hyFit : Fits W (y.regs 29 + words.length) := hwFit.of_le (by omega)
  exact ⟨y, (hu.seq (hv.seq (hw.seq hy))).mono (by simp only [queryInitializedTime]; omega),
    hyHeader, hyWords, hyFit⟩

end DesignPIR.Lib.TreeClient
