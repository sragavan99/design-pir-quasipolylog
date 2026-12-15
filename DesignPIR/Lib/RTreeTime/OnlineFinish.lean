import DesignPIR.Lib.RTreeTime.OnlineFold
import DesignPIR.Lib.TreeServers.AnswerLeaf

/-! Return the relocated packed answer list past the common input. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit TreeServers TwoServers

/-- Move the return pointer to the physical list header and store its packed word count. -/
def onlineLeafFinishCode {r : ℕ} (bank : Fin 64 → Fin r) : Code Basis.standard (r + 3) :=
  let dst := (bank answerLeafOutputReg).castAdd 3
  .seq (.op (.bin .add dst dst gapSizeReg)) (.op (.store dst ((bank 31).castAdd 3)))

/-- The logical accumulator determines the packed output in the relocated memory. -/
theorem online_leaf_finish_execBounded {r W L gap n jStar level : ℕ}
    (bank : Fin 64 → Fin r) (hBank : bank.Injective) (hW : 0 < W)
    {x : Data r} {y : Data (r + 3)} (answer : Bits (answerLeafLength n jStar level))
    (hx : AnswerLeafRegisters .online W n jStar level (x.comap bank)) :
    let H := answerLeafHeader .online W n jStar level
    let p := (bank answerLeafOutputReg).castAdd 3
    H + 1 + packedWordCount W (answerLeafLength n jStar level) ≤ L →
    Fits W (L + gap) → MemoryGapMatches H gap L x y →
    Block.HoldsList (H + 1) (pack W answer) x.mem →
    ∃ z, ExecBounded W (L + gap) (onlineLeafFinishCode bank) y z 2 ∧
      outputList z.mem (z.regs p) = pack W answer ∧ z.regs p + (pack W answer).length < L + gap := by
  intro H p hBelow hFit hMatch hPack
  let k := (bank 31).castAdd 3
  let placed := y.set p (H + gap)
  let z := placed.write (H + gap) (pack W answer).length
  have hpointer : y.regs p = H := (hMatch.regs (bank answerLeafOutputReg)).trans hx.header
  have hAdd : BinOp.add.eval (y.regs p) (y.regs gapSizeReg) = H + gap := by
    rw [hpointer, hMatch.size_eq]
    rfl
  have hp : ExecBounded (B := Basis.standard) W (L + gap) (.op (.bin .add p p gapSizeReg)) y placed 1 := by
    dsimp only [placed]
    rw [← hAdd]
    exact ExecBounded.bin (hAdd.symm ▸ hFit.of_le (by omega))
  have hReg : placed.regs p = H + gap := Data.set_regs_self ..
  have hne : k ≠ p := fun he => (by decide : (31 : Fin 64) ≠ answerLeafOutputReg)
    (hBank (Fin.castAdd_injective r 3 he))
  have hWords : placed.regs k = (pack W answer).length := by
    rw [length_pack hW]
    exact (Data.set_regs_of_ne hne _).trans ((hMatch.regs (bank 31)).trans hx.answerWords)
  have hz : ExecBounded (B := Basis.standard) W (L + gap) (.op (.store p k)) placed z 1 := by
    simpa only [z, hReg, hWords] using
      (ExecBounded.store (B := Basis.standard) (w := W) (s := k)
        (show placed.regs p < L + gap from hReg.symm ▸ (by omega)))
  have hzReg : z.regs p = H + gap := hReg
  refine ⟨z, hp.seq hz, ?_, ?_⟩
  · rw [hzReg, outputList_eq_iff]
    refine ⟨Function.update_self .., ?_⟩
    intro i
    have hAddr : H + 1 + i.val < L := by
      have hi : i.val < (pack W answer).length := i.isLt
      have hp := length_pack hW answer
      omega
    have he : addressWithGap H gap (H + 1 + i.val) = H + gap + 1 + i.val := by
      rw [addressWithGap, ite_eq_right (by omega)]
      omega
    change z.mem (H + gap + 1 + i.val) = _
    rw [show z.mem = Function.update y.mem (H + gap) (pack W answer).length from rfl,
      Function.update_of_ne (by omega), ← he, hMatch.mem _ hAddr]
    exact hPack i
  · rw [hzReg, length_pack hW]
    omega

end DesignPIR.Lib.RTreeTime
