import DesignPIR.Lib.Summaries.CyclePosition

/-! Rotate a logical position mask without overflowing the physical word. -/

namespace DesignPIR.Lib.Summaries

open Cslib.WordRAM

/-- Logical rotation modulo `width`, with the mask kept below `2^width`. -/
def rotateMask (width mask shift : ℕ) : ℕ :=
  ((mask % 2 ^ (width - shift)) <<< shift) ||| (mask >>> (width - shift))

/-- Low and high parts separately fit in the same logical width. -/
theorem rotateMask_lt {width mask shift : ℕ} (hmask : mask < 2 ^ width) (hshift : shift ≤ width) :
    rotateMask width mask shift < 2 ^ width := by
  unfold rotateMask
  refine Nat.or_lt_two_pow ?_ ((Nat.shiftRight_le _ _).trans_lt hmask)
  rw [Nat.shiftLeft_eq]
  calc
    _ < 2 ^ (width - shift) * 2 ^ shift := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.two_pow_pos _)
    _ = 2 ^ width := by rw [← pow_add, Nat.sub_add_cancel hshift]

/-- Rotation sends bit `p` to bit `(p + shift) mod width`. -/
theorem rotateMask_testBit {width mask shift p : ℕ} (hmask : mask < 2 ^ width) (hshift : shift < width)
    (hp : p < width) :
    (rotateMask width mask shift).testBit ((p + shift) % width) = mask.testBit p := by
  unfold rotateMask
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
  by_cases h : p + shift < width
  · rw [Nat.mod_eq_of_lt h]
    have hp' : p < width - shift := by omega
    have harr : width - shift + (p + shift) = width + p := by omega
    have hb : mask.testBit (width + p) = false := Nat.testBit_lt_two_pow
      (hmask.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
    simp [hp', harr, hb]
  · have hs : p + shift - width < shift := by omega
    have hw' : p + shift - width < width := by omega
    rw [Nat.mod_eq_sub_mod (by omega : width ≤ p + shift), Nat.mod_eq_of_lt hw']
    have hz : width - shift + (p + shift - width) = p := by omega
    simp [show ¬ shift ≤ p + shift - width by omega, hz]

/-- Registers `1`–`3` contain logical width, mask and shift. Register `0` receives
rotation in seven instructions, with only registers `4`–`6` used for scratch. -/
def rotateMaskCode : Code Basis.standard 7 :=
  .seq (.op (Op.bin .sub 4 1 3)) <|
  .seq (.op (.const 5 1)) <|
  .seq (.op (Op.bin .shiftLeft 5 5 4)) <|
  .seq (.op (Op.bin .mod 0 2 5)) <|
  .seq (.op (Op.bin .shiftLeft 0 0 3)) <|
  .seq (.op (Op.bin .shiftRight 6 2 4)) <|
  .op (Op.bin .or 0 0 6)

/-- The RAM executes the logical-width rotation, with the input words and memory preserved. -/
theorem rotateMaskCode_exec {W : ℕ} (x : Data 7) (hw : x.regs 1 < W)
    (hmask : x.regs 2 < 2 ^ x.regs 1) (hshift : x.regs 3 ≤ x.regs 1) :
    ∃ y, Exec W rotateMaskCode x y 7 ∧
      y.regs 0 = rotateMask (x.regs 1) (x.regs 2) (x.regs 3) ∧
      y.regs 1 = x.regs 1 ∧ y.regs 2 = x.regs 2 ∧ y.regs 3 = x.regs 3 ∧ y.mem = x.mem := by
  let cutoff := x.regs 1 - x.regs 3
  have hW : 0 < W := by omega
  have hone : Fits W 1 := Nat.one_lt_two_pow (by omega)
  have hc : Fits W cutoff := by
    exact (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right two_pos (show cutoff ≤ W by omega))
  have hpow : Fits W (1 <<< cutoff) := by
    rw [Fits, Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right (by decide) (show cutoff < W by omega)
  have hmaskFit : Fits W (x.regs 2) := hmask.trans_le (Nat.pow_le_pow_right two_pos hw.le)
  have hmod := hmaskFit.of_le (Nat.mod_le (x.regs 2) (1 <<< cutoff))
  have hlow : Fits W ((x.regs 2 % (1 <<< cutoff)) <<< x.regs 3) := by
    rw [Nat.shiftLeft_eq 1, one_mul, Fits, Nat.shiftLeft_eq]
    refine (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos _)).trans_le ?_
    rw [← pow_add, show cutoff + x.regs 3 = x.regs 1 from Nat.sub_add_cancel hshift]
    exact Nat.pow_le_pow_right two_pos hw.le
  have hhi := hmaskFit.of_le (Nat.shiftRight_le (x.regs 2) cutoff)
  have hresult := Nat.or_lt_two_pow hlow hhi
  unfold cutoff at hc hpow hmod hlow hhi hresult
  unfold rotateMaskCode
  wram_exec [hc, hone, hpow, hmod, hlow, hhi, hresult]
  wram_simp [rotateMask, Nat.shiftLeft_eq, one_mul]

end DesignPIR.Lib.Summaries
