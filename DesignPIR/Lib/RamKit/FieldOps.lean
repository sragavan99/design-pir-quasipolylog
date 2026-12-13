import DesignPIR.Lib.RamKit.FieldBasis
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! # Single-step operations on field words -/

namespace DesignPIR.Lib.RamKit

open Cslib Cslib.WordRAM

private theorem one_lt_stage_capacity (j : ℕ) : 1 < 2 ^ stageFieldDegree j :=
  Nat.one_lt_two_pow (by unfold stageFieldDegree; omega)

theorem stage_word_zero (j : ℕ) : stageWord j 0 = 0 := by
  have h := (one_lt_stage_capacity j).pos
  have he : stageElement j 0 = 0 := by
    rw [← polynomial_word_value_eq_stage_element j h]
    simp only [polynomialWordValue, Cslib.polyOfCode_zero, map_zero]
  rw [← he, stage_word_stage_element j 0 h]

theorem stage_word_one (j : ℕ) : stageWord j 1 = 1 := by
  have h := one_lt_stage_capacity j
  have he : stageElement j 1 = 1 := by
    rw [← polynomial_word_value_eq_stage_element j h]
    simp only [polynomialWordValue, Cslib.polyOfCode_one, map_one]
  rw [← he, stage_word_stage_element j 1 h]

theorem stage_word_algebra_map_bit (j : ℕ) (b : F2) :
    stageWord j (algebraMap F2 (StageField j) b) = b.val := by
  have h := ZMod.val_lt b
  have he := ZMod.natCast_zmod_val b
  interval_cases h' : b.val
  · rw [Nat.cast_zero] at he
    simp only [← he, map_zero, stage_word_zero]
  · rw [Nat.cast_one] at he
    simp only [← he, map_one, stage_word_one]

theorem stage_word_add (j : ℕ) (a b : StageField j) :
    stageWord j (a + b) = stageWord j a ^^^ stageWord j b := by
  have ha := stage_word_lt j a
  have hb := stage_word_lt j b
  have hsum := Nat.xor_lt_two_pow ha hb
  have hp := polynomial_word_value_xor (stageFieldGenerator j) (stageWord j a) (stageWord j b)
  rw [polynomial_word_value_eq_stage_element j hsum,
    polynomial_word_value_eq_stage_element j ha, polynomial_word_value_eq_stage_element j hb,
    stage_element_stage_word, stage_element_stage_word] at hp
  rw [← hp, stage_word_stage_element j _ hsum]

theorem stage_projection_val_eq_low_bit (j : ℕ) (a : StageField j) :
    (stageProjection j a).val = wordBit (stageWord j a) 0 := by
  let i : Fin (stageFieldDegree j) := ⟨0, by unfold stageFieldDegree; omega⟩
  change ((stageFieldBasis j).repr a i).val = wordBit (stageWord j a) i
  exact (stage_word_bit j a i).symm

/-- XOR computes field-word addition in one instruction. -/
theorem stage_add_exec {W r : ℕ} (j : ℕ) {x : Data r} {dst lhs rhs : Fin r}
    {a b : StageField j} (hW : stageFieldDegree j ≤ W)
    (ha : x.regs lhs = stageWord j a) (hb : x.regs rhs = stageWord j b) :
    Exec W (.op (Op.bin .xor dst lhs rhs)) x (x.set dst (stageWord j (a + b))) 1 := by
  have hfit : Fits W (stageWord j (a + b)) :=
    (stage_word_lt j (a + b)).trans_le (Nat.pow_le_pow_right two_pos hW)
  have heq : BinOp.xor.eval (x.regs lhs) (x.regs rhs) = stageWord j (a + b) := by
    rw [BinOp.eval, ha, hb, stage_word_add]
  rw [← heq] at hfit ⊢
  exact Exec.bin hfit

/-- Multiply a field word by its generator. Registers 0, 1, 2, and 3 hold the input, full monic
modulus, leading bit of the modulus, and one. Register 0 receives the result. -/
def fieldShiftCode : Code Basis.standard 4 :=
  .seq (.op (Op.bin .shiftLeft 0 0 3)) <|
  .branch (.lt 0 2) (.op (.copy 0 0)) (.op (Op.bin .xor 0 0 1))

theorem field_shift_code_exec_within {m W : ℕ} {x : Data 4}
    (hW : m < W) (hv : x.regs 0 < 2 ^ m)
    (hlo : 2 ^ m ≤ x.regs 1) (hhi : x.regs 1 < 2 ^ (m + 1))
    (ht : x.regs 2 = 2 ^ m) (hone : x.regs 3 = 1) :
    ExecWithin W fieldShiftCode x (x.set 0 (fieldShift m (x.regs 1) (x.regs 0))) 4 := by
  have hs : Fits W (x.regs 0 <<< 1) := by
    rw [Fits, Nat.shiftLeft_eq]
    refine (Nat.mul_lt_mul_of_pos_right hv (show 0 < 2 ^ (1 : ℕ) by decide)).trans_le ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos hW
  unfold fieldShiftCode
  by_cases h : (x.regs 0 <<< 1) < 2 ^ m
  · wram_exec [hone, ht, hs, h]
    simp only [fieldShift, ite_eq_left h, Data.set_set]
  · have hr := field_shift_lt hv hlo hhi
    have hrf : Fits W ((x.regs 0 <<< 1) ^^^ x.regs 1) := by
      rw [fieldShift, ite_eq_right h] at hr
      exact hr.trans_le (Nat.pow_le_pow_right two_pos hW.le)
    wram_exec [hone, ht, hs, h, hrf]
    simp only [fieldShift, ite_eq_right h, Data.set_set]

end DesignPIR.Lib.RamKit
