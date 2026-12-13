import DesignPIR.Lib.RamKit.Word
import DesignPIR.Lib.RamKit.Encoding
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Foundations.FieldTheory.Finite.Trinomial

/-! # Binary extension-field arithmetic by shifts and exclusive-or -/

namespace DesignPIR.Lib.RamKit

open Cslib.WordRAM Cslib Polynomial

/-- Interpret a word as a binary polynomial and evaluate it at a specified field generator. -/
noncomputable def polynomialWordValue {K : Type*} [CommRing K] [Algebra F2 K]
    (θ : K) (v : ℕ) : K :=
  aeval θ (polyOfCode v)

/-- Multiplication by the polynomial variable, reducing the high coefficient with a monic
degree-`m` modulus supplied as its full binary code. -/
def fieldShift (m modulus v : ℕ) : ℕ :=
  if (v <<< 1) < 2 ^ m then v <<< 1 else (v <<< 1) ^^^ modulus

private theorem shift_left_one_lt {m v : ℕ} (hv : v < 2 ^ m) :
    (v <<< 1) < 2 ^ (m + 1) := by
  rw [Nat.shiftLeft_eq, pow_succ]
  exact Nat.mul_lt_mul_of_pos_right hv (by decide)

private theorem shift_right_eq_one {m v : ℕ} (hlo : 2 ^ m ≤ v) (hhi : v < 2 ^ (m + 1)) :
    v >>> m = 1 := by
  rw [Nat.shiftRight_eq_div_pow]
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m)]
    simpa only [pow_succ'] using hhi
  · rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos m), one_mul]
    exact hlo

theorem field_shift_lt {m modulus v : ℕ} (hv : v < 2 ^ m)
    (hlo : 2 ^ m ≤ modulus) (hhi : modulus < 2 ^ (m + 1)) :
    fieldShift m modulus v < 2 ^ m := by
  unfold fieldShift
  split_ifs with h
  · exact h
  · have hshift := shift_right_eq_one (m := m) (Nat.le_of_not_gt h) (shift_left_one_lt hv)
    have hmod := shift_right_eq_one hlo hhi
    have hz : (((v <<< 1) ^^^ modulus) >>> m) = 0 := by
      rw [Nat.shiftRight_xor_distrib, hshift, hmod, Nat.xor_self]
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff] at hz
    exact hz.resolve_left (Nat.two_pow_pos m).ne'

theorem polynomial_word_value_xor {K : Type*} [CommRing K] [Algebra F2 K] (θ : K)
    (u v : ℕ) :
    polynomialWordValue θ (u ^^^ v) = polynomialWordValue θ u + polynomialWordValue θ v := by
  simp only [polynomialWordValue, polyOfCode_xor, map_add]

theorem polynomial_word_value_field_shift {K : Type*} [CommRing K] [Algebra F2 K] (θ : K)
    (m modulus v : ℕ) (hroot : polynomialWordValue θ modulus = 0) :
    polynomialWordValue θ (fieldShift m modulus v) = θ * polynomialWordValue θ v := by
  have hs : polynomialWordValue θ (v <<< 1) = θ * polynomialWordValue θ v := by
    simp only [polynomialWordValue, polyOfCode_shiftLeft, pow_one, map_mul, aeval_X]
  unfold fieldShift
  split_ifs
  · exact hs
  · rw [polynomial_word_value_xor, hroot, add_zero, hs]

private theorem polynomial_word_value_low_bit_mul {K : Type*} [CommRing K] [Algebra F2 K]
    (θ : K) (v a : ℕ) :
    polynomialWordValue θ ((v &&& 1) * a) =
      polynomialWordValue θ (v &&& 1) * polynomialWordValue θ a := by
  have h : v &&& 1 < 2 := word_bit_lt v 0
  interval_cases (v &&& 1) <;>
    simp only [zero_mul, one_mul, polynomialWordValue, polyOfCode_zero, polyOfCode_one,
      map_zero, map_one]

private theorem polynomial_word_value_step {K : Type*} [CommRing K] [Algebra F2 K]
    (θ : K) (m modulus a b acc : ℕ) (hroot : polynomialWordValue θ modulus = 0) :
    polynomialWordValue θ (acc ^^^ ((b &&& 1) * a)) +
        polynomialWordValue θ (fieldShift m modulus a) * polynomialWordValue θ (b >>> 1) =
      polynomialWordValue θ acc + polynomialWordValue θ a * polynomialWordValue θ b := by
  have hsplit : polynomialWordValue θ b =
      polynomialWordValue θ (b &&& 1) + θ * polynomialWordValue θ (b >>> 1) := by
    have h := congrArg (aeval θ) (polyOfCode_eq_and_add_shiftRight b 1)
    simpa only [polynomialWordValue, map_add, map_mul, pow_one, aeval_X] using h
  rw [polynomial_word_value_xor, polynomial_word_value_low_bit_mul,
    polynomial_word_value_field_shift _ _ _ _ hroot, hsplit]
  ring

private def fieldMulStepCode : Code Basis.standard 9 :=
  .seq (.op (Op.bin .and 8 1 6)) <|
  .seq (.op (Op.bin .mul 8 8 0)) <|
  .seq (.op (Op.bin .xor 4 4 8)) <|
  .seq (.op (Op.bin .shiftRight 1 1 6)) <|
  .seq (.op (Op.bin .shiftLeft 0 0 6)) <|
  .seq (.branch (.lt 0 7) (.op (.copy 0 0)) (.op (Op.bin .xor 0 0 2))) <|
  .op (Op.bin .add 5 5 6)

private def fieldMulSetupCode : Code Basis.standard 9 :=
  .seq (.op (.const 4 0)) <|
  .seq (.op (.const 5 0)) <|
  .seq (.op (.const 6 1)) <|
  .op (Op.bin .shiftLeft 7 6 3)

/-- Multiply field words using the supplied degree and modulus. Registers 0 and 1 hold the
operands, register 2 holds the full monic modulus, register 3 holds its degree, and register 4
receives the product. Registers 0, 1 and 4–8 may change. -/
def fieldMulCode : Code Basis.standard 9 :=
  .seq fieldMulSetupCode (.loop (.lt 5 3) fieldMulStepCode)


private theorem field_mul_step_code_exec_within {m W : ℕ} {x : Data 9}
    (hW : m < W) (ha : x.regs 0 < 2 ^ m) (hb : x.regs 1 < 2 ^ m)
    (hacc : x.regs 4 < 2 ^ m) (hmlo : 2 ^ m ≤ x.regs 2) (hmhi : x.regs 2 < 2 ^ (m + 1))
    (hi : x.regs 5 < m) (hone : x.regs 6 = 1) (htop : x.regs 7 = 2 ^ m) :
    ∃ y, ExecWithin W fieldMulStepCode x y 9 ∧
      y.regs 0 = fieldShift m (x.regs 2) (x.regs 0) ∧
      y.regs 1 = x.regs 1 >>> 1 ∧ y.regs 2 = x.regs 2 ∧ y.regs 3 = x.regs 3 ∧
      y.regs 4 = x.regs 4 ^^^ ((x.regs 1 &&& 1) * x.regs 0) ∧ y.regs 5 = x.regs 5 + 1 ∧
      y.regs 6 = 1 ∧ y.regs 7 = 2 ^ m ∧ y.mem = x.mem := by
  have hf {v k : ℕ} (hv : v < 2 ^ k) (hk : k ≤ W) : Fits W v :=
    hv.trans_le (Nat.pow_le_pow_right two_pos hk)
  have hWB : 1 ≤ W := by omega
  have hbit : x.regs 1 &&& 1 < 2 := word_bit_lt (x.regs 1) 0
  have hbitfit := hf (k := 1) hbit hWB
  have hmul : (x.regs 1 &&& 1) * x.regs 0 < 2 ^ m := by
    have hle := Nat.mul_le_mul_right (x.regs 0) (Nat.le_of_lt_succ hbit)
    exact (by simpa only [one_mul] using hle : (x.regs 1 &&& 1) * x.regs 0 ≤ x.regs 0).trans_lt ha
  have hmulfit := hf hmul hW.le
  have haccfit := hf (Nat.xor_lt_two_pow hacc hmul) hW.le
  have hshrfit := hf ((Nat.shiftRight_le (x.regs 1) 1).trans_lt hb) hW.le
  have hshlfit := hf (shift_left_one_lt ha) hW
  have hifit : Fits W (x.regs 5 + 1) :=
    (Nat.succ_le_of_lt hi).trans_lt (hW.trans Nat.lt_two_pow_self)
  unfold fieldMulStepCode
  by_cases hs : (x.regs 0 <<< 1) < 2 ^ m
  · wram_exec [hone, htop, hbitfit, hmulfit, haccfit, hshrfit, hshlfit, hifit, hs]
    wram_simp [fieldShift, hs, hone, htop]
  · have hredfit : Fits W ((x.regs 0 <<< 1) ^^^ x.regs 2) := by
      have hred := field_shift_lt ha hmlo hmhi
      rw [fieldShift, ite_eq_right hs] at hred
      exact hf hred hW.le
    wram_exec [hone, htop, hbitfit, hmulfit, haccfit, hshrfit, hshlfit, hifit, hs, hredfit]
    wram_simp [fieldShift, hs, hone, htop]

private structure FieldMulInvariant {K : Type*} [CommRing K] [Algebra F2 K] (θ : K)
    (m modulus multiplier : ℕ) (product : K) (mem : ℕ → ℕ) (i : ℕ) (x : Data 9) : Prop where
  shifted_lt : x.regs 0 < 2 ^ m
  multiplier_eq : x.regs 1 = multiplier >>> i
  modulus_eq : x.regs 2 = modulus
  degree_eq : x.regs 3 = m
  result_lt : x.regs 4 < 2 ^ m
  one_eq : x.regs 6 = 1
  top_eq : x.regs 7 = 2 ^ m
  mem_eq : x.mem = mem
  product_eq : polynomialWordValue θ (x.regs 4) +
    polynomialWordValue θ (x.regs 0) * polynomialWordValue θ (x.regs 1) = product

/-- Run the shift-and-XOR multiplier in eleven instructions per coefficient and six for setup
and loop exit. The supplied modulus must be monic of degree `m` and vanish at `θ`. -/
theorem field_mul_code_exec_within {K : Type*} [CommRing K] [Algebra F2 K] (θ : K)
    {m W : ℕ} {x : Data 9} (hW : m < W) (ha : x.regs 0 < 2 ^ m) (hb : x.regs 1 < 2 ^ m)
    (hmlo : 2 ^ m ≤ x.regs 2) (hmhi : x.regs 2 < 2 ^ (m + 1)) (hm : x.regs 3 = m)
    (hroot : polynomialWordValue θ (x.regs 2) = 0) :
    ∃ y, ExecWithin W fieldMulCode x y (11 * m + 6) ∧ y.regs 4 < 2 ^ m ∧
      polynomialWordValue θ (y.regs 4) =
        polynomialWordValue θ (x.regs 0) * polynomialWordValue θ (x.regs 1) ∧
      y.regs 2 = x.regs 2 ∧ y.regs 3 = m ∧ y.mem = x.mem := by
  have h0 : Fits W 0 := Nat.two_pow_pos W
  have h1 : Fits W 1 := Nat.one_lt_two_pow (by omega)
  have htop : Fits W (1 <<< m) := by
    rw [Fits, Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right one_lt_two hW
  let z := (((x.set 4 0).set 5 0).set 6 1).set 7 (2 ^ m)
  have he : ExecWithin W fieldMulSetupCode x z 4 := by
    unfold fieldMulSetupCode
    wram_exec [h0, h1, hm, htop]
    simp only [z, Nat.shiftLeft_eq, one_mul]
  let P (i : ℕ) (s : Data 9) :=
    FieldMulInvariant θ m (x.regs 2) (x.regs 1)
      (polynomialWordValue θ (x.regs 0) * polynomialWordValue θ (x.regs 1)) x.mem i s
  have hz : P (z.regs 5) z := by
    refine ⟨ha, ?_, rfl, hm, Nat.two_pow_pos m, rfl, rfl, rfl, ?_⟩
    · exact Nat.shiftRight_zero.symm
    · change polynomialWordValue θ 0 + polynomialWordValue θ (x.regs 0) *
        polynomialWordValue θ (x.regs 1) = _
      simp only [polynomialWordValue, polyOfCode_zero, map_zero, zero_add]
  obtain ⟨y, hy, hyP, _⟩ := ExecWithin.loop_count (index := 5) (limit := 3)
      (body := fieldMulStepCode) (T := 9) P (fun s hs => hs.degree_eq) (by
    intro s hs hi
    have hlo := hs.modulus_eq.symm ▸ hmlo
    have hhi := hs.modulus_eq.symm ▸ hmhi
    have hbr : s.regs 1 < 2 ^ m := by
      rw [hs.multiplier_eq]
      exact (Nat.shiftRight_le _ _).trans_lt hb
    obtain ⟨t, ht, hta, htb, htmod, htm, htres, hti, htone, httop, htmem⟩ :=
      field_mul_step_code_exec_within hW hs.shifted_lt hbr hs.result_lt hlo hhi hi hs.one_eq hs.top_eq
    refine ⟨t, ht, ⟨?_, ?_, htmod.trans hs.modulus_eq, htm.trans hs.degree_eq, ?_,
      htone, httop, htmem.trans hs.mem_eq, ?_⟩, hti⟩
    · rw [hta]
      exact field_shift_lt hs.shifted_lt hlo hhi
    · rw [htb, hs.multiplier_eq, ← Nat.shiftRight_add]
    · rw [htres]
      apply Nat.xor_lt_two_pow hs.result_lt
      have hbit : s.regs 1 &&& 1 < 2 := word_bit_lt (s.regs 1) 0
      have hle := Nat.mul_le_mul_right (s.regs 0) (Nat.le_of_lt_succ hbit)
      exact (by simpa only [one_mul] using hle : (s.regs 1 &&& 1) * s.regs 0 ≤ s.regs 0).trans_lt
        hs.shifted_lt
    · rw [hta, htb, htres, polynomial_word_value_step _ _ _ _ _ _
        (hs.modulus_eq.symm ▸ hroot)]
      exact hs.product_eq) (by change 0 ≤ m; omega) hz
  refine ⟨y, ?_, hyP.result_lt, ?_, hyP.modulus_eq, hyP.degree_eq, hyP.mem_eq⟩
  · exact (he.seq hy).mono (by change 4 + (m - 0) * (9 + 2) + 2 ≤ 11 * m + 6; omega)
  · have hyzero : y.regs 1 = 0 := by
      rw [hyP.multiplier_eq, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hb]
    have hh := hyP.product_eq
    rw [hyzero] at hh
    simpa only [polynomialWordValue, polyOfCode_zero, map_zero, mul_zero, add_zero] using hh

end DesignPIR.Lib.RamKit
