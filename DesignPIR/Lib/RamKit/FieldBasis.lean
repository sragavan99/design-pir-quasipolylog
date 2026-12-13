import DesignPIR.Lib.RamKit.Field

/-! # Word coordinates in the fixed finite-field power bases -/

namespace DesignPIR.Lib.RamKit

open Cslib Cslib.WordRAM Polynomial

theorem coeff_poly_of_code_eq_word_bit (v i : ℕ) :
    (Cslib.polyOfCode v).coeff i = (wordBit v i : F2) := by
  rw [Cslib.coeff_polyOfCode, test_bit_eq_decide_word_bit]
  have h := word_bit_lt v i
  interval_cases wordBit v i <;> decide

theorem coeff_poly_of_code_word_of_bits {m : ℕ} (x : Bits m) (i : ℕ) :
    (Cslib.polyOfCode (wordOfBits x)).coeff i = if h : i < m then x ⟨i, h⟩ else 0 := by
  rw [coeff_poly_of_code_eq_word_bit, word_bit_word_of_bits]
  split_ifs
  · exact ZMod.natCast_zmod_val _
  · exact Nat.cast_zero

theorem nat_degree_galois_minpoly (m : ℕ) (hm : 0 < m) :
    (minpoly F2 (galoisPowerBasis m).1.gen).natDegree = m := by
  rw [(galoisPowerBasis m).1.natDegree_minpoly, ← (galoisPowerBasis m).1.finrank]
  exact GaloisField.finrank 2 hm.ne'

/-- The full monic modulus of the frozen power basis, including its leading bit. -/
noncomputable def galoisModulus (m : ℕ) : ℕ :=
  wordOfBits fun i : Fin (m + 1) => (minpoly F2 (galoisPowerBasis m).1.gen).coeff i

theorem galois_modulus_lt (m : ℕ) : galoisModulus m < 2 ^ (m + 1) :=
  word_of_bits_lt _

theorem le_galois_modulus (m : ℕ) (hm : 0 < m) : 2 ^ m ≤ galoisModulus m := by
  have hmonic := minpoly.monic (galoisPowerBasis m).1.isIntegral_gen
  have hc : (minpoly F2 (galoisPowerBasis m).1.gen).coeff m = 1 := by
    rw [← hmonic.leadingCoeff, leadingCoeff, nat_degree_galois_minpoly m hm]
  have hb : (galoisModulus m).testBit m = true := by
    rw [test_bit_eq_decide_word_bit, galoisModulus, word_bit_word_of_bits, dite_eq_left (Nat.lt_succ_self m)]
    rw [hc]
    decide
  by_contra! h
  rw [Nat.testBit_eq_false_of_lt h] at hb
  contradiction

theorem poly_of_code_galois_modulus (m : ℕ) (hm : 0 < m) :
    Cslib.polyOfCode (galoisModulus m) = minpoly F2 (galoisPowerBasis m).1.gen := by
  ext i
  rw [galoisModulus, coeff_poly_of_code_word_of_bits]
  split_ifs with hi
  · rfl
  · symm
    apply coeff_eq_zero_of_natDegree_lt
    rw [nat_degree_galois_minpoly m hm]
    omega

theorem galois_modulus_eq_binary_polynomial_code (m : ℕ) (hm : 0 < m) :
    galoisModulus m = binaryPolynomialCode (minpoly F2 (galoisPowerBasis m).1.gen) := by
  let p := minpoly F2 (galoisPowerBasis m).1.gen
  have hsup : p.support ⊆ Finset.range (m + 1) := by
    intro i hi
    have h := le_natDegree_of_mem_supp i hi
    have hdeg := nat_degree_galois_minpoly m hm
    change p.natDegree = m at hdeg
    rw [hdeg] at h
    exact Finset.mem_range.2 (Nat.lt_succ_of_le h)
  unfold galoisModulus wordOfBits binaryPolynomialCode
  change (∑ i : Fin (m + 1), (p.coeff i).val * 2 ^ (i : ℕ)) = ∑ i ∈ p.support, 2 ^ i
  rw [Fin.sum_univ_eq_sum_range (fun i => (p.coeff i).val * 2 ^ i)]
  rw [← Finset.sum_subset hsup (fun i _ h => by rw [notMem_support_iff.1 h, ZMod.val_zero, zero_mul])]
  apply Finset.sum_congr rfl
  intro i hi
  have hne : p.coeff i ≠ 0 := mem_support_iff.1 hi
  have hv : (p.coeff i).val < 2 := ZMod.val_lt _
  have hnv : (p.coeff i).val ≠ 0 := fun e => hne ((ZMod.val_eq_zero _).1 e)
  rw [show (p.coeff i).val = 1 by omega, one_mul]

theorem polynomial_word_value_galois_modulus (m : ℕ) (hm : 0 < m) :
    polynomialWordValue (galoisPowerBasis m).1.gen (galoisModulus m) = 0 := by
  rw [polynomialWordValue, poly_of_code_galois_modulus m hm]
  exact minpoly.aeval _ _

/-- Translate a reduced polynomial evaluation to the frozen numerical coordinates. -/
theorem polynomial_word_value_eq_galois_basis (m : ℕ) (hm : 0 < m) {v : ℕ}
    (hv : v < 2 ^ m) :
    polynomialWordValue (galoisPowerBasis m).1.gen v =
      (galoisBasis m hm).equivFun.symm (bitsOfWord m v) := by
  have hd : (Cslib.polyOfCode v).natDegree < m := by
    rcases eq_or_ne v 0 with rfl | h0
    · simpa only [Cslib.polyOfCode_zero, natDegree_zero] using hm
    · rw [Cslib.natDegree_polyOfCode h0]
      exact Nat.log_lt_of_lt_pow h0 hv
  rw [polynomialWordValue, aeval_eq_sum_range' hd, Module.Basis.equivFun_symm_apply]
  rw [← Fin.sum_univ_eq_sum_range
    (fun i => (Cslib.polyOfCode v).coeff i • (galoisPowerBasis m).1.gen ^ i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_poly_of_code_eq_word_bit]
  simp only [bitsOfWord, galoisBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow,
    finCongr_symm_apply_coe]

/-- The full monic modulus for the fixed stage field. -/
noncomputable def stageModulus (j : ℕ) : ℕ := galoisModulus (stageFieldDegree j)

private theorem stage_degree_pos (j : ℕ) : 0 < stageFieldDegree j := by
  simp only [stageFieldDegree]
  omega

theorem stage_modulus_eq_binary_polynomial_code (j : ℕ) :
    stageModulus j = binaryPolynomialCode (minpoly F2 (stageFieldGenerator j)) :=
  galois_modulus_eq_binary_polynomial_code (stageFieldDegree j) (stage_degree_pos j)

theorem polynomial_word_value_eq_stage_element (j : ℕ) {v : ℕ}
    (hv : v < 2 ^ (stageFieldDegree j)) :
    polynomialWordValue (stageFieldGenerator j) v = stageElement j v :=
  polynomial_word_value_eq_galois_basis (stageFieldDegree j) (stage_degree_pos j) hv

theorem stage_word_mul_code_exec_within (j : ℕ) {W : ℕ} {x : Data 9}
    (hW : stageFieldDegree j < W) (a b : StageField j)
    (ha : x.regs 0 = stageWord j a) (hb : x.regs 1 = stageWord j b)
    (hg : x.regs 2 = stageModulus j) (hm : x.regs 3 = stageFieldDegree j) :
    ∃ y, ExecWithin W fieldMulCode x y (11 * stageFieldDegree j + 6) ∧
      y.regs 4 = stageWord j (a * b) ∧ y.regs 2 = stageModulus j ∧
      y.regs 3 = stageFieldDegree j ∧ y.mem = x.mem := by
  have hal := ha.symm ▸ stage_word_lt j a
  have hbl := hb.symm ▸ stage_word_lt j b
  have hlo : 2 ^ stageFieldDegree j ≤ x.regs 2 := by
    rw [hg, stageModulus]
    exact le_galois_modulus (stageFieldDegree j) (stage_degree_pos j)
  have hhi : x.regs 2 < 2 ^ (stageFieldDegree j + 1) := by
    rw [hg, stageModulus]
    exact galois_modulus_lt (stageFieldDegree j)
  have hroot : polynomialWordValue (stageFieldGenerator j) (x.regs 2) = 0 := by
    rw [hg, stageModulus, stageFieldGenerator]
    exact polynomial_word_value_galois_modulus (stageFieldDegree j) (stage_degree_pos j)
  obtain ⟨y, he, hy, hval, hymod, hym, hymem⟩ :=
    field_mul_code_exec_within (stageFieldGenerator j) hW hal hbl hlo hhi hm hroot
  refine ⟨y, he, ?_, hymod.trans hg, hym, hymem⟩
  have hr (v : ℕ) (hv : v < 2 ^ stageFieldDegree j) :=
    polynomial_word_value_eq_stage_element j hv
  rw [hr _ hy, hr _ hal, hr _ hbl, ha, hb, stage_element_stage_word, stage_element_stage_word]
    at hval
  rw [← stage_word_stage_element j _ hy, hval]

end DesignPIR.Lib.RamKit
