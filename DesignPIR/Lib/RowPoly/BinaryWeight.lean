import DesignPIR.Defs.RowPoly

/-! Binary weights of powers of two, distinct binary positions, and concatenated digits. -/

namespace DesignPIR.Lib.RowPoly

open Finset

@[simp]
theorem wt_zero : wt 0 = 0 := by
  simp only [wt, Nat.digits_zero, List.sum_nil]

private theorem wt_eq_mod_add_div (n : ℕ) : wt n = n % 2 + wt (n / 2) := by
  by_cases hn : n = 0
  · simp only [hn, wt_zero, Nat.zero_mod, Nat.zero_div, add_zero]
  · conv_lhs => rw [wt, Nat.digits_eq_cons_digits_div one_lt_two hn]
    rfl

/-- The binary weight counts the indices at which the binary expansion has a one. -/
theorem wt_eq_length_bitIndices (n : ℕ) : wt n = n.bitIndices.length := by
  induction n using Nat.binaryRec with
  | zero => simp only [wt_zero, Nat.bitIndices_zero, List.length_nil]
  | bit b n ih =>
    cases b
    · rw [Nat.bit_false, wt_eq_mod_add_div, Nat.bitIndices_two_mul, List.length_map]
      have hmod : (2 * n) % 2 = 0 := by omega
      have hdiv : (2 * n) / 2 = n := by omega
      rw [hmod, hdiv, zero_add, ih]
    · rw [Nat.bit_true, wt_eq_mod_add_div, Nat.bitIndices_two_mul_add_one,
        List.length_cons, List.length_map]
      have hmod : (2 * n + 1) % 2 = 1 := by omega
      have hdiv : (2 * n + 1) / 2 = n := by omega
      rw [hmod, hdiv, ih, Nat.add_comm]

private theorem wt_eq_card_bitIndices (n : ℕ) : wt n = n.bitIndices.toFinset.card := by
  rw [List.toFinset_card_of_nodup Nat.bitIndices_nodup, wt_eq_length_bitIndices]

theorem wt_eq_zero {n : ℕ} : wt n = 0 ↔ n = 0 := by
  constructor
  · intro h
    have hbits := card_eq_zero.mp ((wt_eq_card_bitIndices n).symm.trans h)
    simpa only [hbits, sum_empty] using (sum_toFinset_bitIndices_two_pow n).symm
  · rintro rfl
    exact wt_zero

theorem wt_pos {n : ℕ} : 0 < wt n ↔ 0 < n := by
  simp only [Nat.pos_iff_ne_zero, ne_eq, wt_eq_zero]

theorem wt_two_pow (k : ℕ) : wt (2 ^ k) = 1 := by
  rw [wt_eq_length_bitIndices, Nat.bitIndices_two_pow, List.length_singleton]

theorem wt_two_pow_mul (k n : ℕ) : wt (2 ^ k * n) = wt n := by
  simp only [wt_eq_length_bitIndices, Nat.bitIndices_two_pow_mul, List.length_map]

/-- When the lower part fits in `k` bits, concatenating it with the higher part adds weights. -/
theorem wt_add_two_pow_mul {k u v : ℕ} (hu : u < 2 ^ k) :
    wt (u + 2 ^ k * v) = wt u + wt v := by
  by_cases hv : v = 0
  · simp only [hv, mul_zero, add_zero, wt_zero]
  · have hlen : (Nat.digits 2 u).length ≤ k := (Nat.digits_length_le_iff one_lt_two u).2 hu
    have hd := Nat.digits_append_zeroes_append_digits
      (k := k - (Nat.digits 2 u).length) (n := u) one_lt_two (Nat.pos_of_ne_zero hv)
    rw [Nat.add_sub_of_le hlen] at hd
    conv_lhs => rw [wt, ← hd]
    simp only [List.sum_append, List.sum_replicate_nat, Nat.mul_zero, add_zero, wt]

/-- Each distinct bit position contributes one to the weight. -/
theorem wt_sum_two_pow (s : Finset ℕ) : wt (∑ k ∈ s, 2 ^ k) = s.card := by
  rw [wt_eq_card_bitIndices, toFinset_bitIndices_sum_two_pow]

theorem wt_sum_pow_two_finset {ℓ : ℕ} (R : Finset (Fin ℓ)) :
    wt (∑ j ∈ R, 2 ^ j.val) = R.card := by
  have hinj : Function.Injective (Fin.val : Fin ℓ → ℕ) := Fin.val_injective
  simpa only [sum_image hinj.injOn, card_image_of_injective R hinj] using
    (wt_sum_two_pow (R.image Fin.val))

end DesignPIR.Lib.RowPoly
