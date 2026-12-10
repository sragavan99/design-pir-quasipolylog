import DesignPIR.Defs.RowPoly

/-! Binary weight and the factorization of a power into powers of two. -/

namespace DesignPIR.Lib.Lowering

open Finset

private theorem wt_div (n : ℕ) : wt n = n % 2 + wt (n / 2) := by
  by_cases hn : n = 0
  · simp [hn, wt, Nat.digits_zero]
  · conv_lhs => rw [wt, Nat.digits_eq_cons_digits_div (by decide : 1 < 2) hn]
    rfl

theorem wt_eq_card_bitIndices (n : ℕ) : wt n = n.bitIndices.toFinset.card := by
  rw [List.toFinset_card_of_nodup Nat.bitIndices_nodup]
  induction n using Nat.binaryRec with
  | zero => simp [wt, Nat.digits_zero]
  | bit b n ih =>
    cases b
    · rw [Nat.bit_false, wt_div, Nat.bitIndices_two_mul, List.length_map]
      simpa using ih
    · rw [Nat.bit_true, wt_div, Nat.bitIndices_two_mul_add_one, List.length_cons, List.length_map]
      have hr : (2 * n + 1) % 2 = 1 := by omega
      have hd : (2 * n + 1) / 2 = n := by omega
      rw [hr, hd, ih, Nat.add_comm]

theorem wt_pos {n : ℕ} (hn : n ≠ 0) : 0 < wt n := by
  rw [wt_eq_card_bitIndices, Finset.card_pos]
  by_contra! he
  have hsum := Finset.sum_toFinset_bitIndices_two_pow n
  rw [he, Finset.sum_empty] at hsum
  exact hn hsum.symm

/-- The weights of a number and its complement in the lowest bits sum to the bit width. -/
theorem wt_complement_add (r e : ℕ) (he : e < 2 ^ r) :
    wt (2 ^ r - 1 - e) + wt e = r := by
  induction r generalizing e with
  | zero =>
    have : e = 0 := by simpa using he
    simp [this, wt, Nat.digits_zero]
  | succ r ih =>
    rw [pow_succ] at he ⊢
    have he' : e / 2 < 2 ^ r := by omega
    have hcomp : 2 ^ r * 2 - 1 - e = 2 * (2 ^ r - 1 - e / 2) + (1 - e % 2) := by omega
    have hmod : (2 ^ r * 2 - 1 - e) % 2 = 1 - e % 2 := by omega
    have hdiv : (2 ^ r * 2 - 1 - e) / 2 = 2 ^ r - 1 - e / 2 := by omega
    calc
      wt (2 ^ r * 2 - 1 - e) + wt e =
          ((2 ^ r * 2 - 1 - e) % 2 + wt ((2 ^ r * 2 - 1 - e) / 2)) +
            (e % 2 + wt (e / 2)) := by rw [← wt_div, ← wt_div]
      _ = r + 1 := by
        rw [hmod, hdiv]
        have h := ih (e / 2) he'
        omega

theorem pow_eq_prod_pow_bits {R : Type} [CommMonoid R] (x : R) (n : ℕ) :
    x ^ n = ∏ j ∈ n.bitIndices.toFinset, x ^ (2 ^ j) := by
  rw [Finset.prod_pow_eq_pow_sum, Finset.sum_toFinset_bitIndices_two_pow]

end DesignPIR.Lib.Lowering
