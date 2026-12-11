import DesignPIR.Defs.DesignsMore

/-! Bounding communication by dictionary cardinalities and caps. -/

namespace DesignPIR.Lib.LiftedSqrt

open Finset

private theorem cost_le_card_mul_pow {X : Type} {U : Finset (Finset X)} {k : ℕ}
    (hU : ∀ u ∈ U, u.card ≤ k) :
    cost 2 U ≤ U.card * 2 ^ k := by
  unfold cost
  calc
    _ ≤ ∑ _u ∈ U, 2 ^ k := sum_le_sum fun u hu => Nat.pow_le_pow_right (by decide) (hU u hu)
    _ = _ := by simp

/-- The communication bound from the lifted-seed cardinalities, before choosing
the seed width and the lift count. -/
theorem comm_le_of_dictionary_bounds {n w k ℓ : ℕ} {G : MLPoly (Fin w)} (P : PIRScheme n 2)
    (hq : G.HasQueryCap k) (ha : G.HasAnswerCap (2 ^ ℓ - 1))
    (hqcard : G.querySets.card ≤ (2 ^ ℓ * (k + 1)) ^ ℓ)
    (hacard : G.answerSets.card ≤ 4 ^ (2 ^ ℓ) * (k + 1) ^ (2 ^ ℓ - 1))
    (hlen : ∀ b, P.qlen b = cost 2 G.querySets ∧ P.alen b = cost 2 G.answerSets) :
    P.comm ≤ 2 * (2 ^ ℓ * (k + 1)) ^ ℓ * 2 ^ k + (8 * (k + 1)) ^ (2 ^ ℓ) := by
  let d : ℕ := 2 ^ ℓ
  have hd : 0 < d := by dsimp [d]; positivity
  have hqcost : cost 2 G.querySets ≤ (d * (k + 1)) ^ ℓ * 2 ^ k :=
    (cost_le_card_mul_pow hq).trans (Nat.mul_le_mul_right _ hqcard)
  have hacost : cost 2 G.answerSets ≤ 4 ^ d * (k + 1) ^ (d - 1) * 2 ^ (d - 1) :=
    (cost_le_card_mul_pow ha).trans (Nat.mul_le_mul_right _ hacard)
  have hcomm : P.comm = 2 * cost 2 G.querySets + 2 * cost 2 G.answerSets := by
    unfold Scheme.comm
    simp only [(hlen _).1, (hlen _).2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.mul_add, Nat.cast_ofNat]
  rw [hcomm]
  apply Nat.add_le_add (by simpa only [mul_assoc] using Nat.mul_le_mul_left 2 hqcost)
  calc
    _ ≤ 2 * (4 ^ d * (k + 1) ^ (d - 1) * 2 ^ (d - 1)) := Nat.mul_le_mul_left 2 hacost
    _ = 8 ^ d * (k + 1) ^ (d - 1) := by
      have he : 2 * 2 ^ (d - 1) = (2 : ℕ) ^ d := by
        conv_rhs => rw [show d = d - 1 + 1 by omega, pow_succ']
      rw [show (8 : ℕ) ^ d = 4 ^ d * 2 ^ d by rw [← mul_pow]; rfl, ← he]
      ring
    _ ≤ 8 ^ d * (k + 1) ^ d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))
    _ = _ := (mul_pow _ _ _).symm

end DesignPIR.Lib.LiftedSqrt
