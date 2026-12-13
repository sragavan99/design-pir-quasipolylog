import DesignPIR.Defs.Tower
import DesignPIR.Lib.TPrivate.Communication

/-! Dictionary counts, starting-stage bounds, and communication estimates for the tower. -/

namespace DesignPIR.Lib.Lagrange

open Finset

/-- Enumerating the elements of a capped set and padding with a separate symbol encodes it
injectively as a word of length equal to the cap. -/
theorem card_capped_dictionary_le (w k : ℕ) :
    (cappedDictionary (X := Fin w) k).card ≤ (w + 1) ^ k := by
  let D := cappedDictionary (X := Fin w) k
  let code (s : D) (i : Fin k) : Option (Fin w) :=
    if hi : i.val < s.val.card then some (s.val.equivFin.symm ⟨i.val, hi⟩).val else none
  have hrecover (s : D) (x : Fin w) : x ∈ s.val ↔ ∃ i, code s i = some x := by
    constructor
    · intro hx
      let i := s.val.equivFin ⟨x, hx⟩
      have hc : s.val.card ≤ k := (mem_filter.mp s.property).2
      refine ⟨⟨i.val, i.isLt.trans_le hc⟩, ?_⟩
      change (if hi : i.val < s.val.card then some (s.val.equivFin.symm ⟨i.val, hi⟩).val
        else none) = some x
      rw [dite_eq_left i.isLt]
      exact congrArg (fun y : s.val => some y.val) (s.val.equivFin.symm_apply_apply ⟨x, hx⟩)
    · rintro ⟨i, hi⟩
      unfold code at hi
      split at hi
      · next h =>
        rw [← Option.some.inj hi]
        exact (s.val.equivFin.symm ⟨i.val, h⟩).property
      · contradiction
  have hinj : Function.Injective code := by
    intro s t h
    apply Subtype.ext
    ext x
    rw [hrecover s x, hrecover t x, h]
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
    using Fintype.card_le_of_injective code hinj

private theorem cost_capped_dictionary_le (w k : ℕ) :
    cost 2 (cappedDictionary (X := Fin w) k) ≤ (w + 1) ^ k * 2 ^ k := by
  calc
    cost 2 (cappedDictionary (X := Fin w) k) ≤
        (cappedDictionary (X := Fin w) k).card * 2 ^ k := by
      unfold cost
      rw [← Nat.nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun s hs =>
        Nat.pow_le_pow_right (by decide) (mem_filter.mp hs).2
    _ ≤ _ := Nat.mul_le_mul_right _ (card_capped_dictionary_le w k)

/-- The cube at the first tower stage has room for all the database records. -/
theorem records_le_width {n : ℕ} (hn : 2 ≤ n) :
    n ≤ 2 ^ lagrangeWidth (firstTreeStage n) :=
  (Nat.le_pow_clog (by decide) n).trans
    (Nat.pow_le_pow_right (by decide) (TPrivate.clog_le_first_stage_width hn))

/-- The ceiling-logarithm definition of the first stage gives the minimal-width inequalities. -/
theorem first_tree_stage_bounds {n : ℕ} (hn : 2 ≤ n) :
    let J := firstTreeStage n
    Real.logb 2 (n : ℝ) ≤ lagrangeWidth J ∧
      (2 : ℝ) ^ J < 1 + Real.logb 2 (n : ℝ) ∧ (J : ℝ) < 1 + loglog n := by
  intro J
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hwidth : Real.logb 2 (n : ℝ) ≤ lagrangeWidth J := by
    apply (Real.logb_le_iff_le_rpow one_lt_two hnR).2
    rw [Real.rpow_natCast]
    exact_mod_cast records_le_width hn
  let k := Nat.clog 2 n
  have hk : 0 < k := Nat.clog_pos (by decide) (by omega)
  have hstage : 0 < Nat.clog 2 (k + 1) := Nat.clog_pos (by decide) (by omega)
  have hJ : J < Nat.clog 2 (k + 1) := by
    change Nat.clog 2 (k + 1) - 1 < _
    omega
  have hpow : 2 ^ J ≤ k := Nat.le_of_lt_succ (Nat.pow_lt_of_lt_clog hJ)
  have hk_pow : 2 ^ (k - 1) < n := Nat.pow_lt_of_lt_clog (show k - 1 < k by omega)
  have hk_log : ((k - 1 : ℕ) : ℝ) < Real.logb 2 (n : ℝ) := by
    apply (Real.lt_logb_iff_rpow_lt one_lt_two hnR).2
    rw [Real.rpow_natCast]
    exact_mod_cast hk_pow
  rw [Nat.cast_sub hk, Nat.cast_one] at hk_log
  have hpowR : (2 : ℝ) ^ J ≤ (k : ℝ) := by exact_mod_cast hpow
  have hlt : (2 : ℝ) ^ J < 1 + Real.logb 2 (n : ℝ) := by linarith only [hpowR, hk_log]
  have hL : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    apply (Real.le_logb_iff_rpow_le one_lt_two hnR).2
    rw [Real.rpow_one]
    exact_mod_cast hn
  have hprod : (0 : ℝ) < 2 * Real.logb 2 (n : ℝ) := by linarith only [hL]
  refine ⟨hwidth, hlt, ?_⟩
  have hlogr := (Real.lt_logb_iff_rpow_lt one_lt_two hprod).2
    (show (2 : ℝ) ^ (J : ℝ) < 2 * Real.logb 2 (n : ℝ) by
      rw [Real.rpow_natCast]
      linarith only [hlt, hL])
  rwa [Real.logb_mul two_ne_zero (by linarith only [hL]),
    Real.logb_self_eq_one one_lt_two] at hlogr

private theorem stage_le_query_cap (j : ℕ) : j ≤ lagrangeQueryCap j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    cases j with
    | zero => decide
    | succ j =>
      unfold lagrangeQueryCap at ih ⊢
      rw [Nat.choose_succ_succ (j + 1) 1, Nat.choose_one_right]
      change j + 1 + 1 ≤ 1 + (j + 1 + (j + 1).choose 2)
      omega

private theorem twice_choose_two_add (j : ℕ) : 2 * j.choose 2 + j = j ^ 2 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.choose_succ_succ j 1, Nat.choose_one_right]
    change 2 * (j + j.choose 2) + (j + 1) = (j + 1) ^ 2
    nlinarith only [ih]

private theorem communication_exponent (j : ℕ) :
    (j + 2) * lagrangeQueryCap j + 1 = (j ^ 3 + j ^ 2) / 2 + 3 := by
  have h := congrArg (fun t : ℕ => (j + 2) * t) (twice_choose_two_add j)
  have htwice : 2 * ((j + 2) * lagrangeQueryCap j + 1) = j ^ 3 + j ^ 2 + 6 := by
    unfold lagrangeQueryCap
    nlinarith only [h]
  omega

/-- With the two full dictionaries the number of query and answer bits at one server is
bounded by the cubic exponent from the paper. -/
theorem communication_le (j : ℕ) :
    cost 2 (lagrangeQueryDictionary j) + cost 2 (lagrangeAnswerDictionary j) ≤
      2 ^ ((j ^ 3 + j ^ 2) / 2 + 3) := by
  have hw : lagrangeWidth j + 1 = 2 ^ (j + 1) :=
    Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
  have hcount (k : ℕ) : cost 2 (cappedDictionary (X := Fin (lagrangeWidth j)) k) ≤
      2 ^ ((j + 2) * k) := by
    have h := cost_capped_dictionary_le (lagrangeWidth j) k
    rw [hw, ← mul_pow, ← pow_succ, ← pow_mul] at h
    exact h
  have ha : cost 2 (lagrangeAnswerDictionary j) ≤ 2 ^ ((j + 2) * lagrangeQueryCap j) :=
    (hcount j).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (stage_le_query_cap j)))
  calc
    _ ≤ 2 ^ ((j + 2) * lagrangeQueryCap j) + 2 ^ ((j + 2) * lagrangeQueryCap j) :=
      Nat.add_le_add (hcount _) ha
    _ = 2 ^ ((j + 2) * lagrangeQueryCap j + 1) := by rw [pow_succ, mul_two]
    _ = _ := by rw [communication_exponent]

/-- The cubic communication estimate implies the claimed eventual real-power bound with
constant 15 and threshold 4. -/
theorem communication_eventually_le {n : ℕ} (hn : 4 ≤ n) :
    let J := firstTreeStage n
    ((cost 2 (lagrangeQueryDictionary J) + cost 2 (lagrangeAnswerDictionary J) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (15 * loglog n ^ 3) := by
  intro J
  let z := loglog n
  have hlog : (2 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    apply (Real.le_logb_iff_rpow_le one_lt_two (by positivity : 0 < (n : ℝ))).2
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact_mod_cast hn
  have hz : 1 ≤ z := by
    change (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 (n : ℝ))
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two (by norm_num) hlog
  have hJ : (J : ℝ) ≤ 2 * z := by
    have h := (first_tree_stage_bounds (show 2 ≤ n by omega)).2.2
    change (J : ℝ) < 1 + z at h
    linarith only [h, hz]
  have hsquare := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) J) hJ 2
  have hcube := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) J) hJ 3
  rw [mul_pow] at hsquare hcube
  norm_num at hsquare hcube
  have hsq : z ^ 2 ≤ z ^ 3 := by
    rw [pow_succ]
    exact le_mul_of_one_le_right (by positivity) hz
  have hone : 1 ≤ z ^ 3 := one_le_pow₀ hz
  calc
    _ ≤ (2 : ℝ) ^ ((J ^ 3 + J ^ 2) / 2 + 3 : ℕ) := by
      exact_mod_cast communication_le J
    _ = (2 : ℝ) ^ (((J ^ 3 + J ^ 2) / 2 + 3 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hdiv : (((J ^ 3 + J ^ 2) / 2 : ℕ) : ℝ) ≤ (J : ℝ) ^ 3 + (J : ℝ) ^ 2 := by
        exact_mod_cast Nat.div_le_self (J ^ 3 + J ^ 2) 2
      rw [Nat.cast_add, Nat.cast_ofNat]
      linarith only [hdiv, hsquare, hcube, hsq, hone]

end DesignPIR.Lib.Lagrange
