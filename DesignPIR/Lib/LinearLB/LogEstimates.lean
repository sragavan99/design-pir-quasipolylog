import DesignPIR.Statements.LowerBound

/-!
# Choosing the order in the logarithmic lower bound
-/

namespace DesignPIR.Lib.LinearLB

lemma exists_logb_add_one_le_mul (a : ℝ) (ha : 0 < a) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ L ≥ R, Real.logb 2 (L + 1) ≤ a * L := by
  have h := (Real.isLittleO_logb_id_atTop (b := 2)).bound (show 0 < a / 2 by positivity)
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp h
  refine ⟨max T 1, le_max_right _ _, fun L hL => ?_⟩
  have hLT := (le_max_left T 1).trans hL
  have hL1 := (le_max_right T 1).trans hL
  have hnorm := hT (L + 1) (by linarith)
  rw [Real.norm_eq_abs, id, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ L + 1)] at hnorm
  calc
    Real.logb 2 (L + 1) ≤ |Real.logb 2 (L + 1)| := le_abs_self _
    _ ≤ a / 2 * (L + 1) := hnorm
    _ ≤ a * L := by nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr hL1)]

lemma exists_nat_logb_ge (T : ℝ) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n ≥ n₀, T ≤ Real.logb 2 n := by
  refine ⟨max 2 ⌈(2 : ℝ) ^ T⌉₊, le_max_left _ _, fun n hn => ?_⟩
  have hn' : (0 : ℝ) < n := by
    exact_mod_cast (show 0 < n by exact (by decide : 0 < 2).trans_le ((le_max_left _ _).trans hn))
  apply (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hn').mpr
  exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 ⌈(2 : ℝ) ^ T⌉₊).trans hn)

lemma logb_le_two_mul {t : ℝ} (ht : 2 ≤ t) : Real.logb 2 t ≤ 2 * t := by
  rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < t)
  have hc : 0 ≤ 2 * Real.log 2 - 1 := by linarith only [Real.log_two_gt_d9]
  nlinarith only [hlog, mul_nonneg (show 0 ≤ t by positivity) hc]

lemma choose_logb_le (ℓ k : ℕ) (hk : 0 < k) :
    Real.logb 2 ((ℓ + k).choose k) ≤ (k : ℝ) * Real.logb 2 (4 * (1 + (ℓ : ℝ) / k)) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hB : (0 : ℝ) < (ℓ + k).choose k := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left k ℓ)
  have hterm : (0 : ℝ) ≤ 1 + (ℓ : ℝ) / k := by positivity
  have hbase : Real.exp 1 / k * (↑(ℓ + k) : ℝ) ≤ 4 * (1 + (ℓ : ℝ) / k) := by
    calc
      _ = Real.exp 1 * (1 + (ℓ : ℝ) / k) := by push_cast; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_one_lt_three.le.trans (by norm_num)) hterm
  have hBpow : ((ℓ + k).choose k : ℝ) ≤ (4 * (1 + (ℓ : ℝ) / k)) ^ k := by
    calc
      _ ≤ ∑ i ∈ Finset.range (k + 1), ((ℓ + k).choose i : ℝ) :=
        Finset.single_le_sum (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr (by omega))
      _ ≤ (Real.exp 1 / k * (↑(ℓ + k) : ℝ)) ^ k :=
        Real.sum_choose_le_exp_pow (Nat.le_add_left k ℓ)
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hbase k
  simpa only [Real.logb_pow] using
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hB hBpow

end DesignPIR.Lib.LinearLB
