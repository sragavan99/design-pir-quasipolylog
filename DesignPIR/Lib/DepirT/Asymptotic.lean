import DesignPIR.Defs.RowPoly

/-! Exponential domination of the logarithmic polynomials in the probe bounds. -/

namespace DesignPIR.Lib.DepirT

open Filter Asymptotics

/-- A fixed polynomial power is eventually bounded by any positive multiple of (2^x). -/
theorem eventually_pow_le_mul_two_rpow (m : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, x ^ m ≤ c * (2 : ℝ) ^ x := by
  have h := (isLittleO_pow_exp_pos_mul_atTop m (Real.log_pos one_lt_two)).bound hc
  filter_upwards [h, eventually_ge_atTop (0 : ℝ)] with x hx hx0
  simpa only [Real.norm_of_nonneg (pow_nonneg hx0 m), Real.norm_of_nonneg (Real.exp_nonneg _),
    Real.rpow_def_of_pos (zero_lt_two : (0 : ℝ) < 2)] using hx

/-- The communication bound is eventually below any positive power of the database size. -/
theorem eventually_two_rpow_loglog_pow_le (m : ℕ) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (C * loglog n ^ m) ≤ (n : ℝ) ^ ε := by
  have hC : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hbase : (1 : ℝ) < 2 := one_lt_two
  have hL : Tendsto loglog atTop atTop :=
    (Real.tendsto_logb_atTop hbase).comp
      ((Real.tendsto_logb_atTop hbase).comp tendsto_natCast_atTop_atTop)
  filter_upwards [(hL.eventually (eventually_pow_le_mul_two_rpow m (div_pos hε hC))),
      eventually_ge_atTop (2 : ℕ), hL.eventually (eventually_ge_atTop (0 : ℝ))] with n hn h2 hn0
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos hbase (by exact_mod_cast (show 1 < n by omega))
  change loglog n ^ m ≤ ε / max C 1 * (2 : ℝ) ^ loglog n at hn
  have hexp : (2 : ℝ) ^ loglog n = Real.logb 2 (n : ℝ) :=
    Real.rpow_logb zero_lt_two (by norm_num) hlog
  have hpow : (2 : ℝ) ^ (ε * Real.logb 2 (n : ℝ)) = (n : ℝ) ^ ε := by
    rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb zero_lt_two (by norm_num) hn_pos]
  rw [← hpow]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  calc
    C * loglog n ^ m ≤ max C 1 * loglog n ^ m :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hn0 _)
    _ ≤ ε * Real.logb 2 (n : ℝ) := by
      rw [hexp, div_mul_eq_mul_div] at hn
      simpa only [mul_comm (max C 1)] using (le_div_iff₀ hC).mp hn

end DesignPIR.Lib.DepirT
