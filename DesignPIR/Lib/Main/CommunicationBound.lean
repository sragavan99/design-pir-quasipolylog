import DesignPIR.Defs.RowPoly

/-! Analytic bounds for the communication guarantee in the main theorem. -/

namespace DesignPIR.Lib.Main

open Filter Asymptotics

/-- Rational logarithm bounds certify the communication coefficient for slope 24. -/
theorem gamma24_div_two_lt : gamma 24 / 2 < 8.144 := by
  have hpartial := Real.sum_range_le_log_div (x := (1 : ℝ) / 47)
    (by norm_num) (by norm_num) 2
  rw [show (1 + (1 : ℝ) / 47) / (1 - 1 / 47) = 24 / 23 by norm_num] at hpartial
  have hlower : (13256 : ℝ) / 311469 ≤ Real.log (24 / 23) := by
    norm_num [Finset.sum_range_succ] at hpartial
    linarith only [hpartial]
  have hupper : Real.log 2 < (1910051 : ℝ) / 2755620 :=
    Real.log_two_lt_d9.trans (by norm_num)
  have hcertificate : (125 : ℝ) * (1910051 / 2755620) < 2036 * (13256 / 311469) := by
    norm_num
  have hlog_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb : (125 : ℝ) / 2036 < Real.logb 2 (24 / 23) := by
    rw [Real.logb, lt_div_iff₀ hlog_two_pos]
    linarith only [hlower, hupper, hcertificate]
  have hpos : 0 < Real.logb 2 (24 / 23) := (by norm_num : (0 : ℝ) < 125 / 2036).trans hlogb
  unfold gamma
  rw [show (24 : ℝ) - 1 = 23 by norm_num,
    div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), div_lt_iff₀ hpos]
  linarith only [hlogb]

/-- The extra bit and the design's logarithmic error are both little-o of the leading scale. -/
theorem add_one_isLittleO_of_isBigO {f : ℕ → ℝ}
    (hf : f =O[atTop] (fun n => loglog n * Real.logb 2 (loglog n))) :
    (fun n => f n + 1) =o[atTop] (fun n => loglog n ^ 2) := by
  have hbase : (1 : ℝ) < 2 := by norm_num
  have hL : Tendsto loglog atTop atTop :=
    (Real.tendsto_logb_atTop hbase).comp
      ((Real.tendsto_logb_atTop hbase).comp tendsto_natCast_atTop_atTop)
  have hlog : (fun n : ℕ => Real.logb 2 (loglog n)) =o[atTop] loglog :=
    (Real.isLittleO_logb_id_atTop (b := 2)).comp_tendsto hL
  have hterm : (fun n => loglog n * Real.logb 2 (loglog n)) =o[atTop]
      (fun n => loglog n ^ 2) := by
    simpa only [pow_two] using (isBigO_refl loglog atTop).mul_isLittleO hlog
  have hpow : Tendsto (fun n : ℕ => loglog n ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hL
  have hconst : (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun n => loglog n ^ 2) :=
    (isLittleO_const_id_atTop (1 : ℝ)).comp_tendsto hpow
  exact (hf.trans_isLittleO hterm).add hconst

/-- Doubling communication contributes at most one to its base-two logarithm. -/
theorem logb_two_mul_le_add_one (x : ℝ) :
    Real.logb 2 (2 * x) ≤ Real.logb 2 x + 1 := by
  by_cases hx : x = 0
  · simp only [hx, mul_zero, Real.logb_zero, zero_add, zero_le_one]
  rw [Real.logb_mul two_ne_zero hx, Real.logb_self_eq_one (by norm_num), add_comm]

end DesignPIR.Lib.Main
