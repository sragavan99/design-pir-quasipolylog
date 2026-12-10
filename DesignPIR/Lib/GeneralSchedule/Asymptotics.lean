import DesignPIR.Defs.RowPoly

/-! The uniform asymptotic error in the schedule estimate of “A schedule for any slope”. -/

namespace DesignPIR.Lib.GeneralSchedule

open Filter Asymptotics

theorem one_le_logb_of_two_le {n : ℕ} (hn : 2 ≤ n) : 1 ≤ Real.logb 2 n := by
  rw [← Real.logb_self_eq_one one_lt_two]
  exact Real.logb_le_logb_of_le one_lt_two (by norm_num) (by exact_mod_cast hn)

theorem loglog_nonneg_of_two_le {n : ℕ} (hn : 2 ≤ n) : 0 ≤ loglog n :=
  Real.logb_nonneg one_lt_two (one_le_logb_of_two_le hn)

private theorem tendsto_loglog_atTop : Tendsto loglog atTop atTop :=
  (Real.tendsto_logb_atTop one_lt_two).comp
    ((Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop)

/-- The error from replacing the stage by `loglog n + d`, including the change in the square. -/
noncomputable def scheduleError (g C D d : ℝ) (n : ℕ) : ℝ :=
  let L := loglog n
  let x := L + d
  g * d * L + g / 2 * d ^ 2 + C * x * Real.logb 2 x + D * (x + 2) + 1

theorem schedule_error_isBigO {g C D d : ℝ} (hg : 0 ≤ g) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hd : 1 ≤ d) :
    scheduleError g C D d =O[atTop] (fun n => loglog n * Real.logb 2 (loglog n)) := by
  let c := Real.logb 2 (d + 1)
  refine IsBigO.of_bound (g * d + g / 2 * d ^ 2 + C * (d + 1) * (c + 1) + D * (d + 3) + 1) ?_
  have he : ∀ᶠ n : ℕ in atTop, 2 ≤ loglog n := tendsto_atTop.mp tendsto_loglog_atTop 2
  filter_upwards [he] with n hL
  let L := loglog n
  let x := L + d
  change 2 ≤ L at hL
  have hL₀ : 0 ≤ L := by linarith
  have hL₁ : 1 ≤ L := by linarith
  have hd₀ : 0 ≤ d := by linarith
  have hx₁ : 1 ≤ x := by dsimp only [x]; linarith
  have hx₀ : 0 ≤ x := hx₁.trans' zero_le_one
  have hxlog := Real.logb_nonneg one_lt_two hx₁
  have hc : 0 ≤ c := Real.logb_nonneg one_lt_two (by linarith)
  have hlogL : 1 ≤ Real.logb 2 L := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two (by norm_num) hL
  have hlogL₀ : 0 ≤ Real.logb 2 L := by linarith
  have hLL : L ≤ L * Real.logb 2 L := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hlogL hL₀
  have hOne : 1 ≤ L * Real.logb 2 L := hL₁.trans hLL
  have hxle : x ≤ (d + 1) * L := by
    dsimp only [x]
    nlinarith only [mul_nonneg hd₀ (sub_nonneg.mpr hL₁)]
  have hlogxle : Real.logb 2 x ≤ (c + 1) * Real.logb 2 L := by
    have hlog := Real.logb_le_logb_of_le one_lt_two (show 0 < x by linarith) hxle
    rw [Real.logb_mul (show d + 1 ≠ 0 by linarith) (show L ≠ 0 by linarith)] at hlog
    change Real.logb 2 x ≤ c + Real.logb 2 L at hlog
    have hcL := mul_le_mul_of_nonneg_left hlogL hc
    linarith only [hlog, hcL]
  have hlinear := mul_le_mul_of_nonneg_left hLL (show 0 ≤ g * d by positivity)
  have hconstant := mul_le_mul_of_nonneg_left hOne (show 0 ≤ g / 2 * d ^ 2 by positivity)
  have hlogTerm : C * x * Real.logb 2 x ≤
      C * ((d + 1) * L) * ((c + 1) * Real.logb 2 L) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hxle hC) hlogxle hxlog (by positivity)
  have hxadd : x + 2 ≤ (d + 3) * L := by linarith only [hxle, hL]
  have hlast := mul_le_mul_of_nonneg_left
    (hxadd.trans (mul_le_mul_of_nonneg_left hLL (show 0 ≤ d + 3 by positivity))) hD
  have hf : 0 ≤ scheduleError g C D d n := by
    change 0 ≤ g * d * L + g / 2 * d ^ 2 + C * x * Real.logb 2 x + D * (x + 2) + 1
    positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hf, abs_of_nonneg (mul_nonneg hL₀ hlogL₀)]
  change g * d * L + g / 2 * d ^ 2 + C * x * Real.logb 2 x + D * (x + 2) + 1 ≤ _
  linarith only [hlinear, hconstant, hlogTerm, hlast, hOne]

end DesignPIR.Lib.GeneralSchedule
