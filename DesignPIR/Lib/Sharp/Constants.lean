import DesignPIR.Lib.FinerRows.Lambda

/-! Numerical bounds for the leading coefficient of the sharp communication estimate. -/

namespace DesignPIR.Lib.Sharp

open Finset
open DesignPIR.Lib.FinerRows (finerLambda_bounds)

private theorem rational_log_bounds {q z lower upper : ℝ} (n : ℕ)
    (hz₀ : 0 ≤ z) (hz₁ : z < 1) (hq : (1 + z) / (1 - z) = q)
    (hlower : lower ≤ 2 * ∑ i ∈ range n, z ^ (2 * i + 1) / (2 * i + 1))
    (hupper : 2 * ((∑ i ∈ range n, z ^ (2 * i + 1) / (2 * i + 1)) +
      z ^ (2 * n + 1) / (1 - z ^ 2)) ≤ upper) :
    lower ≤ Real.log q ∧ Real.log q ≤ upper := by
  have hlo := Real.sum_range_le_log_div hz₀ hz₁ n
  have hhi := Real.log_div_le_sum_range_add hz₀ hz₁ n
  rw [hq] at hlo hhi
  exact ⟨by linarith, by linarith⟩

/-- The bounds on the communication coefficient `c*` from the proof of `thm:main-sharp`. -/
private theorem cStar_bounds : 3.776213 < cStar ∧ cStar < 3.776215 := by
  have hlo : (0.0917780546 : ℝ) ≤ Real.log (11.403498 / 10.403498) ∧
      Real.log (11.403498 / 10.403498) ≤ 0.0917780548 :=
    rational_log_bounds 4 (z := 250000 / 5451749) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sum_range_succ]) (by norm_num [sum_range_succ])
  have hhi : (0.0917780630 : ℝ) ≤ Real.log (11.403497 / 10.403497) ∧
      Real.log (11.403497 / 10.403497) ≤ 0.0917780633 :=
    rational_log_bounds 4 (z := 500000 / 10903497) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sum_range_succ]) (by norm_num [sum_range_succ])
  have hpos : 0 < 6 + finerLambda := by linarith [finerLambda_bounds.1]
  have hqlo : (11.403498 : ℝ) / 10.403498 ≤ (7 + finerLambda) / (6 + finerLambda) := by
    rw [div_le_div_iff₀ (by norm_num) hpos]
    linarith [finerLambda_bounds.2]
  have hqhi : (7 + finerLambda) / (6 + finerLambda) ≤ (11.403497 : ℝ) / 10.403497 := by
    rw [div_le_div_iff₀ hpos (by norm_num)]
    linarith [finerLambda_bounds.1]
  have hloglo := hlo.1.trans (Real.log_le_log (by norm_num) hqlo)
  have hloghi := (Real.log_le_log (lt_of_lt_of_le (by norm_num) hqlo) hqhi).trans hhi.2
  have hlogpos : 0 < Real.log ((7 + finerLambda) / (6 + finerLambda)) := by linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : cStar = Real.log 2 / (2 * Real.log ((7 + finerLambda) / (6 + finerLambda))) := by
    unfold cStar gamma Real.logb
    rw [show 7 + finerLambda - 1 = 6 + finerLambda by ring]
    field_simp
  rw [hc]
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    linarith only [hloghi, Real.log_two_gt_d9]
  · rw [div_lt_iff₀ (by positivity)]
    linarith only [hloglo, Real.log_two_lt_d9]

/-- The advertised upper bound from `thm:main-sharp`. -/
theorem cStar_lt : cStar < 3.777 := lt_trans cStar_bounds.2 (by norm_num)

end DesignPIR.Lib.Sharp
