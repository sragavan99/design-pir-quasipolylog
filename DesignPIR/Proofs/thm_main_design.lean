import DesignPIR.Proofs.prop_general_schedule
import DesignPIR.Proofs.thm_row_poly

/-! Proof of `thm:main-design` (paper, “A schedule for any slope”). -/

namespace DesignPIR

theorem thm_main_design : Statements.thm_main_design := by
  refine prop_general_schedule 24 0 (by norm_num) le_rfl ?_
  intro h D hh hD
  obtain ⟨P, hrow, hdeg, hentry⟩ := thm_row_poly h D hh hD
  refine ⟨P, hrow, ?_, hentry⟩
  have hbase : (1 : ℝ) < 2 := by norm_num
  have hD_real : (1 : ℝ) ≤ D := by exact_mod_cast hD
  by_cases hzero : P.totalDegree = 0
  · simp only [hzero, Nat.cast_zero, Real.logb_zero, add_zero]
    have hlogD : 0 ≤ Real.logb 2 D := Real.logb_nonneg hbase hD_real
    positivity
  · have hdeg_pos : (0 : ℝ) < P.totalDegree := by
      exact_mod_cast Nat.pos_of_ne_zero hzero
    have hdeg_real : (P.totalDegree : ℝ) ≤ (2 : ℝ) ^ (24 * h) * (D : ℝ) ^ 3 := by
      exact_mod_cast hdeg
    have hD_pos : (0 : ℝ) < D := zero_lt_one.trans_le hD_real
    calc
      Real.logb 2 P.totalDegree ≤ Real.logb 2 ((2 : ℝ) ^ (24 * h) * (D : ℝ) ^ 3) :=
        Real.logb_le_logb_of_le hbase hdeg_pos hdeg_real
      _ = 24 * h + 3 * Real.logb 2 D + 0 := by
        rw [Real.logb_mul (by positivity) (pow_ne_zero _ hD_pos.ne')]
        simp only [Real.logb_pow, Real.logb_self_eq_one hbase, mul_one, Nat.cast_mul,
          Nat.cast_ofNat, add_zero]

end DesignPIR
