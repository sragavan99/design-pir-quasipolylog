import DesignPIR.Defs.Finer

/-!
# The root constant for finer row polynomials
-/

namespace DesignPIR.Lib.FinerRows

open Finset

/-- The natural logarithm of the ratio in `eq:finer-c`. -/
private noncomputable def lambdaLog (x : ℝ) : ℝ :=
  (x - 1) * Real.log (2 * (x - 1)) - x * Real.log x

private theorem hasDerivAt_lambdaLog (x : ℝ) (hx : 2 < x) :
    HasDerivAt lambdaLog (Real.log (2 * (x - 1) / x)) x := by
  have hx₀ : 0 < x := by linarith
  have hx₁ : 0 < x - 1 := by linarith
  have hx₂ : 0 < 2 * (x - 1) := by positivity
  have hsub : HasDerivAt (fun t : ℝ => t - 1) 1 x := (hasDerivAt_id x).sub_const 1
  have hdouble : HasDerivAt (fun t : ℝ => 2 * (t - 1)) (2 * 1) x := hsub.const_mul 2
  have hlog := ((hsub.mul (hdouble.log hx₂.ne')).sub
    ((hasDerivAt_id x).mul ((hasDerivAt_id x).log hx₀.ne')))
  convert hlog using 1
  · rfl
  · rw [Real.log_div hx₂.ne' hx₀.ne']
    dsimp
    field_simp [hx₀.ne', hx₁.ne']
    ring

private theorem lambdaLog_strictMono : StrictMonoOn lambdaLog (Set.Ioi 2) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · intro x hx
    exact (hasDerivAt_lambdaLog x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    change 2 < x at hx
    rw [(hasDerivAt_lambdaLog x hx).deriv]
    apply Real.log_pos
    rw [lt_div_iff₀ (show 0 < x by linarith)]
    linarith

private theorem lambda_equation_iff (x : ℝ) (hx : 2 < x) :
    ((2 : ℝ) ^ (x - 1) * (x - 1) ^ (x - 1) = x ^ x) ↔ lambdaLog x = 0 := by
  have hx₀ : 0 < x := by linarith
  have hx₁ : 0 < x - 1 := by linarith
  have hleft := mul_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (x - 1))
    (Real.rpow_pos_of_pos hx₁ (x - 1))
  have hright := Real.rpow_pos_of_pos hx₀ x
  have hlog : Real.log ((2 : ℝ) ^ (x - 1) * (x - 1) ^ (x - 1)) - Real.log (x ^ x) =
      lambdaLog x := by
    rw [Real.log_mul (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne'
      (Real.rpow_pos_of_pos hx₁ _).ne', Real.log_rpow (by norm_num : (0 : ℝ) < 2),
      Real.log_rpow hx₁, Real.log_rpow hx₀, lambdaLog, Real.log_mul two_ne_zero hx₁.ne']
    ring
  rw [← hlog, sub_eq_zero]
  exact (Real.log_injOn_pos.eq_iff hleft hright).symm

private theorem lambdaLog_eq {x : ℝ} (hx : 2 < x) :
    lambdaLog x = (x - 1) * Real.log (2 * (x - 1) / x) -
      (2 * Real.log 2 + Real.log (x / 4)) := by
  have hx₀ : x ≠ 0 := by linarith
  have hx₁ : 2 * (x - 1) ≠ 0 := by linarith
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero]
    ring
  rw [lambdaLog, Real.log_div hx₁ hx₀, Real.log_div hx₀ (by norm_num), hlog4]
  ring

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

private theorem lambdaLog_lower_endpoint : lambdaLog 4.403497 < 0 := by
  rw [lambdaLog_eq (by norm_num)]
  have hr : (0.4355516150 : ℝ) ≤ Real.log (2 * (4.403497 - 1) / 4.403497) ∧
      Real.log (2 * (4.403497 - 1) / 4.403497) ≤ 0.4355516153 :=
    rational_log_bounds 7 (z := 2403497 / 11210491) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sum_range_succ]) (by norm_num [sum_range_succ])
  have hs : (0.0961046368 : ℝ) ≤ Real.log (4.403497 / 4) ∧
      Real.log (4.403497 / 4) ≤ 0.0961046370 :=
    rational_log_bounds 4 (z := 403497 / 8403497) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sum_range_succ]) (by norm_num [sum_range_succ])
  linarith only [hr.2, hs.1, Real.log_two_gt_d9]

private theorem lambdaLog_upper_endpoint : 0 < lambdaLog 4.403498 := by
  rw [lambdaLog_eq (by norm_num)]
  have hr : (0.4355516817 : ℝ) ≤ Real.log (2 * (4.403498 - 1) / 4.403498) ∧
      Real.log (2 * (4.403498 - 1) / 4.403498) ≤ 0.4355516820 :=
    rational_log_bounds 7 (z := 1201749 / 5605247) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sum_range_succ]) (by norm_num [sum_range_succ])
  have hs : (0.0961048639 : ℝ) ≤ Real.log (4.403498 / 4) ∧
      Real.log (4.403498 / 4) ≤ 0.0961048641 :=
    rational_log_bounds 4 (z := 201749 / 4201749) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sum_range_succ]) (by norm_num [sum_range_succ])
  linarith only [hr.1, hs.2, Real.log_two_lt_d9]

private theorem finerLambda_root_and_bounds :
    4.403497 < finerLambda ∧ finerLambda < 4.403498 ∧ lambdaLog finerLambda = 0 := by
  have hcontinuous : ContinuousOn lambdaLog (Set.Icc 4.403497 4.403498) := by
    intro x hx
    have hx₀ : 2 < x := lt_of_lt_of_le (by norm_num) hx.1
    exact (hasDerivAt_lambdaLog x hx₀).continuousAt.continuousWithinAt
  obtain ⟨x, hx, hroot⟩ := intermediate_value_Icc
    (by norm_num : (4.403497 : ℝ) ≤ 4.403498) hcontinuous
    (show (0 : ℝ) ∈ Set.Icc (lambdaLog 4.403497) (lambdaLog 4.403498) from
      ⟨lambdaLog_lower_endpoint.le, lambdaLog_upper_endpoint.le⟩)
  have hx₀ : 2 < x := lt_of_lt_of_le (by norm_num) hx.1
  have hset : {y : ℝ | 2 < y ∧ (2 : ℝ) ^ (y - 1) * (y - 1) ^ (y - 1) = y ^ y} = {x} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hy, heq⟩
      exact lambdaLog_strictMono.injOn hy hx₀ (((lambda_equation_iff y hy).mp heq).trans hroot.symm)
    · rintro rfl
      exact ⟨hx₀, (lambda_equation_iff y hx₀).mpr hroot⟩
  rw [finerLambda, hset, csInf_singleton]
  refine ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_, hroot⟩
  · rintro rfl
    exact lambdaLog_lower_endpoint.ne hroot
  · rintro rfl
    exact (ne_of_gt lambdaLog_upper_endpoint) hroot

/-- The interval for the root `Λ` in the proof of `thm:main-sharp`. -/
theorem finerLambda_bounds : 4.403497 < finerLambda ∧ finerLambda < 4.403498 :=
  ⟨finerLambda_root_and_bounds.1, finerLambda_root_and_bounds.2.1⟩

/-- The constant `Λ` from `eq:finer-c` satisfies its equation and is the unique root above `2`. -/
theorem finerLambda_spec :
    (2 < finerLambda ∧ (2 : ℝ) ^ (finerLambda - 1) * (finerLambda - 1) ^ (finerLambda - 1) =
      finerLambda ^ finerLambda) ∧
    ∀ x : ℝ, 2 < x → (2 : ℝ) ^ (x - 1) * (x - 1) ^ (x - 1) = x ^ x → x = finerLambda := by
  have hΛ : 2 < finerLambda := lt_trans (by norm_num) finerLambda_bounds.1
  have hroot := finerLambda_root_and_bounds.2.2
  refine ⟨⟨hΛ, (lambda_equation_iff finerLambda hΛ).mpr hroot⟩, ?_⟩
  intro x hx hpow
  exact lambdaLog_strictMono.injOn hx hΛ (((lambda_equation_iff x hx).mp hpow).trans hroot.symm)

end DesignPIR.Lib.FinerRows
