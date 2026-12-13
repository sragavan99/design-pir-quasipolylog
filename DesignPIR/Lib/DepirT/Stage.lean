import DesignPIR.Lib.DepirT.Asymptotic
import DesignPIR.Lib.CodeCors.Bounds
import DesignPIR.Lib.Lagrange.Communication
import DesignPIR.Defs.DepirTree

/-! Truncation stages for the masked tree and the initial stage for a database. -/

namespace DesignPIR.Lib.DepirT

open Filter

/-- The starting stage is small enough that its base-two exponential is at most
one plus the base-two logarithm of the database size. -/
theorem two_pow_firstTreeStage_le {n : ℕ} (hn : 2 ≤ n) :
    (2 : ℝ) ^ firstTreeStage n ≤ 1 + Real.logb 2 (n : ℝ) :=
  (Lib.Lagrange.first_tree_stage_bounds hn).2.1.le

/-- The initial stage is at most twice the iterated logarithm for `n ≥ 4`. -/
theorem firstTreeStage_le_two_loglog {n : ℕ} (hn : 4 ≤ n) :
    (firstTreeStage n : ℝ) ≤ 2 * loglog n := by
  have hJ := (Lib.Lagrange.first_tree_stage_bounds (show 2 ≤ n by omega)).2.2
  linarith only [hJ, Lib.CodeCors.one_le_loglog hn]

private theorem loglog_le_firstTreeStage_succ {n : ℕ} (hn : 2 ≤ n) :
    loglog n ≤ (firstTreeStage n : ℝ) + 1 := by
  have hwidth := (Lib.Lagrange.first_tree_stage_bounds hn).1
  have hpow : (lagrangeWidth (firstTreeStage n) : ℝ) ≤ (2 : ℝ) ^ (firstTreeStage n + 1) := by
    unfold lagrangeWidth
    exact_mod_cast Nat.sub_le (2 ^ (firstTreeStage n + 1)) 1
  have hnlog := Lib.CodeCors.one_le_log_two hn
  unfold loglog
  rw [← Nat.cast_one, ← Nat.cast_add, Real.logb_le_iff_le_rpow one_lt_two (by linarith only [hnlog]),
    Real.rpow_natCast]
  exact hwidth.trans hpow

/-- The initial stage tends to infinity with the database size. -/
theorem tendsto_firstTreeStage : Tendsto firstTreeStage atTop atTop := by
  apply tendsto_atTop.2
  intro k
  have hbase : (1 : ℝ) < 2 := one_lt_two
  have hL : Tendsto loglog atTop atTop :=
    (Real.tendsto_logb_atTop hbase).comp
      ((Real.tendsto_logb_atTop hbase).comp tendsto_natCast_atTop_atTop)
  filter_upwards [hL.eventually (eventually_ge_atTop ((k : ℝ) + 1)),
    eventually_ge_atTop (2 : ℕ)] with n hlarge hn
  have := hlarge.trans (loglog_le_firstTreeStage_succ hn)
  exact_mod_cast (add_le_add_iff_right (1 : ℝ)).mp this

/-- A terminal stage can make the logarithm of the component count as small as
any positive multiple of `2 ^ J`. -/
theorem exists_truncation_stage (r : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ jStar : ℕ, 1 ≤ jStar ∧
      (r : ℝ) * ((truncationConstant jStar : ℝ) + (2 : ℝ) ^ r * (2 * (jStar : ℝ) + 3))
        ≤ η * (2 : ℝ) ^ jStar := by
  let B : ℝ := (r : ℝ) * (440 + 5 * (2 : ℝ) ^ r) + 1
  have hB : 0 < B := by unfold B; positivity
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_pow_le_mul_two_rpow 2 (div_pos hη hB))
  obtain ⟨j, hpoly, hj⟩ := (h.and (eventually_ge_atTop (1 : ℕ))).exists
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  refine ⟨j, hj, ?_⟩
  have hP : (truncationConstant j : ℝ) ≤ 440 * (j : ℝ) ^ 2 := by
    unfold truncationConstant
    push_cast
    have h1 : (j : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith only [hjR, sq_nonneg ((j : ℝ) - 1)]
    have h2 : (1 : ℝ) ≤ (j : ℝ) ^ 2 := hjR.trans h1
    linarith only [h1, h2]
  have hQ : 2 * (j : ℝ) + 3 ≤ 5 * (j : ℝ) ^ 2 := by
    nlinarith only [hjR, sq_nonneg ((j : ℝ) - 1)]
  calc
    _ ≤ (r : ℝ) * (440 * (j : ℝ) ^ 2 + (2 : ℝ) ^ r * (5 * (j : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add hP (mul_le_mul_of_nonneg_left hQ (by positivity)))
        (by positivity)
    _ ≤ B * (j : ℝ) ^ 2 := by
      unfold B
      rw [add_mul]
      calc
        _ = (r : ℝ) * (440 + 5 * (2 : ℝ) ^ r) * (j : ℝ) ^ 2 := by ring
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    _ ≤ _ := by
      change (j : ℝ) ^ 2 ≤ η / B * (2 : ℝ) ^ (j : ℝ) at hpoly
      rw [Real.rpow_natCast, div_mul_eq_mul_div] at hpoly
      simpa only [mul_comm B] using (le_div_iff₀ hB).mp hpoly

end DesignPIR.Lib.DepirT
