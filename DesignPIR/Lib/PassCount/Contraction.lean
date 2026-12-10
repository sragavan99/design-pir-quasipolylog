import DesignPIR.Lib.PassCount.Loops

/-! The contraction of excess over `M` during intermediate and final passes in “A schedule for any slope”. -/

namespace DesignPIR.Lib.PassCount

open Function

variable {S : SchedParams}

theorem gamma_eq_inv_neg_logb_rho (hS : SchedSetup S) :
    gamma S.A = (-Real.logb 2 S.ρ)⁻¹ := by
  have hA : S.A ≠ 0 := by linarith [hS.1]
  have hρ : S.ρ = (S.A - 1) / S.A := by
    unfold SchedParams.ρ
    field_simp
  have hratio : S.A / (S.A - 1) = S.ρ⁻¹ := by rw [hρ, inv_div]
  rw [gamma, hratio, Real.logb_inv, one_div]

theorem logb_rho_neg (hS : SchedSetup S) : Real.logb 2 S.ρ < 0 :=
  Real.logb_neg (by norm_num) (rho_pos hS) (rho_lt_one hS)

theorem gamma_pos (hS : SchedSetup S) : 0 < gamma S.A := by
  rw [gamma_eq_inv_neg_logb_rho hS]
  exact inv_pos.mpr (neg_pos.mpr (logb_rho_neg hS))

theorem count_lt_gamma_logb_of_one_lt (hS : SchedSetup S) {k : ℕ} {x : ℝ}
    (hx : 0 < x) (h : 1 < S.ρ ^ k * x) : (k : ℝ) < gamma S.A * Real.logb 2 x := by
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) zero_lt_one h
  rw [Real.logb_one, Real.logb_mul (pow_ne_zero _ (rho_pos hS).ne') hx.ne',
    Real.logb_pow] at hlog
  rw [gamma_eq_inv_neg_logb_rho hS, ← div_eq_inv_mul]
  apply (lt_div_iff₀ (neg_pos.mpr (logb_rho_neg hS))).2
  linarith only [hlog]

private theorem iterate_excess_le_pow_mul {f : ℕ → ℕ} {b k : ℕ} {m r : ℝ}
    (hr : 0 ≤ r)
    (h : ∀ i < k, (f^[i + 1] b : ℝ) - m ≤ r * ((f^[i] b : ℝ) - m)) :
    (f^[k] b : ℝ) - m ≤ r ^ k * ((b : ℝ) - m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ ≤ r * ((f^[k] b : ℝ) - m) := h k (Nat.lt_succ_self _)
      _ ≤ r * (r ^ k * ((b : ℝ) - m)) :=
        mul_le_mul_of_nonneg_left (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) hr
      _ = _ := by rw [pow_succ', mul_assoc]

theorem midCap_excess_le (hsteps : Statements.lem_cap_steps) (hS : SchedSetup S) {j : ℕ}
    (hj : 0 < j) :
    (S.midCap j : ℝ) - S.M ≤ S.ρ ^ S.ν j * ((S.liftCap j : ℝ) - S.M) := by
  rw [midCap_eq_iterate_liftCap hj]
  apply iterate_excess_le_pow_mul (rho_pos hS).le
  intro k hk
  let b := S.φ^[k] (S.liftCap j)
  have hb : S.B < b := lt_iterate_apply_of_lt_passCount hk
  have hMb : S.M < (b : ℝ) :=
    (threshold_lt_intermediate_cap hS).trans (by exact_mod_cast hb)
  simpa only [iterate_succ_apply'] using (hsteps S hS b hMb).2.2.1

private theorem final_excess_le (hsteps : Statements.lem_cap_steps) (hS : SchedSetup S)
    {i : ℕ} (hi : i < S.νStar) :
    (S.ψ^[i] (S.midCap S.J) : ℝ) - S.M ≤ S.ρ ^ i * ((S.midCap S.J : ℝ) - S.M) := by
  apply iterate_excess_le_pow_mul (rho_pos hS).le
  intro k hk
  let b := S.ψ^[k] (S.midCap S.J)
  have hb : S.T < b := lt_iterate_apply_of_lt_passCount (hk.trans hi)
  have hMb : S.M < (b : ℝ) :=
    (threshold_le_final_cap S).trans_lt (by exact_mod_cast hb)
  have hnext : S.T < S.ψ b := by
    rw [show S.ψ b = S.ψ^[k + 1] (S.midCap S.J) by rw [iterate_succ_apply']]
    exact lt_iterate_apply_of_lt_passCount ((Nat.succ_le_of_lt hk).trans_lt hi)
  have hφ : S.T < S.φ b := by
    unfold SchedParams.ψ at hnext
    exact (lt_max_iff.mp hnext).resolve_right (lt_irrefl _)
  rw [iterate_succ_apply']
  change (S.ψ b : ℝ) - S.M ≤ S.ρ * ((b : ℝ) - S.M)
  simpa only [SchedParams.ψ, max_eq_left hφ.le] using (hsteps S hS b hMb).2.2.1

/-- The final passes use only `φ` until the last step, so their number is controlled by the
contraction of the excess over `M` (“A schedule for any slope”, `lem:pass-count`(3)). -/
theorem final_count_lt (hsteps : Statements.lem_cap_steps) (hS : SchedSetup S) :
    (S.νStar : ℝ) < 2 * gamma S.A * Real.logb 2 S.J + 1 := by
  rcases Nat.eq_zero_or_pos S.νStar with hzero | hpos
  · have hJnat : 1 ≤ S.J := by have := top_ge_twenty_seven hS; omega
    have hlog := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (show (1 : ℝ) ≤ S.J by exact_mod_cast hJnat)
    rw [hzero, Nat.cast_zero]
    nlinarith [mul_nonneg (gamma_pos hS).le hlog]
  let i := S.νStar - 1
  have hi : i < S.νStar := by dsimp [i]; omega
  have hb : S.T < S.ψ^[i] (S.midCap S.J) := lt_iterate_apply_of_lt_passCount hi
  have hremain : (1 : ℝ) ≤ (S.ψ^[i] (S.midCap S.J) : ℝ) - S.M := by
    have h : (S.T : ℝ) + 1 ≤ (S.ψ^[i] (S.midCap S.J) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hb
    linarith [threshold_le_final_cap S]
  have hstart : (S.midCap S.J : ℝ) - S.M < (S.B : ℝ) := by
    have h : (S.midCap S.J : ℝ) ≤ (S.B : ℝ) := by exact_mod_cast midCap_le hsteps hS S.J
    linarith [threshold_pos hS]
  have hprod : 1 < S.ρ ^ i * (S.B : ℝ) := by
    calc
      (1 : ℝ) ≤ (S.ψ^[i] (S.midCap S.J) : ℝ) - S.M := hremain
      _ ≤ S.ρ ^ i * ((S.midCap S.J : ℝ) - S.M) := final_excess_le hsteps hS hi
      _ < _ := mul_lt_mul_of_pos_left hstart (pow_pos (rho_pos hS) _)
  have hcount := count_lt_gamma_logb_of_one_lt hS (intermediate_cap_pos hS) hprod
  have hν : (S.νStar : ℝ) = (i : ℝ) + 1 := by
    exact_mod_cast (show S.νStar = i + 1 by dsimp [i]; omega)
  rw [SchedParams.B, Nat.cast_pow, Real.logb_pow] at hcount
  push_cast at hcount
  nlinarith only [hcount, hν]

end DesignPIR.Lib.PassCount
