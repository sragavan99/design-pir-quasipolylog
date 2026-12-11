import DesignPIR.Defs.RowPoly

/-! The logarithmic overhead of the forbidden-graph compiler. -/

namespace DesignPIR.Lib.ForbiddenGraph

private theorem logb_two_le_of_four_le {v : ℕ} (hv : 4 ≤ v) :
    2 ≤ Real.logb 2 v := by
  have hl := Real.logb_le_logb_of_le (b := 2) one_lt_two (by norm_num : (0 : ℝ) < 4)
    (by exact_mod_cast hv : (4 : ℝ) ≤ v)
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, Real.logb_rpow (by norm_num)
    (by norm_num)] at hl
  exact hl

private theorem loglog_succ_bound {v : ℕ} (hv : 4 ≤ v) :
    0 ≤ loglog (v + 1) ∧ loglog (v + 1) ≤ 2 * loglog v ∧ 1 ≤ loglog v := by
  have hv' : (1 : ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by omega)
  have hlog : 2 ≤ Real.logb 2 v := logb_two_le_of_four_le hv
  have hlog' : 2 ≤ Real.logb 2 ((v + 1 : ℕ) : ℝ) :=
    logb_two_le_of_four_le (by omega : 4 ≤ v + 1)
  have hloglog : 1 ≤ loglog v := by
    unfold loglog
    rw [← Real.logb_self_eq_one (b := 2) one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two (by norm_num) hlog
  refine ⟨Real.logb_nonneg one_lt_two (by linarith only [hlog']), ?_, hloglog⟩
  have hpos : (0 : ℝ) < v := by linarith only [hv']
  have hupper : Real.logb 2 ((v + 1 : ℕ) : ℝ) ≤ 2 * Real.logb 2 v := by
    calc
      _ ≤ Real.logb 2 (2 * (v : ℝ)) := by
        apply Real.logb_le_logb_of_le one_lt_two
        · positivity
        · push_cast
          linarith only [hv']
      _ = 1 + Real.logb 2 v := by
        rw [Real.logb_mul two_ne_zero hpos.ne', Real.logb_self_eq_one one_lt_two]
      _ ≤ _ := by linarith only [hlog]
  calc
    loglog (v + 1) ≤ Real.logb 2 (2 * Real.logb 2 v) :=
      Real.logb_le_logb_of_le one_lt_two (by linarith only [hlog']) hupper
    _ = 1 + loglog v := by
      unfold loglog
      rw [Real.logb_mul two_ne_zero (by linarith only [hlog]), Real.logb_self_eq_one one_lt_two]
    _ ≤ _ := by linarith only [hloglog]

private theorem clog_succ_bound {v : ℕ} (hv : 4 ≤ v) :
    (Nat.clog 2 (v + 1) : ℝ) ≤ (2 : ℝ) ^ (3 * loglog v ^ 2) := by
  obtain ⟨_, hupper, hloglog⟩ := loglog_succ_bound hv
  have hlog : 2 ≤ Real.logb 2 ((v + 1 : ℕ) : ℝ) :=
    logb_two_le_of_four_le (by omega : 4 ≤ v + 1)
  have hpos : 0 < Real.logb 2 ((v + 1 : ℕ) : ℝ) := by linarith only [hlog]
  have hceil : (Nat.clog 2 (v + 1) : ℝ) ≤ Real.logb 2 ((v + 1 : ℕ) : ℝ) + 1 := by
    rw [← Real.natCeil_logb_natCast 2 (v + 1)]
    exact (Nat.ceil_lt_add_one hpos.le).le
  calc
    _ ≤ 2 * Real.logb 2 ((v + 1 : ℕ) : ℝ) := by linarith only [hceil, hlog]
    _ = (2 : ℝ) ^ (1 + loglog (v + 1)) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one, loglog,
        Real.rpow_logb (by norm_num) (by norm_num) hpos]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le one_le_two
      nlinarith only [hupper, hloglog, mul_nonneg (sub_nonneg.mpr hloglog)
        (show 0 ≤ loglog v by linarith only [hloglog])]

/-- The extra record and both logarithmic overheads preserve the squared iterated-log scale. -/
theorem share_size_bound {v B : ℕ} {K : ℝ} (hv : 4 ≤ v) (hK : 0 < K)
    (hB : (B : ℝ) ≤ (2 : ℝ) ^ (K * loglog (v + 1) ^ 2)) :
    ((Nat.clog 2 v * (B + Nat.clog 2 (v + 1)) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((4 * K + 7) * loglog v ^ 2) := by
  obtain ⟨hpos, hupper, hloglog⟩ := loglog_succ_bound hv
  have hsq : loglog (v + 1) ^ 2 ≤ 4 * loglog v ^ 2 := by
    calc
      _ ≤ (2 * loglog v) ^ 2 := pow_le_pow_left₀ hpos hupper _
      _ = _ := by ring
  have hKsq : K * loglog (v + 1) ^ 2 ≤ (4 * K + 3) * loglog v ^ 2 := by
    calc
      _ ≤ K * (4 * loglog v ^ 2) := mul_le_mul_of_nonneg_left hsq hK.le
      _ ≤ _ := by nlinarith only [sq_nonneg (loglog v)]
  have hB' := hB.trans (Real.rpow_le_rpow_of_exponent_le (x := 2) one_le_two hKsq)
  have hceil := clog_succ_bound hv
  have hceil' : (Nat.clog 2 v : ℝ) ≤ (2 : ℝ) ^ (3 * loglog v ^ 2) :=
    le_trans (by exact_mod_cast Nat.clog_monotone 2 (Nat.le_succ v)) hceil
  have hceil'' : (Nat.clog 2 (v + 1) : ℝ) ≤ (2 : ℝ) ^ ((4 * K + 3) * loglog v ^ 2) :=
    hceil.trans (Real.rpow_le_rpow_of_exponent_le (x := 2) one_le_two <| by
    have := mul_nonneg hK.le (sq_nonneg (loglog v))
    nlinarith)
  push_cast
  calc
    _ ≤ (2 : ℝ) ^ (3 * loglog v ^ 2) * (2 * (2 : ℝ) ^ ((4 * K + 3) * loglog v ^ 2)) := by
      apply mul_le_mul hceil' _ (by positivity) (by positivity)
      linarith only [hB', hceil'']
    _ = (2 : ℝ) ^ (3 * loglog v ^ 2 + (1 + (4 * K + 3) * loglog v ^ 2)) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num) 1, Real.rpow_one]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le one_le_two
      nlinarith only [hloglog, mul_nonneg (sub_nonneg.mpr hloglog)
        (show 0 ≤ loglog v by linarith only [hloglog])]

end DesignPIR.Lib.ForbiddenGraph
