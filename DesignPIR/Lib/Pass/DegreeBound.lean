import DesignPIR.Defs.RowPoly


/-! The degree bound needed to lower each term in a pass. -/

namespace DesignPIR.Lib.Pass

/-- The degree condition for lowering a term whose answer-set size is `r ≤ b`. -/
theorem degree_le_of_pass {A c₀ : ℝ} {b b' r d D n : ℕ} (hA : 1 ≤ A)
    (hb'r : b' ≤ r) (hrb : r ≤ b) (hD : 1 ≤ D) (hDd : D ≤ d)
    (hpass : A * ((b : ℝ) - b') + 3 * Real.logb 2 d + c₀ < b)
    (hdeg : Real.logb 2 n ≤ A * (↑(r - b') : ℝ) + 3 * Real.logb 2 D + c₀) :
    n ≤ 2 ^ r - 1 := by
  by_cases hn : n = 0
  · simp only [hn, Nat.zero_le]
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hbase : (1 : ℝ) < 2 := by norm_num
  have hlog : Real.logb 2 D ≤ Real.logb 2 d :=
    Real.logb_le_logb_of_le hbase (by exact_mod_cast hD) (by exact_mod_cast hDd)
  have hmono : 0 ≤ (A - 1) * ((b : ℝ) - r) :=
    mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr (by exact_mod_cast hrb))
  rw [Nat.cast_sub hb'r] at hdeg
  have hlog_lt : Real.logb 2 n < r := by
    linarith only [hdeg, hlog, hmono, hpass]
  have hlt : (n : ℝ) < (2 : ℝ) ^ r := by
    apply (Real.logb_lt_logb_iff hbase hn_pos (by positivity)).mp
    rwa [Real.logb_pow, Real.logb_self_eq_one hbase, mul_one]
  have hn_lt : n < 2 ^ r := by exact_mod_cast hlt
  omega

end DesignPIR.Lib.Pass
