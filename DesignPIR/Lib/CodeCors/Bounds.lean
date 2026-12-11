import DesignPIR.Defs.RowPoly

/-! Logarithmic estimates for the compilers' communication bounds. -/

namespace DesignPIR.Lib.CodeCors

theorem one_le_log_two {n : ℕ} (hn : 2 ≤ n) : 1 ≤ Real.logb 2 n := by
  rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)

theorem two_le_log_two {n : ℕ} (hn : 4 ≤ n) : 2 ≤ Real.logb 2 n := by
  apply (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mpr
  norm_num
  exact_mod_cast hn

theorem one_le_loglog {n : ℕ} (hn : 4 ≤ n) : 1 ≤ loglog n := by
  unfold loglog
  rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (two_le_log_two hn)

theorem log_two_succ_le {n : ℕ} (hn : 2 ≤ n) : Real.logb 2 (↑(n + 1) : ℝ) ≤ 2 * Real.logb 2 n := by
  have hle : Real.logb 2 (↑(n + 1) : ℝ) ≤ Real.logb 2 (2 * (n : ℝ)) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    push_cast
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)] at hle
  linarith [one_le_log_two hn]

theorem loglog_succ_le {n : ℕ} (hn : 4 ≤ n) : loglog (n + 1) ≤ 2 * loglog n := by
  have hle : loglog (n + 1) ≤ Real.logb 2 (2 * Real.logb 2 n) := by
    unfold loglog
    have hn' : 2 ≤ n + 1 := by omega
    apply Real.logb_le_logb_of_le (by norm_num) (lt_of_lt_of_le zero_lt_one (one_le_log_two hn'))
    exact log_two_succ_le (by omega)
  rw [Real.logb_mul (by norm_num) (ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_log_two (by omega)))),
    Real.logb_self_eq_one (by norm_num)] at hle
  change loglog (n + 1) ≤ 1 + loglog n at hle
  linarith [one_le_loglog hn]

theorem log_two_nat_le {s : ℕ} (hs : 1 ≤ s) : Real.logb 2 s ≤ s := by
  apply (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mpr
  rw [Real.rpow_natCast]
  exact_mod_cast Nat.lt_two_pow_self (n := s) |>.le

/-- A single constant bounds both the number of parties and the quadratic table width. -/
noncomputable def loglogPartiesConstant : ℝ := 2 * Real.logb (8 / 7) 2 + 8

theorem loglogPartiesConstant_pos : 0 < loglogPartiesConstant := by
  have h : 0 ≤ Real.logb (8 / 7) 2 := Real.logb_nonneg (by norm_num) (by norm_num)
  unfold loglogPartiesConstant
  linarith

theorem loglog_server_bounds {n R : ℕ} (hn : 4 ≤ n)
    (hR : R ≤ ⌈Real.logb (8 / 7) (⌈Real.logb 2 n⌉₊ : ℕ)⌉₊ + 6) :
    let w := ⌈Real.logb 2 n⌉₊
    let N := 1 + w + w.choose 2
    ((R + 1 : ℕ) : ℝ) ≤ loglogPartiesConstant * loglog n ∧
      (N : ℝ) ≤ 7 * (Real.logb 2 n) ^ 2 := by
  dsimp only
  let x := Real.logb 2 n
  let y := loglog n
  let w := ⌈x⌉₊
  change ((R + 1 : ℕ) : ℝ) ≤ loglogPartiesConstant * y ∧
    ((1 + w + w.choose 2 : ℕ) : ℝ) ≤ 7 * x ^ 2
  have hx : 1 ≤ x := one_le_log_two (by omega)
  have hy : 1 ≤ y := one_le_loglog hn
  have hw : x ≤ (w : ℝ) := Nat.le_ceil x
  have hw' : (w : ℝ) ≤ 2 * x := by
    have h := Nat.ceil_lt_add_one (zero_le_one.trans hx)
    change (w : ℝ) < x + 1 at h
    linarith
  constructor
  · let a := Real.logb (8 / 7) 2
    have ha : 0 ≤ a := Real.logb_nonneg (by norm_num) (by norm_num)
    have hlog : Real.logb (8 / 7) (w : ℝ) ≤ a * (1 + y) := by
      calc
        _ ≤ Real.logb (8 / 7) (2 * x) := Real.logb_le_logb_of_le (by norm_num) (by linarith) hw'
        _ = a * (1 + y) := by
          rw [Real.logb_mul (by norm_num) (by linarith : x ≠ 0)]
          have hbase := Real.mul_logb (a := (8 / 7 : ℝ)) (b := 2) (c := x)
            (by norm_num) (by norm_num) (by norm_num)
          change a * y = Real.logb (8 / 7) x at hbase
          rw [← hbase]
          change a + a * y = _
          ring
    have hRn : R ≤ ⌈Real.logb (8 / 7) (w : ℝ)⌉₊ + 6 := hR
    have hR' : (R : ℝ) ≤ (↑⌈Real.logb (8 / 7) (w : ℝ)⌉₊ : ℝ) + 6 := by
      exact_mod_cast hRn
    have hceil := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1 : ℝ) < 8 / 7)
      (hx.trans hw))
    push_cast
    change (R : ℝ) + 1 ≤ (2 * a + 8) * y
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hy)]
  · have hchoose : (w.choose 2 : ℝ) ≤ (w : ℝ) ^ 2 := by
      exact_mod_cast Nat.choose_le_pow w 2
    push_cast
    have hsq := pow_le_pow_left₀ (show 0 ≤ (w : ℝ) by positivity) hw' 2
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (zero_le_one.trans hx), sq_nonneg (x - 1)]

end DesignPIR.Lib.CodeCors
