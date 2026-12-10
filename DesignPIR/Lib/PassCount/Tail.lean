import DesignPIR.Lib.PassCount.Contraction

/-! Counting the intermediate passes in a tail of the schedule in “A schedule for any slope”. -/

namespace DesignPIR.Lib.PassCount

open Function Finset

variable {S : SchedParams}

private theorem midCap_gt_rho_mul_of_pos (hsteps : Statements.lem_cap_steps)
    (hS : SchedSetup S) {l : ℕ} (hl : 0 < l) (hν : 0 < S.ν l) :
    S.ρ * (S.B : ℝ) < (S.midCap l : ℝ) := by
  let k := S.ν l - 1
  have hk : k < S.ν l := by dsimp [k]; omega
  have hν' : S.ν l = k + 1 := by dsimp [k]; omega
  let b := S.φ^[k] (S.liftCap l)
  have hb : S.B < b := lt_iterate_apply_of_lt_passCount hk
  have hb' : (S.B : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hMb := (threshold_lt_intermediate_cap hS).trans hb'
  rw [midCap_eq_iterate_liftCap hl, hν', iterate_succ_apply']
  exact (mul_lt_mul_of_pos_left hb' (rho_pos hS)).trans (hsteps S hS b hMb).1

/-- Once an intermediate pass has occurred, each intermediate endpoint stays above `ρ B`. -/
private theorem midCap_gt_rho_mul (hsteps : Statements.lem_cap_steps) (hS : SchedSetup S)
    {start l : ℕ} (hstart : 0 < start) (hν : 0 < S.ν start) (hl : start ≤ l) :
    S.ρ * (S.B : ℝ) < (S.midCap l : ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hl
  clear hl
  induction n with
  | zero => exact midCap_gt_rho_mul_of_pos hsteps hS hstart hν
  | succ n ih =>
    have hl' : 0 < start + (n + 1) := by omega
    by_cases h : 0 < S.ν (start + (n + 1))
    · exact midCap_gt_rho_mul_of_pos hsteps hS hl' h
    · rw [midCap_eq_iterate_liftCap hl', Nat.eq_zero_of_not_pos h, iterate_zero_apply,
        SchedParams.liftCap, show start + (n + 1) - 1 = start + n by omega]
      have hmono : S.midCap (start + n) ≤ 2 * S.midCap (start + n) + 1 := by omega
      exact ih.trans_le (by exact_mod_cast hmono)

private theorem half_intermediate_cap_lt_rho_mul_sub_threshold (hS : SchedSetup S) :
    (S.B : ℝ) / 2 < S.ρ * (S.B : ℝ) - S.M := by
  have hB := intermediate_cap_pos hS
  have hρ := mul_le_mul_of_nonneg_right (nine_tenths_le_rho hS) hB.le
  linarith only [hB, hρ, threshold_lt_quarter_intermediate_cap hS]

private theorem quarter_intermediate_cap_lt_excess (hsteps : Statements.lem_cap_steps)
    (hS : SchedSetup S) {start l : ℕ} (hstart : 0 < start) (hν : 0 < S.ν start) (hl : start ≤ l) :
    (S.B : ℝ) / 4 < (S.midCap (l - 1) : ℝ) - S.M := by
  rcases eq_or_lt_of_le hl with rfl | hlt
  · have hlift : S.B < S.liftCap start := lt_of_not_ge fun h =>
      hν.ne' (passCount_eq_zero_of_le h)
    have hcast : (S.B : ℝ) < 2 * (S.midCap (start - 1) : ℝ) + 1 := by
      rw [SchedParams.liftCap] at hlift
      exact_mod_cast hlift
    linarith only [hcast, four_mul_threshold_add_two_le hS]
  · have hprev := midCap_gt_rho_mul hsteps hS hstart hν
      (show start ≤ l - 1 by omega)
    linarith only [hprev, half_intermediate_cap_lt_rho_mul_sub_threshold hS, intermediate_cap_pos hS]

private theorem liftCap_excess_le (hS : SchedSetup S) {l : ℕ}
    (h : (S.B : ℝ) / 4 ≤ (S.midCap (l - 1) : ℝ) - S.M) :
    (S.liftCap l : ℝ) - S.M ≤ (2 + 16 / (S.J : ℝ)) * ((S.midCap (l - 1) : ℝ) - S.M) := by
  have hJnat : 0 < S.J := by have := top_ge_twenty_seven hS; omega
  have hJ : (0 : ℝ) < S.J := by exact_mod_cast hJnat
  have hM : S.M + 1 ≤ (16 / (S.J : ℝ)) * ((S.B : ℝ) / 4) := by
    calc
      S.M + 1 ≤ 4 * (S.J : ℝ) := threshold_add_one_le hS
      _ = _ := by rw [SchedParams.B, Nat.cast_pow]; field_simp; ring
  calc
    (S.liftCap l : ℝ) - S.M = 2 * ((S.midCap (l - 1) : ℝ) - S.M) + (S.M + 1) := by
      rw [SchedParams.liftCap]
      push_cast
      ring
    _ ≤ 2 * ((S.midCap (l - 1) : ℝ) - S.M) +
        (16 / (S.J : ℝ)) * ((S.midCap (l - 1) : ℝ) - S.M) := by
      gcongr
      exact hM.trans (mul_le_mul_of_nonneg_left h (by positivity))
    _ = _ := by ring

/-- Multiply the lift bound and the intermediate pass factors from the first active stage on. -/
private theorem midCap_excess_le_mul_pow (hsteps : Statements.lem_cap_steps) (hS : SchedSetup S)
    {start : ℕ} (hstart : 0 < start) (hν : 0 < S.ν start) (n : ℕ) :
    (S.midCap (start - 1 + n) : ℝ) - S.M ≤
      (S.B : ℝ) * (2 + 16 / (S.J : ℝ)) ^ n *
        S.ρ ^ (∑ l ∈ Icc start (start - 1 + n), S.ν l) := by
  induction n with
  | zero =>
    have hempty : Icc start (start - 1) = ∅ := Icc_eq_empty_of_lt (by omega)
    simp only [add_zero, hempty, sum_empty, pow_zero, mul_one]
    have hb : (S.midCap (start - 1) : ℝ) ≤ (S.B : ℝ) := by
      exact_mod_cast midCap_le hsteps hS (start - 1)
    linarith only [hb, threshold_pos hS]
  | succ n ih =>
    let l := start - 1 + (n + 1)
    have hl : start ≤ l := by dsimp [l]; omega
    have hlpos : 0 < l := hstart.trans_le hl
    have hprev : l - 1 = start - 1 + n := rfl
    have hsplit : (∑ u ∈ Icc start l, S.ν u) =
        (∑ u ∈ Icc start (start - 1 + n), S.ν u) + S.ν l := by
      exact sum_Icc_succ_top (show start ≤ start - 1 + n + 1 by omega) S.ν
    have hstep := liftCap_excess_le hS
      (quarter_intermediate_cap_lt_excess hsteps hS hstart hν hl).le
    have hρ : 0 ≤ S.ρ ^ S.ν l := pow_nonneg (rho_pos hS).le _
    let q : ℝ := 2 + 16 / (S.J : ℝ)
    have hq : 0 ≤ q := by dsimp [q]; positivity
    change (S.midCap l : ℝ) - S.M ≤ (S.B : ℝ) * q ^ (n + 1) * S.ρ ^ (∑ u ∈ Icc start l, S.ν u)
    calc
      (S.midCap l : ℝ) - S.M ≤ S.ρ ^ S.ν l * ((S.liftCap l : ℝ) - S.M) :=
        midCap_excess_le hsteps hS hlpos
      _ ≤ S.ρ ^ S.ν l * (q * ((S.midCap (l - 1) : ℝ) - S.M)) :=
        mul_le_mul_of_nonneg_left hstep hρ
      _ ≤ S.ρ ^ S.ν l *
          (q * ((S.B : ℝ) * q ^ n * S.ρ ^ (∑ u ∈ Icc start (start - 1 + n), S.ν u))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hprev ▸ ih) hq) hρ
      _ = _ := by rw [hsplit, pow_succ, pow_add]; ring

private theorem logb_lift_factor_le (hJ : (0 : ℝ) < S.J) :
    Real.logb 2 (2 + 16 / (S.J : ℝ)) ≤ 1 + 12 / (S.J : ℝ) := by
  have hfactor : (2 : ℝ) + 16 / (S.J : ℝ) = 2 * (1 + 8 / (S.J : ℝ)) := by ring
  have hpos : (0 : ℝ) < 1 + 8 / (S.J : ℝ) := by positivity
  have hlog := Real.log_le_sub_one_of_pos hpos
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hln : (8 : ℝ) ≤ 12 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hquot : (8 : ℝ) / (S.J : ℝ) ≤ 12 * Real.log 2 / (S.J : ℝ) :=
    div_le_div_of_nonneg_right hln hJ.le
  rw [hfactor, Real.logb_mul (by norm_num) hpos.ne', Real.logb_self_eq_one (by norm_num),
    add_le_add_iff_left, Real.logb, div_le_iff₀ hlog2, div_mul_eq_mul_div]
  linarith only [hlog, hquot]

private theorem count_mul_logb_lift_factor_le (hJ : (0 : ℝ) < S.J) {j m : ℕ}
    (hmJ : m ≤ S.J) (hmj : m + j ≤ S.J + 1) :
    1 + (m : ℝ) * Real.logb 2 (2 + 16 / (S.J : ℝ)) ≤ (S.J : ℝ) - j + 14 := by
  have hmJ' : (m : ℝ) ≤ S.J := by exact_mod_cast hmJ
  have hmj' : (m : ℝ) + j ≤ (S.J : ℝ) + 1 := by exact_mod_cast hmj
  have hmul : (m : ℝ) * (12 / (S.J : ℝ)) ≤ 12 := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hJ).2 (by linarith only [hmJ'])
  calc
    _ ≤ 1 + (m : ℝ) * (1 + 12 / (S.J : ℝ)) := by
      gcongr
      exact logb_lift_factor_le hJ
    _ ≤ _ := by linarith only [hmj', hmul]

private theorem intermediate_count_lt_from (hsteps : Statements.lem_cap_steps) (hS : SchedSetup S)
    {j start : ℕ} (hj : 0 < j) (hjs : j ≤ start) (hsJ : start ≤ S.J) (hν : 0 < S.ν start) :
    (S.NGe start : ℝ) < gamma S.A * ((S.J : ℝ) - j + 14) := by
  have hstart : 0 < start := hj.trans_le hjs
  let m := S.J - (start - 1)
  have hm : start - 1 + m = S.J := by dsimp [m]; omega
  let q : ℝ := 2 + 16 / (S.J : ℝ)
  have hq : 0 < q := by dsimp [q]; positivity
  have hB := intermediate_cap_pos hS
  have hprod := midCap_excess_le_mul_pow hsteps hS hstart hν m
  rw [hm] at hprod
  have hlast := midCap_gt_rho_mul hsteps hS hstart hν hsJ
  have hend : (S.B : ℝ) / 2 < (S.midCap S.J : ℝ) - S.M := by
    linarith only [half_intermediate_cap_lt_rho_mul_sub_threshold hS, hlast]
  have hhalf : (S.B : ℝ) / 2 < (S.B : ℝ) * q ^ m * S.ρ ^ S.NGe start :=
    hend.trans_le hprod
  have hnorm : 1 < S.ρ ^ S.NGe start * (2 * q ^ m) := by
    apply (mul_lt_mul_iff_of_pos_left hB).1
    calc
      (S.B : ℝ) * 1 = 2 * ((S.B : ℝ) / 2) := by ring
      _ < 2 * ((S.B : ℝ) * q ^ m * S.ρ ^ S.NGe start) :=
        mul_lt_mul_of_pos_left hhalf (by norm_num)
      _ = _ := by ring
  have hcount := count_lt_gamma_logb_of_one_lt hS (by positivity : 0 < (2 : ℝ) * q ^ m) hnorm
  rw [Real.logb_mul (by norm_num) (pow_ne_zero _ hq.ne'), Real.logb_self_eq_one (by norm_num),
    Real.logb_pow] at hcount
  have hJ : (0 : ℝ) < S.J := by exact_mod_cast hstart.trans_le hsJ
  have hlog := count_mul_logb_lift_factor_le hJ (Nat.sub_le ..)
    (show m + j ≤ S.J + 1 by dsimp [m]; omega)
  exact hcount.trans_le (mul_le_mul_of_nonneg_left hlog (gamma_pos hS).le)

/-- The intermediate-pass tail obeys the lift and contraction bound of “A schedule for any slope”,
`lem:pass-count`(2). -/
theorem intermediate_count_lt (hsteps : Statements.lem_cap_steps) (hS : SchedSetup S)
    {j : ℕ} (hj : j ∈ Icc 1 S.J) :
    (S.NGe j : ℝ) < gamma S.A * ((S.J : ℝ) - j + 14) := by
  by_cases hpass : ∃ l, l ∈ Icc j S.J ∧ 0 < S.ν l
  · classical
    let start := Nat.find hpass
    obtain ⟨hstart, hν⟩ := Nat.find_spec hpass
    have hjs : j ≤ start := (mem_Icc.mp hstart).1
    have hsJ : start ≤ S.J := (mem_Icc.mp hstart).2
    have hN : S.NGe start = S.NGe j := by
      unfold SchedParams.NGe
      apply sum_subset
      · intro l hl
        have hl' := mem_Icc.mp hl
        exact mem_Icc.mpr ⟨hjs.trans hl'.1, hl'.2⟩
      · intro l hl hls
        have hlt : l < start := lt_of_not_ge fun h => hls (mem_Icc.mpr ⟨h, (mem_Icc.mp hl).2⟩)
        exact Nat.eq_zero_of_not_pos fun hp => Nat.find_min hpass hlt ⟨hl, hp⟩
    rw [← hN]
    exact intermediate_count_lt_from hsteps hS (mem_Icc.mp hj).1 hjs hsJ hν
  · have hN : S.NGe j = 0 := by
      unfold SchedParams.NGe
      exact sum_eq_zero fun l hl => Nat.eq_zero_of_not_pos fun hp => hpass ⟨l, hl, hp⟩
    have hjJ : (j : ℝ) ≤ S.J := by exact_mod_cast (mem_Icc.mp hj).2
    rw [hN, Nat.cast_zero]
    exact mul_pos (gamma_pos hS) (by linarith)

end DesignPIR.Lib.PassCount
