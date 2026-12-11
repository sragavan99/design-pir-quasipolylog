import DesignPIR.Defs.RowPoly

/-! Balancing the query and answer bounds in the lifted-seed construction. -/

namespace DesignPIR.Lib.LiftedSqrt

open Filter Asymptotics
open scoped Topology

private theorem exists_balanced_widths {L B : ℝ} (hL : 2 ≤ L) (hB : 1 ≤ B)
    (hlog : Real.logb 2 L = B) (hcubic : B ^ 3 ≤ L) :
    ∃ k ℓ : ℕ, 1 ≤ k ∧ L ≤ (((k + 1) * 2 ^ ℓ - 1 : ℕ) : ℝ) ∧
      ((2 * (2 ^ ℓ * (k + 1)) ^ ℓ * 2 ^ k + (8 * (k + 1)) ^ (2 ^ ℓ) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (8 * Real.sqrt (L * B)) := by
  let x := Real.sqrt (L / B)
  let S := Real.sqrt (L * B)
  have hb : (1 : ℝ) < 2 := by norm_num
  have hLpos : 0 < L := by linarith
  have hBpos : 0 < B := by linarith
  have hB2 : B ≤ B ^ 2 := by nlinarith only [mul_nonneg hBpos.le (sub_nonneg.mpr hB)]
  have hBL : B ≤ L := hB2.trans ((by
    nlinarith only [mul_nonneg (sq_nonneg B) (sub_nonneg.mpr hB)] : B ^ 2 ≤ B ^ 3).trans hcubic)
  have hx1 : 1 ≤ x := by
    change 1 ≤ Real.sqrt (L / B)
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((le_div_iff₀ hBpos).mpr (by simpa only [one_mul] using hBL))
  have hxpos : 0 < x := by linarith
  have hSnonneg : 0 ≤ S := Real.sqrt_nonneg _
  have hx_sq : x ^ 2 = L / B := Real.sq_sqrt (by positivity)
  have hS_sq : S ^ 2 = L * B := Real.sq_sqrt (by positivity)
  have hSx : S = x * B := by
    apply (sq_eq_sq₀ hSnonneg (mul_nonneg hxpos.le hBpos.le)).mp
    rw [hS_sq, mul_pow, hx_sq]
    field_simp
  have hLS : L = x * S := by
    rw [hSx, ← mul_assoc, ← pow_two, hx_sq]
    field_simp
  have hBsq : B ^ 2 ≤ S := by
    apply (sq_le_sq₀ (sq_nonneg B) hSnonneg).mp
    rw [hS_sq, show (B ^ 2) ^ 2 = B ^ 3 * B by ring]
    exact mul_le_mul_of_nonneg_right hcubic hBpos.le
  have hS1 : 1 ≤ S := hB.trans (hB2.trans hBsq)
  have hxL : x ≤ L := by
    rw [hLS]
    exact le_mul_of_one_le_right hxpos.le hS1
  let ℓ := ⌊Real.logb 2 x⌋₊
  let d : ℕ := 2 ^ ℓ
  have hdpos : 0 < d := by dsimp [d]; positivity
  have hdreal1 : 1 ≤ (d : ℝ) := by exact_mod_cast hdpos
  have hdreal : 0 < (d : ℝ) := by exact_mod_cast hdpos
  have hcastd : (d : ℝ) = (2 : ℝ) ^ (ℓ : ℝ) := by
    simp only [d, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
  have hfloor : (ℓ : ℝ) ≤ Real.logb 2 x := Nat.floor_le (Real.logb_nonneg hb hx1)
  have hℓ : (ℓ : ℝ) ≤ B := by
    rw [← hlog]
    exact hfloor.trans (Real.logb_le_logb_of_le hb hxpos hxL)
  have hlogd : Real.logb 2 d = ℓ := by
    rw [hcastd, Real.logb_rpow (by norm_num) (by norm_num)]
  have hdx : (d : ℝ) ≤ x := by
    rw [hcastd]
    exact (Real.le_logb_iff_rpow_le hb hxpos).mp hfloor
  have hxd : x < 2 * (d : ℝ) := by
    calc
      x < (2 : ℝ) ^ ((ℓ : ℝ) + 1) :=
        (Real.logb_lt_iff_lt_rpow hb hxpos).mp (Nat.lt_floor_add_one _)
      _ = 2 * (d : ℝ) := by rw [Real.rpow_add_one (by norm_num), ← hcastd, mul_comm]
  let k := ⌈L / (d : ℝ)⌉₊
  have hklo : L / (d : ℝ) ≤ k := Nat.le_ceil _
  have hkhi : (k : ℝ) < L / (d : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hkpos : 0 < k := by exact_mod_cast (div_pos hLpos hdreal).trans_le hklo
  have hwidth : L ≤ (((k + 1) * d - 1 : ℕ) : ℝ) := by
    have hcap : k * d ≤ (k + 1) * d - 1 := by
      rw [Nat.add_mul, one_mul]
      omega
    calc
      L ≤ (k : ℝ) * (d : ℝ) := (div_le_iff₀ hdreal).mp hklo
      _ ≤ _ := by exact_mod_cast hcap
  have hkS : (k : ℝ) ≤ 2 * S + 1 := by
    have hdiv : L / (d : ℝ) ≤ 2 * S := (div_le_iff₀ hdreal).mpr (by
      rw [hLS, mul_right_comm]
      exact mul_le_mul_of_nonneg_right hxd.le hSnonneg)
    linarith only [hkhi, hdiv]
  have hdS : (d : ℝ) * B ≤ S := hSx ▸ mul_le_mul_of_nonneg_right hdx hBpos.le
  have hkL : (k : ℝ) + 1 ≤ 2 * L := by
    have hdiv := div_le_self hLpos.le hdreal1
    linarith only [hkhi, hdiv, hL]
  have hk1 : 1 ≤ (k : ℝ) + 1 := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
    linarith only [hk0]
  have hlogk : Real.logb 2 ((k : ℝ) + 1) ≤ B + 1 := by
    calc
      _ ≤ Real.logb 2 (2 * L) := Real.logb_le_logb_of_le hb (by positivity) hkL
      _ = B + 1 := by rw [Real.logb_mul (by norm_num) hLpos.ne', Real.logb_self_eq_one hb, hlog,
        add_comm]
  have hqexp : 1 + (ℓ : ℝ) * ((ℓ : ℝ) + Real.logb 2 ((k : ℝ) + 1)) + k ≤ 7 * S := by
    have hprod : (ℓ : ℝ) * ((ℓ : ℝ) + Real.logb 2 ((k : ℝ) + 1)) ≤ B * (2 * B + 1) := by
      refine mul_le_mul hℓ (by linarith only [hℓ, hlogk]) ?_ hBpos.le
      exact add_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg hb hk1)
    have hprod' : B * (2 * B + 1) ≤ 3 * S := by nlinarith only [hB2, hBsq]
    linarith only [hprod, hprod', hkS, hS1]
  have haexp : (d : ℝ) * (3 + Real.logb 2 ((k : ℝ) + 1)) ≤ 5 * S := by
    calc
      _ ≤ (d : ℝ) * (5 * B) := mul_le_mul_of_nonneg_left (by linarith only [hlogk, hB]) hdreal.le
      _ = 5 * ((d : ℝ) * B) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hdS (by norm_num)
  have hqterm : 2 * ((d : ℝ) * ((k : ℝ) + 1)) ^ ℓ * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (7 * S) := by
    apply (Real.logb_le_iff_le_rpow hb (by positivity)).mp
    simpa (disch := positivity) only [Real.logb_mul, Real.logb_pow, hlogd,
      Real.logb_self_eq_one hb, mul_one] using hqexp
  have hlog8 : Real.logb 2 8 = 3 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one hb]
    norm_num
  have haterm : (8 * ((k : ℝ) + 1)) ^ d ≤ (2 : ℝ) ^ (5 * S) := by
    apply (Real.logb_le_iff_le_rpow hb (by positivity)).mp
    simpa (disch := positivity) only [Real.logb_pow, Real.logb_mul, hlog8] using haexp
  refine ⟨k, ℓ, hkpos, hwidth, ?_⟩
  push_cast
  have hcastd' : (d : ℝ) = (2 : ℝ) ^ ℓ := by simp only [d, Nat.cast_pow, Nat.cast_ofNat]
  rw [← hcastd']
  change 2 * ((d : ℝ) * ((k : ℝ) + 1)) ^ ℓ * (2 : ℝ) ^ k + (8 * ((k : ℝ) + 1)) ^ d ≤
    (2 : ℝ) ^ (8 * S)
  calc
    _ ≤ (2 : ℝ) ^ (7 * S) + (2 : ℝ) ^ (5 * S) := add_le_add hqterm haterm
    _ ≤ (2 : ℝ) ^ (7 * S) + (2 : ℝ) ^ (7 * S) := by
      apply add_le_add_right
      exact Real.rpow_le_rpow_of_exponent_le hb.le (by linarith only [hSnonneg])
    _ = (2 : ℝ) ^ (7 * S + 1) := by rw [Real.rpow_add_one (by norm_num)]; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hb.le (by linarith only [hS1])

/-- There is a power-of-two table degree within a factor two of the balance
point. At the resulting widths, both dictionary costs are at most exponential
in the square root of `log₂ n * log₂(log₂ n)`. -/
theorem eventually_exists_balanced_parameters :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ k ℓ : ℕ, 1 ≤ k ∧ n ≤ 2 ^ ((k + 1) * 2 ^ ℓ - 1) ∧
      ((2 * (2 ^ ℓ * (k + 1)) ^ ℓ * 2 ^ k + (8 * (k + 1)) ^ (2 ^ ℓ) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (8 * Real.sqrt (Real.logb 2 n * loglog n)) := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have hL : Tendsto (fun n : ℕ => Real.logb 2 n) atTop atTop :=
    (Real.tendsto_logb_atTop hb).comp tendsto_natCast_atTop_atTop
  have he : ∀ᶠ n : ℕ in atTop, 2 ≤ Real.logb 2 n ∧
      (loglog n) ^ 3 ≤ Real.logb 2 n := by
    have hsmall := (Real.isLittleO_pow_logb_id_atTop (b := 2) (n := 3)).bound
      (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [tendsto_atTop.mp hL 2, hL.eventually hsmall] with n hn hsmall
    have hB : 0 ≤ loglog n := Real.logb_nonneg hb (by linarith only [hn])
    have hn' : 0 ≤ Real.logb 2 n := by linarith only [hn]
    refine ⟨hn, ?_⟩
    simp only [id_eq, one_mul, Real.norm_eq_abs] at hsmall
    change |(loglog n) ^ 3| ≤ |Real.logb 2 n| at hsmall
    rwa [abs_of_nonneg (pow_nonneg hB _), abs_of_nonneg hn'] at hsmall
  obtain ⟨n₀, h⟩ := eventually_atTop.mp he
  refine ⟨max n₀ 1, ?_⟩
  intro n hn
  have hL2 := (h n ((le_max_left _ _).trans hn)).1
  have hB3 := (h n ((le_max_left _ _).trans hn)).2
  have hB1 : 1 ≤ loglog n := by
    rw [loglog, ← Real.logb_self_eq_one hb]
    exact Real.logb_le_logb_of_le hb (by norm_num) hL2
  obtain ⟨k, ℓ, hk, hw, hC⟩ := exists_balanced_widths hL2 hB1 rfl hB3
  refine ⟨k, ℓ, hk, ?_, hC⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast ((le_max_right n₀ 1).trans hn)
  have hpow := (Real.logb_le_iff_le_rpow hb hnpos).mp hw
  rw [Real.rpow_natCast] at hpow
  exact_mod_cast hpow

end DesignPIR.Lib.LiftedSqrt
