import DesignPIR.Lib.LinearLB.LogEstimates

namespace DesignPIR

open Lib.LinearLB

theorem lem_lb_choice_of_k : Statements.lem_lb_choice_of_k := by
  obtain ⟨R, hR, hsmall⟩ := exists_logb_add_one_le_mul (1 / 112) (by norm_num)
  let c₀ := max R 64
  have hc₀ : 0 < c₀ := lt_of_lt_of_le (by norm_num) (le_max_right R 64)
  refine ⟨c₀, 1 / 256, hc₀, by norm_num, ?_⟩
  intro ℓ L X hℓ _ hL hmaster
  have hℓlog : 1 ≤ Real.logb 2 (ℓ + 2 : ℕ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast (show 2 ≤ ℓ + 2 by omega))
  have hLc : c₀ ≤ L := (le_mul_of_one_le_right hc₀.le hℓlog).trans hL
  have hLR := (le_max_left R (64 : ℝ)).trans hLc
  have hL64 := (le_max_right R (64 : ℝ)).trans hLc
  have hLp : 0 < L := by linarith only [hL64]
  let t : ℝ := 2 + (ℓ : ℝ) / L
  let σ := Real.logb 2 t
  have ht : 2 ≤ t := le_add_of_nonneg_right (by positivity)
  have hs : 1 ≤ σ := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) ht
  have hsp : 0 < σ := zero_lt_one.trans_le hs
  let z := L / (64 * σ)
  let k : ℕ := max 1 ⌊z⌋₊
  have hzp : 0 < z := by dsimp only [z]; positivity
  have hk : 1 ≤ k := le_max_left _ _
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hklo : z / 2 ≤ (k : ℝ) := by
    by_cases hz : z ≤ 2
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith only [hz, hk1]
    · have hfloor : (⌊z⌋₊ : ℝ) ≤ k := by exact_mod_cast (le_max_right 1 ⌊z⌋₊)
      linarith only [hfloor, Nat.lt_floor_add_one z, lt_of_not_ge hz]
  have hkhi : (k : ℝ) ≤ L + 1 := by
    have hzL : z ≤ L := div_le_self hLp.le (by linarith only [hs])
    have hfloor := (Nat.floor_le hzp.le).trans hzL
    have hkcases : k = 1 ∨ k = ⌊z⌋₊ := max_choice _ _
    rcases hkcases with h | h
    · simp only [h, Nat.cast_one]; linarith only [hLp]
    · rw [h]; linarith only [hfloor]
  have hB : Real.logb 2 ((ℓ + k).choose k) ≤
      L / 4 + Real.logb 2 (ℓ + 2 : ℕ) := by
    by_cases hk1 : k = 1
    · rw [hk1, Nat.choose_one_right]
      have hlogle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (show (0 : ℝ) < (ℓ + 1 : ℕ) by positivity)
        (show ((ℓ + 1 : ℕ) : ℝ) ≤ (ℓ + 2 : ℕ) by exact_mod_cast (show ℓ + 1 ≤ ℓ + 2 by omega))
      linarith only [hlogle, hLp]
    · have hkz : (k : ℝ) ≤ z := by
        rcases max_choice 1 ⌊z⌋₊ with he | he
        · exact (hk1 he).elim
        · rw [show k = ⌊z⌋₊ from he]; exact Nat.floor_le hzp.le
      have hkσ : (k : ℝ) * (64 * σ) ≤ L := (le_div_iff₀ (by positivity)).mp hkz
      have hz_eq : z / 2 = L / (128 * σ) := by dsimp only [z]; ring
      rw [hz_eq] at hklo
      have hLk : L / k ≤ 128 * σ := by
        apply (div_le_iff₀ hkR).mpr
        simpa only [mul_comm] using (div_le_iff₀ (show 0 < 128 * σ by positivity)).mp hklo
      have htq : (ℓ : ℝ) / L ≤ t := by dsimp only [t]; linarith
      have htne : t ≠ 0 := (show 0 < t by linarith only [ht]).ne'
      have hsbound : σ ≤ 2 * t := logb_le_two_mul ht
      have hq : (ℓ : ℝ) / k ≤ 256 * t ^ 2 := by
        calc
          _ = ((ℓ : ℝ) / L) * (L / k) := by field_simp
          _ ≤ t * (128 * (2 * t)) := by
            apply mul_le_mul htq (hLk.trans (mul_le_mul_of_nonneg_left hsbound (by norm_num)))
              (by positivity) (by linarith only [ht])
          _ = _ := by ring
      have hbase : 4 * (1 + (ℓ : ℝ) / k) ≤ 2048 * t ^ 2 := by
        have ht2 : 1 ≤ t ^ 2 := one_le_pow₀ (by linarith only [ht])
        linarith only [hq, ht2]
      have hlogbase : Real.logb 2 (4 * (1 + (ℓ : ℝ) / k)) ≤ 11 + 2 * σ := by
        have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hbase
        have h2048 : Real.logb 2 2048 = 11 := by
          rw [show (2048 : ℝ) = 2 ^ (11 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
        rw [Real.logb_mul (by norm_num) (pow_ne_zero _ htne), h2048, Real.logb_pow] at hle
        exact hle
      have hkB := (choose_logb_le ℓ k hk).trans (mul_le_mul_of_nonneg_left hlogbase hkR.le)
      have hm : (k : ℝ) * (11 + 2 * σ) ≤ L / 4 := by
        nlinarith only [hkσ, mul_nonneg hkR.le (sub_nonneg.mpr hs)]
      linarith only [hkB, hm, hℓlog]
  have hlogs : Real.logb 2 (ℓ + k : ℕ) ≤
      Real.logb 2 (ℓ + 2 : ℕ) + Real.logb 2 (L + 1) := by
    have hle : ((ℓ + k : ℕ) : ℝ) ≤ ((ℓ + 2 : ℕ) : ℝ) * (L + 1) := by
      push_cast
      nlinarith only [hkhi, mul_nonneg (Nat.cast_nonneg ℓ) hLp.le, hLp]
    rw [← Real.logb_mul (show ((ℓ + 2 : ℕ) : ℝ) ≠ 0 by positivity)
      (show L + 1 ≠ 0 by positivity)]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
  have hℓ64 : 64 * Real.logb 2 (ℓ + 2 : ℕ) ≤ L :=
    (mul_le_mul_of_nonneg_right (le_max_right R 64) (zero_le_one.trans hℓlog)).trans hL
  have hXk : L / 2 ≤ X / k := by
    linarith only [hmaster k hk, hB, hlogs, hℓ64, hsmall L hLR, hL64]
  have hX := (le_div_iff₀ hkR).mp hXk
  have htarget : (1 / 256) * L ^ 2 / σ = L / 2 * (z / 2) := by
    dsimp only [z]
    ring
  rw [htarget]
  exact (mul_le_mul_of_nonneg_left hklo (by positivity)).trans hX

end DesignPIR
