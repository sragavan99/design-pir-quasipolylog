import DesignPIR.Statements.MultiServer

/-! The table cardinality and communication bound for the one-sided recursion. -/

namespace DesignPIR.Lib.LoglogServers

open Finset

theorem card_quadratic_recursion_indices (w : ℕ) :
    Fintype.card (BoundedSubset w 2) = 1 + w + w.choose 2 := by
  classical
  let s : Finset (Finset (Fin w)) := univ
  have hs (j : ℕ) : (s.filter fun u => u.card = j).card = w.choose j := by
    rw [show s = (univ : Finset (Fin w)).powerset from powerset_univ.symm,
      ← powersetCard_eq_filter, card_powersetCard, card_fin]
  rw [Fintype.card_subtype]
  change (s.filter fun u => u.card ≤ 2).card = _
  calc
    _ = ∑ j ∈ range 3, (s.filter fun u => u.card = j).card := by
      simpa only [mem_range, Nat.lt_succ_iff] using
        (sum_card_fiberwise_eq_card_filter s (range 3) Finset.card).symm
    _ = _ := by simp only [hs, sum_range_succ, range_zero, sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_one_right]

theorem log_width_bounds {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ ⌈Real.logb 2 n⌉₊ ∧ n ≤ 2 ^ ⌈Real.logb 2 n⌉₊ := by
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn₁ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 1 ≤ Real.logb 2 n := by
    simpa only [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      using Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) hn₁
  have hw := Nat.le_ceil (Real.logb 2 n)
  constructor
  · exact_mod_cast hl.trans hw
  · have hp := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hn₀).mp hw
    rw [Real.rpow_natCast] at hp
    exact_mod_cast hp

/-- The ratio involved in changing logarithms from base `2` to base `8/7`. -/
noncomputable def logBaseRatio : ℝ := Real.log 2 / Real.log (8 / 7)

theorem logBaseRatio_pos : 0 < logBaseRatio :=
  div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

theorem one_sided_comm_bound {n R : ℕ} (hn : 4 ≤ n)
    (hR : R ≤ ⌈Real.logb (8 / 7) (⌈Real.logb 2 n⌉₊ : ℕ)⌉₊ + 6) :
    let w := ⌈Real.logb 2 n⌉₊
    let N := 1 + w + w.choose 2
    (((R + 1) * (R * N + 1) : ℕ) : ℝ) ≤
      (10 * (2 * logBaseRatio + 8) ^ 2) * (Real.logb 2 n) ^ 2 * loglog n ^ 2 := by
  dsimp only
  let L := Real.logb 2 n
  let w := ⌈L⌉₊
  let N := 1 + w + w.choose 2
  change (((R + 1) * (R * N + 1) : ℕ) : ℝ) ≤
    (10 * (2 * logBaseRatio + 8) ^ 2) * L ^ 2 * loglog n ^ 2
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hl₂ : 2 ≤ L := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 4) hn'
    have h4 : Real.logb 2 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow]
      norm_num [Real.logb_self_eq_one]
    simpa only [h4] using h
  have hl₀ : 0 < L := by linarith
  have hlog : 1 ≤ loglog n := by
    change 1 ≤ Real.logb 2 L
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 2) hl₂
    simpa [Real.logb_self_eq_one] using h
  have hw₁ : 1 ≤ (w : ℝ) := by linarith [Nat.le_ceil L]
  have hw₀ : 0 < (w : ℝ) := by linarith
  have hw₂ : (w : ℝ) ≤ 2 * L := by linarith [Nat.ceil_lt_add_one hl₀.le]
  have hlogw : Real.logb 2 w ≤ 1 + loglog n := by
    apply (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hw₀ hw₂).trans_eq
    rw [Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) hl₀.ne', Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    rfl
  have hchange : Real.logb (8 / 7) w = logBaseRatio * Real.logb 2 w := by
    unfold logBaseRatio Real.logb
    have hne : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp
  have hr : (R : ℝ) + 1 ≤ (2 * logBaseRatio + 8) * loglog n := by
    have hRN : R ≤ ⌈Real.logb (8 / 7) w⌉₊ + 6 := hR
    have hR' : (R : ℝ) ≤ (⌈Real.logb (8 / 7) w⌉₊ : ℕ) + 6 := by exact_mod_cast hRN
    have hnonneg := Real.logb_nonneg (by norm_num : (1 : ℝ) < 8 / 7) hw₁
    have hceil := Nat.ceil_lt_add_one hnonneg
    have hmul := mul_le_mul_of_nonneg_left hlogw logBaseRatio_pos.le
    have hmul' := mul_le_mul_of_nonneg_left hlog (show 0 ≤ logBaseRatio + 8 by linarith [logBaseRatio_pos])
    linarith only [hR', hceil, hchange, hmul, hmul']
  have hN₀ : N ≤ (w + 1) ^ 2 := by
    dsimp [N]
    nlinarith only [Nat.choose_le_pow w 2]
  have hN : (N : ℝ) ≤ 9 * L ^ 2 := by
    have hN' : (N : ℝ) ≤ ((w : ℝ) + 1) ^ 2 := by exact_mod_cast hN₀
    calc
      _ ≤ _ := hN'
      _ ≤ (3 * L) ^ 2 := by gcongr; linarith
      _ = _ := by ring
  have hN₁ : (N : ℝ) + 1 ≤ 10 * L ^ 2 := by
    nlinarith only [hN, hl₂, mul_nonneg (show 0 ≤ L - 1 by linarith) (show 0 ≤ L + 1 by linarith)]
  push_cast
  calc
    ((R : ℝ) + 1) * ((R : ℝ) * N + 1) ≤ ((R : ℝ) + 1) ^ 2 * ((N : ℝ) + 1) := by
      rw [pow_two, mul_assoc]
      gcongr
      nlinarith only [show (0 : ℝ) ≤ N by positivity, show (0 : ℝ) ≤ R by positivity]
    _ ≤ ((2 * logBaseRatio + 8) * loglog n) ^ 2 * (10 * L ^ 2) := by
      gcongr
    _ = _ := by ring

end DesignPIR.Lib.LoglogServers
