import DesignPIR.Defs.BlockSummary

/-! # Probe, storage and truncation-stage bounds for two servers -/

namespace DesignPIR.Lib.DepirTwo

open Filter

/-- The exponent used for two-server storage. -/
noncomputable def storageExponent (ε : ℝ) (jStar : ℕ) : ℝ :=
  ε + (summaryLength jStar 2 : ℝ) / 2 ^ jStar

private theorem truncation_length_le {n j jStar T : ℕ} {α : ℝ} (hn : 0 < n)
    (hj : jStar ≤ j) (hwidth : (2 : ℝ) ^ j < 1 + Real.logb 2 (n : ℝ))
    (hα : 0 ≤ α) (hT : (T : ℝ) ≤ α * 2 ^ jStar) :
    (2 : ℝ) ^ (T * truncationBlocks j jStar) ≤ (2 : ℝ) ^ α * (n : ℝ) ^ α := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : (2 : ℝ) ^ jStar * (truncationBlocks j jStar : ℝ) = 2 ^ j := by
    rw [truncationBlocks, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Nat.add_sub_of_le hj]
  have hexp : (T : ℝ) * (truncationBlocks j jStar : ℝ) ≤ α * (1 + Real.logb 2 (n : ℝ)) :=
    calc
      (T : ℝ) * (truncationBlocks j jStar : ℝ)
          ≤ (α * 2 ^ jStar) * (truncationBlocks j jStar : ℝ) :=
        mul_le_mul_of_nonneg_right hT (by positivity)
      _ = α * 2 ^ j := by rw [mul_assoc, hd]
      _ ≤ α * (1 + Real.logb 2 (n : ℝ)) := mul_le_mul_of_nonneg_left hwidth.le hα
  rw [← Real.rpow_natCast, Nat.cast_mul]
  calc
    (2 : ℝ) ^ ((T : ℝ) * (truncationBlocks j jStar : ℝ))
        ≤ (2 : ℝ) ^ (α * (1 + Real.logb 2 (n : ℝ))) := Real.rpow_le_rpow_of_exponent_le one_le_two hexp
    _ = (2 : ℝ) ^ α * (n : ℝ) ^ α := by
      rw [mul_add, mul_one, Real.rpow_add (by norm_num), mul_comm α (Real.logb 2 (n : ℝ)),
        Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hn']

private theorem pairBound_eq {j jStar : ℕ} :
    tabulationPairBound j jStar 2 =
      2 ^ ((truncationConstant jStar + 2 * jStar + 3) * truncationBlocks j jStar) := by
  rw [tabulationPairBound, ← pow_add]
  congr 1
  ring

/-- The bound on the number of tabulation probes at a stage satisfying the tower width
estimate. -/
theorem tabulationPairBound_le {n j jStar : ℕ} {ε : ℝ} (hn : 0 < n) (hj : jStar ≤ j)
    (hwidth : (2 : ℝ) ^ j < 1 + Real.logb 2 (n : ℝ)) (hε : 0 ≤ ε)
    (hstage : (truncationConstant jStar : ℝ) + 2 * jStar + 3 ≤ ε * 2 ^ jStar) :
    (tabulationPairBound j jStar 2 : ℝ) ≤ (2 : ℝ) ^ ε * (n : ℝ) ^ ε := by
  rw [pairBound_eq, Nat.cast_pow, Nat.cast_ofNat]
  apply truncation_length_le hn hj hwidth hε
  push_cast
  exact hstage

/-- The length of the padded tabulation satisfies the storage bound, including the slots
reserved for unused pairs. -/
theorem paddedTabulation_length_le {n j jStar : ℕ} {ε : ℝ} (hn : 0 < n) (hj : jStar ≤ j)
    (hwidth : (2 : ℝ) ^ j < 1 + Real.logb 2 (n : ℝ)) (hε : 0 ≤ ε)
    (hstage : (truncationConstant jStar : ℝ) + 2 * jStar + 3 ≤ ε * 2 ^ jStar) :
    ((tabulationPairBound j jStar 2 * 2 ^ (truncationBlocks j jStar * summaryLength jStar 2) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ storageExponent ε jStar * (n : ℝ) ^ storageExponent ε jStar := by
  rw [pairBound_eq, ← pow_add]
  have hpow : (truncationConstant jStar + 2 * jStar + 3) * truncationBlocks j jStar +
      truncationBlocks j jStar * summaryLength jStar 2 =
      (truncationConstant jStar + 2 * jStar + 3 + summaryLength jStar 2) *
        truncationBlocks j jStar := by ring
  rw [hpow, Nat.cast_pow, Nat.cast_ofNat]
  apply truncation_length_le hn hj hwidth
  · unfold storageExponent
    positivity
  · unfold storageExponent
    rw [add_mul, div_mul_cancel₀ _ (by positivity)]
    push_cast
    exact add_le_add hstage le_rfl

private theorem truncation_polynomial_le {j : ℕ} (hj : 1 ≤ j) :
    (truncationConstant j : ℝ) + 2 * j + 3 ≤ 450 * (j : ℝ) ^ 2 := by
  rw [truncationConstant]
  push_cast
  have h := show (1 : ℝ) ≤ j by exact_mod_cast hj
  have hjnonneg : (0 : ℝ) ≤ j := by positivity
  have hprod := mul_nonneg (sub_nonneg.mpr h) hjnonneg
  have hj2 : (j : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith only [hprod]
  nlinarith only [h, hj2]

private theorem eventually_truncation_le : ∀ᶠ j : ℕ in atTop,
    (truncationConstant j : ℝ) + 2 * j + 3 ≤ (2 : ℝ) ^ ((j : ℝ) / 2) := by
  have hb : (1 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) :=
    Real.one_lt_rpow one_lt_two (by norm_num)
  have hratio := tendsto_pow_const_div_const_pow_of_one_lt 2 hb
  have hsmall := hratio.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 450 by norm_num))
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℕ)] with j h hj
  change (j : ℝ) ^ 2 / ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ j < 1 / 450 at h
  have hp : (0 : ℝ) < ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ j := by positivity
  have hp' : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ j = (2 : ℝ) ^ ((j : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have hle := (div_lt_iff₀ hp).mp h
  rw [hp'] at hle
  exact (truncation_polynomial_le hj).trans (by linarith only [hle])

private theorem logb_two_div_ge_one {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    1 ≤ Real.logb 2 (2 / ε) := by
  have h : (2 : ℝ) ≤ 2 / ε := (le_div_iff₀ hε).2 (by linarith only [hε1])
  calc
    1 = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
    _ ≤ Real.logb 2 (2 / ε) := Real.logb_le_logb_of_le one_lt_two (by norm_num) h

/-- The least truncation stage exists and is at most an absolute constant times
`log₂(2/ε)`. -/
theorem exists_least_stage :
    ∃ M : ℝ, 0 < M ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ jStar : ℕ,
        IsLeast {j : ℕ | 1 ≤ j ∧ (truncationConstant j : ℝ) + 2 * j + 3 ≤ ε * 2 ^ j} jStar ∧
        (jStar : ℝ) ≤ M * Real.logb 2 (2 / ε) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 eventually_truncation_le
  refine ⟨(N : ℝ) + 4, by positivity, ?_⟩
  intro ε hε hε1
  let L := Real.logb 2 (2 / ε)
  have hL : 1 ≤ L := logb_two_div_ge_one hε hε1
  let j : ℕ := N + ⌈2 * L⌉₊
  have hjN : N ≤ j := Nat.le_add_right _ _
  have hceil : 2 * L ≤ (⌈2 * L⌉₊ : ℝ) := Nat.le_ceil _
  have hjL : 2 * L ≤ (j : ℝ) := by dsimp [j]; push_cast; linarith only [hceil, Nat.cast_nonneg (α := ℝ) N]
  have hj1 : 1 ≤ j := by
    exact_mod_cast (show (1 : ℝ) ≤ (j : ℝ) by linarith only [hL, hjL])
  have hp : 2 / ε ≤ (2 : ℝ) ^ ((j : ℝ) / 2) := by
    apply (Real.logb_le_iff_le_rpow one_lt_two (by positivity)).mp
    change L ≤ (j : ℝ) / 2
    linarith only [hjL]
  have hεp : (1 : ℝ) ≤ ε * (2 : ℝ) ^ ((j : ℝ) / 2) := by
    have h := (div_le_iff₀ hε).mp hp
    rw [mul_comm] at h
    linarith only [h]
  have hdom : (2 : ℝ) ^ ((j : ℝ) / 2) ≤ ε * 2 ^ j := by
    have h := mul_le_mul_of_nonneg_right hεp (show 0 ≤ (2 : ℝ) ^ ((j : ℝ) / 2) by positivity)
    rw [one_mul, mul_assoc, ← Real.rpow_add (by norm_num),
      show (j : ℝ) / 2 + (j : ℝ) / 2 = j by ring, Real.rpow_natCast] at h
    exact h
  have hexists : ∃ j : ℕ, 1 ≤ j ∧ (truncationConstant j : ℝ) + 2 * j + 3 ≤ ε * 2 ^ j :=
    ⟨j, hj1, (hN j hjN).trans hdom⟩
  classical
  refine ⟨Nat.find hexists, ⟨Nat.find_spec hexists, fun _ hk => Nat.find_min' hexists hk⟩, ?_⟩
  change (Nat.find hexists : ℝ) ≤ ((N : ℝ) + 4) * L
  have hceil' : (⌈2 * L⌉₊ : ℝ) < 2 * L + 1 := Nat.ceil_lt_add_one (by linarith only [hL])
  have hjbound : (j : ℝ) ≤ ((N : ℝ) + 4) * L := by
    dsimp [j]
    push_cast
    have hNL := mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α := ℝ) N)
    linarith only [hceil', hNL, hL]
  exact (by exact_mod_cast Nat.find_min' hexists ⟨hj1, (hN j hjN).trans hdom⟩ : (Nat.find hexists : ℝ) ≤ j).trans hjbound

private theorem summaryLength_le {j : ℕ} (hj : 1 ≤ j) :
    summaryLength j 2 ≤ 2 ^ (6 * j ^ 3) := by
  have hw : lagrangeWidth j + 1 = 2 ^ (j + 1) := by
    rw [lagrangeWidth, Nat.sub_add_cancel (Nat.one_le_two_pow)]
  have hk : lagrangeQueryCap j ≤ j ^ 2 := by
    have h : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hjnonneg : (0 : ℝ) ≤ j := by positivity
    have hprod := mul_nonneg (sub_nonneg.mpr h) hjnonneg
    have hj2 : (j : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith only [hprod]
    exact_mod_cast (show (lagrangeQueryCap j : ℝ) ≤ (j : ℝ) ^ 2 by
      rw [lagrangeQueryCap, Nat.cast_add, Nat.cast_one, Nat.cast_choose_two]
      nlinarith only [h, hj2])
  have hdeg : stageFieldDegree j ≤ 2 ^ (j + 2) := by
    rw [stageFieldDegree, pow_add, mul_comm (2 ^ j)]
    exact Nat.mul_le_mul_left 4 (Nat.succ_le_of_lt Nat.lt_two_pow_self)
  calc
    summaryLength j 2 = stageFieldDegree j * 2 ^ ((j + 2) * lagrangeQueryCap j) := by
      rw [summaryLength, hw, mul_assoc, ← pow_mul, ← pow_add]
      rw [show (j + 1) * lagrangeQueryCap j + lagrangeQueryCap j =
        (j + 2) * lagrangeQueryCap j by ring]
    _ ≤ 2 ^ (j + 2) * 2 ^ ((j + 2) * j ^ 2) :=
      Nat.mul_le_mul hdeg (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hk))
    _ ≤ 2 ^ (6 * j ^ 3) := by
      rw [← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      have h : (1 : ℝ) ≤ j := by exact_mod_cast hj
      have hjnonneg : (0 : ℝ) ≤ j := by positivity
      have hprod := mul_nonneg (sub_nonneg.mpr h) hjnonneg
      have hj2 : (j : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith only [hprod]
      have hj3 : (j : ℝ) ^ 2 ≤ (j : ℝ) ^ 3 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (j : ℝ))]
      exact_mod_cast (show (j : ℝ) + 2 + ((j : ℝ) + 2) * (j : ℝ) ^ 2 ≤ 6 * (j : ℝ) ^ 3 by
        nlinarith only [h, hj2, hj3])

/-- The storage exponent is at most singly exponential in the cube of the truncation stage. -/
theorem storageExponent_le {ε : ℝ} (hε : ε ≤ 1) {jStar : ℕ} (hjStar : 1 ≤ jStar) :
    storageExponent ε jStar ≤ (2 : ℝ) ^ (7 * (jStar : ℝ) ^ 3) := by
  have hpow : (1 : ℝ) ≤ 2 ^ jStar := one_le_pow₀ one_le_two
  have hsum : (summaryLength jStar 2 : ℝ) ≤ (2 : ℝ) ^ (6 * jStar ^ 3 : ℕ) :=
    by exact_mod_cast summaryLength_le hjStar
  have hdiv : (summaryLength jStar 2 : ℝ) / 2 ^ jStar ≤ summaryLength jStar 2 :=
    div_le_self (by positivity) hpow
  have hfirst : (1 : ℝ) ≤ 2 ^ (6 * jStar ^ 3 : ℕ) := one_le_pow₀ one_le_two
  calc
    storageExponent ε jStar ≤ 1 + (2 : ℝ) ^ (6 * jStar ^ 3 : ℕ) :=
      add_le_add hε (hdiv.trans hsum)
    _ ≤ (2 : ℝ) ^ (6 * jStar ^ 3 : ℕ) + (2 : ℝ) ^ (6 * jStar ^ 3 : ℕ) :=
      add_le_add hfirst le_rfl
    _ = (2 : ℝ) ^ (6 * jStar ^ 3 + 1 : ℕ) := by rw [pow_succ]; ring
    _ ≤ (2 : ℝ) ^ (7 * (jStar : ℝ) ^ 3) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le one_le_two
      have h : (1 : ℝ) ≤ jStar := by exact_mod_cast hjStar
      have hj3 : (1 : ℝ) ≤ (jStar : ℝ) ^ 3 := one_le_pow₀ h
      push_cast
      linarith only [hj3]

/-- At any least stage the exponent has an absolute bound in terms of the error parameter. -/
theorem exists_storageExponent_bound :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ jStar : ℕ,
        IsLeast {j : ℕ | 1 ≤ j ∧ (truncationConstant j : ℝ) + 2 * j + 3 ≤ ε * 2 ^ j} jStar ∧
        storageExponent ε jStar ≤ (2 : ℝ) ^ (C * Real.logb 2 (2 / ε) ^ 3) := by
  obtain ⟨M, hM, hstage⟩ := exists_least_stage
  refine ⟨7 * M ^ 3, ?_⟩
  intro ε hε hε1
  obtain ⟨jStar, hleast, hj⟩ := hstage ε hε hε1
  refine ⟨jStar, hleast, (storageExponent_le hε1 hleast.1.1).trans ?_⟩
  apply Real.rpow_le_rpow_of_exponent_le one_le_two
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hj 3) (by norm_num)

end DesignPIR.Lib.DepirTwo
