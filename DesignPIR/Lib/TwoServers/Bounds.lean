import DesignPIR.Lib.Summaries.TraceCode
import DesignPIR.Lib.DepirT.Stage
import DesignPIR.Lib.DepirTwo.Bounds

/-! # Counts for the two-server algorithms -/

namespace DesignPIR.Lib.TwoServers

open Filter

/-- The geometric tail in the path-length count, in units of one terminal block. -/
private def pathTail (j : ℕ) : ℕ := 8 * j ^ 2 + 32 * j + 54

private theorem stageCodeLength_add_pathTail_le (j : ℕ) :
    Summaries.stageCodeLength (j + 1) + pathTail (j + 1) ≤ 2 * pathTail j := by
  have hl : Summaries.stageCodeLength (j + 1) ≤ 8 * (j + 1) ^ 2 + 6 := by
    unfold Summaries.stageCodeLength
    have h : 2 ≤ 2 * (j + 1) := by omega
    have hp : 0 < (j + 1) ^ 2 := Nat.pow_pos (by omega)
    omega
  calc
    _ ≤ (8 * (j + 1) ^ 2 + 6) + pathTail (j + 1) := Nat.add_le_add_right hl _
    _ = 2 * pathTail j := by unfold pathTail; ring

private theorem traceCodeLength_add_pathTail_le (jStar depth : ℕ) :
    Summaries.traceCodeLength jStar depth + pathTail (jStar + depth) ≤ 2 ^ depth * pathTail jStar := by
  induction depth with
  | zero => simp [Summaries.traceCodeLength]
  | succ depth ih =>
      rw [Summaries.traceCodeLength, Nat.pow_succ]
      have hs := stageCodeLength_add_pathTail_le (jStar + depth)
      rw [← Nat.add_assoc jStar depth 1]
      calc
        _ ≤ 2 * (Summaries.traceCodeLength jStar depth + pathTail (jStar + depth)) := by omega
        _ ≤ 2 * (2 ^ depth * pathTail jStar) := Nat.mul_le_mul_left 2 ih
        _ = _ := by ring

/-- One extra bit per terminal block fits in the padded path-code field, providing slack for
per-entry work and temporary storage. -/
theorem pathCodeLength_succ_le (J jStar : ℕ) :
    Summaries.pathCodeLength J jStar + truncationBlocks J jStar ≤
      truncationConstant jStar * truncationBlocks J jStar := by
  let d := J - jStar
  have hbound : Summaries.pathCodeLength J jStar ≤ 2 ^ d * pathTail jStar :=
    (Nat.le_add_right _ _).trans (traceCodeLength_add_pathTail_le jStar d)
  have hcoef : pathTail jStar + 1 ≤ truncationConstant jStar := by
    unfold pathTail truncationConstant
    nlinarith only [Nat.zero_le jStar, Nat.zero_le (jStar ^ 2)]
  calc
    _ ≤ 2 ^ d * pathTail jStar + 2 ^ d := Nat.add_le_add_right hbound _
    _ = (pathTail jStar + 1) * truncationBlocks J jStar := by
      change 2 ^ d * pathTail jStar + 2 ^ d = (pathTail jStar + 1) * 2 ^ d
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ hcoef

/-- Number of code pairs that the online algorithm may inspect, counting every fixed-width
shared-word candidate even for paths with fewer shared positions. -/
def scannedPairs (J jStar : ℕ) : ℕ :=
  2 ^ (Summaries.pathCodeLength J jStar + (2 * jStar + 3) * truncationBlocks J jStar)

/-- The number of scanned pairs leaves a multiplicative factor `2^d` in the probe budget. -/
theorem scannedPairs_mul_slack_le (J jStar : ℕ) :
    scannedPairs J jStar * 2 ^ truncationBlocks J jStar ≤ tabulationPairBound J jStar 2 := by
  rw [scannedPairs, tabulationPairBound, ← pow_add, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h := pathCodeLength_succ_le J jStar
  omega

/-- At the selected truncation cutoff the padded pair count is `O(n^ε)`, including the
factor `2^d` that absorbs the work within a pair. -/
theorem scannedPairs_mul_slack_le_rpow {n jStar : ℕ} {ε : ℝ} (hn : 2 ≤ n)
    (hj : jStar ≤ firstTreeStage n) (hε : 0 ≤ ε)
    (hcut : (truncationConstant jStar : ℝ) + 2 * jStar + 3 ≤ ε * 2 ^ jStar) :
    ((scannedPairs (firstTreeStage n) jStar * 2 ^ truncationBlocks (firstTreeStage n) jStar : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ ε * (n : ℝ) ^ ε := by
  exact (Nat.cast_le.mpr (scannedPairs_mul_slack_le _ _)).trans
    (DepirTwo.tabulationPairBound_le (by omega) hj
      (Lagrange.first_tree_stage_bounds hn).2.1 hε hcut)

/-- A polynomial in the stage is eventually smaller than the number of terminal blocks. -/
theorem eventually_stage_pow_le_blocks (jStar m : ℕ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (firstTreeStage n : ℝ) ^ m ≤
      truncationBlocks (firstTreeStage n) jStar := by
  let C' := max C 1
  have hC' : 0 < C' := one_pos.trans_le (le_max_right C 1)
  have hD : 0 < (2 : ℝ) ^ jStar * C' := by positivity
  have hC : C ≤ C' := le_max_left C 1
  have h := (tendsto_natCast_atTop_atTop.comp DepirT.tendsto_firstTreeStage).eventually
    (DepirT.eventually_pow_le_mul_two_rpow m (show 0 < 1 / ((2 : ℝ) ^ jStar * C') by positivity))
  filter_upwards [h, DepirT.tendsto_firstTreeStage.eventually_ge_atTop jStar] with n hn hJ
  change (firstTreeStage n : ℝ) ^ m ≤
    1 / ((2 : ℝ) ^ jStar * C') * (2 : ℝ) ^ (firstTreeStage n : ℝ) at hn
  rw [Real.rpow_natCast] at hn
  have hmul : (firstTreeStage n : ℝ) ^ m * ((2 : ℝ) ^ jStar * C') ≤ 2 ^ firstTreeStage n := by
    apply (le_div_iff₀ hD).mp
    simpa only [one_div, inv_mul_eq_div] using hn
  have hpow : (2 : ℝ) ^ firstTreeStage n = 2 ^ jStar * truncationBlocks (firstTreeStage n) jStar := by
    rw [truncationBlocks, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Nat.add_sub_of_le hJ]
  calc
    _ ≤ C' * (firstTreeStage n : ℝ) ^ m :=
      mul_le_mul_of_nonneg_right hC (by positivity)
    _ ≤ _ := by
      apply (mul_le_mul_iff_right₀ (show 0 < (2 : ℝ) ^ jStar by positivity)).mp
      rw [← hpow]
      convert hmul using 1
      ring

/-- Exponentiating the preceding comparison absorbs the time of a fixed-stage pair routine. -/
theorem eventually_pair_work_le_slack (jStar m : ℕ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (C * (firstTreeStage n : ℝ) ^ m) ≤
      (2 : ℝ) ^ truncationBlocks (firstTreeStage n) jStar := by
  filter_upwards [eventually_stage_pow_le_blocks jStar m C] with n hn
  calc
    _ ≤ (2 : ℝ) ^ (truncationBlocks (firstTreeStage n) jStar : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two hn
    _ = _ := Real.rpow_natCast _ _

/-- The number of terminal blocks is at most the database logarithm. This converts an
`O(d)` allowance per stored bit into the preprocessing time of the two-server statement. -/
theorem truncationBlocks_le_logb {n jStar : ℕ} (hn : 2 ≤ n) (hjStar : 1 ≤ jStar)
    (hJ : jStar ≤ firstTreeStage n) :
    (truncationBlocks (firstTreeStage n) jStar : ℝ) ≤ Real.logb 2 n := by
  have hbase : (2 : ℝ) ≤ (2 : ℝ) ^ jStar := by
    simpa only [pow_one] using pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hjStar
  have hmul : (2 : ℝ) ^ jStar * (truncationBlocks (firstTreeStage n) jStar : ℝ) =
      (2 : ℝ) ^ firstTreeStage n := by
    rw [truncationBlocks, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Nat.add_sub_of_le hJ]
  have htwice := mul_le_mul_of_nonneg_right hbase
    (Nat.cast_nonneg (α := ℝ) (truncationBlocks (firstTreeStage n) jStar))
  rw [hmul] at htwice
  have hlog : (1 : ℝ) ≤ Real.logb 2 n :=
    (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).mpr (by simpa using show (2 : ℝ) ≤ n by exact_mod_cast hn)
  have hwidth := (Lagrange.first_tree_stage_bounds hn).2.1
  linarith only [htwice, hlog, hwidth]

/-- Any fixed exponential of a polynomial in the stage is subpolynomial in the record count. -/
theorem eventually_stage_work_le_rpow (m : ℕ) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (C * (firstTreeStage n : ℝ) ^ m) ≤ (n : ℝ) ^ ε := by
  let H := max C 0
  filter_upwards [DepirT.eventually_two_rpow_loglog_pow_le m (H * 2 ^ m) hε,
    eventually_ge_atTop (4 : ℕ)] with n hn h4
  apply le_trans _ hn
  apply Real.rpow_le_rpow_of_exponent_le one_le_two
  calc
    _ ≤ H * (firstTreeStage n : ℝ) ^ m :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ H * (2 * loglog n) ^ m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (DepirT.firstTreeStage_le_two_loglog h4) _) (le_max_right _ _)
    _ = _ := by rw [mul_pow, mul_assoc]

/-- The online work budget pays for stage setup and one bounded operation per scanned pair. -/
theorem eventually_online_work_le_rpow (jStar m : ℕ) (Cinit Cpair : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hcut : (truncationConstant jStar : ℝ) + 2 * jStar + 3 ≤ ε * 2 ^ jStar) :
    ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (Cinit * (firstTreeStage n : ℝ) ^ m) +
        (scannedPairs (firstTreeStage n) jStar : ℝ) * (2 : ℝ) ^ (Cpair * (firstTreeStage n : ℝ) ^ m) ≤
      (1 + (2 : ℝ) ^ ε) * (n : ℝ) ^ ε := by
  filter_upwards [eventually_stage_work_le_rpow m Cinit hε, eventually_pair_work_le_slack jStar m Cpair,
    DepirT.tendsto_firstTreeStage.eventually_ge_atTop jStar, eventually_ge_atTop (2 : ℕ)]
    with n hinit hpair hj hn
  have hall := scannedPairs_mul_slack_le_rpow hn hj hε.le hcut
  push_cast at hall
  rw [add_mul, one_mul]
  exact add_le_add hinit ((mul_le_mul_of_nonneg_left hpair (by positivity)).trans hall)

end DesignPIR.Lib.TwoServers
