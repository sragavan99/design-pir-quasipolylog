import DesignPIR.Lib.TwoServers.ServerFold

/-! # Turn the setup and per-pair instruction bounds into the real server budgets -/

namespace DesignPIR.Lib.TwoServers

open Filter

theorem server_setup_steps_le {n jStar : ℕ} (hn : 2 ≤ n) (hj : 1 ≤ jStar)
    (hJ : jStar ≤ firstTreeStage n) :
    serverSetupSteps n jStar + 4 ≤ 2 ^ (12 * firstTreeStage n) := by
  let J := firstTreeStage n
  let b := 2 ^ (J + 1)
  let B := b ^ 2
  have hJ0 : 1 ≤ J := hj.trans hJ
  have hb : 1 ≤ b := Nat.one_le_two_pow
  have hbB : b ≤ B := by
    dsimp only [B]
    rw [pow_two]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hjb : J ≤ b := (Nat.lt_two_pow_self (n := J)).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hcb : Nat.clog 2 n ≤ b := (TPrivate.clog_le_first_stage_width hn).trans (Nat.sub_le ..)
  have hcap : lagrangeQueryCap J ≤ B + 2 := by
    have hc := Nat.choose_le_pow J 2
    have hsq := Nat.pow_le_pow_left hjb 2
    unfold lagrangeQueryCap
    omega
  have hJB : J ≤ B := hjb.trans hbB
  have hcB : Nat.clog 2 n ≤ B := hcb.trans hbB
  have hB : 1 ≤ B := hb.trans hbB
  calc
    _ ≤ 256 * B := by
      unfold serverSetupSteps TwoClient.clientSizesSteps TwoClient.stageSteps
      change 4 * (Nat.clog 2 n + J + 1) + 13 + 9 * (lagrangeQueryCap J + J) + 24 +
        13 * (J - jStar) + 54 + 4 ≤ _
      omega
    _ = 2 ^ (8 + ((J + 1) * 2)) := by
      rw [pow_add, pow_mul]
      rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- Any callback bounded by an exponential of a fixed polynomial in the stage gives the
desired online time bound. -/
theorem eventually_serverFold_steps_le {jStar m : ℕ} (C : ℝ) (T : ℕ → ℕ)
    (hjStar : 1 ≤ jStar) {ε : ℝ} (hε : 0 < ε)
    (hcut : (truncationConstant jStar : ℝ) + 2 * jStar + 3 ≤ ε * 2 ^ jStar)
    (hcost : ∀ᶠ n : ℕ in atTop, (T n + 11 : ℝ) ≤ (2 : ℝ) ^ (C * (firstTreeStage n : ℝ) ^ m)) :
    ∀ᶠ n : ℕ in atTop, serverFoldSteps n jStar (T n) ≤ ⌊(1 + (2 : ℝ) ^ ε) * (n : ℝ) ^ ε⌋₊ := by
  filter_upwards [eventually_stage_work_le_rpow 1 12 hε, eventually_pair_work_le_slack jStar m C,
    DepirT.tendsto_firstTreeStage.eventually_ge_atTop jStar, eventually_ge_atTop (2 : ℕ), hcost]
    with n hsetup hpair hJ hn hT
  have hinit : (serverSetupSteps n jStar + 4 : ℝ) ≤ (n : ℝ) ^ ε := by
    apply le_trans _ hsetup
    rw [pow_one, show (12 : ℝ) * (firstTreeStage n : ℝ) = ((12 * firstTreeStage n : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
    exact_mod_cast server_setup_steps_le hn hjStar hJ
  have hm : (T n + 11 : ℝ) ≤ (2 : ℝ) ^ truncationBlocks (firstTreeStage n) jStar := hT.trans hpair
  have h := scannedPairs_mul_slack_le_rpow hn hJ hε.le hcut
  push_cast at h
  apply Nat.le_floor
  unfold serverFoldSteps
  push_cast
  rw [add_mul, one_mul]
  have hp := (mul_le_mul_of_nonneg_left hm
    (Nat.cast_nonneg (α := ℝ) (scannedPairs (firstTreeStage n) jStar))).trans h
  linarith

/-- The same stage slack absorbs the work per record in a pair-first direct scan. -/
theorem eventually_directFold_steps_le {jStar m : ℕ} (C : ℝ) (T : ℕ → ℕ)
    (hjStar : 1 ≤ jStar) {ε : ℝ} (hε : 0 < ε)
    (hcut : (truncationConstant jStar : ℝ) + 2 * jStar + 3 ≤ ε * 2 ^ jStar)
    (hcost : ∀ᶠ n : ℕ in atTop, (T n + 11 : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (C * (firstTreeStage n : ℝ) ^ m)) :
    ∀ᶠ n : ℕ in atTop, serverFoldSteps n jStar (T n) ≤ ⌊(1 + (2 : ℝ) ^ ε) * (n : ℝ) ^ (1 + ε)⌋₊ := by
  filter_upwards [eventually_stage_work_le_rpow 1 12 hε, eventually_pair_work_le_slack jStar m C,
    DepirT.tendsto_firstTreeStage.eventually_ge_atTop jStar, eventually_ge_atTop (2 : ℕ), hcost]
    with n hsetup hpair hJ hn hT
  have hinit : (serverSetupSteps n jStar + 4 : ℝ) ≤ (n : ℝ) ^ ε := by
    apply le_trans _ hsetup
    rw [pow_one, show (12 : ℝ) * (firstTreeStage n : ℝ) = ((12 * firstTreeStage n : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
    exact_mod_cast server_setup_steps_le hn hjStar hJ
  have hm : (T n + 11 : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ truncationBlocks (firstTreeStage n) jStar :=
    hT.trans (mul_le_mul_of_nonneg_left hpair (by positivity))
  have h := scannedPairs_mul_slack_le_rpow hn hJ hε.le hcut
  push_cast at h
  apply Nat.le_floor
  unfold serverFoldSteps
  push_cast
  rw [Real.rpow_add (by positivity : 0 < (n : ℝ)), Real.rpow_one, add_mul, one_mul]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hinit' : (serverSetupSteps n jStar + 4 : ℝ) ≤ (n : ℝ) * (n : ℝ) ^ ε :=
    hinit.trans (le_mul_of_one_le_left (by positivity) hn1)
  have hp := (mul_le_mul_of_nonneg_left hm
    (Nat.cast_nonneg (α := ℝ) (scannedPairs (firstTreeStage n) jStar)))
  rw [mul_left_comm] at hp
  have hp' := hp.trans (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (n : ℝ)))
  rw [mul_left_comm (n : ℝ)] at hp'
  linarith

end DesignPIR.Lib.TwoServers
