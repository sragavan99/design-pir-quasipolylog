import DesignPIR.Defs.TPrivate

/-! Bounds for the starting stage and communication of the stage-based server tree. -/

namespace DesignPIR.Lib.TPrivate

theorem clog_le_first_stage_width {n : ℕ} (hn : 2 ≤ n) :
    Nat.clog 2 n ≤ 2 ^ (firstTreeStage n + 1) - 1 := by
  have hk : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) (by omega)
  have hstage : 0 < Nat.clog 2 (Nat.clog 2 n + 1) :=
    Nat.clog_pos (by decide) (by omega)
  have h := Nat.le_pow_clog (b := 2) (by decide) (Nat.clog 2 n + 1)
  unfold firstTreeStage
  rw [Nat.sub_add_cancel hstage]
  omega

private theorem two_le_logb_of_four_le {n : ℕ} (hn : 4 ≤ n) : 2 ≤ Real.logb 2 n := by
  apply (Real.le_logb_iff_rpow_le one_lt_two (by positivity : 0 < (n : ℝ))).2
  rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  norm_num
  exact_mod_cast hn

private theorem firstTreeStage_lt {n : ℕ} (hn : 4 ≤ n) :
    (firstTreeStage n : ℝ) < loglog n + 1 := by
  let k := Nat.clog 2 n
  have hk : 0 < k := Nat.clog_pos (by decide) (by omega)
  have hh : 0 < Nat.clog 2 (k + 1) := Nat.clog_pos (by decide) (by omega)
  have hJ : firstTreeStage n < Nat.clog 2 (k + 1) := by
    change Nat.clog 2 (k + 1) - 1 < _
    omega
  have hp : 2 ^ firstTreeStage n ≤ k := Nat.le_of_lt_succ (Nat.pow_lt_of_lt_clog hJ)
  have hk_pow : 2 ^ (k - 1) < n := Nat.pow_lt_of_lt_clog (show k - 1 < k by omega)
  have hk_log : ((k - 1 : ℕ) : ℝ) < Real.logb 2 n := by
    refine (Real.lt_logb_iff_rpow_lt one_lt_two (by positivity : 0 < (n : ℝ))).2 ?_
    rw [Real.rpow_natCast]
    exact_mod_cast hk_pow
  rw [Nat.cast_sub hk] at hk_log
  have hlog := two_le_logb_of_four_le hn
  have hlt : (2 : ℝ) ^ (firstTreeStage n : ℝ) < 2 * Real.logb 2 n := by
    rw [Real.rpow_natCast]
    have hpc : (2 : ℝ) ^ firstTreeStage n ≤ (k : ℝ) := by exact_mod_cast hp
    exact hpc.trans_lt (by norm_num at hk_log; linarith only [hk_log, hlog])
  have h := (Real.lt_logb_iff_rpow_lt one_lt_two (by linarith : 0 < 2 * Real.logb 2 n)).2 hlt
  rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one one_lt_two] at h
  simpa [loglog, add_comm] using h

/-- The constant in the stage-tree communication exponent, as a function of the depth. -/
noncomputable def stageCommConstant (r : ℕ) : ℝ :=
  r + 64 ^ r * (1 + 10 * (r : ℝ)) ^ (r + 1)

theorem stage_comm_le {DB Tgt Val : Type} {n r s : ℕ} (hn : 4 ≤ n) (hr : 1 ≤ r)
    (hs : s ≤ 2 ^ r) (P : Scheme DB Tgt Val s)
    (hcounts : let θ := firstTreeStage n + 10 * (r - 1) + 1
      ∀ b : Fin s, ∃ ℓ : Fin r,
        Real.logb 2 ((P.qlen b + P.alen b : ℕ) : ℝ) ≤
          ((θ : ℝ) + 1) * (64 * (θ : ℝ) + 1) ^ (ℓ.val + 1)) :
    (P.comm : ℝ) ≤ (2 : ℝ) ^ (stageCommConstant r * loglog n ^ (r + 1)) := by
  let θ := firstTreeStage n + 10 * (r - 1) + 1
  let z := loglog n
  let B := ((θ : ℝ) + 1) * (64 * (θ : ℝ) + 1) ^ r
  have hz : 1 ≤ z := by
    change 1 ≤ Real.logb 2 (Real.logb 2 n)
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two (by norm_num) (two_le_logb_of_four_le hn)
  have hθ : (θ : ℝ) + 1 ≤ z + 10 * (r : ℝ) := by
    dsimp only [θ, z]
    push_cast [Nat.cast_sub hr]
    linarith [firstTreeStage_lt hn]
  have hθz : (θ : ℝ) + 1 ≤ (1 + 10 * (r : ℝ)) * z := by
    calc
      _ ≤ z + 10 * (r : ℝ) := hθ
      _ ≤ _ := by
        nlinarith only [mul_nonneg (show (0 : ℝ) ≤ 10 * r by positivity) (sub_nonneg.mpr hz)]
  have hB : B ≤ 64 ^ r * ((1 + 10 * (r : ℝ)) * z) ^ (r + 1) := by
    calc
      B ≤ ((θ : ℝ) + 1) * (64 * ((θ : ℝ) + 1)) ^ r := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = (64 : ℝ) ^ r * ((θ : ℝ) + 1) ^ (r + 1) := by rw [mul_pow, pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hθz _) (by positivity)
  have hexp : (r : ℝ) + B ≤ stageCommConstant r * z ^ (r + 1) := by
    calc
      _ ≤ r + 64 ^ r * ((1 + 10 * (r : ℝ)) * z) ^ (r + 1) := add_le_add_right hB _
      _ = r + (64 ^ r * (1 + 10 * (r : ℝ)) ^ (r + 1)) * z ^ (r + 1) := by rw [mul_pow, mul_assoc]
      _ ≤ _ := by
        rw [stageCommConstant, add_mul]
        exact add_le_add_left (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hz)) _
  have hsingle (b : Fin s) :
      ((P.qlen b + P.alen b : ℕ) : ℝ) ≤ (2 : ℝ) ^ B := by
    obtain ⟨ℓ, hℓ⟩ := hcounts b
    have hlog : Real.logb 2 ((P.qlen b + P.alen b : ℕ) : ℝ) ≤ B :=
      hℓ.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) ℓ.isLt) (by positivity))
    by_cases hb : P.qlen b + P.alen b = 0
    · simp [hb, Real.rpow_nonneg]
    · exact (Real.logb_le_iff_le_rpow one_lt_two
        (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb))).mp hlog
  calc
    (P.comm : ℝ) = ∑ b, ((P.qlen b + P.alen b : ℕ) : ℝ) := by simp [Scheme.comm]
    _ ≤ ∑ _ : Fin s, (2 : ℝ) ^ B := Finset.sum_le_sum (fun b _ => hsingle b)
    _ = (s : ℝ) * (2 : ℝ) ^ B := by simp
    _ ≤ (2 : ℝ) ^ r * (2 : ℝ) ^ B := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
    _ = (2 : ℝ) ^ ((r : ℝ) + B) := by rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

end DesignPIR.Lib.TPrivate
