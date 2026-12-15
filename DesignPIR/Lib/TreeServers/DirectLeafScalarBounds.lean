import DesignPIR.Lib.TreeServers.DirectLeafScalar

/-! The direct probe allowance depends on the leaf depth and stage, not on the selected slot. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM RamKit TreeBuild TreeMain

/-- Budget for forwarding a database record through the canonical ancestors. -/
def canonicalForwardRecordTime (J jStar : ℕ) : ℕ → ℕ
  | 0 => 1
  | level + 1 =>
    canonicalForwardRecordTime J jStar level + (17 * lagrangeWidth (J - level * jStar) +
      11 * (truncationBlocks (J - level * jStar) jStar * lagrangeWidth jStar) + 34)

private theorem forward_record_path_time_append (steps : List ForwardRecordStep) (step : ForwardRecordStep) :
    forwardRecordPathTime (steps ++ [step]) = forwardRecordPathTime steps +
      (17 * step.descriptor.recordWidth + 11 * step.descriptor.positionCount + 34) := by
  induction steps with
  | nil => simp [forwardRecordPathTime]; omega
  | cons a steps ih => simp only [List.cons_append, forwardRecordPathTime, ih]; omega

/-- The canonical descriptor widths and counts fix the forwarding budget. -/
theorem canonical_forward_record_time_eq {n J jStar level j : ℕ}
    {cfg : Configuration jStar} {u : TaskAt n J jStar level j} (hu : CanonicalTaskAncestry cfg u)
    (κ : u.I) (bases : ℕ → ℕ) :
    forwardRecordPathTime (canonicalForwardSteps u.path κ bases) = canonicalForwardRecordTime J jStar level := by
  induction hu with
  | root => rfl
  | @child J level j u h hu ih =>
    change forwardRecordPathTime (canonicalForwardSteps u.path κ.1 bases ++ [_]) = _
    rw [forward_record_path_time_append, ih κ.1]
    change canonicalForwardRecordTime J jStar level +
      (17 * lagrangeWidth j + 11 * (truncationBlocks j jStar * lagrangeWidth jStar) + 34) = _
    rw [u.stage_eq]
    rfl

/-- A single budget for every occupied contribution of one canonical leaf. -/
def canonicalDirectLeafProbeTime (n J jStar level : ℕ) : ℕ :=
  let j := J - level * jStar
  let m := alphabetBits jStar level
  8 * truncationBlocks j jStar + 6 +
    (n * (9 + canonicalForwardRecordTime J jStar level +
      preparedProbeTime j jStar (2 ^ m) m + 14) + 5) + 1

theorem direct_leaf_probe_time_eq {n J jStar level j : ℕ}
    {cfg : Configuration jStar} {u : TaskAt n J jStar level j} (hu : CanonicalTaskAncestry cfg u)
    (κ : u.I) (bases : ℕ → ℕ) :
    directLeafProbeTime u κ bases = canonicalDirectLeafProbeTime n J jStar level := by
  rw [directLeafProbeTime, canonical_forward_record_time_eq hu, canonical_path_letter_bits hu,
    u.alphabet_card, alphabet_bits_eq, u.stage_eq]
  rfl

private theorem truncation_blocks_le_stage_power (J j jStar : ℕ) (h : j ≤ J) :
    truncationBlocks j jStar ≤ 2 ^ J :=
  Nat.pow_le_pow_right two_pos ((Nat.sub_le ..).trans h)

private theorem lagrange_width_le_stage_power (J j : ℕ) (h : j ≤ J) :
    lagrangeWidth j ≤ 2 * 2 ^ J := by
  rw [lagrangeWidth, pow_succ, Nat.mul_comm]
  exact (Nat.sub_le ..).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos h))

private def forwardRecordCoefficient (jStar : ℕ) : ℕ := 68 + 11 * lagrangeWidth jStar

private theorem canonical_forward_record_time_le (J jStar level : ℕ) :
    canonicalForwardRecordTime J jStar level ≤ level * (forwardRecordCoefficient jStar * 2 ^ J) + 1 := by
  induction level with
  | zero => simp [canonicalForwardRecordTime]
  | succ level ih =>
    let E := 2 ^ J
    let j := J - level * jStar
    let w := lagrangeWidth jStar
    have hE : 1 ≤ E := Nat.two_pow_pos J
    have hWidth : lagrangeWidth j ≤ 2 * E := lagrange_width_le_stage_power J j (Nat.sub_le ..)
    have hBlocks : truncationBlocks j jStar ≤ E := truncation_blocks_le_stage_power J j jStar (Nat.sub_le ..)
    have hStep :
        17 * lagrangeWidth j + 11 * (truncationBlocks j jStar * w) + 34 ≤
          forwardRecordCoefficient jStar * E := by
      calc
        _ ≤ 17 * (2 * E) + 11 * (E * w) + 34 * E := by
          exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hWidth)
            (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hBlocks))) (Nat.le_mul_of_pos_right _ hE)
        _ = _ := by unfold forwardRecordCoefficient w; ring
    change canonicalForwardRecordTime J jStar level +
      (17 * lagrangeWidth j + 11 * (truncationBlocks j jStar * w) + 34) ≤
        (level + 1) * (forwardRecordCoefficient jStar * E) + 1
    rw [Nat.add_mul, Nat.one_mul]
    exact (Nat.add_le_add ih hStep).trans_eq (by unfold E; ac_rfl)

private def terminalRecordCoefficient (jStar level : ℕ) : ℕ :=
  let m := alphabetBits jStar level
  34 + 11 * lagrangeWidth jStar + (terminalFactorTime jStar (2 ^ m) (m * lagrangeWidth jStar) + 15)

private theorem canonical_prepared_probe_time_le (J jStar level : ℕ) :
    let m := alphabetBits jStar level
    preparedProbeTime (J - level * jStar) jStar (2 ^ m) m ≤
      terminalRecordCoefficient jStar level * 2 ^ J + 49 := by
  dsimp only
  let E := 2 ^ J
  let j := J - level * jStar
  let w := lagrangeWidth jStar
  let m := alphabetBits jStar level
  let B := terminalFactorTime jStar (2 ^ m) (m * w) + 15
  have hWidth : lagrangeWidth j ≤ 2 * E := lagrange_width_le_stage_power J j (Nat.sub_le ..)
  have hBlocks : truncationBlocks j jStar ≤ E := truncation_blocks_le_stage_power J j jStar (Nat.sub_le ..)
  change 17 * lagrangeWidth j + 11 * (truncationBlocks j jStar * w) + 24 +
    (truncationBlocks j jStar * B + 11) + 14 ≤ (34 + 11 * w + B) * E + 49
  calc
    _ ≤ 17 * (2 * E) + 11 * (E * w) + 24 + (E * B + 11) + 14 := by
      exact Nat.add_le_add_right (Nat.add_le_add
        (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ hWidth)
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hBlocks))) _)
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hBlocks) _)) _
    _ = _ := by ring

/-- Multiplier of the single exponential stage factor in the direct scan budget. -/
def directLeafProbeCoefficient (jStar level : ℕ) : ℕ :=
  level * forwardRecordCoefficient jStar + terminalRecordCoefficient jStar level + 93

/-- The direct scanner and summary packing are bounded by linear work per original row
times a factor exponential in the root stage. -/
theorem canonical_direct_leaf_probe_time_le (n J jStar level : ℕ) (hn : 1 ≤ n) :
    canonicalDirectLeafProbeTime n J jStar level ≤ n * (directLeafProbeCoefficient jStar level * 2 ^ J) := by
  let E := 2 ^ J
  let F := level * forwardRecordCoefficient jStar
  let B := terminalRecordCoefficient jStar level
  let j := J - level * jStar
  let m := alphabetBits jStar level
  have hE : 1 ≤ E := Nat.two_pow_pos J
  have hForward : canonicalForwardRecordTime J jStar level ≤ F * E + 1 := by
    simpa only [F, Nat.mul_assoc] using canonical_forward_record_time_le J jStar level
  have hTerminal : preparedProbeTime j jStar (2 ^ m) m ≤ B * E + 49 :=
    canonical_prepared_probe_time_le J jStar level
  have hBlocks : truncationBlocks j jStar ≤ E := truncation_blocks_le_stage_power J j jStar (Nat.sub_le ..)
  have hRow :
      9 + canonicalForwardRecordTime J jStar level + preparedProbeTime j jStar (2 ^ m) m + 14
        ≤ (F + B + 73) * E := by
    calc
      _ ≤ 9 + (F * E + 1) + (B * E + 49) + 14 := by
        exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left hForward _) hTerminal) _
      _ = F * E + B * E + 73 := by ring
      _ ≤ F * E + B * E + 73 * E := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hE) _
      _ = _ := by ring
  have hFixed : 8 * truncationBlocks j jStar + 12 ≤ n * (20 * E) := by
    calc
      _ ≤ 8 * E + 12 * E :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hBlocks) (Nat.le_mul_of_pos_right _ hE)
      _ = 20 * E := by ring
      _ ≤ _ := Nat.le_mul_of_pos_left _ hn
  unfold canonicalDirectLeafProbeTime directLeafProbeCoefficient
  change 8 * truncationBlocks j jStar + 6 +
    (n * (9 + canonicalForwardRecordTime J jStar level + preparedProbeTime j jStar (2 ^ m) m + 14) + 5) + 1 ≤
      n * ((F + B + 93) * E)
  calc
    _ = n * (9 + canonicalForwardRecordTime J jStar level + preparedProbeTime j jStar (2 ^ m) m + 14) +
      (8 * truncationBlocks j jStar + 12) := by ring
    _ ≤ n * ((F + B + 73) * E) + n * (20 * E) := Nat.add_le_add (Nat.mul_le_mul_left _ hRow) hFixed
    _ = _ := by ring

open Finset in
/-- Uniformly across the leaves, the direct scan fits the same type of stage factor
as the preparation. The factor also pays for the split and the padding guard. -/
theorem direct_leaf_callback_time_le {t jStar : ℕ} (C : ℝ) :
    ∃ D : ℝ, ∀ (n : ℕ) (b : Fin (t + 1)) (Tprep : ℕ),
      1 ≤ n → 1 ≤ firstTreeStage n →
      let level := serverLeafLevel t b
      let P := (firstTreeStage n : ℝ) ^ (2 * level + 3)
      (Tprep : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (C * P) →
      ((Tprep + canonicalDirectLeafProbeTime n (firstTreeStage n) jStar level + 5 : ℕ) : ℝ) ≤
        (n : ℝ) * (2 : ℝ) ^ (D * P) := by
  let K := ∑ b : Fin (t + 1), directLeafProbeCoefficient jStar (serverLeafLevel t b)
  let M : ℝ := max C ((K : ℝ) + 1)
  refine ⟨M + 3, ?_⟩
  intro n b Tprep hn hJ
  dsimp only
  intro hT
  let J := firstTreeStage n
  let level := serverLeafLevel t b
  let P := (J : ℝ) ^ (2 * level + 3)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hJR : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hP : 1 ≤ P := one_le_pow₀ hJR
  have hJP : (J : ℝ) ≤ P := by
    exact (pow_one (J : ℝ)).symm.le.trans
      (pow_le_pow_right₀ hJR (show 1 ≤ 2 * level + 3 by omega))
  have hP0 : 0 ≤ P := by positivity
  have hK : directLeafProbeCoefficient jStar level ≤ K :=
    single_le_sum (f := fun b => directLeafProbeCoefficient jStar (serverLeafLevel t b))
      (fun _ _ => Nat.zero_le _) (mem_univ b)
  have hKP : (K : ℝ) ≤ (K : ℝ) * P := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg K)
  have hKJ : (K : ℝ) + J ≤ M * P := by
    calc
      _ ≤ (K : ℝ) * P + P := add_le_add hKP hJP
      _ = ((K : ℝ) + 1) * P := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hP0
  have hProbe : (canonicalDirectLeafProbeTime n J jStar level : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (M * P) := by
    have hKPow : directLeafProbeCoefficient jStar level ≤ 2 ^ K := hK.trans Nat.lt_two_pow_self.le
    have hNat := (canonical_direct_leaf_probe_time_le n J jStar level hn).trans
      (Nat.mul_le_mul_left n (Nat.mul_le_mul_right (2 ^ J) hKPow))
    calc
      _ ≤ ((n * (2 ^ K * 2 ^ J) : ℕ) : ℝ) := by exact_mod_cast hNat
      _ = (n : ℝ) * (2 : ℝ) ^ ((K : ℝ) + J) := by
        rw [← pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_add]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le one_le_two hKJ) (Nat.cast_nonneg n)
  have hPrep : (Tprep : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (M * P) :=
    hT.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hP0)) (Nat.cast_nonneg n))
  have hMN : 0 ≤ M := (by positivity : 0 ≤ (K : ℝ) + 1).trans (le_max_right _ _)
  have hOne : 1 ≤ (n : ℝ) * (2 : ℝ) ^ (M * P) :=
    one_le_mul_of_one_le_of_one_le hnR (Real.one_le_rpow one_le_two (mul_nonneg hMN hP0))
  have hThree : (2 : ℝ) ^ (3 : ℕ) ≤ (2 : ℝ) ^ (3 * P) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le one_le_two
    norm_num
    linarith only [hP]
  have hSum :
      ((Tprep + canonicalDirectLeafProbeTime n J jStar level + 5 : ℕ) : ℝ) ≤
        8 * ((n : ℝ) * (2 : ℝ) ^ (M * P)) := by
    push_cast
    linarith only [hProbe, hPrep, hOne]
  calc
    _ ≤ 8 * ((n : ℝ) * (2 : ℝ) ^ (M * P)) := hSum
    _ ≤ (2 : ℝ) ^ (3 * P) * ((n : ℝ) * (2 : ℝ) ^ (M * P)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      norm_num at hThree
      exact hThree
    _ = (n : ℝ) * (2 : ℝ) ^ ((M + 3) * P) := by
      rw [add_mul, Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
      ring

open Filter in
/-- A preparation scratch bound leaves the complete direct callback below a fitted
linear frontier. The direct probe only reads the prepared buffers. -/
theorem eventually_direct_leaf_scratch_fits (htree : Legacy.Statements.lem_depir_tree)
    (hcounts : Statements.lem_depir_counts) {t jStar : ℕ} (cfg : Configuration jStar)
    (ht : 2 ≤ t) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (_ : 2 ≤ n) (_ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
        (b : Fin (t + 1)) (W S : ℕ), 0 < W → logWidth 3 n ≤ W →
        (S : ℝ) ≤ (2 : ℝ) ^ (C * (firstTreeStage n : ℝ) ^ (2 * serverLeafLevel t b + 3)) →
        answerLeafScratchBase .direct W n jStar (serverLeafLevel t b) + S ≤ 6 * n ∧
        Fits W (answerLeafScratchBase .direct W n jStar (serverLeafLevel t b) + S) := by
  filter_upwards [eventually_direct_answer_frontier htree hcounts cfg ht C] with n hBound
  intro hn hJ b W S hW hLog hS
  have hEnd := hBound hn hJ b W S hW hS
  exact ⟨hEnd, (direct_answer_frontier_fits hn hLog).of_le hEnd⟩

/-- The shared setup width also fits the direct callback's database length and the
flattened component and answer index. -/
theorem direct_leaf_callback_word_fits {n t jStar W : ℕ} (cfg : Configuration jStar)
    (ht : 2 ≤ t) (hn : 4 ≤ n) (hcut : 2 ^ jStar + 2 ≤ n)
    (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (hComm : (scheme cfg n t (by omega) ht hJ).toPIRScheme.comm ≤ n)
    (hW : logWidth (allLeafAnswerWidth t jStar) n ≤ W) (b : Fin (t + 1)) :
    let level := serverLeafLevel t b
    0 < W ∧ Fits W n ∧ Fits W (answerLeafComponents n jStar level * answerLeafLength n jStar level) := by
  let J := firstTreeStage n
  let level := serverLeafLevel t b
  let V := logWidth (serverSetupWidth jStar level) n
  have hSetup := server_setup_width_le_all t jStar b
  have hWidth : serverSetupWidth jStar level + serverSetupWidth jStar level ≤ allLeafAnswerWidth t jStar := by
    rw [allLeafAnswerWidth, two_mul]
    exact Nat.add_le_add hSetup hSetup
  have hV : V + V ≤ W := by
    simpa only [V, logWidth, Nat.add_mul] using (logWidth_mono hWidth (le_refl n)).trans hW
  have hVpos : 0 < V := Nat.mul_pos (by unfold serverSetupWidth; omega) (Nat.succ_pos _)
  have hLevel : level < (tree t).height := by
    have hDepth := server_leaf_depth cfg (by omega : 2 ≤ n) ht hJ b
    have hHeight := leaf_depth_le_height (tree t) (leaves t b)
    omega
  obtain ⟨hnV, hlevelV, _⟩ := server_setup_fits_of_comm_le .direct cfg hn ht hJ hComm hLevel hcut
    (show logWidth (serverSetupWidth jStar level) n ≤ V from le_rfl)
  have hA : answerLeafLength n jStar level ≤ n :=
    (level_lengths_le_comm (level := level + 1) cfg (by omega : 2 ≤ n) ht hJ (by omega)).2.trans hComm
  have hC : Fits V (answerLeafComponents n jStar level) := by
    apply (hlevelV level le_rfl).stored.of_le
    change 2 ^ componentBits J jStar (level + 1) ≤ 2 ^ storageBits J jStar level
    unfold storageBits
    exact Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
  have hCount : Fits (V + V) (answerLeafComponents n jStar level * answerLeafLength n jStar level) := by
    have hAV := hnV.of_le (show answerLeafLength n jStar level ≤ 2 * n by omega)
    unfold Fits at hC hAV ⊢
    rw [pow_add]
    exact (Nat.mul_le_mul_left _ hAV.le).trans_lt (Nat.mul_lt_mul_of_pos_right hC (Nat.two_pow_pos V))
  exact ⟨by omega, (hnV.of_le (by omega)).mono (by omega), hCount.mono hV⟩

end DesignPIR.Lib.TreeServers
