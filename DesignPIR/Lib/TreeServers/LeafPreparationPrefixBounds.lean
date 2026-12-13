import DesignPIR.Lib.TreeServers.LeafPreparationPrefix

/-! Uniform word, scratch, and time bounds for shared leaf preparation. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM Filter RamKit Summaries SummariesAlt TwoServers

/-- A fixed multiplier for the padded component, field words, and ancestor shifts. -/
def leafPreparationWidth (jStar level : ℕ) : ℕ :=
  max 5 (max (storageWidth jStar level) (2 ^ (level + 1)))

theorem leaf_preparation_width_fits {n jStar level W : ℕ} (hn : 2 ≤ n)
    (hStage : (level + 1) * jStar < firstTreeStage n)
    (hW : logWidth (leafPreparationWidth jStar level) n ≤ W) :
    let J := firstTreeStage n
    Fits W J ∧ Fits W (answerLeafComponents n jStar level) ∧
      lagrangeWidth J < W ∧ stageFieldDegree J < W ∧
      ∀ i : Fin (level + 1), Fits W (alphabetBits jStar i.val * lagrangeWidth (J - i.val * jStar)) := by
  let J := firstTreeStage n
  let k := leafPreparationWidth jStar level
  have hFive : logWidth 5 n ≤ W := (logWidth_mono (le_max_left ..) le_rfl).trans hW
  obtain ⟨hField, hLagrange⟩ := prepDecoder_width hn hFive
  have hW1 : Nat.log 2 n + 1 ≤ W := by
    unfold logWidth at hFive
    omega
  have hJFit : Fits W J :=
    (Nat.lt_two_pow_self.trans_le (stage_power_le_log_succ hn)).trans_le hW1 |>.trans Nat.lt_two_pow_self
  have hStorage : storageWidth jStar level ≤ k := (le_max_left ..).trans (le_max_right 5 _)
  have hStore := stored_length_fits (jStar := jStar) (level := level) hn ((logWidth_mono hStorage le_rfl).trans hW)
  refine ⟨hJFit, hStore.of_le ?_, hLagrange, hField, ?_⟩
  · exact Nat.pow_le_pow_right two_pos (Nat.le_add_right ..)
  · intro i
    have hI : i.val ≤ level := Nat.le_of_lt_succ i.isLt
    have hTop : i.val * jStar ≤ J := (Nat.mul_le_mul_right jStar i.isLt.le).trans hStage.le
    have hShiftWidth : 2 ^ (level + 1) ≤ k := (le_max_right ..).trans (le_max_right 5 _)
    exact (inverse_ancestor_word_width_at_log hn hI hTop
      ((logWidth_mono hShiftWidth le_rfl).trans hW)).trans_lt Nat.lt_two_pow_self

private theorem leaf_preparation_power_le {K m J level : ℕ} (hJ : 1 ≤ J) :
    ((K * (2 ^ J) ^ m : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (((K + m : ℕ) : ℝ) * (J : ℝ) ^ (2 * level + 3)) := by
  have hNum : K * (2 ^ J) ^ m ≤ 2 ^ (K + J * m) := by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le le_rfl
  have hJR : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hPower : (J : ℝ) ≤ (J : ℝ) ^ (2 * level + 3) := by
    simpa only [pow_one] using pow_le_pow_right₀ hJR (show 1 ≤ 2 * level + 3 by omega)
  have hPowerOne : 1 ≤ (J : ℝ) ^ (2 * level + 3) := hJR.trans hPower
  calc
    _ ≤ ((2 ^ (K + J * m) : ℕ) : ℝ) := by exact_mod_cast hNum
    _ = (2 : ℝ) ^ ((K : ℝ) + (J : ℝ) * (m : ℝ)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      push_cast
      rfl
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le one_le_two
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_left hPowerOne (Nat.cast_nonneg (α := ℝ) K),
        mul_le_mul_of_nonneg_right hPower (Nat.cast_nonneg (α := ℝ) m)]

/-- Both modulus and component buffers fit the common slice width at every leaf. -/
theorem eventually_leaf_preparation_prefix_room (maxDepth : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let J := firstTreeStage n
      let M := answerScratchSliceCount maxDepth
      M ≤ n ∧ J + 1 ≤ n / M ∧
        ∀ level ≤ maxDepth, ∀ H jStar,
          prepComponentWorkspaceEnd H J jStar (level + 1) ≤ H + n / M := by
  let M := answerScratchSliceCount maxDepth
  let K := 47 * (maxDepth + 2)
  have hM : 0 < M := by unfold M answerScratchSliceCount; omega
  filter_upwards [eventually_answer_scratch_slice_room hM,
    eventually_level_factor_le 1 ((K + 2 : ℕ) : ℝ) (δ := 1 / 2) (by norm_num),
    DepirT.tendsto_firstTreeStage.eventually_ge_atTop 1] with n hRoom hFactor hJ
  let J := firstTreeStage n
  have hBudget : K * (2 ^ J) ^ 2 ≤ n / M := hRoom.2 _ <|
    (leaf_preparation_power_le (K := K) (m := 2) (level := 0) hJ).trans (hFactor (0 : Fin 1))
  have hSize : J + 1 ≤ K * (2 ^ J) ^ 2 :=
    (Nat.lt_two_pow_self.trans_le (Nat.le_self_pow (by decide) _)).trans_le
      (Nat.le_mul_of_pos_left _ (by dsimp [K]; omega))
  refine ⟨hRoom.1, hSize.trans hBudget, ?_⟩
  intro level hLevel H jStar
  exact (prep_component_workspace_le H J jStar (level + 1)).trans
    (Nat.add_le_add_left ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 47 (by omega : level + 2 ≤ maxDepth + 2))).trans hBudget) H)

/-- An upper bound for the capped geometry reader at every ancestor. -/
def leafPreparationAncestorTime (J : ℕ) : ℕ := 2300 * (2 ^ J) ^ 4

theorem leaf_preparation_ancestor_time_le {J jStar count : ℕ} (hStage : count * jStar ≤ J) (i : Fin count) :
    11 + (22 + readComponentGeometryTime jStar (J - i.val * jStar - jStar) +
      (6 * lagrangeWidth (J - i.val * jStar) + 24)) ≤ leafPreparationAncestorTime J := by
  apply canonical_prep_path_time_le (Nat.sub_le ..)
  have hStep := (Nat.mul_le_mul_right jStar (Nat.succ_le_of_lt i.isLt)).trans hStage
  rw [Nat.succ_mul] at hStep
  omega

theorem leaf_preparation_prefix_time_le {J level : ℕ} (hJ : 1 ≤ J) :
    let count := level + 1
    (leafPreparationPrefixTime J count (leafPreparationAncestorTime J) : ℝ) ≤
      (2 : ℝ) ^ (((10409 + componentDecodeTime count + 2303 * count : ℕ) : ℝ) *
        (J : ℝ) ^ (2 * level + 3)) := by
  let count := level + 1
  let K := 10400 + componentDecodeTime count + 2303 * count
  let v := 2 ^ J
  have hv : 0 < v := Nat.two_pow_pos _
  have hV : v ≤ v ^ 9 := Nat.le_self_pow (by decide) _
  have hV4 : v ^ 4 ≤ v ^ 9 := Nat.pow_le_pow_right hv (by decide)
  have hV1 : 1 ≤ v ^ 9 := Nat.pow_pos hv
  have hStage : J + 1 ≤ v := Nat.lt_two_pow_self
  have hModuli : modulusTableTime (stageFieldDegree J) ≤ 10300 * v ^ 9 := by
    simpa [truncationBlocks, v] using modulusTableTime_le_blocks J 0 (Nat.zero_le J)
  have hStageTable : stageModulusTableTime (J + 1) ≤ 14 * v ^ 9 := by
    have h := hStage.trans hV
    unfold stageModulusTableTime
    omega
  have hTime : leafPreparationPrefixTime J count (leafPreparationAncestorTime J) ≤ K * v ^ 9 := by
    have hExtra : 65 + componentDecodeTime count + 3 * count ≤
        (65 + componentDecodeTime count + 3 * count) * v ^ 9 := Nat.le_mul_of_pos_right _ hV1
    have hPaths := Nat.mul_le_mul_left (2300 * count) hV4
    calc
      _ = (65 + componentDecodeTime count + 3 * count) + (2300 * count) * v ^ 4 +
          modulusTableTime (stageFieldDegree J) + stageModulusTableTime (J + 1) := by
        unfold leafPreparationPrefixTime leafPreparationAncestorTime
        dsimp only [v]
        ring
      _ ≤ _ := by
        calc
          _ ≤ (65 + componentDecodeTime count + 3 * count) * v ^ 9 + (2300 * count) * v ^ 9 +
              10300 * v ^ 9 + 14 * v ^ 9 :=
            Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hExtra hPaths) hModuli) hStageTable
          _ = (10379 + componentDecodeTime count + 2303 * count) * v ^ 9 := by ring
          _ ≤ K * v ^ 9 := Nat.mul_le_mul_right _ (by dsimp [K]; omega)
  have hCoefficient : K + 9 = 10409 + componentDecodeTime count + 2303 * count := by
    dsimp only [K]
    omega
  exact (Nat.cast_le.mpr hTime).trans <| by
    simpa only [hCoefficient] using leaf_preparation_power_le (K := K) (m := 9) (level := level) hJ

end DesignPIR.Lib.TreeServers
