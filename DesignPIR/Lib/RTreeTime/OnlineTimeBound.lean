import DesignPIR.Lib.RTreeTime.OnlineStart
import DesignPIR.Lib.TreeServers.AnswerBounds
import DesignPIR.Lib.TreeServers.CanonicalLeafPreparationBounds
import DesignPIR.Lib.TreeServers.RecursiveSelectorCostBounds

/-! Uniform time for the relocated common-input online answer. -/

namespace DesignPIR.Lib.RTreeTime

open RTimingFacts TreeBuild TreeServers Finset

private theorem online_rpow_coefficient_mono {A B P : ℝ} (hP : 0 ≤ P) (hAB : A ≤ B) :
    (2 : ℝ) ^ (A * P) ≤ (2 : ℝ) ^ (B * P) :=
  Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_right hAB hP)

private theorem nat_factor_le_level_exp (c : ℕ) {P : ℝ} (hP : 1 ≤ P) :
    (c : ℝ) ≤ (2 : ℝ) ^ ((c : ℝ) * P) := by
  calc
    (c : ℝ) ≤ (2 : ℝ) ^ c := by exact_mod_cast Nat.lt_two_pow_self.le
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two
        (le_mul_of_one_le_right (Nat.cast_nonneg _) hP)

private def scalarTimeCoefficient (t : ℕ) (C : ℝ) : ℝ :=
  let K := max (max C (canonicalLeafPrefixTimeCoefficient t : ℝ)) 8
  max (K + 3) 1 + 5 + 4

private theorem common_scalar_time_le {J j jStar t T : ℕ} (C : ℝ)
    (b : Fin (t + 1)) (hJ : 1 ≤ J) (hj : j ≤ J) :
    let level := treeParentLevel b
    let P : ℝ := (J : ℝ) ^ (2 * level + 3)
    let Tprep := leafPreparationPrefixTime J (level + 1) (leafPreparationAncestorTime J) + (T + 8) + 3
    let Tscalar := 4 * (2 + Tprep) + (9 * truncationBlocks j jStar + 22) + 3
    (T : ℝ) ≤ (2 : ℝ) ^ (C * P) →
    (Tscalar : ℝ) ≤ (2 : ℝ) ^ (scalarTimeCoefficient t C * P) := by
  intro level P Tprep Tscalar hT
  let K := max (max C (canonicalLeafPrefixTimeCoefficient t : ℝ)) 8
  have hJR : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hP : 1 ≤ P := one_le_pow₀ hJR
  have hP₀ : 0 ≤ P := zero_le_one.trans hP
  have hK8 : (8 : ℝ) ≤ K := le_max_right ..
  have hKB : (canonicalLeafPrefixTimeCoefficient t : ℝ) ≤ K :=
    (le_max_right ..).trans (le_max_left ..)
  have hKC : C ≤ K := (le_max_left ..).trans (le_max_left ..)
  have hPrefix := (canonical_leaf_prefix_time_le hJ b).trans (online_rpow_coefficient_mono hP₀ hKB)
  have hPrep : (Tprep : ℝ) ≤ (2 : ℝ) ^ ((K + 3) * P) :=
    canonical_leaf_preparation_time_le hJ ((by norm_num : (0 : ℝ) ≤ 8).trans hK8) hPrefix
      (hT.trans (online_rpow_coefficient_mono hP₀ hKC))
      (by exact (nat_factor_le_level_exp 8 hP).trans (online_rpow_coefficient_mono hP₀ hK8))
  let D := max (K + 3) 1 + 5
  have hCb := online_leaf_callback_time_le (j := j) (jStar := jStar)
    (level := level) (K + 3) hJ hj hPrep
  have hWork : Tscalar ≤ 4 * (Tprep + (8 * truncationBlocks j jStar + 17) + 5) := by
    dsimp only [Tscalar]
    omega
  have hFour : (4 : ℝ) ≤ (2 : ℝ) ^ ((4 : ℝ) * P) := nat_factor_le_level_exp 4 hP
  calc
    (Tscalar : ℝ) ≤ 4 * ((Tprep + (8 * truncationBlocks j jStar + 17) + 5 : ℕ) : ℝ) := by
      exact_mod_cast hWork
    _ ≤ (2 : ℝ) ^ ((4 : ℝ) * P) * (2 : ℝ) ^ (D * P) :=
      mul_le_mul hFour hCb (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (scalarTimeCoefficient t C * P) := by
      rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
      congr 1
      unfold D scalarTimeCoefficient K
      ring

private def onlineTimeFactor (t : ℕ) : ℕ :=
  (∑ b : Fin (t + 1), onlineLeafOffsetsTime (treeLeafOffsetLevels b)) + 100

private theorem common_answer_time_le_scaled {n jStar t Tscalar : ℕ} (b : Fin (t + 1)) :
    let level := treeParentLevel b
    3 * b.val + 6 + onlineLeafStartTime n jStar b +
        answerLeafComponents n jStar level * answerLeafLength n jStar level * (Tscalar + 38) +
        2 + 2 + 1 ≤
      onlineTimeFactor t * answerTreeTime n jStar t b Tscalar := by
  intro level
  let K := onlineTimeFactor t
  let setup := serverSetupTime n jStar level
  let offsetTime := onlineLeafOffsetsTime (treeLeafOffsetLevels b)
  let count := answerLeafComponents n jStar level * answerLeafLength n jStar level
  have hK : 100 ≤ K := Nat.le_add_left .. 
  have hOffset : offsetTime + 100 ≤ K := by
    apply Nat.add_le_add_right
    exact single_le_sum (f := fun b : Fin (t + 1) => onlineLeafOffsetsTime (treeLeafOffsetLevels b))
      (fun _ _ => Nat.zero_le _) (mem_univ b)
  have hFive : 5 ≤ K := by omega
  have hDispatch : 3 * b.val ≤ K * (3 * b.val) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hSetup : 5 * setup ≤ K * setup := Nat.mul_le_mul_right setup hFive
  have hExtra : offsetTime + 81 ≤ K * 22 := by
    have h := Nat.le_mul_of_pos_right K (by decide : 0 < 22)
    omega
  have hFold : count * (Tscalar + 38) ≤ K * (count * (Tscalar + 11)) := by
    calc
      _ ≤ count * (4 * (Tscalar + 11)) := Nat.mul_le_mul_left count (by omega)
      _ = 4 * (count * (Tscalar + 11)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hLegacy : answerTreeTime n jStar t b Tscalar =
      3 * b.val + setup + 22 + count * (Tscalar + 11) := by
    unfold answerTreeTime answerLeafTime count setup level treeParentLevel serverLeafLevel
    omega
  have hStart : onlineLeafStartTime n jStar b = 5 * setup + offsetTime + 70 := by
    unfold onlineLeafStartTime onlineGapStartTime setup level offsetTime
    omega
  have hScale : K * (3 * b.val + setup + 22 + count * (Tscalar + 11)) =
      K * (3 * b.val) + K * setup + K * 22 + K * (count * (Tscalar + 11)) := by ring
  change 3 * b.val + 6 + onlineLeafStartTime n jStar b + count * (Tscalar + 38) + 2 + 2 + 1 ≤
    K * answerTreeTime n jStar t b Tscalar
  rw [hStart, hLegacy, hScale]
  omega

/-- The compiled common-input online branch, including its final halt, fits a
uniform level-dependent allowance once the occupied callback has that bound. -/
theorem online_common_answer_time_le (hcounts : Statements.lem_depir_counts)
    {t jStar : ℕ} (ht : 2 ≤ t) (hStar : 1 ≤ jStar) (C : ℝ) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ n, Nat.clog 2 (t + 1) * jStar < firstTreeStage n →
      ∀ (b : Fin (t + 1)) (j T : ℕ), j ≤ firstTreeStage n →
      let J := firstTreeStage n
      let level := treeParentLevel b
      let Tprep := leafPreparationPrefixTime J (level + 1) (leafPreparationAncestorTime J) + (T + 8) + 3
      let Tscalar := 4 * (2 + Tprep) + (9 * truncationBlocks j jStar + 22) + 3
      (T : ℝ) ≤ (2 : ℝ) ^ (C * (J : ℝ) ^ (2 * level + 3)) →
      3 * b.val + 6 + onlineLeafStartTime n jStar b +
        answerLeafComponents n jStar level * answerLeafLength n jStar level * (Tscalar + 38) +
        2 + 2 + 1 ≤ onlineTreeAllowance C' n jStar level := by
  obtain ⟨D, hD⟩ := online_answer_tree_time_le hcounts ht hStar (scalarTimeCoefficient t C)
  let K := onlineTimeFactor t
  let C' := (K : ℝ) + max D 1
  refine ⟨C', by dsimp [C']; linarith [Nat.cast_nonneg (α := ℝ) K, le_max_right D 1], ?_⟩
  intro n hStage b j T hj J level Tprep Tscalar hT
  let P : ℝ := (J : ℝ) ^ (2 * level + 3)
  let cap := (depirLevelBounds J jStar (level + 1)).componentCount
  have hJ : 1 ≤ J := by dsimp [J]; omega
  have hJR : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hP : 1 ≤ P := one_le_pow₀ hJR
  have hP₀ := zero_le_one.trans hP
  have hScalar : (Tscalar : ℝ) ≤ (2 : ℝ) ^ (scalarTimeCoefficient t C * P) :=
    common_scalar_time_le C b hJ hj hT
  have hOld := hD n hStage b Tscalar hScalar
  have hScaled : K * answerTreeTime n jStar t b Tscalar ≤ onlineTreeAllowance C' n jStar level := by
    have hBound : (answerTreeTime n jStar t b Tscalar : ℝ) ≤
        (cap : ℝ) * (2 : ℝ) ^ (D * P) :=
      (Nat.cast_le.mpr hOld).trans (Nat.floor_le (by positivity))
    rw [onlineTreeAllowance, Nat.le_floor_iff (by positivity), Nat.cast_mul]
    change (K : ℝ) * (answerTreeTime n jStar t b Tscalar : ℝ) ≤ (cap : ℝ) * (2 : ℝ) ^ (C' * P)
    calc
      _ ≤ (K : ℝ) * ((cap : ℝ) * (2 : ℝ) ^ (D * P)) :=
        mul_le_mul_of_nonneg_left hBound (by positivity)
      _ ≤ (2 : ℝ) ^ ((K : ℝ) * P) * ((cap : ℝ) * (2 : ℝ) ^ (max D 1 * P)) :=
        mul_le_mul (nat_factor_le_level_exp K hP)
          (mul_le_mul_of_nonneg_left (online_rpow_coefficient_mono hP₀ (le_max_left ..)) (by positivity))
          (by positivity) (by positivity)
      _ = _ := by
        rw [show (2 : ℝ) ^ ((K : ℝ) * P) * ((cap : ℝ) * (2 : ℝ) ^ (max D 1 * P)) =
          (cap : ℝ) * ((2 : ℝ) ^ ((K : ℝ) * P) * (2 : ℝ) ^ (max D 1 * P)) by ring,
          ← Real.rpow_add (by norm_num : 0 < (2 : ℝ)), show C' * P = (K : ℝ) * P + max D 1 * P by
            unfold C'; ring]
  exact (common_answer_time_le_scaled b).trans hScaled

end DesignPIR.Lib.RTreeTime
