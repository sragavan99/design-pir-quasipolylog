import DesignPIR.Lib.TwoServers.PrepDecoderBounds
import DesignPIR.Lib.TwoServers.PairCoordinate
import DesignPIR.Lib.SummariesAlt.ModulusTable
import DesignPIR.Lib.SummariesAlt.TerminalFunctional

/-! # Space and time bounds for the two-server terminal multipliers -/

namespace DesignPIR.Lib.TwoServers

open Summaries SummariesAlt Filter

private theorem stageFieldDegree_le_stagePower {j J : ℕ} (hj : j ≤ J) :
    stageFieldDegree j ≤ 4 * 2 ^ J := by
  have hJ : J + 1 ≤ 2 ^ J := Nat.lt_two_pow_self
  exact Nat.mul_le_mul_left 4 ((Nat.add_le_add_right hj 1).trans hJ)

private theorem terminalArithmeticCapacity_le_stagePower (J : ℕ) :
    terminalArithmeticCapacity J ≤ 4 * (2 ^ J) ^ 2 := by
  have hJ : J + 1 ≤ 2 ^ J := Nat.lt_two_pow_self
  unfold terminalArithmeticCapacity
  rw [pow_two, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hJ)

/-- The degree table, three terminal arithmetic rows, and retained terminal weights
all fit in a quadratic allocation after the geometry decoder. -/
theorem twoPrepTerminalWords_le (J jStar : ℕ) (hj : jStar ≤ J) :
    stageFieldDegree J + 1 + 3 * terminalArithmeticCapacity J + 2 + truncationBlocks J jStar ≤
      (20 * (2 ^ jStar) ^ 2) * truncationBlocks J jStar ^ 2 := by
  let t := 2 ^ J
  let p := 2 ^ jStar
  let d := truncationBlocks J jStar
  have ht : 1 ≤ t := Nat.two_pow_pos _
  have ht2 : t ≤ t ^ 2 := Nat.le_self_pow (by decide) t
  have hd : d ≤ t := Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)
  have hcap : terminalArithmeticCapacity J ≤ 4 * t ^ 2 := terminalArithmeticCapacity_le_stagePower J
  have hm : stageFieldDegree J ≤ 4 * t := stageFieldDegree_le_stagePower le_rfl
  calc
    _ ≤ 20 * t ^ 2 := by omega
    _ = _ := by rw [show t = p * d from twoPow_stage_eq J jStar hj]; ring

private theorem canonicalInterpolationBudget_le_stagePower {j J M : ℕ}
    (hj : j ≤ J) (hM : M ≤ terminalArithmeticCapacity J) :
    canonicalInterpolationBudget j M ≤ 4780 * (2 ^ J) ^ 5 := by
  let t := 2 ^ J
  have ht : 0 < t := Nat.two_pow_pos _
  have ht2 : 1 ≤ t ^ 2 := Nat.pow_pos ht
  have ht25 : t ^ 2 ≤ t ^ 5 := Nat.pow_le_pow_right ht (by decide)
  have hM' : M + 1 ≤ 5 * t ^ 2 := by
    have hcap : terminalArithmeticCapacity J ≤ 4 * t ^ 2 := terminalArithmeticCapacity_le_stagePower J
    omega
  have hs : stageFieldDegree j ≤ 4 * t := stageFieldDegree_le_stagePower hj
  calc
    _ ≤ 43 * (M + 1) ^ 2 * stageFieldDegree j + 30 * (stageFieldDegree j) ^ 2 :=
      canonicalInterpolationBudget_le _ _
    _ ≤ 43 * (5 * t ^ 2) ^ 2 * (4 * t) + 30 * (4 * t) ^ 2 := by gcongr
    _ = 4300 * t ^ 5 + 480 * t ^ 2 := by ring
    _ ≤ 4300 * t ^ 5 + 480 * t ^ 5 :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ ht25) _
    _ = _ := by ring

private theorem loweringPowerValueBudget_le_stagePower {j J m w : ℕ}
    (hj : j ≤ J) (hm : m ≤ 2 * 2 ^ J) (hw : w ≤ 2 * 2 ^ J) :
    loweringPowerValueBudget j m w ≤ 400 * (2 ^ J) ^ 2 := by
  let t := 2 ^ J
  have ht : 1 ≤ t := Nat.two_pow_pos _
  have ht2 : t ≤ t ^ 2 := Nat.le_self_pow (by decide) t
  have hs : stageFieldDegree j ≤ 4 * t := stageFieldDegree_le_stagePower hj
  unfold loweringPowerValueBudget
  calc
    _ ≤ (13 * (2 * t) + 7) + 6 + ((22 * (2 * t) + 26) * (2 * t) + 5) +
          ((2 * t) * (11 * (4 * t) + 14) + 6) := by gcongr
    _ = 176 * t ^ 2 + 106 * t + 24 := by ring
    _ ≤ _ := by change _ ≤ 400 * t ^ 2; omega

private theorem activeLoweringBudget_le_stagePower {j J : ℕ} (hj : j < J) :
    activeLoweringBudget j ≤ 6000 * (2 ^ J) ^ 5 := by
  let t := 2 ^ J
  let m := 2 * (j + 1) - 1
  have ht : 0 < t := Nat.two_pow_pos _
  have hj1 : j + 1 ≤ J := Nat.succ_le_of_lt hj
  have hJ : J + 1 ≤ t := Nat.lt_two_pow_self
  have hm : m ≤ 2 * t := by dsimp [m]; omega
  have hw : lagrangeWidth (j + 1) ≤ 2 * t := by
    unfold lagrangeWidth
    rw [pow_succ, Nat.mul_comm (2 ^ (j + 1))]
    exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right two_pos hj1))
  have hs : stageFieldDegree (j + 1) ≤ 4 * t := stageFieldDegree_le_stagePower hj1
  have hcap : loweringOtherCount (j + 1) m ≤ terminalArithmeticCapacity J := by
    simpa only [loweringOtherCount, loweringNodeCount, Nat.add_comm 1, Nat.add_sub_cancel] using
      loweringOtherCount_le_capacity hj1 (show m ≤ 2 * (j + 1) - 1 from le_rfl)
  have hI : canonicalInterpolationBudget (j + 1) (loweringOtherCount (j + 1) m) ≤ 4780 * t ^ 5 :=
    canonicalInterpolationBudget_le_stagePower hj1 hcap
  have hP : loweringPowerValueBudget (j + 1) m (lagrangeWidth (j + 1)) ≤ 400 * t ^ 2 :=
    loweringPowerValueBudget_le_stagePower hj1 hm hw
  have ht15 : t ≤ t ^ 5 := Nat.le_self_pow (by decide) t
  have ht25 : t ^ 2 ≤ t ^ 5 := Nat.pow_le_pow_right ht (by decide)
  change 24 + canonicalInterpolationBudget (j + 1) (loweringOtherCount (j + 1) m) + 17 +
    loweringPowerValueBudget (j + 1) m (lagrangeWidth (j + 1)) + (22 * stageFieldDegree (j + 1) + 13) ≤
      6000 * t ^ 5
  omega

private theorem terminalChildBudget_le_stagePower {j J : ℕ} (hj : j < J) :
    terminalChildStepBudget (stageLoweringProductBudget activeLoweringBudget) j + 19 ≤
      12000 * (2 ^ J) ^ 6 := by
  let t := 2 ^ J
  have ht : 0 < t := Nat.two_pow_pos _
  have hJ : J + 1 ≤ t := Nat.lt_two_pow_self
  have hjt : j ≤ t := by omega
  have hS : stageLoweringProductBudget activeLoweringBudget j ≤ t * (6000 * t ^ 5 + 10) + 6 := by
    unfold stageLoweringProductBudget
    have hb : activeLoweringBudget j ≤ 6000 * t ^ 5 := activeLoweringBudget_le_stagePower hj
    gcongr
  have hI : canonicalInterpolationBudget j (childOtherCount j) ≤ 4780 * t ^ 5 :=
    canonicalInterpolationBudget_le_stagePower hj.le (childOtherCount_le_capacity hj)
  have hD : stageFieldDegree (j + 1) ≤ 4 * t := stageFieldDegree_le_stagePower (Nat.succ_le_of_lt hj)
  have ht16 : t ≤ t ^ 6 := Nat.le_self_pow (by decide) t
  have ht56 : t ^ 5 ≤ t ^ 6 := Nat.pow_le_pow_right ht (by decide)
  rw [show t * (6000 * t ^ 5 + 10) + 6 = 6000 * t ^ 6 + 10 * t + 6 by ring] at hS
  unfold terminalChildStepBudget
  change _ ≤ 12000 * t ^ 6
  omega

/-- The work bound for the arithmetic of the entire terminal-weight row. -/
theorem terminalWeightArraySteps_le_blocks (J jStar : ℕ) (hj : jStar ≤ J) :
    2 ^ (J - jStar) * (decodedTerminalFunctionalBudget jStar (J - jStar) + 10) + 4 ≤
      (12019 * (2 ^ jStar) ^ 8) * truncationBlocks J jStar ^ 8 := by
  let t := 2 ^ J
  let p := 2 ^ jStar
  let depth := J - jStar
  let d := truncationBlocks J jStar
  have ht : 0 < t := Nat.two_pow_pos _
  have hJ : J + 1 ≤ t := Nat.lt_two_pow_self
  have hd : d ≤ t := Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)
  have hdepth : depth ≤ t := (Nat.sub_le _ _).trans ((Nat.le_add_right _ 1).trans hJ)
  have hfun : decodedTerminalFunctionalBudget jStar depth ≤ depth * (12000 * t ^ 6) + 5 := by
    apply decodedTerminalFunctionalBudget_le
    intro j hj'
    rw [show jStar + depth = J from Nat.add_sub_of_le hj] at hj'
    exact terminalChildBudget_le_stagePower hj'
  change d * (decodedTerminalFunctionalBudget jStar depth + 10) + 4 ≤ _
  calc
    _ ≤ t * (t * (12000 * t ^ 6) + 5 + 10) + 4 :=
      Nat.add_le_add_right (Nat.mul_le_mul hd
        (Nat.add_le_add_right (hfun.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hdepth) _)) _)) _
    _ = 12000 * t ^ 8 + 15 * t + 4 := by ring
    _ ≤ 12019 * t ^ 8 := by
      have ht8 : t ≤ t ^ 8 := Nat.le_self_pow (by decide) t
      omega
    _ = _ := by rw [show t = p * d from twoPow_stage_eq J jStar hj]; ring

/-- The search for all primitive moduli through the root degree is also polynomial
in the terminal count, since the field degree is linear in the root stage. -/
theorem modulusTableTime_le_blocks (J jStar : ℕ) (hj : jStar ≤ J) :
    modulusTableTime (stageFieldDegree J) ≤
      (10300 * (2 ^ jStar) ^ 9) * truncationBlocks J jStar ^ 9 := by
  let t := 2 ^ J
  let p := 2 ^ jStar
  let d := truncationBlocks J jStar
  have ht : 0 < t := Nat.two_pow_pos _
  have hstage : stageFieldDegree J ≤ 4 * t := stageFieldDegree_le_stagePower le_rfl
  have hpow : 2 ^ stageFieldDegree J = (2 * t) ^ 4 := by
    rw [stageFieldDegree, Nat.mul_comm 4, pow_mul,
      show 2 ^ (J + 1) = 2 * t by simp only [t, pow_succ, Nat.mul_comm]]
  unfold modulusTableTime
  rw [hpow]
  calc
    _ ≤ 4 * t * (10 * (((2 * t) ^ 4) ^ 2) + 13) + 4 := by gcongr
    _ = 10240 * t ^ 9 + 52 * t + 4 := by ring
    _ ≤ 10300 * t ^ 9 := by
      have ht9 : t ≤ t ^ 9 := Nat.le_self_pow (by decide) t
      omega
    _ = _ := by rw [show t = p * d from twoPow_stage_eq J jStar hj]; ring

/-- Checking and ranking the shared and answer coordinates only costs a quadratic
number of steps in the number of terminals. -/
theorem pairCoordinateSteps_le_blocks (J jStar : ℕ) (hj : jStar ≤ J) :
    pairCoordinateSteps J ≤ (130 * (2 ^ jStar) ^ 2) * truncationBlocks J jStar ^ 2 := by
  let t := 2 ^ J
  let p := 2 ^ jStar
  let d := truncationBlocks J jStar
  have ht : 1 ≤ t := Nat.two_pow_pos _
  have ht2 : t ≤ t ^ 2 := Nat.le_self_pow (by decide) t
  have hJ : J ≤ t := Nat.lt_two_pow_self.le
  have hw : lagrangeWidth J ≤ 2 * t := by
    unfold lagrangeWidth
    rw [pow_succ, Nat.mul_comm (2 ^ J) 2]
    exact Nat.sub_le _ _
  unfold pairCoordinateSteps
  calc
    _ ≤ 16 * (2 * t) + 13 + ((2 * t) * (6 * t + 14) + 9 * t + 23) + 10 := by gcongr
    _ = 12 * t ^ 2 + 69 * t + 46 := by ring
    _ ≤ 130 * t ^ 2 := by omega
    _ = _ := by rw [show t = p * d from twoPow_stage_eq J jStar hj]; ring

/-- The prepared degree table and terminal multipliers, together with a fixed
instruction allowance and the candidate coordinate routine, fit the per-region budget. -/
theorem eventually_twoPrepDecoderSteps_le_region_with_weights (jStar setup : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let J := firstTreeStage n
      let depth := J - jStar
      readPathBudget jStar depth + emitPathGeometryBudget jStar depth +
        (modulusTableTime (stageFieldDegree J) +
          (2 ^ depth * (decodedTerminalFunctionalBudget jStar depth + 10) + 4) +
          pairCoordinateSteps J + setup) ≤
        prepRegionBits n jStar := by
  let p := 2 ^ jStar
  let A := 12019 * p ^ 8
  let B := 10300 * p ^ 9
  let R := 130 * p ^ 2
  filter_upwards [eventually_twoPrepDecoderSteps_le_region jStar (B + A + R + setup) 9,
    DepirT.tendsto_firstTreeStage.eventually_ge_atTop jStar] with n hbudget hj
  let J := firstTreeStage n
  let depth := J - jStar
  let d := truncationBlocks J jStar
  have hd : 0 < d := Nat.two_pow_pos _
  have hM := modulusTableTime_le_blocks J jStar hj
  have hT := terminalWeightArraySteps_le_blocks J jStar hj
  have hR : pairCoordinateSteps J ≤ R * d ^ 9 := (pairCoordinateSteps_le_blocks J jStar hj).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd (by decide)))
  change modulusTableTime (stageFieldDegree J) ≤ B * d ^ 9 at hM
  change 2 ^ depth * (decodedTerminalFunctionalBudget jStar depth + 10) + 4 ≤ A * d ^ 8 at hT
  have h8 : d ^ 8 ≤ d ^ 9 := Nat.pow_le_pow_right hd (by decide)
  have hs : setup ≤ setup * d ^ 9 := Nat.le_mul_of_pos_right _ (Nat.pow_pos hd)
  change readPathBudget jStar depth + emitPathGeometryBudget jStar depth + _ ≤ _
  refine le_trans (Nat.add_le_add_left ?_ _) hbudget
  simp only [Nat.add_mul]
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add hM (hT.trans (Nat.mul_le_mul_left _ h8))) hR) hs

end DesignPIR.Lib.TwoServers
