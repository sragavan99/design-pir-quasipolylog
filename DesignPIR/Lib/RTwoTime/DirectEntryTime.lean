import DesignPIR.Lib.TwoServers.SummaryBounds
import DesignPIR.Lib.RTwoTime.DirectEntryLevels

/-! Stage-power budgets for the two-word entry traversal. -/

namespace DesignPIR.Lib.RTwoTime

open Summaries SummariesAlt

open private branch_le_stage_cube one_le_stage_cube stage_le_cube entry_calls_le_stage_pow
  stageBound_poly stageBound_mul stageBound_const stageBound_add stageBound_mono
  from DesignPIR.Lib.TwoServers.SummaryBounds

/-- The traversal charges at most three state changes per level and query leaf.
The initialization and loop-body allowances can both use a fixed stage power. -/
theorem directEntryTraversalBudget_le_stage_pow {J jStar start step Cstart Cstep m : ℕ}
    (hJ : 1 ≤ J) (hStage : jStar ≤ J)
    (hStart : start + 2 ≤ 2 ^ (Cstart * J ^ m))
    (hStep : step + 2 ≤ 2 ^ (Cstep * J ^ m)) :
    start + (3 * ((J - jStar) + loweringCount jStar (J - jStar)) + 1) *
      (2 * J) ^ (J ^ 2 / 2) * (step + 2) + 2 ≤
      2 ^ ((Cstart + Cstep + 9) * J ^ max 3 m) := by
  let branch := (J - jStar) + loweringCount jStar (J - jStar)
  let calls := (2 * J) ^ (J ^ 2 / 2)
  let stagePower := J ^ max 3 m
  have hBranch : branch ≤ 2 * J ^ 3 := branch_le_stage_cube hJ hStage
  have hCube := one_le_stage_cube hJ
  have hRows : 3 * branch + 1 ≤ 2 ^ (6 * J ^ 3) :=
    stageBound_poly (k := 3) (m := 3) hJ (show 7 ≤ 2 ^ 3 by decide) (by omega)
  have hCount : (3 * branch + 1) * calls ≤ 2 ^ (8 * J ^ 3) :=
    stageBound_mul hRows (entry_calls_le_stage_pow hJ)
  have hM : J ^ m ≤ stagePower := Nat.pow_le_pow_right hJ (le_max_right _ _)
  have hThree : J ^ 3 ≤ stagePower := Nat.pow_le_pow_right hJ (le_max_left _ _)
  have hInit : start + 2 ≤ 2 ^ ((Cstart + Cstep + 8) * stagePower) := by
    apply hStart.trans
    exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul (by omega) hM)
  have hRun : (3 * branch + 1) * calls * (step + 2) ≤ 2 ^ ((Cstart + Cstep + 8) * stagePower) := by
    calc
      _ ≤ 2 ^ (8 * stagePower) * 2 ^ ((Cstart + Cstep) * stagePower) :=
        Nat.mul_le_mul (hCount.trans (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left 8 hThree)))
          (hStep.trans (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul (Nat.le_add_left _ _) hM)))
      _ = _ := by
        rw [← pow_add, ← Nat.add_mul, show 8 + (Cstart + Cstep) = Cstart + Cstep + 8 by omega]
  have hPos : 1 ≤ stagePower := Nat.one_le_pow _ _ hJ
  change start + (3 * branch + 1) * calls * (step + 2) + 2 ≤
    2 ^ ((Cstart + Cstep + 9) * stagePower)
  calc
    _ = start + 2 + (3 * branch + 1) * calls * (step + 2) := by omega
    _ ≤ 2 ^ ((Cstart + Cstep + 8) * stagePower) + 2 ^ ((Cstart + Cstep + 8) * stagePower) :=
      Nat.add_le_add hInit hRun
    _ = 2 ^ ((Cstart + Cstep + 8) * stagePower + 1) := by rw [pow_succ]; omega
    _ ≤ _ := Nat.pow_le_pow_right two_pos (by
      have h : (Cstart + Cstep + 9) * stagePower = (Cstart + Cstep + 8) * stagePower + stagePower := by ring
      rw [h]
      exact Nat.add_le_add_left hPos _)

/-- Staging the root and child descriptors, including fixed setup operations,
fits a cubic stage-power allowance. -/
theorem directEntryLevelsWithOverhead_le_stage_pow {J jStar overhead : ℕ}
    (hJ : 1 ≤ J) (hStage : jStar < J) (hOverhead : overhead ≤ 100) :
    directEntryLevelsTime jStar (J - jStar - 1) + overhead ≤ 2 ^ (11 * J ^ 3) := by
  let d := J - jStar - 1
  have hTop : jStar + d + 1 = J := by dsimp [d]; omega
  have hDepth : d ≤ J := by omega
  have hCount : d + 1 ≤ J := by omega
  have hStageCount : jStar + d ≤ J := by omega
  have hProduct := Nat.mul_le_mul (show 40 * J + 60 ≤ 100 * J by omega) hDepth
  have hSquare : 1 ≤ J ^ 2 := Nat.one_le_pow _ _ hJ
  have hLinear : J ≤ J ^ 2 := by
    simpa only [pow_one] using (Nat.pow_le_pow_right hJ (show 1 ≤ 2 by decide))
  change directEntryLevelsTime jStar d + overhead ≤ _
  unfold directEntryLevelsTime
  rw [entry_levels_cost_eq, hTop]
  apply stageBound_poly (k := 9) (m := 2) hJ (show 381 ≤ 2 ^ 9 by decide)
  nlinarith only [hProduct, hSquare, hLinear, hCount, hStageCount, hOverhead]

/-- The two-word rotation and descriptor step fit a fixed cubic exponent. -/
theorem directEntryWideStepWithOverhead_le_stage_pow {J : ℕ} (hJ : 1 ≤ J) :
    (17 * lagrangeWidth J + 8 * (J + 1) + 180) + 2 ≤ 2 ^ (10 * J ^ 3) := by
  have hCube := one_le_stage_cube hJ
  have hWidth : lagrangeWidth J ≤ 2 ^ (2 * J ^ 3) :=
    (Nat.sub_le ..).trans (Nat.pow_le_pow_right two_pos (by
      have := stage_le_cube hJ
      omega))
  have hRotation : 17 * lagrangeWidth J ≤ 2 ^ (7 * J ^ 3) :=
    stageBound_mul (stageBound_const hJ (show 17 ≤ 2 ^ 5 by decide)) hWidth
  have hRest : 8 * (J + 1) + 182 ≤ 2 ^ (9 * J ^ 3) :=
    stageBound_poly (k := 8) (m := 1) hJ (show 198 ≤ 2 ^ 8 by decide) (by
      simp only [pow_one]
      omega)
  have h := stageBound_add hJ (stageBound_mono hRotation (by decide : 7 ≤ 9)) hRest
  omega

end DesignPIR.Lib.RTwoTime
