import DesignPIR.Lib.TwoBuild.Construction

/-! # The least truncation stage as a function of the exponent parameter -/

namespace DesignPIR.Lib.TwoBuild

open Filter

/-- The paper's cutoff condition for two servers. -/
def stageCondition (ε : ℝ) : Set ℕ :=
  {j | 1 ≤ j ∧ (truncationConstant j : ℝ) + 2 * j + 3 ≤ ε * 2 ^ j}

/-- The least positive stage satisfying the cutoff condition. -/
noncomputable def leastStage (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) : ℕ :=
  ((DepirTwo.exists_least_stage.choose_spec).2 ε hε hε₁).choose

theorem leastStage_spec (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    IsLeast (stageCondition ε) (leastStage ε hε hε₁) :=
  ((DepirTwo.exists_least_stage.choose_spec).2 ε hε hε₁).choose_spec.1

theorem leastStage_pos (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    1 ≤ leastStage ε hε hε₁ :=
  (leastStage_spec ε hε hε₁).1.1

/-- An absolute exponent coefficient bounds the storage exponent at the fixed stage. -/
theorem storageExponent_le_at_leastStage :
    ∃ C : ℝ, ∀ ε : ℝ, ∀ (hε : 0 < ε) (hε₁ : ε ≤ 1),
      DepirTwo.storageExponent ε (leastStage ε hε hε₁) ≤
        (2 : ℝ) ^ (C * Real.logb 2 (2 / ε) ^ 3) := by
  obtain ⟨C, hbound⟩ := DepirTwo.exists_storageExponent_bound
  refine ⟨C, fun ε hε hε₁ => ?_⟩
  obtain ⟨j, hj, hexp⟩ := hbound ε hε hε₁
  rw [(leastStage_spec ε hε hε₁).unique hj]
  exact hexp

/-- The concrete two-server family with the cutoff fixed by the exponent. -/
noncomputable def twoScheme (truncation : Legacy.Statements.prop_truncation) (ε : ℝ)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (n : ℕ) : PreprocessedPIRScheme n 2 :=
  scheme truncation n (leastStage ε hε hε₁) (leastStage_pos ε hε hε₁)

/-- Any fixed stage is eventually below the starting tower stage. -/
theorem eventually_lt_firstTreeStage (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, j < firstTreeStage n :=
  DepirT.tendsto_firstTreeStage.eventually (eventually_ge_atTop (j + 1))

end DesignPIR.Lib.TwoBuild
