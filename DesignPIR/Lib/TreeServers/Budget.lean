import DesignPIR.Lib.DepirT.Bounds

/-! Bounds for the level-dependent work of the masked-tree servers. -/

namespace DesignPIR.Lib.TreeServers

open Filter

/-- Any fixed level-dependent exponential factor in the online and direct server
bounds is eventually at most a positive power of the database length, uniformly
across the levels of the tree. -/
theorem eventually_level_factor_le (r : ℕ) (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ ℓ : Fin r,
      (2 : ℝ) ^ (C * (firstTreeStage n : ℝ) ^ (2 * ℓ.val + 3)) ≤ (n : ℝ) ^ δ := by
  let m := 2 * r + 1
  let D := max C 0 * (2 : ℝ) ^ m
  filter_upwards [DepirT.eventually_two_rpow_loglog_pow_le m D hδ,
    eventually_ge_atTop (4 : ℕ),
    DepirT.tendsto_firstTreeStage.eventually (eventually_ge_atTop (1 : ℕ))] with n hsmall hn hJ ℓ
  have hJ₁ : (1 : ℝ) ≤ firstTreeStage n := by exact_mod_cast hJ
  have hexp (hℓ : ℓ.val < r) : 2 * ℓ.val + 3 ≤ m := by
    dsimp only [m]
    omega
  apply le_trans _ hsmall
  apply Real.rpow_le_rpow_of_exponent_le one_le_two
  calc
    _ ≤ max C 0 * (firstTreeStage n : ℝ) ^ (2 * ℓ.val + 3) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C 0 * (firstTreeStage n : ℝ) ^ m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hJ₁ (hexp ℓ.isLt)) (le_max_right _ _)
    _ ≤ max C 0 * (2 * loglog n) ^ m :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (DepirT.firstTreeStage_le_two_loglog hn) m)
        (le_max_right _ _)
    _ = D * loglog n ^ m := by simp only [D, mul_pow, mul_assoc]

/-- A positive amount of slack above twice the exponent charged for components
absorbs the level-dependent exponential work per component. -/
theorem eventually_leaf_work_le (hcounts : Statements.lem_depir_counts) {r jStar : ℕ}
    {η δ : ℝ} (hj : 1 ≤ jStar) (hη : 0 < η) (hη₁ : η ≤ 1) (hηδ : η + η < δ)
    (hcomponent : (r : ℝ) *
      ((truncationConstant jStar : ℝ) + (2 : ℝ) ^ r * (2 * (jStar : ℝ) + 3)) ≤
        η * (2 : ℝ) ^ jStar) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ ℓ : Fin r,
      let J := firstTreeStage n
      let I := (depirLevelBounds J jStar (ℓ.val + 1)).componentCount
      (I : ℝ) * (2 : ℝ) ^ (C * (J : ℝ) ^ (2 * ℓ.val + 3)) ≤ 2 * (n : ℝ) ^ δ := by
  filter_upwards [DepirT.eventually_tree_stage_bounds r jStar hη,
    eventually_level_factor_le r C (sub_pos.mpr hηδ)] with n hstage hfactor ℓ
  obtain ⟨hn, hJ, houtput⟩ := hstage
  have htwo : 2 ≤ n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hI := (DepirT.leaf_cost_bounds hcounts htwo rfl hj hJ ℓ.isLt
    hη.le hη₁ (le_refl (η + η)) hcomponent houtput).1
  calc
    _ ≤ (2 * (n : ℝ) ^ (η + η)) * (n : ℝ) ^ (δ - (η + η)) :=
      mul_le_mul hI (hfactor ℓ) (by positivity) (by positivity)
    _ = 2 * (n : ℝ) ^ δ := by rw [mul_assoc, ← Real.rpow_add hnR, add_sub_cancel]

end DesignPIR.Lib.TreeServers
