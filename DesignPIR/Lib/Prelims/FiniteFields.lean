import DesignPIR.Defs.Schemes

/-! Power bases from generators of the units and trace duality for finite extensions. -/

namespace DesignPIR.Lib.Prelims

/-- A generator of the units also generates the field extension. Its powers below the
extension degree form a basis. -/
theorem exists_powerBasis_of_units_generator {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] (θ : Kˣ) (hθ : ∀ u : Kˣ, u ∈ Subgroup.zpowers θ) :
    ∃ B : PowerBasis F K, B.gen = (θ : K) := by
  let A := IntermediateField.adjoin F ({(θ : K)} : Set K)
  have hA : A = ⊤ := by
    apply top_unique
    intro z _
    by_cases hz : z = 0
    · simpa only [hz] using A.zero_mem
    · obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (hθ (Units.mk0 z hz))
      have hz' : (θ : K) ^ j = z := by
        simpa only [Units.val_zpow_eq_zpow_val, Units.val_mk0] using
          congrArg (fun u : Kˣ => (u : K)) hj
      rw [← hz']
      exact A.pow_mem (IntermediateField.mem_adjoin_simple_self F (θ : K)) j
  have hθintegral : IsIntegral F (θ : K) := Algebra.IsIntegral.isIntegral _
  exact ⟨PowerBasis.ofAdjoinSimpleEqTop hθintegral hA,
    PowerBasis.ofAdjoinSimpleEqTop_gen hθintegral hA⟩

/-- The trace form is a perfect pairing for a finite separable field extension. -/
theorem existsUnique_trace_mul {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [Algebra.IsSeparable F K] (μ : K →ₗ[F] F) :
    ∃! c : K, ∀ z : K, μ z = Algebra.trace F K (c * z) := by
  let e := (Algebra.traceForm F K).toDual (traceForm_nondegenerate F K)
  have he (c z : K) : e c z = Algebra.trace F K (c * z) := by
    rw [LinearMap.BilinForm.toDual_def, Algebra.traceForm_apply]
  refine ⟨e.symm μ, ?_, ?_⟩
  · intro z
    rw [← he, LinearEquiv.apply_symm_apply]
  · intro c hc
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    apply LinearMap.ext
    intro z
    rw [he, hc]

end DesignPIR.Lib.Prelims
