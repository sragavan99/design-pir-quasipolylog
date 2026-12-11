import DesignPIR.Defs.RowPolyMore

/-! The codimension of an intersection with the annihilator of a direction. -/

namespace DesignPIR.Lib.RowPolyInterp

open Module

variable {V : Type} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]

theorem finrank_inf_dualAnnihilator_add_one (w : V) (S : Submodule F2 (Dual V))
    (hS : ¬ S ≤ (F2 ∙ w).dualAnnihilator) :
    finrank F2 (S ⊓ (F2 ∙ w).dualAnnihilator : Submodule F2 (Dual V)) + 1 = finrank F2 S := by
  let evaluation := Module.Dual.eval F2 V w
  have hann : (F2 ∙ w).dualAnnihilator = LinearMap.ker evaluation := by
    ext φ
    change φ ∈ ((F2 ∙ w).dualAnnihilator : Set (Dual V)) ↔ φ ∈ LinearMap.ker evaluation
    rw [Submodule.coe_dualAnnihilator_span]
    simp [evaluation]
  rw [hann] at hS ⊢
  let restriction := evaluation.comp S.subtype
  have hne : restriction ≠ 0 := by
    intro hzero
    apply hS
    intro u hu
    exact LinearMap.mem_ker.mpr (congrFun (congrArg DFunLike.coe hzero) ⟨u, hu⟩)
  have hsurj : Function.Surjective restriction :=
    surjective_of_ne_zero_of_finrank_eq_one (K := F2) (A := F2) (V := S) (W := F2)
      (finrank_self F2) (f := restriction) hne
  have hrank := LinearMap.finrank_range_add_finrank_ker (K := F2) (V := S) restriction
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_self] at hrank
  have hker : finrank F2 (LinearMap.ker restriction) =
      finrank F2 (S ⊓ LinearMap.ker evaluation : Submodule F2 (Dual V)) := by
    change finrank F2 ((LinearMap.ker evaluation).comap S.subtype) = _
    exact (Submodule.submoduleOfEquivInf (LinearMap.ker evaluation) S).finrank_eq
  rw [hker, add_comm] at hrank
  exact hrank

end DesignPIR.Lib.RowPolyInterp
