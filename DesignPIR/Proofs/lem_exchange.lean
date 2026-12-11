import DesignPIR.Statements.LowerBound

namespace DesignPIR

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem lem_exchange : Statements.lem_exchange := by
  intro F K _ _ _ N N' g η hη hAlg
  let R := Algebra.adjoin F (Set.range g)
  let E := IntermediateField.adjoin F (Set.range g)
  have hsub : Set.range η ⊆ (AlgebraicIndependent.matroid F K).closure (Set.range g) := by
    rintro x ⟨j, rfl⟩
    rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure]
    exact (IsFractionRing.isAlgebraic_iff R E K).mpr (hAlg j)
  have hInd : (AlgebraicIndependent.matroid F K).Indep (Set.range η) :=
    AlgebraicIndependent.matroid_indep_iff.mpr hη.coe_range
  have hrange : (Set.range g).encard ≤ (N : ℕ∞) := by
    simpa only [Set.image_univ, Set.encard_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin] using Set.encard_image_le g Set.univ
  suffices (N' : ℕ∞) ≤ N by exact_mod_cast this
  calc
    (N' : ℕ∞) = (Set.range η).encard := by
      rw [hη.injective.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    _ = (AlgebraicIndependent.matroid F K).eRk (Set.range η) := hInd.eRk_eq_encard.symm
    _ ≤ (AlgebraicIndependent.matroid F K).eRk
          ((AlgebraicIndependent.matroid F K).closure (Set.range g)) :=
      (AlgebraicIndependent.matroid F K).eRk_mono hsub
    _ = (AlgebraicIndependent.matroid F K).eRk (Set.range g) := Matroid.eRk_closure_eq ..
    _ ≤ _ := ((AlgebraicIndependent.matroid F K).eRk_le_encard _).trans hrange

end DesignPIR
