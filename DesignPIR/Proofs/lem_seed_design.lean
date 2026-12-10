import DesignPIR.Proofs.lem_boolean_cube

/-! Proof of `lem:seed-design`. -/

namespace DesignPIR

open Finset

theorem lem_seed_design : Statements.lem_seed_design := by
  intro X _ _ _
  let F : MLPoly X := fun _ y => y univ
  change IsDesign F ∧ F.HasQueryCap (Fintype.card X) ∧ F.HasAnswerCap 0 ∧
    F.HasTableDegree 1 ∧ F.terms = {(∅, {univ})}
  have hterms : F.terms = {(∅, {univ})} := by
    apply (lem_boolean_cube.2.2 X F).2
    funext l y
    simp only [F, sum_singleton, monomial, prod_empty, prod_singleton, one_mul]
  refine ⟨?_, ?_, ?_, ?_, hterms⟩
  · change diff F = fun l _ => shift l univ
    funext l y
    change y univ + shift l univ + y univ = shift l univ
    rw [add_comm (y univ) (shift l univ), CharTwo.add_cancel_right]
  · simp only [MLPoly.HasQueryCap, MLPoly.querySets, hterms, singleton_biUnion,
      mem_singleton, forall_eq, card_univ, le_refl]
  · simp only [MLPoly.HasAnswerCap, MLPoly.answerSets, hterms, image_singleton,
      mem_singleton, forall_eq, card_empty, le_refl]
  · simp only [MLPoly.HasTableDegree, hterms, mem_singleton, forall_eq, card_singleton, le_refl]

end DesignPIR
