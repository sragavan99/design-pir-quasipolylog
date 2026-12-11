import DesignPIR.Defs.TPrivate
import DesignPIR.Lib.BooleanCube.Designs
import DesignPIR.Lib.DiffBasic.Monomials
import DesignPIR.Lib.Pass.FiniteSum
import DesignPIR.Lib.Stages.Construction

/-! Validity of the stage designs, with their entry-free terms removed, as level data. -/

namespace DesignPIR.Lib.Stages

open Finset

private theorem sum_terms_with_entries {X : Type} [Fintype X] [DecidableEq X] (F : MLPoly X) :
    (F.sumTerms fun m => m.2.Nonempty) =
      (fun l y => ∑ m ∈ F.terms.filter (fun m => m.2.Nonempty), monomial m.1 m.2 l y) := by
  unfold MLPoly.sumTerms
  rw [filter_congr_decidable]

/-- Deleting terms without entries does not change the difference of a polynomial. -/
private theorem diff_sum_terms_with_entries {X : Type} [Fintype X] [DecidableEq X]
    (F : MLPoly X) : diff (F.sumTerms fun m => m.2.Nonempty) = diff F := by
  rw [sum_terms_with_entries]
  calc
    _ = (fun l y => ∑ m ∈ F.terms.filter (fun m => m.2.Nonempty),
        diff (monomial m.1 m.2) l y) := Lib.Pass.diff_sum _ _
    _ = (fun l y => ∑ m ∈ F.terms, diff (monomial m.1 m.2) l y) := by
      funext l y
      apply sum_subset (filter_subset _ _)
      intro m hm hnot
      have he : m.2 = ∅ := not_nonempty_iff_eq_empty.mp fun h => hnot (mem_filter.mpr ⟨hm, h⟩)
      rw [he, Lib.DiffBasic.diff_monomial]
      simp only [powerset_empty, filter_singleton, ne_eq, not_true_eq_false, ite_false, sum_empty]
    _ = diff (fun l y => ∑ m ∈ F.terms, monomial m.1 m.2 l y) := (Lib.Pass.diff_sum _ _).symm
    _ = diff F := congrArg diff (Lib.BooleanCube.eq_sum_terms F).symm

private theorem mem_card_filter {X : Type} [Fintype X] [DecidableEq X] {s : Finset X}
    {k : ℕ} (h : s.card ≤ k) : s ∈ univ.filter (fun t : Finset X => t.card ≤ k) :=
  mem_filter.mpr ⟨mem_univ _, h⟩

/-- A stride of ten stages makes the next width at least the preceding table degree. -/
theorem stage_level_data_valid {J r : ℕ} (hr : 1 ≤ r)
    (G : (ℓ : Fin r) → MLPoly (Fin (2 ^ (J + 10 * ℓ.val + 1) - 1)))
    (hG : ∀ ℓ, IsStageDesign (J + 10 * ℓ.val) (G ℓ)) :
    (stageLevelData J r G).Valid := by
  let L := stageLevelData J r G
  refine ⟨hr, ?_, ?_⟩
  · change 2 ≤ Fintype.card (ZMod 2)
    rw [ZMod.card]
  · intro ℓ
    let j := J + 10 * ℓ.val
    obtain ⟨hD, hQ, hA, hT⟩ := hG ℓ
    have ht : (L.design ℓ).terms = (G ℓ).terms.filter (fun m => m.2.Nonempty) :=
      Lib.BooleanCube.terms_eq_of_eq_sum_monomial _ (sum_terms_with_entries (G ℓ))
    have hmem (m : Finset (Fin (2 ^ (j + 1) - 1)) × Finset (Finset (Fin (2 ^ (j + 1) - 1))))
        (hm : m ∈ (L.design ℓ).terms) : m ∈ (G ℓ).terms ∧ m.2.Nonempty := by
      have hm' : m ∈ (G ℓ).terms.filter (fun m => m.2.Nonempty) := ht ▸ hm
      exact mem_filter.mp hm'
    refine ⟨(diff_sum_terms_with_entries (G ℓ)).trans hD, ?_, ?_,
      stage_table_degree_pos _, fun m hm => (hmem m hm).2, fun m hm => hT m (hmem m hm).1, ?_⟩
    · intro u hu
      obtain ⟨m, hm, hu'⟩ := mem_biUnion.mp hu
      exact mem_card_filter (X := Fin (2 ^ (j + 1) - 1))
        (hQ u (mem_biUnion.mpr ⟨m, (hmem m hm).1, hu'⟩))
    · intro a ha
      obtain ⟨m, hm, rfl⟩ := mem_image.mp ha
      exact mem_card_filter (X := Fin (2 ^ (j + 1) - 1))
        (hA m.1 (mem_image_of_mem Prod.fst (hmem m hm).1))
    · intro h
      have he : J + 10 * (ℓ.val + 1) + 1 = J + 10 * ℓ.val + 11 := by omega
      change stageTableDegree (J + 10 * ℓ.val) ≤ 2 ^ (J + 10 * (ℓ.val + 1) + 1) - 1
      rw [he]
      have hlt := stage_table_degree_lt (J + 10 * ℓ.val)
      omega

end DesignPIR.Lib.Stages
