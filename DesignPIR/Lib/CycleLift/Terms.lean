import DesignPIR.Lib.CycleLift.Blocks
import DesignPIR.Proofs.lem_boolean_cube
import DesignPIR.Proofs.lem_diff_basic

/-! Term support and bounds for the cycle lift. -/

namespace DesignPIR.Lib.CycleLift

open Finset

private theorem prod_union_f2 {α : Type} [DecidableEq α] (f : α → F2) (s t : Finset α) :
    ∏ a ∈ s ∪ t, f a = (∏ a ∈ s, f a) * ∏ a ∈ t, f a := by
  by_cases h : ∃ a ∈ s ∩ t, f a = 0
  · obtain ⟨a, ha, h0⟩ := h
    obtain ⟨hs, ht⟩ := mem_inter.mp ha
    rw [prod_eq_zero (mem_union_left t hs) h0, prod_eq_zero hs h0, zero_mul]
  · have hone : ∏ a ∈ s ∩ t, f a = 1 := by
      apply prod_eq_one
      intro a ha
      have h01 : ∀ z : F2, z = 0 ∨ z = 1 := by decide
      exact (h01 (f a)).resolve_left (fun h0 => h ⟨a, ha, h0⟩)
    rw [← prod_union_inter, hone, mul_one]

private theorem mul_monomial_monomial {X : Type} [DecidableEq X]
    (p : X) (a b : Finset X) (S T : Finset (Finset X)) (l : X → F2) (y : Finset X → F2) :
    l p * monomial a S l y * monomial b T l y =
      monomial (insert p (a ∪ b)) (S ∪ T) l y := by
  unfold monomial
  rw [← singleton_union, prod_union_f2 l {p} (a ∪ b), prod_singleton,
    prod_union_f2 l a b, prod_union_f2 y S T]
  ring

private theorem coeff_sum {X ι : Type} [Fintype X] [DecidableEq X]
    (s : Finset ι) (G : ι → MLPoly X) (a : Finset X) (S : Finset (Finset X)) :
    MLPoly.coeff (fun l y => ∑ i ∈ s, G i l y) a S = ∑ i ∈ s, (G i).coeff a S := by
  unfold MLPoly.coeff
  simp_rw [sum_comm (s := S.powerset) (t := s)]
  rw [sum_comm (s := a.powerset) (t := s)]

private theorem coeff_monomial_eq_zero {X : Type} [Fintype X] [DecidableEq X]
    {m n : Finset X × Finset (Finset X)} (h : m ≠ n) :
    (monomial n.1 n.2).coeff m.1 m.2 = 0 := by
  have hterms : (monomial n.1 n.2).terms = {n} :=
    (lem_boolean_cube.2.2 X (monomial n.1 n.2)).2 {n} (by simp)
  have hn : m ∉ (monomial n.1 n.2).terms := by simpa only [hterms, mem_singleton] using h
  simpa [MLPoly.terms] using hn

variable {w : ℕ}

private theorem lift_eq_sum_monomials (F : MLPoly (Fin w)) :
    lift F = fun l y =>
      ∑ p : CyclePos w, ∑ μ ∈ (blockCopy p F).terms, ∑ μ' ∈ (blockCopy (cycAdd p w) F).terms,
        monomial (insert p (μ.1 ∪ μ'.1)) (μ.2 ∪ μ'.2) l y := by
  funext l y
  have expand (p : CyclePos w) :
      blockCopy p F l y = ∑ μ ∈ (blockCopy p F).terms, monomial μ.1 μ.2 l y :=
    congrFun (congrFun (lem_boolean_cube.2.2 (CyclePos w) (blockCopy p F)).1 l) y
  unfold lift
  apply sum_congr rfl
  intro p _
  calc
    _ = ∑ μ ∈ (blockCopy p F).terms, ∑ μ' ∈ (blockCopy (cycAdd p w) F).terms,
          l p * monomial μ.1 μ.2 l y * monomial μ'.1 μ'.2 l y := by
      rw [expand p, expand (cycAdd p w)]
      simp only [← mul_sum, ← sum_mul]
    _ = _ := by simp_rw [mul_monomial_monomial]

private theorem coeff_lift (F : MLPoly (Fin w)) (a : Finset (CyclePos w))
    (S : Finset (Finset (CyclePos w))) :
    (lift F).coeff a S =
      ∑ p : CyclePos w, ∑ μ ∈ (blockCopy p F).terms, ∑ μ' ∈ (blockCopy (cycAdd p w) F).terms,
        (monomial (insert p (μ.1 ∪ μ'.1)) (μ.2 ∪ μ'.2)).coeff a S := by
  rw [lift_eq_sum_monomials F, coeff_sum]
  apply sum_congr rfl
  intro p _
  rw [coeff_sum]
  apply sum_congr rfl
  intro μ _
  rw [coeff_sum]

/-- A term with nonzero coefficient must occur in a product at some pivot. -/
theorem mem_terms_lift (F : MLPoly (Fin w)) (m : Finset (CyclePos w) × Finset (Finset (CyclePos w)))
    (hm : m ∈ (lift F).terms) :
    ∃ p : CyclePos w, ∃ μ ∈ (blockCopy p F).terms, ∃ μ' ∈ (blockCopy (cycAdd p w) F).terms,
      m = (insert p (μ.1 ∪ μ'.1), μ.2 ∪ μ'.2) := by
  have h : (lift F).coeff m.1 m.2 ≠ 0 := by
    simpa only [MLPoly.terms, mem_filter, mem_univ, true_and] using hm
  rw [coeff_lift] at h
  by_contra hnone
  apply h
  refine sum_eq_zero fun p _ => sum_eq_zero fun μ hμ => sum_eq_zero fun μ' hμ' => ?_
  exact coeff_monomial_eq_zero (m := m)
    (n := (insert p (μ.1 ∪ μ'.1), μ.2 ∪ μ'.2))
    (fun hEq => hnone ⟨p, μ, hμ, μ', hμ', hEq⟩)

private theorem terms_blockCopy (F : MLPoly (Fin w)) (p : CyclePos w) :
    (blockCopy p F).terms =
      F.terms.image fun m => (m.1.image (blockMap w p), m.2.image (Finset.image (blockMap w p))) :=
  lem_diff_basic.2.2.1 (Fin w) (CyclePos w) (blockMap w p) (blockMap_injective p) F

private theorem querySets_blockCopy (F : MLPoly (Fin w)) (p : CyclePos w) :
    (blockCopy p F).querySets = F.querySets.image (Finset.image (blockMap w p)) := by
  simp only [MLPoly.querySets, terms_blockCopy, image_biUnion, biUnion_image]

private theorem query_subset_block {F : MLPoly (Fin w)} {p : CyclePos w}
    {u : Finset (CyclePos w)} (hu : u ∈ (blockCopy p F).querySets) : u ⊆ block p := by
  rw [querySets_blockCopy] at hu
  obtain ⟨v, _, rfl⟩ := mem_image.mp hu
  exact image_subset_image (subset_univ v)

private theorem empty_notMem_querySets_blockCopy (F : MLPoly (Fin w)) (p : CyclePos w)
    (hF : ∅ ∉ F.querySets) : ∅ ∉ (blockCopy p F).querySets := by
  rw [querySets_blockCopy]
  intro h
  obtain ⟨u, hu, himage⟩ := mem_image.mp h
  exact hF ((image_eq_empty.mp himage) ▸ hu)

/-- The two blocks can share only the empty query set. -/
theorem card_entries_union (F : MLPoly (Fin w)) (hF : ∅ ∉ F.querySets) (p : CyclePos w)
    (μ : Finset (CyclePos w) × Finset (Finset (CyclePos w))) (hμ : μ ∈ (blockCopy p F).terms)
    (μ' : Finset (CyclePos w) × Finset (Finset (CyclePos w)))
    (hμ' : μ' ∈ (blockCopy (cycAdd p w) F).terms) :
    (μ.2 ∪ μ'.2).card = μ.2.card + μ'.2.card := by
  apply card_union_of_disjoint
  refine disjoint_left.mpr ?_
  intro u hu hu'
  have h₁ : u ∈ (blockCopy p F).querySets := mem_biUnion.mpr ⟨μ, hμ, hu⟩
  have h₂ : u ∈ (blockCopy (cycAdd p w) F).querySets := mem_biUnion.mpr ⟨μ', hμ', hu'⟩
  have hEmpty : u = ∅ := eq_empty_iff_forall_notMem.mpr fun q hq =>
    disjoint_left.mp (disjoint_blocks p) (query_subset_block h₁ hq) (query_subset_block h₂ hq)
  exact empty_notMem_querySets_blockCopy F p hF (hEmpty ▸ h₁)

private theorem hasQueryCap_blockCopy (F : MLPoly (Fin w)) (p : CyclePos w) {k : ℕ}
    (hF : F.HasQueryCap k) : (blockCopy p F).HasQueryCap k := by
  intro u hu
  rw [querySets_blockCopy] at hu
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hu
  rw [card_image_of_injective _ (blockMap_injective p)]
  exact hF v hv

private theorem term_fst_card_blockCopy (F : MLPoly (Fin w)) (p : CyclePos w) {T : ℕ}
    (hF : F.HasAnswerCap T) {m : Finset (CyclePos w) × Finset (Finset (CyclePos w))}
    (hm : m ∈ (blockCopy p F).terms) : m.1.card ≤ T := by
  rw [terms_blockCopy] at hm
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
  rw [Prod.fst, card_image_of_injective _ (blockMap_injective p)]
  exact hF n.1 (mem_image_of_mem Prod.fst hn)

private theorem hasTableDegree_blockCopy (F : MLPoly (Fin w)) (p : CyclePos w) {d : ℕ}
    (hF : F.HasTableDegree d) : (blockCopy p F).HasTableDegree d := by
  intro m hm
  rw [terms_blockCopy] at hm
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
  rw [Prod.snd, card_image_of_injective _ (image_injective (blockMap_injective p))]
  exact hF n hn

theorem hasQueryCap_lift (F : MLPoly (Fin w)) {k : ℕ} (hF : F.HasQueryCap k) :
    (lift F).HasQueryCap k := by
  intro u hu
  obtain ⟨m, hm, hum⟩ := mem_biUnion.mp hu
  obtain ⟨p, μ, hμ, μ', hμ', rfl⟩ := mem_terms_lift F m hm
  rcases mem_union.mp hum with h | h
  · exact hasQueryCap_blockCopy F p hF u (mem_biUnion.mpr ⟨μ, hμ, h⟩)
  · exact hasQueryCap_blockCopy F (cycAdd p w) hF u (mem_biUnion.mpr ⟨μ', hμ', h⟩)

theorem hasAnswerCap_lift (F : MLPoly (Fin w)) {T : ℕ} (hF : F.HasAnswerCap T) :
    (lift F).HasAnswerCap (2 * T + 1) := by
  intro a ha
  obtain ⟨m, hm, rfl⟩ := mem_image.mp ha
  obtain ⟨p, μ, hμ, μ', hμ', rfl⟩ := mem_terms_lift F m hm
  have h₁ := term_fst_card_blockCopy F p hF hμ
  have h₂ := term_fst_card_blockCopy F (cycAdd p w) hF hμ'
  have h₃ := card_insert_le p (μ.1 ∪ μ'.1)
  have h₄ := card_union_le μ.1 μ'.1
  change (insert p (μ.1 ∪ μ'.1)).card ≤ 2 * T + 1
  omega

theorem hasTableDegree_lift (F : MLPoly (Fin w)) {d : ℕ} (hF : F.HasTableDegree d) :
    (lift F).HasTableDegree (2 * d) := by
  intro m hm
  obtain ⟨p, μ, hμ, μ', hμ', rfl⟩ := mem_terms_lift F m hm
  have h₁ := hasTableDegree_blockCopy F p hF μ hμ
  have h₂ := hasTableDegree_blockCopy F (cycAdd p w) hF μ' hμ'
  have h₃ := card_union_le μ.2 μ'.2
  change (μ.2 ∪ μ'.2).card ≤ 2 * d
  omega

end DesignPIR.Lib.CycleLift
