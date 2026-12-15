import DesignPIR.Lib.TruncStages.CycleLift
import DesignPIR.Lib.TruncInterp.Cube

/-! # Coefficients of the cycle lift for a chosen tower -/

namespace DesignPIR.Lib.RTrunc

open Finset CycleLift TruncInterp
open TruncStages (lagrangeChildMap_injective lagrangeChildMap_disjoint)

private theorem prod_union_f2 {X : Type} [DecidableEq X] (l : X → F2) (a b : Finset X) :
    ∏ p ∈ a ∪ b, l p = (∏ p ∈ a, l p) * ∏ p ∈ b, l p := by
  by_cases h : ∃ p ∈ a ∩ b, l p = 0
  · obtain ⟨p, hp, h0⟩ := h
    have ha := (mem_inter.mp hp).1
    rw [prod_eq_zero (mem_union_left b ha) h0, prod_eq_zero ha h0, zero_mul]
  · have hone : ∏ p ∈ a ∩ b, l p = 1 := by
      refine prod_eq_one fun p hp => ?_
      have h01 : ∀ f : F2, f = 0 ∨ f = 1 := by decide
      exact (h01 (l p)).resolve_left (fun h0 => h ⟨p, hp, h0⟩)
    rw [← prod_union_inter, hone, mul_one]

private theorem cycleLift_sum_monomials (hcube : Statements.lem_boolean_cube)
    (choices : LagrangeFieldChoices) (j : ℕ) :
    lagrangeStagePolynomialWith choices (j + 1) 0 = fun l y =>
      ∑ p : Fin (lagrangeWidth (j + 1)),
        ∑ m ∈ (lagrangeTowerWith choices j).terms, ∑ n ∈ (lagrangeTowerWith choices j).terms,
          monomial (lagrangeLiftedAnswerSet j p (fun side => if side then n.1 else m.1))
            (m.2.image (Finset.image (lagrangeChildMap j p false)) ∪
              n.2.image (Finset.image (lagrangeChildMap j p true))) l y := by
  funext l y
  let e := lagrangeLiftPosition j
  change rename e (lift (lagrangeTowerWith choices j)) l y = _
  unfold rename lift
  refine Fintype.sum_equiv e _ _ fun q => ?_
  have hchild (side : Bool) : blockCopy (if side then cycAdd q (lagrangeWidth j) else q)
      (lagrangeTowerWith choices j) (l ∘ e) (fun u => y (u.image e)) =
        (lagrangeTowerWith choices j) (l ∘ lagrangeChildMap j (e q) side)
          (fun u => y (u.image (lagrangeChildMap j (e q) side))) := by
    unfold blockCopy rename
    have hmap : lagrangeChildMap j (e q) side =
        e ∘ blockMap (lagrangeWidth j) (if side then cycAdd q (lagrangeWidth j) else q) := by
      simp only [lagrangeChildMap, e, Equiv.symm_apply_apply, Function.comp_def]
    simp only [hmap, image_image, Function.comp_def]
  have hleft := hchild false
  have hright := hchild true
  simp only [Bool.false_eq_true, ite_false, ite_true] at hleft hright
  rw [hleft, hright]
  have expand (side : Bool) :
      (lagrangeTowerWith choices j) (l ∘ lagrangeChildMap j (e q) side)
          (fun u => y (u.image (lagrangeChildMap j (e q) side))) =
        ∑ m ∈ (lagrangeTowerWith choices j).terms, monomial m.1 m.2
          (l ∘ lagrangeChildMap j (e q) side)
          (fun u => y (u.image (lagrangeChildMap j (e q) side))) :=
    congrFun (congrFun (hcube.2.2 (Fin (lagrangeWidth j)) (lagrangeTowerWith choices j)).1 _) _
  rw [expand false, expand true]
  rw [mul_sum _ _ ((l ∘ e) q), sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro n _
  have hφ (side : Bool) := lagrangeChildMap_injective j (e q) side
  simp only [lagrangeLiftedAnswerSet, Bool.false_eq_true, ite_false, ite_true, monomial,
    ← prod_image (f := l) (fun _ _ _ _ h => hφ _ h),
    ← prod_image (f := y) (fun _ _ _ _ h => image_injective (hφ _) h),
    ← singleton_union, prod_union_f2, prod_singleton, Function.comp_apply]
  ac_rfl

private theorem child_entries_disjoint (htower : Statements.lem_tower) (choices : LagrangeFieldChoices) {j : ℕ}
    (p : Fin (lagrangeWidth (j + 1))) {m n : Finset (Fin (lagrangeWidth j)) × Finset (Finset (Fin (lagrangeWidth j)))}
    (hm : m ∈ (lagrangeTowerWith choices j).terms) :
    Disjoint (m.2.image (Finset.image (lagrangeChildMap j p false)))
      (n.2.image (Finset.image (lagrangeChildMap j p true))) := by
  refine disjoint_left.mpr fun u h₁ h₂ => ?_
  obtain ⟨v, hv, rfl⟩ := mem_image.mp h₁
  obtain ⟨w, _, hw⟩ := mem_image.mp h₂
  obtain ⟨r, hr⟩ := (htower choices j).2.2.2.1 m hm |>.2 v hv
  have hrL : lagrangeChildMap j p false r ∈ univ.image (lagrangeChildMap j p false) :=
    mem_image_of_mem _ (mem_univ _)
  have hrR : lagrangeChildMap j p false r ∈ univ.image (lagrangeChildMap j p true) :=
    image_subset_image (subset_univ w) (hw ▸ mem_image_of_mem _ hr.2.1)
  exact disjoint_left.mp (lagrangeChildMap_disjoint j p) hrL hrR

private theorem evalAnswerCoefficient_cycleLift_terms
    (htower : Statements.lem_tower) (hcube : Statements.lem_boolean_cube)
    (choices : LagrangeFieldChoices) (j : ℕ)
    (b : Finset (Fin (lagrangeWidth (j + 1)))) (y : StageEntries (j + 1)) :
    (lagrangeStagePolynomialWith choices (j + 1) 0).evalAnswerCoefficient b y =
      ∑ p : Fin (lagrangeWidth (j + 1)),
        ∑ m ∈ (lagrangeTowerWith choices j).terms, ∑ n ∈ (lagrangeTowerWith choices j).terms,
          if lagrangeLiftedAnswerSet j p (fun side => if side then n.1 else m.1) = b then
            (∏ u ∈ m.2, y (u.image (lagrangeChildMap j p false))) *
              ∏ u ∈ n.2, y (u.image (lagrangeChildMap j p true)) else 0 := by
  rw [cycleLift_sum_monomials hcube choices, evalAnswerCoefficient_sum]
  apply sum_congr rfl
  intro p _
  rw [evalAnswerCoefficient_sum]
  apply sum_congr rfl
  intro m hm
  rw [evalAnswerCoefficient_sum]
  apply sum_congr rfl
  intro n _
  rw [evalAnswerCoefficient_monomial, prod_union (child_entries_disjoint htower choices p hm)]
  have hφ (side : Bool) := lagrangeChildMap_injective j p side
  congr 1
  rw [prod_image (fun _ _ _ _ h => image_injective (hφ false) h),
    prod_image (fun _ _ _ _ h => image_injective (hφ true) h)]

private theorem sum_tower_terms_by_answer {V : Type} [AddCommMonoid V]
    (htower : Statements.lem_tower) (choices : LagrangeFieldChoices) (j : ℕ)
    (f : Finset (Fin (lagrangeWidth j)) × Finset (Finset (Fin (lagrangeWidth j))) → V) :
    ∑ m ∈ (lagrangeTowerWith choices j).terms, f m =
      ∑ a : ↥(cappedDictionary (X := Fin (lagrangeWidth j)) j),
        ∑ m ∈ (lagrangeTowerWith choices j).terms.filter (fun m => m.1 = a.val), f m := by
  symm
  rw [sum_coe_sort (cappedDictionary (X := Fin (lagrangeWidth j)) j)
    (fun a => ∑ m ∈ (lagrangeTowerWith choices j).terms.filter (fun m => m.1 = a), f m)]
  apply sum_fiberwise_of_maps_to (g := Prod.fst)
  intro m hm
  have hc := (htower choices j).2.2.1 m.1 (mem_image_of_mem Prod.fst hm)
  simpa [cappedDictionary] using hc

/-- A coefficient of the lifted tower is the sum over pivots and capped child answer sets
whose images together with the pivot give the target answer set. -/
theorem evalAnswerCoefficient_cycleLift
    (htower : Statements.lem_tower) (hcube : Statements.lem_boolean_cube)
    (choices : LagrangeFieldChoices) (j : ℕ)
    (b : Finset (Fin (lagrangeWidth (j + 1)))) (y : StageEntries (j + 1)) :
    (lagrangeStagePolynomialWith choices (j + 1) 0).evalAnswerCoefficient b y =
      ∑ p : Fin (lagrangeWidth (j + 1)),
        ∑ a₀ : ↥(cappedDictionary (X := Fin (lagrangeWidth j)) j),
          ∑ a₁ : ↥(cappedDictionary (X := Fin (lagrangeWidth j)) j),
            if lagrangeLiftedAnswerSet j p (fun side => if side then a₁.val else a₀.val) = b then
              (lagrangeTowerWith choices j).evalAnswerCoefficient a₀.val (y.pullback (lagrangeChildMap j p false)) *
                (lagrangeTowerWith choices j).evalAnswerCoefficient a₁.val (y.pullback (lagrangeChildMap j p true))
            else 0 := by
  rw [evalAnswerCoefficient_cycleLift_terms htower hcube choices]
  refine sum_congr rfl fun p _ => ?_
  let product (side : Bool)
      (m : Finset (Fin (lagrangeWidth j)) × Finset (Finset (Fin (lagrangeWidth j)))) :=
    ∏ u ∈ m.2, y (u.image (lagrangeChildMap j p side))
  let value (m n : Finset (Fin (lagrangeWidth j)) × Finset (Finset (Fin (lagrangeWidth j)))) :=
    if lagrangeLiftedAnswerSet j p (fun side => if side then n.1 else m.1) = b then
      product false m * product true n else 0
  change (∑ m ∈ (lagrangeTowerWith choices j).terms, ∑ n ∈ (lagrangeTowerWith choices j).terms, value m n) = _
  rw [sum_tower_terms_by_answer htower choices j]
  refine sum_congr rfl fun a₀ _ => ?_
  simp_rw [sum_tower_terms_by_answer htower choices j (value _)]
  rw [sum_comm]
  refine sum_congr rfl fun a₁ _ => ?_
  calc
    _ = ∑ m ∈ (lagrangeTowerWith choices j).terms.filter (fun m => m.1 = a₀.val),
        ∑ n ∈ (lagrangeTowerWith choices j).terms.filter (fun n => n.1 = a₁.val),
          if lagrangeLiftedAnswerSet j p (fun side => if side then a₁.val else a₀.val) = b then
            product false m * product true n else 0 := by
      refine sum_congr rfl fun m hm => sum_congr rfl fun n hn => ?_
      simp only [value, (mem_filter.mp hm).2, (mem_filter.mp hn).2]
    _ = _ := by
      by_cases he : lagrangeLiftedAnswerSet j p (fun side => if side then a₁.val else a₀.val) = b
      · simp only [he, ite_true, MLPoly.evalAnswerCoefficient, product, EntryVector.pullback,
          sum_mul, mul_sum]
        exact sum_comm
      · simp [he]

end DesignPIR.Lib.RTrunc
