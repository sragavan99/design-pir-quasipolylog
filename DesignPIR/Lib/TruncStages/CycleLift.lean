import DesignPIR.Statements.Truncation
import DesignPIR.Lib.Legacy.Statements.Truncation
import DesignPIR.Statements.Tower
import DesignPIR.Lib.Legacy.Statements.Tower
import DesignPIR.Statements.Designs
import DesignPIR.Lib.Legacy.Statements.Designs
import DesignPIR.Lib.CycleLift.Blocks

/-! Evaluating a cycle-lift coefficient over the new stage field. -/

namespace DesignPIR.Lib.TruncStages

open Finset Lib.CycleLift

theorem lagrangeChildMap_injective (j : ℕ) (p : Fin (lagrangeWidth (j + 1))) (side : Bool) :
    Function.Injective (lagrangeChildMap j p side) :=
  (lagrangeLiftPosition j).injective.comp (blockMap_injective _)

theorem lagrangeChildMap_disjoint (j : ℕ) (p : Fin (lagrangeWidth (j + 1))) :
    Disjoint (univ.image (lagrangeChildMap j p false)) (univ.image (lagrangeChildMap j p true)) := by
  let e := lagrangeLiftPosition j
  simpa only [lagrangeChildMap, Bool.false_eq_true, ite_false, ite_true, block, image_image,
    Function.comp_def] using (disjoint_image e.injective).2 (disjoint_blocks (e.symm p))

theorem lagrangeChildMap_cover (j : ℕ) (p : Fin (lagrangeWidth (j + 1))) :
    insert p (univ.image (lagrangeChildMap j p false) ∪ univ.image (lagrangeChildMap j p true)) = univ := by
  let e := lagrangeLiftPosition j
  have he := congrArg (image e) (insert_union_blocks (e.symm p))
  simpa only [image_insert, Equiv.apply_symm_apply, image_union, image_univ_of_surjective e.surjective,
    lagrangeChildMap, Bool.false_eq_true, ite_false, ite_true, block, image_image,
    Function.comp_def] using he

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

open Classical in
private theorem evalAnswerCoefficient_eq_sum {X E : Type} [Fintype X] [DecidableEq X]
    [CommSemiring E] [Algebra F2 E] (F : MLPoly X) (a : Finset X) (y : EntryVector E X) :
    F.evalAnswerCoefficient a y = ∑ S : Finset (Finset X),
      algebraMap F2 E (F.coeff a S) * ∏ u ∈ S, y u := by
  unfold MLPoly.evalAnswerCoefficient
  simp only [MLPoly.terms, filter_filter, sum_filter, Fintype.sum_prod_type]
  rw [sum_eq_single a]
  · apply sum_congr rfl
    intro S _
    by_cases h : F.coeff a S = 0
    · simp [h]
    · have h01 : ∀ f : F2, f = 0 ∨ f = 1 := by decide
      simp [(h01 _).resolve_left h]
  · intro b _ hb
    apply sum_eq_zero
    intro S _
    simp [hb]
  · simp

private theorem coeff_sum {X I : Type} [Fintype X] [DecidableEq X] (s : Finset I)
    (F : I → MLPoly X) (a : Finset X) (S : Finset (Finset X)) :
    MLPoly.coeff (fun l y => ∑ i ∈ s, F i l y) a S = ∑ i ∈ s, (F i).coeff a S := by
  unfold MLPoly.coeff
  simp_rw [sum_comm (s := S.powerset) (t := s)]
  rw [sum_comm (s := a.powerset) (t := s)]

private theorem evalAnswerCoefficient_sum {X I E : Type} [Fintype X] [DecidableEq X]
    [CommSemiring E] [Algebra F2 E] (s : Finset I) (F : I → MLPoly X)
    (a : Finset X) (y : EntryVector E X) :
    MLPoly.evalAnswerCoefficient (fun l z => ∑ i ∈ s, F i l z) a y =
      ∑ i ∈ s, (F i).evalAnswerCoefficient a y := by
  simp only [evalAnswerCoefficient_eq_sum, coeff_sum, map_sum, sum_mul]
  rw [sum_comm]

private theorem evalAnswerCoefficient_monomial {X E : Type} [Fintype X] [DecidableEq X]
    [CommSemiring E] (hcube : Statements.lem_boolean_cube) (a b : Finset X)
    (S : Finset (Finset X)) (y : EntryVector E X) :
    (monomial a S).evalAnswerCoefficient b y = if a = b then ∏ u ∈ S, y u else 0 := by
  have ht : (monomial a S).terms = {(a, S)} :=
    (hcube.2.2 X (monomial a S)).2 _ (by funext l z; simp)
  rw [MLPoly.evalAnswerCoefficient, ht, filter_singleton]
  by_cases h : a = b <;> simp [h]

private theorem cycleLift_sum_monomials (hcube : Statements.lem_boolean_cube) (j : ℕ) :
    lagrangeStagePolynomial (j + 1) 0 = fun l y =>
      ∑ p : Fin (lagrangeWidth (j + 1)),
        ∑ m ∈ (lagrangeTower j).terms, ∑ n ∈ (lagrangeTower j).terms,
          monomial (lagrangeLiftedAnswerSet j p (fun side => if side then n.1 else m.1))
            (m.2.image (Finset.image (lagrangeChildMap j p false)) ∪
              n.2.image (Finset.image (lagrangeChildMap j p true))) l y := by
  funext l y
  let e := lagrangeLiftPosition j
  change rename e (lift (lagrangeTower j)) l y = _
  unfold rename lift
  refine Fintype.sum_equiv e _ _ fun q => ?_
  have hchild (side : Bool) : blockCopy (if side then cycAdd q (lagrangeWidth j) else q)
      (lagrangeTower j) (l ∘ e) (fun u => y (u.image e)) =
        (lagrangeTower j) (l ∘ lagrangeChildMap j (e q) side)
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
      (lagrangeTower j) (l ∘ lagrangeChildMap j (e q) side)
          (fun u => y (u.image (lagrangeChildMap j (e q) side))) =
        ∑ m ∈ (lagrangeTower j).terms, monomial m.1 m.2
          (l ∘ lagrangeChildMap j (e q) side)
          (fun u => y (u.image (lagrangeChildMap j (e q) side))) :=
    congrFun (congrFun (hcube.2.2 (Fin (lagrangeWidth j)) (lagrangeTower j)).1 _) _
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

private theorem child_entries_disjoint (htower : Legacy.Statements.lem_tower) {j : ℕ}
    (p : Fin (lagrangeWidth (j + 1))) {m n : Finset (Fin (lagrangeWidth j)) × Finset (Finset (Fin (lagrangeWidth j)))}
    (hm : m ∈ (lagrangeTower j).terms) :
    Disjoint (m.2.image (Finset.image (lagrangeChildMap j p false)))
      (n.2.image (Finset.image (lagrangeChildMap j p true))) := by
  refine disjoint_left.mpr fun u h₁ h₂ => ?_
  obtain ⟨v, hv, rfl⟩ := mem_image.mp h₁
  obtain ⟨w, _, hw⟩ := mem_image.mp h₂
  obtain ⟨r, hr⟩ := (htower j).2.2.2.1 m hm |>.2 v hv
  have hrL : lagrangeChildMap j p false r ∈ univ.image (lagrangeChildMap j p false) :=
    mem_image_of_mem _ (mem_univ _)
  have hrR : lagrangeChildMap j p false r ∈ univ.image (lagrangeChildMap j p true) :=
    image_subset_image (subset_univ w) (hw ▸ mem_image_of_mem _ hr.2.1)
  exact disjoint_left.mp (lagrangeChildMap_disjoint j p) hrL hrR

private theorem evalAnswerCoefficient_cycleLift_terms
    (htower : Legacy.Statements.lem_tower) (hcube : Statements.lem_boolean_cube) (j : ℕ)
    (b : Finset (Fin (lagrangeWidth (j + 1)))) (y : StageEntries (j + 1)) :
    (lagrangeStagePolynomial (j + 1) 0).evalAnswerCoefficient b y =
      ∑ p : Fin (lagrangeWidth (j + 1)),
        ∑ m ∈ (lagrangeTower j).terms, ∑ n ∈ (lagrangeTower j).terms,
          if lagrangeLiftedAnswerSet j p (fun side => if side then n.1 else m.1) = b then
            (∏ u ∈ m.2, y (u.image (lagrangeChildMap j p false))) *
              ∏ u ∈ n.2, y (u.image (lagrangeChildMap j p true)) else 0 := by
  rw [cycleLift_sum_monomials hcube, evalAnswerCoefficient_sum]
  apply sum_congr rfl
  intro p _
  rw [evalAnswerCoefficient_sum]
  apply sum_congr rfl
  intro m hm
  rw [evalAnswerCoefficient_sum]
  apply sum_congr rfl
  intro n _
  rw [evalAnswerCoefficient_monomial hcube, prod_union (child_entries_disjoint htower p hm)]
  have hφ (side : Bool) := lagrangeChildMap_injective j p side
  congr 1
  rw [prod_image (fun _ _ _ _ h => image_injective (hφ false) h),
    prod_image (fun _ _ _ _ h => image_injective (hφ true) h)]

private theorem sum_tower_terms_by_answer {V : Type} [AddCommMonoid V]
    (htower : Legacy.Statements.lem_tower) (j : ℕ)
    (f : Finset (Fin (lagrangeWidth j)) × Finset (Finset (Fin (lagrangeWidth j))) → V) :
    ∑ m ∈ (lagrangeTower j).terms, f m =
      ∑ a : ↥(cappedDictionary (X := Fin (lagrangeWidth j)) j),
        ∑ m ∈ (lagrangeTower j).terms.filter (fun m => m.1 = a.val), f m := by
  symm
  rw [sum_coe_sort (cappedDictionary (X := Fin (lagrangeWidth j)) j)
    (fun a => ∑ m ∈ (lagrangeTower j).terms.filter (fun m => m.1 = a), f m)]
  apply sum_fiberwise_of_maps_to (g := Prod.fst)
  intro m hm
  have hc := (htower j).2.2.1 m.1 (mem_image_of_mem Prod.fst hm)
  simpa [cappedDictionary] using hc

/-- A coefficient of the lifted tower is the sum over pivots and capped child answer sets
whose images together with the pivot give the target answer set. -/
theorem evalAnswerCoefficient_cycleLift
    (htower : Legacy.Statements.lem_tower) (hcube : Statements.lem_boolean_cube) (j : ℕ)
    (b : Finset (Fin (lagrangeWidth (j + 1)))) (y : StageEntries (j + 1)) :
    (lagrangeStagePolynomial (j + 1) 0).evalAnswerCoefficient b y =
      ∑ p : Fin (lagrangeWidth (j + 1)),
        ∑ a₀ : ↥(cappedDictionary (X := Fin (lagrangeWidth j)) j),
          ∑ a₁ : ↥(cappedDictionary (X := Fin (lagrangeWidth j)) j),
            if lagrangeLiftedAnswerSet j p (fun side => if side then a₁.val else a₀.val) = b then
              (lagrangeTower j).evalAnswerCoefficient a₀.val (y.pullback (lagrangeChildMap j p false)) *
                (lagrangeTower j).evalAnswerCoefficient a₁.val (y.pullback (lagrangeChildMap j p true))
            else 0 := by
  rw [evalAnswerCoefficient_cycleLift_terms htower hcube]
  refine sum_congr rfl fun p _ => ?_
  let product (side : Bool)
      (m : Finset (Fin (lagrangeWidth j)) × Finset (Finset (Fin (lagrangeWidth j)))) :=
    ∏ u ∈ m.2, y (u.image (lagrangeChildMap j p side))
  let value (m n : Finset (Fin (lagrangeWidth j)) × Finset (Finset (Fin (lagrangeWidth j)))) :=
    if lagrangeLiftedAnswerSet j p (fun side => if side then n.1 else m.1) = b then
      product false m * product true n else 0
  change (∑ m ∈ (lagrangeTower j).terms, ∑ n ∈ (lagrangeTower j).terms, value m n) = _
  rw [sum_tower_terms_by_answer htower j]
  refine sum_congr rfl fun a₀ _ => ?_
  simp_rw [sum_tower_terms_by_answer htower j (value _)]
  rw [sum_comm]
  refine sum_congr rfl fun a₁ _ => ?_
  calc
    _ = ∑ m ∈ (lagrangeTower j).terms.filter (fun m => m.1 = a₀.val),
        ∑ n ∈ (lagrangeTower j).terms.filter (fun n => n.1 = a₁.val),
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

end DesignPIR.Lib.TruncStages
