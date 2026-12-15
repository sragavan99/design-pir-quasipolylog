import DesignPIR.Sanity.Tower
import DesignPIR.Defs.Truncation

/-! # Two distinct primitive generators in the eight-element field -/

namespace DesignPIR.Sanity

open Finset

private abbrev cubicAnswer : Finset (Fin 4) := {0, 1, 2}
private abbrev CubicDegree := cubicAnswer.card
private abbrev CubicField := GaloisField 2 CubicDegree

local instance : NeZero CubicDegree := ⟨by decide⟩

private theorem orderedBasis_eq_pow {m : ℕ} (B : PrimitivePowerBasis m) (hm : 0 < m)
    (i : Fin m) : B.orderedBasis hm i = B.val.gen ^ i.val := by
  unfold PrimitivePowerBasis.orderedBasis
  rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

private theorem cubicField_card_units : Nat.card CubicFieldˣ = 7 := by
  rw [Nat.card_units, GaloisField.card 2 CubicDegree (by decide)]
  decide

private theorem cubicField_zpowers (x : CubicField) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    ∀ u : CubicFieldˣ, u ∈ Subgroup.zpowers (Units.mk0 x hx0) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  intro u
  apply mem_zpowers_of_prime_card cubicField_card_units
  intro h
  exact hx1 (congrArg Units.val h)

private theorem exists_cubic_root : ∃ t : CubicField, t ^ 3 + t + 1 = 0 := by
  let B := LagrangeFieldChoices.canonical.lowering CubicDegree
  let g := B.val.gen
  have hg1 : g ≠ 1 := by
    intro h
    have heq : B.orderedBasis (by decide) (1 : Fin CubicDegree) = B.orderedBasis (by decide) 0 := by
      rw [orderedBasis_eq_pow, orderedBasis_eq_pow]
      change g ^ 1 = g ^ 0
      rw [pow_one, pow_zero, h]
    exact (by decide : (1 : Fin CubicDegree) ≠ 0) ((B.orderedBasis (by decide)).injective heq)
  have hg0 : g ≠ 0 := by
    obtain ⟨u, hu, -⟩ := B.property
    change B.val.gen ≠ 0
    rw [hu]
    exact u.ne_zero
  have hpow : g ^ 7 = 1 := by
    have h : (Units.mk0 g hg0) ^ Nat.card CubicFieldˣ = 1 := pow_card_eq_one'
    rw [cubicField_card_units] at h
    simpa only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] using
      congrArg Units.val h
  have htwo : (2 : CubicField) = 0 := CharTwo.two_eq_zero
  have hprod : (g - 1) * (g ^ 3 + g + 1) * (g ^ 3 + g ^ 2 + 1) = 0 := by
    linear_combination hpow + (g - 1) * g ^ 3 * htwo
  rcases mul_eq_zero.mp hprod with h | h
  · exact ⟨g, (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hg1)⟩
  · refine ⟨g + 1, ?_⟩
    linear_combination h + (g + 1) ^ 2 * htwo

private theorem cubicRoot_ne_zero {t : CubicField} (ht : t ^ 3 + t + 1 = 0) : t ≠ 0 := by
  intro h
  simp [h] at ht

private theorem cubicRoot_ne_one {t : CubicField} (ht : t ^ 3 + t + 1 = 0) : t ≠ 1 := by
  intro h
  have htwo : (2 : CubicField) = 0 := CharTwo.two_eq_zero
  rw [h, one_pow, one_add_one_eq_two, htwo, zero_add] at ht
  exact one_ne_zero ht

private noncomputable def cubicBasis (g : CubicField) (hg0 : g ≠ 0) (hg1 : g ≠ 1) :
    PrimitivePowerBasis CubicDegree :=
  PrimitivePowerBasis.ofGenerator (Units.mk0 g hg0) (cubicField_zpowers g hg0 hg1)

private theorem cubicBasis_generator (g : CubicField) (hg0 : g ≠ 0) (hg1 : g ≠ 1) :
    (cubicBasis g hg0 hg1).val.gen = g :=
  (Lib.Prelims.exists_powerBasis_of_units_generator (F := F2)
    (Units.mk0 g hg0) (cubicField_zpowers g hg0 hg1)).choose_spec

/-- In the eight-element field, a root of `X³ + X + 1` and that root plus one both give
admissible primitive power bases. -/
private theorem cubic_generators : ∃ (t : CubicField) (B B' : PrimitivePowerBasis CubicDegree),
    t ^ 3 + t + 1 = 0 ∧ B.val.gen = t ∧ B'.val.gen = t + 1 ∧ B ≠ B' := by
  obtain ⟨t, ht⟩ := exists_cubic_root
  have h0 := cubicRoot_ne_zero ht
  have h1 := cubicRoot_ne_one ht
  have hplus0 : t + 1 ≠ 0 := fun h => h1 (CharTwo.add_eq_zero.mp h)
  have hplus1 : t + 1 ≠ 1 := fun h => h0 (add_right_cancel (h.trans (zero_add 1).symm))
  refine ⟨t, cubicBasis t h0 h1, cubicBasis (t + 1) hplus0 hplus1, ht,
    cubicBasis_generator t h0 h1, cubicBasis_generator (t + 1) hplus0 hplus1, ?_⟩
  intro h
  have hgen := congrArg (fun B : PrimitivePowerBasis CubicDegree => B.val.gen) h
  rw [cubicBasis_generator, cubicBasis_generator] at hgen
  exact one_ne_zero (add_left_cancel (hgen.symm.trans (add_zero t).symm))

open Lib.Lowering (fieldMonomial invariantRow_apply packedAnswer_apply)

private def cubicQueries : Finset (Finset (Fin 4)) := {{3}}
private def cubicEntries : Finset (Fin 4) → F2 := ind {{2, 3}}
private def cubicLastPosition : cubicAnswer := ⟨2, by decide⟩

private theorem lowering_basis_eq_powWith {w : ℕ} (a : Finset (Fin w)) (ha : 0 < a.card)
    (B : PrimitivePowerBasis a.card) (i : Fin a.card) :
    loweringBasisWith a ha B (a.orderIsoOfFin rfl i) = B.val.gen ^ i.val := by
  simp only [loweringBasisWith, Module.Basis.reindex_apply, orderedBasis_eq_pow]
  change B.val.gen ^ ((a.orderIsoOfFin rfl).toEquiv.symm ((a.orderIsoOfFin rfl).toEquiv i)).val = _
  rw [Equiv.symm_apply_apply]

private theorem lowering_projection_eq_coord {w : ℕ} (a : Finset (Fin w)) (ha : 0 < a.card)
    (B : PrimitivePowerBasis a.card) (z : GaloisField 2 a.card) :
    loweringProjectionWith a ha B z = (B.orderedBasis ha).coord ⟨0, ha⟩ z := by
  simp only [loweringProjectionWith, loweringBasisWith, Module.Basis.coord_apply,
    Module.Basis.repr_reindex_apply]
  change (B.orderedBasis ha).repr z
    ((a.orderIsoOfFin rfl).toEquiv.symm ((a.orderIsoOfFin rfl).toEquiv ⟨0, ha⟩)) = _
  rw [Equiv.symm_apply_apply]

private theorem cubicRow_lookup : ∀ p : cubicAnswer,
    cubicEntries (insert p.val {3}) = if p = cubicLastPosition then 1 else 0 := by
  decide

private theorem cubicRow_value (B : PrimitivePowerBasis CubicDegree) :
    Lib.Lowering.invariantRow (loweringBasisWith cubicAnswer (by decide) B) {3} 0 cubicEntries =
      B.val.gen ^ 2 := by
  rw [invariantRow_apply]
  simp only [Pi.zero_apply, map_zero, zero_mul, add_zero]
  calc
    _ = ∑ p : cubicAnswer,
        if p = cubicLastPosition then loweringBasisWith cubicAnswer (by decide) B p else 0 := by
      refine sum_congr rfl fun p _ => ?_
      rw [cubicRow_lookup p]
      split_ifs <;> simp
    _ = _ := by
      simp only [sum_ite_eq', mem_univ, ite_true]
      have hp : cubicAnswer.orderIsoOfFin rfl ⟨2, by decide⟩ = cubicLastPosition := by
        apply Subtype.ext
        rw [Finset.coe_orderIsoOfFin_apply]
        exact (Finset.orderEmbOfFin_last (s := cubicAnswer) rfl (by decide)).trans (by decide)
      rw [← hp]
      exact lowering_basis_eq_powWith cubicAnswer (by decide) B ⟨2, by decide⟩

private theorem cubicPacked_value (B : PrimitivePowerBasis CubicDegree) :
    Lib.Lowering.packedAnswer (loweringBasisWith cubicAnswer (by decide) B) 0 cubicEntries =
      1 + B.val.gen + B.val.gen ^ 2 := by
  rw [packedAnswer_apply]
  simp only [Pi.zero_apply, map_zero, add_zero, mul_one]
  have hsum : (∑ i : Fin CubicDegree, B.val.gen ^ i.val) =
      ∑ p : cubicAnswer, loweringBasisWith cubicAnswer (by decide) B p :=
    Fintype.sum_equiv (cubicAnswer.orderIsoOfFin rfl).toEquiv
      _ _ (fun i => (lowering_basis_eq_powWith cubicAnswer (by decide) B i).symm)
  rw [← hsum]
  change (∑ i : Fin 3, B.val.gen ^ i.val) = _
  rw [Fin.sum_univ_three]
  simp

private theorem cubicLowering_value (B : PrimitivePowerBasis CubicDegree) :
    gapOneLoweringWith cubicAnswer (by decide) B cubicQueries 0 cubicEntries =
      (B.orderedBasis (by decide)).coord 0
        ((1 + B.val.gen + B.val.gen ^ 2) ^ 6 * B.val.gen ^ 2) := by
  have hmono : fieldMonomial CubicField (cubicAnswer, cubicQueries) 0 cubicEntries = 0 := by
    simp only [fieldMonomial, monomial]
    rw [prod_eq_zero (by decide : (0 : Fin 4) ∈ cubicAnswer)
      (rfl : (0 : Fin 4 → F2) 0 = 0), zero_mul, map_zero]
  simp only [gapOneLoweringWith, gapOneFieldPolynomialWith, Pi.add_apply, Pi.mul_apply,
    Pi.pow_apply, Finset.prod_apply]
  rw [hmono, zero_add, cubicPacked_value, lowering_projection_eq_coord]
  rw [cubicQueries, prod_singleton, cubicRow_value]
  rfl

private theorem cubicProjection_power (B : PrimitivePowerBasis CubicDegree) (i : Fin CubicDegree) :
    (B.orderedBasis (by decide)).coord 0 (B.val.gen ^ i.val) = if i = 0 then 1 else 0 := by
  rw [← orderedBasis_eq_pow B (by decide) i, Module.Basis.coord_apply, Module.Basis.repr_self_apply]

/-- A legal gap-one input distinguishes two primitive generators of the eight-element field. -/
theorem cubicGapOne_generators_differ :
    ∃ (t : CubicField) (B B' : PrimitivePowerBasis CubicDegree), t ^ 3 + t + 1 = 0 ∧
      B.val.gen = t ∧ B'.val.gen = t + 1 ∧ HasIsolatedPositions cubicAnswer cubicQueries ∧
      1 ≤ cubicQueries.card ∧ cubicQueries.card ≤ 2 ^ cubicAnswer.card - 1 ∧
      gapOneLoweringWith cubicAnswer (by decide) B cubicQueries 0 cubicEntries = 0 ∧
      gapOneLoweringWith cubicAnswer (by decide) B' cubicQueries 0 cubicEntries = 1 := by
  obtain ⟨t, B, B', ht, hB, hB', -⟩ := cubic_generators
  have htwo : (2 : CubicField) = 0 := CharTwo.two_eq_zero
  have hcubed : t ^ 3 = t + 1 := by linear_combination ht - (t + 1) * htwo
  have hfourth : t ^ 4 = t ^ 2 + t := by linear_combination t * hcubed
  have hfifth : t ^ 5 = 1 + t + t ^ 2 := by linear_combination t ^ 2 * hcubed + hcubed
  have hplusSquare : (t + 1) ^ 2 = t ^ 2 + 1 := by linear_combination t * htwo
  have hbase : 1 + (t + 1) + (t + 1) ^ 2 = 1 + t + t ^ 2 := by
    linear_combination (t + 1) * htwo
  have hseven : t ^ 7 = 1 := by
    have h : (Units.mk0 t (cubicRoot_ne_zero ht)) ^ Nat.card CubicFieldˣ = 1 := pow_card_eq_one'
    rw [cubicField_card_units] at h
    simpa only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] using congrArg Units.val h
  have halpha : (1 + t + t ^ 2) ^ 6 = t ^ 2 := by
    rw [← hfifth, ← pow_mul, show 5 * 6 = 7 * 4 + 2 by decide, pow_add, pow_mul, hseven,
      one_pow, one_mul]
  have hone (P : PrimitivePowerBasis CubicDegree) : (P.orderedBasis (by decide)).coord 0 1 = 1 := by
    simpa using cubicProjection_power P 0
  have hgen (P : PrimitivePowerBasis CubicDegree) : (P.orderedBasis (by decide)).coord 0 P.val.gen = 0 := by
    simpa using cubicProjection_power P 1
  refine ⟨t, B, B', ht, hB, hB', ?_, by decide, by decide, ?_, ?_⟩
  · intro u hu
    have heq : u = {3} := mem_singleton.mp hu
    subst u
    refine ⟨3, by decide, by decide, by decide, ?_⟩
    intro v hv hne
    exact (hne (mem_singleton.mp hv)).elim
  · rw [cubicLowering_value, hB, halpha, ← pow_add]
    change (B.orderedBasis (by decide)).coord 0 (t ^ 4) = _
    have ht₄ : t ^ 4 = B.val.gen ^ 2 + B.val.gen := by rw [hB, hfourth]
    rw [ht₄, map_add, hgen, add_zero]
    exact cubicProjection_power B 2
  · rw [cubicLowering_value, hB', hbase, halpha, hplusSquare, mul_add, ← pow_add, mul_one]
    change (B'.orderedBasis (by decide)).coord 0 (t ^ 4 + t ^ 2) = _
    have hsum : t ^ 4 + t ^ 2 = 1 + B'.val.gen := by
      rw [hB', hfourth]
      linear_combination (t ^ 2 - 1) * htwo
    rw [hsum, map_add, hone, hgen, add_zero]

open Lib.Lowering (invariantRow packedAnswer)

local instance : NeZero (lagrangeWidth 2) := ⟨by decide⟩

private def leftPos (p : Fin (lagrangeWidth 2)) (i : Fin 3) : Fin (lagrangeWidth 2) :=
  lagrangeLiftPosition 1 (cycAdd (w := lagrangeWidth 1) (Fin.cast rfl p) (i.val + 1))

private def rightPos (p : Fin (lagrangeWidth 2)) (i : Fin 3) : Fin (lagrangeWidth 2) :=
  lagrangeLiftPosition 1 (cycAdd (cycAdd (w := lagrangeWidth 1) (Fin.cast rfl p)
    (lagrangeWidth 1)) (i.val + 1))

private abbrev LiftLabel := Fin (lagrangeWidth 2) × Fin 3 × Fin 3

private def liftAnswerPositions (v : LiftLabel) : Fin 3 → Fin (lagrangeWidth 2) :=
  let (p, left, right) := v
  ![p, leftPos p left, rightPos p right]

private def liftQueries (v : LiftLabel) : Fin 4 → Finset (Fin (lagrangeWidth 2)) :=
  let (p, left, right) := v
  ![{leftPos p (left + 1)}, {leftPos p (left + 2)},
    {rightPos p (right + 1)}, {rightPos p (right + 2)}]

private def liftAnswerSet (v : LiftLabel) : Finset (Fin (lagrangeWidth 2)) :=
  univ.image (liftAnswerPositions v)

private def singletonQueries (a : Finset (Fin (lagrangeWidth 2))) : Finset (Finset (Fin (lagrangeWidth 2))) :=
  (univ \ a).image fun p => {p}

private theorem liftLabel_geometry :
    ∀ v, Function.Injective (liftAnswerPositions v) ∧ Function.Injective (liftQueries v) ∧
      univ.image (liftQueries v) = singletonQueries (liftAnswerSet v) := by
  decide

private def answerTriples : Finset (Finset (Fin (lagrangeWidth 2))) :=
  (univ : Finset (Fin (lagrangeWidth 2))).powersetCard 3

private noncomputable abbrev stageOnePoly (choices : LagrangeFieldChoices) : MLPoly (Fin 3) :=
  rename (Fin.cast (rfl : lagrangeWidth 1 = 3)) (lagrangeTowerWith choices 1)

private theorem stageOne_sum (choices : LagrangeFieldChoices) (l : Fin 3 → F2)
    (y : Finset (Fin 3) → F2) : stageOnePoly choices l y =
      ∑ p : Fin 3, l p * y {p + 1} * y {p + 2} := by
  change (∑ p : Fin 3, l (lagrangeLiftPosition 0 p) *
    y ((univ : Finset (Fin 1)).image (lagrangeLiftPosition 0 ∘ blockMap 1 p)) *
    y ((univ : Finset (Fin 1)).image (lagrangeLiftPosition 0 ∘ blockMap 1 (cycAdd p 1)))) =
    ∑ p : Fin 3, l p * y {p + 1} * y {p + 2}
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  rfl

private theorem liftLabel_monomial (p : Fin (lagrangeWidth 2)) (l : Fin (lagrangeWidth 2) → F2)
    (y : Finset (Fin (lagrangeWidth 2)) → F2) (i j : Fin 3) :
    l p * (l (leftPos p i) *
      y {leftPos p (i + 1)} * y {leftPos p (i + 2)}) *
      (l (rightPos p j) *
        y {rightPos p (j + 1)} * y {rightPos p (j + 2)}) =
      monomial (liftAnswerSet (p, i, j)) (singletonQueries (liftAnswerSet (p, i, j))) l y := by
  obtain ⟨hanswer, hquery, hsets⟩ := liftLabel_geometry (p, i, j)
  rw [monomial, ← hsets, liftAnswerSet, prod_image hanswer.injOn, prod_image hquery.injOn]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, liftAnswerPositions, liftQueries,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  ac_rfl

private noncomputable abbrev cycleLiftTwo (choices : LagrangeFieldChoices) : MLPoly (Fin (lagrangeWidth 2)) :=
  rename (lagrangeLiftPosition 1) (lift (lagrangeTowerWith choices 1))

private theorem stageTwo_lift_raw (choices : LagrangeFieldChoices) :
    cycleLiftTwo choices = fun l y =>
      ∑ v : LiftLabel, monomial (liftAnswerSet v) (singletonQueries (liftAnswerSet v)) l y := by
  funext l y
  simp only [cycleLiftTwo, rename, lift, blockCopy]
  change (∑ p : Fin (lagrangeWidth 2), l p *
    stageOnePoly choices (l ∘ leftPos p) (fun a => y (a.image (leftPos p))) *
    stageOnePoly choices (l ∘ rightPos p) (fun a => y (a.image (rightPos p)))) = _
  simp only [stageOne_sum, Function.comp_apply, image_singleton]
  simp_rw [mul_sum, sum_mul, liftLabel_monomial]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type, sum_comm]

/-- A linear evaluation of the coefficient-one terms agrees with summing the same
weights over the original monomials, including repetitions. -/
private theorem sum_terms_of_monomials {X T : Type} [Fintype X] [DecidableEq X] [Fintype T]
    (term : T → Finset X × Finset (Finset X)) (weight : (Finset X × Finset (Finset X)) → F2) :
    (∑ m ∈ MLPoly.terms (fun l y => ∑ i : T, monomial (term i).1 (term i).2 l y),
      weight m) = ∑ i : T, weight (term i) := by
  let F : MLPoly X := fun l y => ∑ i : T, monomial (term i).1 (term i).2 l y
  have coeff (m : Finset X × Finset (Finset X)) :
      F.coeff m.1 m.2 = ∑ i : T, if m = term i then 1 else 0 := by
    unfold MLPoly.coeff F
    simp_rw [sum_comm (t := (univ : Finset T))]
    change (∑ i : T, (monomial (term i).1 (term i).2).coeff m.1 m.2) = _
    simp only [Lib.BooleanCube.coeff_monomial]
  change ∑ m ∈ F.terms, weight m = _
  calc
    _ = ∑ m : Finset X × Finset (Finset X), F.coeff m.1 m.2 * weight m := by
      rw [MLPoly.terms, sum_filter]
      refine sum_congr rfl fun m _ => ?_
      have bit_cases : ∀ u : F2, u = 0 ∨ u = 1 := by decide
      obtain h | h := bit_cases (F.coeff m.1 m.2) <;> simp [h]
    _ = ∑ i : T, ∑ m : Finset X × Finset (Finset X),
        (if m = term i then 1 else 0) * weight m := by
      simp_rw [coeff, sum_mul]
      rw [sum_comm]
    _ = _ := by simp [ite_mul]

private def hubTriple : Finset (Fin (lagrangeWidth 2)) := {0, 3, 6}

private def starEntries : Finset (Fin (lagrangeWidth 2)) → F2 :=
  ind {{1, 3}, {2, 3}, {3, 4}, {3, 5}}

/-- The entries supported on the four edges of the star leave only the triple containing
the hub and both isolated vertices. -/
private theorem star_vanishing_row :
    ∀ a : answerTriples, a.val ≠ hubTriple → ∃ q ∈ (univ \ a.val), ∀ p ∈ a.val,
      starEntries (insert p {q}) = 0 := by
  decide

private theorem star_active_rows :
    ∀ q ∈ (univ \ hubTriple), ∀ p ∈ hubTriple,
      starEntries (insert p {q}) = if p = 3 then 1 else 0 := by
  decide

private theorem fieldMonomial_at_zero (a : Finset (Fin (lagrangeWidth 2))) (ha : 0 < a.card)
    (S : Finset (Finset (Fin (lagrangeWidth 2)))) : fieldMonomial (GaloisField 2 a.card) (a, S) 0 starEntries = 0 := by
  obtain ⟨p, hp⟩ := card_pos.mp ha
  simp only [fieldMonomial, monomial]
  rw [prod_eq_zero hp (rfl : (0 : Fin (lagrangeWidth 2) → F2) p = 0), zero_mul, map_zero]

private theorem gapOneLowering_off_hub (a : Finset (Fin (lagrangeWidth 2))) (hcard : a ∈ answerTriples)
    (hneq : a ≠ hubTriple) (ha : 0 < a.card) (B : PrimitivePowerBasis a.card) :
    gapOneLoweringWith a ha B (singletonQueries a) 0 starEntries = 0 := by
  obtain ⟨q, hq, hzero⟩ := star_vanishing_row ⟨a, hcard⟩ hneq
  have hz : invariantRow (loweringBasisWith a ha B) {q} 0 starEntries = 0 := by
    rw [invariantRow_apply]
    simp only [Pi.zero_apply, map_zero, zero_mul, add_zero]
    exact sum_eq_zero fun p _ => by rw [hzero p p.property, map_zero, mul_zero]
  have hprod : (∏ u ∈ singletonQueries a,
      invariantRow (loweringBasisWith a ha B) u 0 starEntries) = 0 :=
    prod_eq_zero (mem_image_of_mem _ hq) hz
  simp only [gapOneLoweringWith, gapOneFieldPolynomialWith, Pi.add_apply, Pi.mul_apply,
    Finset.prod_apply]
  rw [fieldMonomial_at_zero a ha, hprod, mul_zero, zero_add, map_zero]

private abbrev HubDegree := hubTriple.card

private theorem hubDegree_pos : 0 < HubDegree := by decide

private theorem hub_rank :
    hubTriple.orderIsoOfFin rfl ⟨1, by decide⟩ = (⟨3, by decide⟩ : hubTriple) := by
  let first : Fin HubDegree := ⟨0, by decide⟩
  let middle : Fin HubDegree := ⟨1, by decide⟩
  let last : Fin HubDegree := ⟨2, by decide⟩
  let iso := hubTriple.orderIsoOfFin rfl
  have hfirst : (iso first).val = 0 := by
    change (hubTriple.orderIsoOfFin rfl first).val = 0
    rw [Finset.coe_orderIsoOfFin_apply]
    exact (Finset.orderEmbOfFin_zero (s := hubTriple) rfl (by decide)).trans (by decide)
  have hlast : (iso last).val = 6 := by
    change (hubTriple.orderIsoOfFin rfl last).val = 6
    rw [Finset.coe_orderIsoOfFin_apply]
    exact (Finset.orderEmbOfFin_last (s := hubTriple) rfl (by decide)).trans (by decide)
  have hlower : (iso first).val < (iso middle).val := iso.strictMono (by decide)
  have hupper : (iso middle).val < (iso last).val := iso.strictMono (by decide)
  have hmem := (iso middle).property
  rw [hfirst] at hlower
  rw [hlast] at hupper
  simp only [hubTriple, mem_insert, mem_singleton] at hmem
  apply Subtype.ext
  exact (hmem.resolve_left (ne_of_gt hlower)).resolve_right (ne_of_lt hupper)

private theorem star_packed (B : PrimitivePowerBasis HubDegree) :
    packedAnswer (loweringBasisWith hubTriple (by decide) B) 0 starEntries =
      1 + B.val.gen + B.val.gen ^ 2 := by
  rw [packedAnswer_apply]
  simp only [Pi.zero_apply, map_zero, add_zero, mul_one]
  have hsum : (∑ i : Fin HubDegree, B.val.gen ^ i.val) =
      ∑ p : hubTriple, loweringBasisWith hubTriple (by decide) B p :=
    Fintype.sum_equiv (hubTriple.orderIsoOfFin rfl).toEquiv _ _
      (fun i => (lowering_basis_eq_powWith hubTriple (by decide) B i).symm)
  rw [← hsum]
  change (∑ i : Fin 3, B.val.gen ^ i.val) = _
  rw [Fin.sum_univ_three]
  simp

private theorem star_row (B : PrimitivePowerBasis HubDegree) (q : Fin (lagrangeWidth 2)) (hq : q ∈ (univ \ hubTriple)) :
    invariantRow (loweringBasisWith hubTriple (by decide) B) {q} 0 starEntries = B.val.gen := by
  let hub : hubTriple := ⟨3, by decide⟩
  rw [invariantRow_apply]
  simp only [Pi.zero_apply, map_zero, zero_mul, add_zero]
  calc
    _ = ∑ p : hubTriple, if p = hub then loweringBasisWith hubTriple (by decide) B p else 0 := by
      refine sum_congr rfl fun p _ => ?_
      rw [star_active_rows q hq p.val p.property]
      by_cases hp : p.val = 3 <;> simp [hp, hub, Subtype.ext_iff]
    _ = _ := by
      simp only [sum_ite_eq', mem_univ, ite_true]
      rw [show hub = hubTriple.orderIsoOfFin rfl ⟨1, by decide⟩ from hub_rank.symm]
      exact (lowering_basis_eq_powWith hubTriple (by decide) B ⟨1, by decide⟩).trans (pow_one _)

private theorem star_activeFiber :
    ((univ.filter fun v : LiftLabel => liftAnswerSet v = hubTriple).card % 2) = 1 := by decide

private noncomputable def starProjection {m : ℕ} (hm : 0 < m)
    (B : PrimitivePowerBasis m) : F2 :=
  (B.orderedBasis hm).coord ⟨0, hm⟩ ((1 + B.val.gen + B.val.gen ^ 2) ^ 3 * B.val.gen ^ 4)

private theorem applyStageTwo (choices : LagrangeFieldChoices)
    (F : MLPoly (Fin (lagrangeWidth 2))) :
    applyLagrangeLoweringsWith choices 2 1 F = lagrangeLoweringStepWith choices 3 F := by
  unfold applyLagrangeLoweringsWith
  rw [show ((List.range' (2 + 1) (2 - 1)).reverse.take 1) = [3] by decide]
  simp only [List.foldl_cons, List.foldl_nil]

private theorem stageTwo_star (choices : LagrangeFieldChoices) :
    lagrangeTowerWith choices 2 0 starEntries =
      starProjection hubDegree_pos (choices.lowering HubDegree) := by
  let evaluateLowered (m : Finset (Fin (lagrangeWidth 2)) × Finset (Finset (Fin (lagrangeWidth 2)))) :=
    if h : m.1.card = 3 ∧ 0 < 3 then
      gapOneLoweringWith m.1 (h.1 ▸ h.2) (choices.lowering m.1.card) m.2 0 starEntries
    else monomial m.1 m.2 0 starEntries
  have hTower : lagrangeTowerWith choices 2 =
      lagrangeLoweringStepWith choices 3 (cycleLiftTwo choices) := by
    rw [lagrangeTowerWith, applyStageTwo]
  rewrite [hTower]
  unfold lagrangeLoweringStepWith
  change (∑ m ∈ (cycleLiftTwo choices).terms, evaluateLowered m) = _
  rewrite [stageTwo_lift_raw, sum_terms_of_monomials
    (fun v : LiftLabel => (liftAnswerSet v, singletonQueries (liftAnswerSet v))) evaluateLowered]
  have hform (v : LiftLabel) :
      evaluateLowered (liftAnswerSet v, singletonQueries (liftAnswerSet v)) =
        if liftAnswerSet v = hubTriple then evaluateLowered (hubTriple, singletonQueries hubTriple)
        else 0 := by
    by_cases hv : liftAnswerSet v = hubTriple
    · simp only [hv, ite_true]
    · rw [ite_eq_right hv]
      have hc : (liftAnswerSet v).card = 3 :=
        (card_image_of_injective _ (liftLabel_geometry v).1).trans (by decide)
      have hm : liftAnswerSet v ∈ answerTriples := mem_powersetCard.mpr ⟨subset_univ _, hc⟩
      unfold evaluateLowered
      rw [dite_eq_left ⟨hc, by decide⟩]
      exact gapOneLowering_off_hub _ hm hv _ _
  simp only [hform]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hcast := congrArg (fun k : ℕ => (k : F2)) star_activeFiber
  rw [ZMod.natCast_mod, Nat.cast_one] at hcast
  rw [hcast, one_mul]
  rw [show evaluateLowered (hubTriple, singletonQueries hubTriple) =
    gapOneLoweringWith hubTriple (by decide) (choices.lowering HubDegree)
      (singletonQueries hubTriple) 0 starEntries from by unfold evaluateLowered; rw [dite_eq_left (by decide)]]
  let B := choices.lowering HubDegree
  have hmono := fieldMonomial_at_zero hubTriple (by decide) (singletonQueries hubTriple)
  have hprod : (∏ u ∈ singletonQueries hubTriple,
      invariantRow (loweringBasisWith hubTriple (by decide) B) u 0 starEntries) =
      B.val.gen ^ 4 := by
    calc
      _ = ∏ u ∈ singletonQueries hubTriple, B.val.gen := by
        refine prod_congr rfl fun u hu => ?_
        obtain ⟨q, hq, rfl⟩ := mem_image.mp hu
        exact star_row B q hq
      _ = _ := by rw [prod_const]; rfl
  simp only [gapOneLoweringWith, gapOneFieldPolynomialWith, Pi.add_apply, Pi.mul_apply,
    Pi.pow_apply, Finset.prod_apply]
  rw [hmono, zero_add, star_packed, hprod, lowering_projection_eq_coord, starProjection]
  rfl
private noncomputable def choicesAtThree (B : PrimitivePowerBasis CubicDegree) : LagrangeFieldChoices :=
  { LagrangeFieldChoices.canonical with
    lowering := fun m => if h : m = CubicDegree then h.symm ▸ B else LagrangeFieldChoices.canonical.lowering m }

private theorem cubicDegree_pos : 0 < CubicDegree := by decide

private theorem stageTwo_cubic (B : PrimitivePowerBasis CubicDegree) :
    lagrangeTowerWith (choicesAtThree B) 2 0 starEntries =
      (B.orderedBasis cubicDegree_pos).coord (0 : Fin CubicDegree)
        ((1 + B.val.gen + B.val.gen ^ 2) ^ 3 * B.val.gen ^ 4) := by
  rw [stageTwo_star]
  change starProjection cubicDegree_pos ((choicesAtThree B).lowering CubicDegree) = _
  have hchoice : (choicesAtThree B).lowering CubicDegree = B := by simp [choicesAtThree]
  rewrite [hchoice, starProjection]
  rfl

/-- Two admissible choices of the cubic generator give different complete stage-two towers. -/
example : ∃ (t : CubicField) (B B' : PrimitivePowerBasis CubicDegree),
    t ^ 3 + t + 1 = 0 ∧ B.val.gen = t ∧ B'.val.gen = t + 1 ∧
      lagrangeTowerWith (choicesAtThree B) 2 ≠ lagrangeTowerWith (choicesAtThree B') 2 := by
  obtain ⟨t, B, B', ht, hB, hB', -⟩ := cubic_generators
  have h0 := cubicRoot_ne_zero ht
  have htwo : (2 : CubicField) = 0 := CharTwo.two_eq_zero
  have hcubed : t ^ 3 = t + 1 := by linear_combination ht - (t + 1) * htwo
  have hfifth : t ^ 5 = 1 + t + t ^ 2 := by
    linear_combination t ^ 2 * hcubed + hcubed
  have hbase : 1 + (t + 1) + (t + 1) ^ 2 = 1 + t + t ^ 2 := by
    linear_combination (t + 1) * htwo
  have hseven : t ^ 7 = 1 := by
    have h : (Units.mk0 t h0) ^ Nat.card CubicFieldˣ = 1 := pow_card_eq_one'
    rw [cubicField_card_units] at h
    simpa only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] using
      congrArg Units.val h
  have halpha : (1 + t + t ^ 2) ^ 3 = t := by
    rw [← hfifth, ← pow_mul, show 5 * 3 = 7 * 2 + 1 by decide, pow_add, pow_mul, hseven]
    simp
  have hFa : lagrangeTowerWith (choicesAtThree B) 2 0 starEntries = 1 := by
    rw [stageTwo_cubic]
    rw [hB, halpha, ← pow_succ', hfifth, ← hB, map_add, map_add]
    simpa using congrArg₂ (fun a b : F2 => a + b)
      (congrArg₂ (fun a b : F2 => a + b) (cubicProjection_power B 0) (cubicProjection_power B 1)) (cubicProjection_power B 2)
  have hFb : lagrangeTowerWith (choicesAtThree B') 2 0 starEntries = 0 := by
    rw [stageTwo_cubic]
    rw [hB', hbase, halpha, ← hcubed, ← pow_mul, ← pow_succ']
    change (B'.orderedBasis cubicDegree_pos).coord (0 : Fin CubicDegree) (t ^ 13) = _
    rw [show 13 = 7 + 3 * 2 by decide, pow_add, hseven, one_mul, pow_mul, hcubed, ← hB']
    exact cubicProjection_power B' 2
  refine ⟨t, B, B', ht, hB, hB', ?_⟩
  intro h
  exact one_ne_zero (hFa.symm.trans ((congrFun (congrFun h 0) starEntries).trans hFb))

end DesignPIR.Sanity
