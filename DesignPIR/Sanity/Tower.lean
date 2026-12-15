import DesignPIR.Defs.Tower
import DesignPIR.Proofs.lem_shift_identity
import DesignPIR.Statements.Tower
import DesignPIR.Lib.BooleanCube.Designs

/-! # Checks for the first tower stages, the lowering, and the stage conventions -/

namespace DesignPIR.Sanity

open Finset
open Lib.Lowering (fieldMonomial invariantRow_apply)

/-- The first widths are `1, 3, 7` and the query cap at stage three is four. -/
example : lagrangeWidth 0 = 1 ∧ lagrangeWidth 1 = 3 ∧ lagrangeWidth 2 = 7 ∧
    lagrangeWidth 2 ≠ 8 ∧ lagrangeQueryCap 0 = 1 ∧ lagrangeQueryCap 3 = 4 ∧
    lagrangeQueryCap 3 ≠ 3 := by
  decide

/-- The degree of `E_1` is eight and the degree of `E_2` is twelve. -/
example : stageFieldDegree 1 = 8 ∧ stageFieldDegree 2 = 12 ∧ stageFieldDegree 2 ≠ 8 := by
  decide

/-- `E_1` has `2^8` elements, which distinguishes it from the field for an exponent of four. -/
example : Nat.card (StageField 1) = 256 ∧ Nat.card (StageField 1) ≠ 16 := by
  rw [GaloisField.card 2 (stageFieldDegree 1) (by decide)]
  decide

/-- The polynomial code distinguishes the first two bit positions, even for polynomials
with just one nonzero coefficient. -/
example : binaryPolynomialCode (1 : Polynomial F2) = 1 ∧
    binaryPolynomialCode (Polynomial.X : Polynomial F2) = 2 ∧
    binaryPolynomialCode (Polynomial.X : Polynomial F2) ≠ 1 := by
  have hone : (1 : Polynomial F2).support = {0} := by
    simpa only [pow_zero] using (Polynomial.support_X_pow (R := F2) 0)
  simp [binaryPolynomialCode, Polynomial.support_X, hone]

/-- The minimum certificate compares the chosen generator to any generator of the units. -/
example {m : ℕ} (z : GaloisField 2 m) (hz : GeneratesFieldUnits z) :
    binaryPolynomialCode (minpoly F2 (galoisPowerBasis m).1.gen) ≤
      binaryPolynomialCode (minpoly F2 z) := by
  obtain ⟨u, hu, hgen⟩ := hz
  obtain ⟨B, hB⟩ := Lib.Prelims.exists_powerBasis_of_units_generator (F := F2) u hgen
  rw [hu, ← hB]
  exact (galoisPowerBasis m).2.2 B ⟨u, hB, hgen⟩

/-- The basis element at each index is the corresponding power of the stage generator. -/
theorem stage_field_basis_eq_pow (j : ℕ) (i : Fin (stageFieldDegree j)) :
    stageFieldBasis j i = stageFieldGenerator j ^ i.val := by
  simp only [stageFieldBasis, galoisBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow,
    finCongr_symm_apply_coe, stageFieldGenerator]

/-- At stage one the first two basis vectors are `1` and `θ₁`. `θ₁` generates the units and `1` does not.
The degree-zero coordinate is one on the first and zero on the second. -/
example :
    let first : Fin (stageFieldDegree 1) := ⟨0, by decide⟩
    let next : Fin (stageFieldDegree 1) := ⟨1, by decide⟩
    stageFieldBasis 1 first = 1 ∧ stageFieldBasis 1 next = stageFieldGenerator 1 ∧
      GeneratesFieldUnits (stageFieldGenerator 1) ∧ ¬ GeneratesFieldUnits (1 : StageField 1) ∧
      stageProjection 1 (stageFieldBasis 1 first) = 1 ∧
      stageProjection 1 (stageFieldBasis 1 next) = 0 := by
  intro first next
  have h₀ : stageFieldBasis 1 first = 1 := (stage_field_basis_eq_pow 1 first).trans (pow_zero _)
  have h₁ : stageFieldBasis 1 next = stageFieldGenerator 1 :=
    (stage_field_basis_eq_pow 1 next).trans (pow_one _)
  have hne : next ≠ first := by decide
  have hθ : stageFieldGenerator 1 ≠ 1 := fun h =>
    hne ((stageFieldBasis 1).injective (h₁.trans (h.trans h₀.symm)))
  have hgen : GeneratesFieldUnits (stageFieldGenerator 1) :=
    (galoisPowerBasis (stageFieldDegree 1)).2.1
  have hone : ¬ GeneratesFieldUnits (1 : StageField 1) := by
    rintro ⟨u, hu, hpowers⟩
    obtain ⟨v, hv, _⟩ := hgen
    have hu₁ : u = 1 := Units.ext hu.symm
    have hv₁ := hpowers v
    rw [hu₁, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at hv₁
    exact hθ (hv.trans (congrArg (fun g : (StageField 1)ˣ => (g : StageField 1)) hv₁))
  refine ⟨h₀, h₁, hgen, hone, ?_⟩
  change (stageFieldBasis 1).coord first (stageFieldBasis 1 first) = 1 ∧
    (stageFieldBasis 1).coord first (stageFieldBasis 1 next) = 0
  simp [Module.Basis.coord_apply, hne]

/-- The zero-index position and the last one retain their order in the first lift. -/
example : (lagrangeLiftPosition 0 (0 : Fin 3)).val = 0 ∧
    (lagrangeLiftPosition 0 (2 : Fin 3)).val = 2 ∧
    (lagrangeLiftPosition 0 (2 : Fin 3)).val ≠ 1 := by
  decide

/-- Position two is isolated in `{1,2}`. Position one is shared with `{1}`. -/
example : IsIsolatedPosition ({0} : Finset (Fin 3)) {{1}, {1, 2}} {1, 2} 2 ∧
    ¬ IsIsolatedPosition ({0} : Finset (Fin 3)) {{1}, {1, 2}} {1, 2} 1 ∧
    HasIsolatedPositions ({0} : Finset (Fin 3)) {{1}, {2}} ∧
    ¬ HasIsolatedPositions ({0} : Finset (Fin 3)) {{1}, {1, 2}} := by
  simp [HasIsolatedPositions, IsIsolatedPosition, mem_singleton]
  decide

/-- A position can fail isolation because it belongs to the answer set, because its
query set is absent from the term, or because it is outside that query set. -/
example : ¬ IsIsolatedPosition ({0} : Finset (Fin 3)) {{0}, {1}} {0} 0 ∧
    ¬ HasIsolatedPositions ({0} : Finset (Fin 3)) {{0}, {1}} ∧
    ¬ IsIsolatedPosition (∅ : Finset (Fin 2)) {{1}} {0} 0 ∧
    ¬ IsIsolatedPosition (∅ : Finset (Fin 2)) {{1}} {1} 0 := by
  simp [HasIsolatedPositions, IsIsolatedPosition, mem_singleton]

/-- The seed reads the full one-position query set and ignores the empty query set. -/
example : lagrangeTower 0 0 (ind {univ}) = 1 ∧ lagrangeTower 0 1 (ind {∅}) = 0 := by
  decide

/-- Stage one has the three terms of the lifted seed, with the pivot omitted from its two
singleton query sets. -/
example (l : Fin 3 → F2) (y : Finset (Fin 3) → F2) : lagrangeTower 1 l y =
    l 0 * y {1} * y {2} + l 1 * y {2} * y {0} + l 2 * y {0} * y {1} := by
  change (∑ p : Fin 3, l (lagrangeLiftPosition 0 p) *
    y ((univ : Finset (Fin 1)).image (lagrangeLiftPosition 0 ∘ blockMap 1 p)) *
    y ((univ : Finset (Fin 1)).image (lagrangeLiftPosition 0 ∘ blockMap 1 (cycAdd p 1)))) = _
  rw [Fin.sum_univ_three]
  rfl

/-- Requiring both entries in a lift term rejects a table that gives only one of them. -/
example : lagrangeTower 1 ![1, 0, 0] (ind ({{1}, {2}} : Finset (Finset (Fin 3)))) = 1 ∧
    lagrangeTower 1 ![1, 0, 0] (ind ({{1}} : Finset (Finset (Fin 3)))) = 0 := by
  decide

/-- The stage-three schedule lowers size five before size four. -/
example {w : ℕ} (F : MLPoly (Fin w)) :
    applyLagrangeLowerings 3 1 F = lagrangeLoweringStep 5 F ∧
    applyLagrangeLowerings 3 2 F = lagrangeLoweringStep 4 (lagrangeLoweringStep 5 F) ∧
    applyLagrangeLowerings 1 1 F = F := by
  exact ⟨rfl, rfl, rfl⟩

/-- The stage-three prefix of length zero is the cycle lift of the preceding stage. -/
example : lagrangeStagePolynomial 3 0 =
    rename (lagrangeLiftPosition 2) (lift (lagrangeTower 2)) := by
  rw [lagrangeStagePolynomial, applyLagrangeLowerings, List.take_zero, List.foldl_nil]

/-- Ending the stage-three schedule gives `H_3`. -/
example : lagrangeStagePolynomial 3 2 = lagrangeTower 3 := by
  rw [lagrangeStagePolynomial]
  conv_rhs => rw [lagrangeTower]

/-- Increasing position order determines the exponent of the corresponding basis entry. -/
theorem lowering_basis_eq_pow {w : ℕ} (a : Finset (Fin w)) (ha : 0 < a.card)
    (i : Fin a.card) :
    loweringBasis a ha (a.orderIsoOfFin rfl i) = loweringGenerator a ^ i.val := by
  simp only [loweringBasis, galoisBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow,
    finCongr_symm_apply_coe, loweringGenerator]
  change (galoisPowerBasis a.card).1.gen ^
      ((a.orderIsoOfFin rfl).toEquiv.symm ((a.orderIsoOfFin rfl).toEquiv i)).val = _
  rw [Equiv.symm_apply_apply]

/-- The first basis element in a lowering is one. -/
private theorem lowering_basis_first {w : ℕ} (a : Finset (Fin w)) (ha : 0 < a.card) :
    loweringBasis a ha (a.orderIsoOfFin rfl ⟨0, ha⟩) = 1 := by
  rw [lowering_basis_eq_pow]
  exact pow_zero _

/-- A two-position lowering assigns `1` to the smaller position and the nontrivial
generator to the larger position, even when the larger one is written first. -/
example :
    let a : Finset (Fin 3) := {2, 0}
    let first : a := ⟨0, by decide⟩
    let next : a := ⟨2, by decide⟩
    loweringBasis a (by decide) first = 1 ∧ loweringBasis a (by decide) next = loweringGenerator a ∧
      loweringGenerator a ≠ 1 := by
  intro a first next
  have ha : 0 < a.card := by decide
  have ha₁ : 1 < a.card := by decide
  let x : a := a.orderIsoOfFin rfl ⟨0, ha⟩
  let y : a := a.orderIsoOfFin rfl ⟨1, ha₁⟩
  have hlt : x.val < y.val := (a.orderIsoOfFin rfl).strictMono
    (show (⟨0, ha⟩ : Fin a.card) < ⟨1, ha₁⟩ from Nat.zero_lt_one)
  have hx : x.val = 2 ∨ x.val = 0 := by simpa only [a, mem_insert, mem_singleton] using x.2
  have hy : y.val = 2 ∨ y.val = 0 := by simpa only [a, mem_insert, mem_singleton] using y.2
  have hxy : x.val = 0 ∧ y.val = 2 := by
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> omega
  have h₀ : a.orderIsoOfFin rfl ⟨0, ha⟩ = first := Subtype.ext hxy.1
  have h₁ : a.orderIsoOfFin rfl ⟨1, ha₁⟩ = next := Subtype.ext hxy.2
  have hfirst : loweringBasis a ha first = 1 := h₀ ▸ lowering_basis_first a ha
  have hnext : loweringBasis a ha next = loweringGenerator a := by
    rw [← h₁, lowering_basis_eq_pow]
    exact pow_one _
  refine ⟨hfirst, hnext, fun h => ?_⟩
  exact (by decide : next ≠ first) ((loweringBasis a ha).injective (hnext.trans (h.trans hfirst.symm)))

/-- The lowering projection sends the first basis element to one and the second to zero. -/
example {w : ℕ} (a : Finset (Fin w)) (ha : 1 < a.card) :
    loweringProjection a (by omega) 1 = 1 ∧
    loweringProjection a (by omega) (loweringBasis a (by omega) (a.orderIsoOfFin rfl ⟨1, ha⟩)) = 0 := by
  have h₀ : (0 : ℕ) < a.card := by omega
  unfold loweringProjection
  constructor
  · rw [← lowering_basis_first a h₀]
    simp [Module.Basis.coord_apply]
  · simp [Module.Basis.coord_apply]

/-- The unprojected gap-one lowering of `λ₀y_{1}` on two positions is `y_{0,1}`.
This example has positive answer size and exactly one isolated entry. -/
private theorem gap_one_field_singleton (l : Fin 2 → F2) (y : Finset (Fin 2) → F2) :
    gapOneFieldPolynomial ({0} : Finset (Fin 2)) (by decide) {{1}} l y =
      algebraMap F2 (GaloisField 2 ({0} : Finset (Fin 2)).card) (y {0, 1}) := by
  let a : Finset (Fin 2) := {0}
  have ha : 0 < a.card := by decide
  have hfirst : loweringBasis a ha (default : a) = 1 := by
    rw [Subsingleton.elim (default : a) (a.orderIsoOfFin rfl ⟨0, ha⟩), lowering_basis_first]
  simp only [gapOneFieldPolynomial, card_singleton, show 2 ^ 1 - 1 - 1 = 0 by decide,
    Pi.add_apply, pow_zero, one_mul, Finset.prod_singleton,
    invariantRow_apply, Fintype.sum_unique, fieldMonomial, monomial, map_mul]
  let b := algebraMap F2 (GaloisField 2 a.card)
  change b (l 0) * b (y {1}) + loweringBasis a ha (default : a) *
    (b (y {0, 1}) + b (l 0) * b (y {1})) = b (y {0, 1})
  rw [hfirst, one_mul, add_comm (b (y {0, 1})), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- The same example projects to `y_{0,1}` over `F₂`. -/
private theorem gap_one_singleton (l : Fin 2 → F2) (y : Finset (Fin 2) → F2) :
    gapOneLowering ({0} : Finset (Fin 2)) (by decide) {{1}} l y = y {0, 1} := by
  rw [gapOneLowering, gap_one_field_singleton]
  let a : Finset (Fin 2) := {0}
  have ha : 0 < a.card := by decide
  have hπ : loweringProjection a ha 1 = 1 := by
    unfold loweringProjection
    rw [← lowering_basis_first a ha]
    simp [Module.Basis.coord_apply]
  change loweringProjection a ha (algebraMap F2 (GaloisField 2 a.card) (y {0, 1})) = _
  rw [show algebraMap F2 (GaloisField 2 a.card) (y {0, 1}) = y {0, 1} • (1 : GaloisField 2 a.card)
    by simp [Algebra.smul_def], map_smul, hπ, smul_eq_mul, mul_one]

/-- The two-position answer set has `Q − D = 2`. At the all-ones answer the
packed answer vanishes, so the exponent kills the invariant summand even though
its row entry `y_{0,2}` survives. -/
example :
    let a : Finset (Fin 3) := {0, 1}
    let y := ind ({{0, 2}} : Finset (Finset (Fin 3)))
    gapOneFieldPolynomial a (by decide) {{2}} 1 y = 0 := by
  intro a y
  have ha : 0 < a.card := by decide
  have hcard : a.card = 2 := by decide
  have hy : y ({2} : Finset (Fin 3)) = 0 := by decide
  have hα : Lib.Lowering.packedAnswer (loweringBasis a ha) 1 y = 0 := by
    rw [Lib.Lowering.packedAnswer_apply]
    simp [CharTwo.add_self_eq_zero]
  simp [gapOneFieldPolynomial, hα, hcard, fieldMonomial, monomial, hy]

/-- Lowering answer size one changes this term. Lowering size two keeps the same term. -/
example :
    let F := monomial ({0} : Finset (Fin 2)) {{1}}
    let y := ind ({{0, 1}} : Finset (Finset (Fin 2)))
    gapOneLowering ({0} : Finset (Fin 2)) (by decide) {{1}} 1 y = 1 ∧
      lagrangeLoweringStep 1 F 1 y = 1 ∧ lagrangeLoweringStep 2 F 1 y = 0 := by
  dsimp only
  have h : (monomial ({0} : Finset (Fin 2)) {{1}}).terms = {({0}, {{1}})} := by
    apply Lib.BooleanCube.terms_eq_of_eq_sum_monomial
    simp
  simp only [lagrangeLoweringStep, h, Finset.sum_singleton, card_singleton,
    show ¬ (1 = 2 ∧ 0 < 2) by decide, show 1 = 1 ∧ 0 < 1 by decide,
    gap_one_singleton]
  decide

/-- The singleton lowering example meets the size and isolation premises of `lem:gap-one`. -/
example :
    let a : Finset (Fin 2) := {0}
    let S : Finset (Finset (Fin 2)) := {{1}}
    0 < a.card ∧ 1 ≤ S.card ∧ S.card ≤ 2 ^ a.card - 1 ∧ HasIsolatedPositions a S := by
  simp [HasIsolatedPositions, IsIsolatedPosition, mem_singleton]

/-- Capped dictionaries include the empty set and all singletons at cap one. They exclude
two-position sets at that cap, and the answer dictionary of stage zero excludes singletons. -/
example : ∅ ∈ lagrangeQueryDictionary 1 ∧ ({1} : Finset (Fin 3)) ∈ lagrangeQueryDictionary 1 ∧
    ({0, 1} : Finset (Fin 3)) ∉ lagrangeQueryDictionary 1 ∧
    ∅ ∈ lagrangeAnswerDictionary 0 ∧ ({0} : Finset (Fin 1)) ∉ lagrangeAnswerDictionary 0 := by
  change (∅ : Finset (Fin 3)) ∈ cappedDictionary 1 ∧
    ({1} : Finset (Fin 3)) ∈ cappedDictionary 1 ∧
    ({0, 1} : Finset (Fin 3)) ∉ cappedDictionary 1 ∧
    (∅ : Finset (Fin 1)) ∈ cappedDictionary 0 ∧ ({0} : Finset (Fin 1)) ∉ cappedDictionary 0
  decide

/-- Stage zero is selected for a two-record database, and the next stage is needed for three. -/
example : firstTreeStage 2 = 0 ∧ firstTreeStage 3 = 1 := by
  decide

private abbrev SeedQuery := TableCoordinate F2 (lagrangeQueryDictionary 0)
private abbrev SeedAnswer := TableCoordinate F2 (lagrangeAnswerDictionary 0)
private abbrev SeedWord := Bits (lagrangeWidth 0)

private theorem seed_full_set_in_dictionary :
    (univ : Finset (Fin (lagrangeWidth 0))) ∈ lagrangeQueryDictionary 0 := by
  unfold lagrangeQueryDictionary cappedDictionary
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [card_univ, Fintype.card_fin]
  decide

/-- The table coordinate read by a one-position record in the seed design. -/
private def seedQueryCoordinate (z : SeedWord) : SeedQuery :=
  ⟨⟨univ, seed_full_set_in_dictionary⟩, fun p => z p.1⟩

/-- There is one answer coordinate at stage zero, on the empty set. -/
private def seedAnswerCoordinate : SeedAnswer :=
  ⟨⟨∅, by simp [lagrangeAnswerDictionary, cappedDictionary]⟩, fun _ => 0⟩

private theorem seed_answer_coordinate_eq (c : SeedAnswer) : c = seedAnswerCoordinate := by
  obtain ⟨⟨a, ha⟩, γ⟩ := c
  have hcard : a.card ≤ 0 := (mem_filter.mp ha).2
  have ha₀ : a = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
  subst a
  have hγ : γ = fun _ => 0 := by
    funext p
    exact (notMem_empty p.1 p.2).elim
  subst γ
  rfl

/-- For a single record at stage zero, the answer is that database bit times the unique
query-table entry addressed by the record in the full-position table. -/
private theorem seed_design_answer (encode : Fin 1 ↪ SeedWord) (db : Bits 1) (Y : SeedQuery → F2)
    (c : SeedAnswer) :
    designAnswer (lagrangeTower 0) (fun z => ∑ i : Fin 1, if encode i = z then db i else 0) Y c =
      db 0 * Y (seedQueryCoordinate (encode 0)) := by
  have hword (z : SeedWord) : (fun p : (∅ : Finset (Fin (lagrangeWidth 0))) => z p.1) =
      fun _ => (0 : F2) := by
    funext p
    exact (notMem_empty p.1 p.2).elim
  have hcoef (z : SeedWord) :
      (lagrangeTower 0).answerCoefficient ∅ (tableRead Y z) = Y (seedQueryCoordinate z) := by
    simp only [MLPoly.answerCoefficient, cubeCoeff, powerset_empty, sum_singleton, lagrangeTower,
      tableRead, dite_eq_left seed_full_set_in_dictionary]
    rfl
  rw [seed_answer_coordinate_eq c]
  simp [designAnswer, seedAnswerCoordinate, hword, hcoef]

/-- Embed the one record at the zero word. -/
private def seedRecord : Fin 1 ↪ SeedWord :=
  ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩

/-- This one-record scheme uses its query-table bit at the zero word. The negative control
sets the answer to zero while preserving its query algorithm and message lengths. -/
private noncomputable def seedScheme (eraseAnswer : Bool) : PIRScheme 1 2 where
  Seed := SeedQuery → F2
  State := Unit
  qlen _ := Fintype.card SeedQuery
  alen _ := Fintype.card SeedAnswer
  query i Y := ((), fun b k =>
    let c := (Fintype.equivFin SeedQuery).symm k
    Y c + if b = 0 then 0 else selectorVector (pointSelectors (seedRecord i)) c)
  answer _ db q _ := if eraseAnswer then 0 else
    db 0 * q (Fintype.equivFin SeedQuery (seedQueryCoordinate 0))
  reconstruct _ x := x 0 (Fintype.equivFin SeedAnswer seedAnswerCoordinate) +
    x 1 (Fintype.equivFin SeedAnswer seedAnswerCoordinate)

/-- The seed scheme obeys the tower relation. Keeping its lengths, queries and reconstruction
and replacing its answers with zero fails the relation on the all-ones query. -/
example : IsLagrangePIRScheme 0 (seedScheme false) ∧ ¬ IsLagrangePIRScheme 0 (seedScheme true) := by
  constructor
  · refine ⟨seedRecord, Equiv.refl _, fun _ => Fintype.equivFin SeedQuery,
      fun _ => Fintype.equivFin SeedAnswer, ?_, ?_, ?_⟩
    · intro i ω b c
      change ω ((Fintype.equivFin SeedQuery).symm (Fintype.equivFin SeedQuery c)) +
        (if b = 0 then 0 else selectorVector (pointSelectors (seedRecord i))
          ((Fintype.equivFin SeedQuery).symm (Fintype.equivFin SeedQuery c))) =
        ω c + if b = 0 then 0 else selectorVector (pointSelectors (seedRecord i)) c
      rw [Equiv.symm_apply_apply]
    · intro b db q c
      rw [seed_design_answer]
      rfl
    · intro i ω x
      have hselector (c : SeedAnswer) : selectorVector (pointSelectors (seedRecord i)) c = 1 := by
        rw [seed_answer_coordinate_eq c]
        change (∏ p : (∅ : Finset (Fin (lagrangeWidth 0))),
          pointSelectors (seedRecord i) p.1 0) = 1
        exact Fintype.prod_empty _
      have hsum (b : Fin 2) : (∑ c : SeedAnswer, x b (Fintype.equivFin SeedAnswer c) *
          selectorVector (pointSelectors (seedRecord i)) c) =
          x b (Fintype.equivFin SeedAnswer seedAnswerCoordinate) := by
        rw [Finset.sum_eq_single seedAnswerCoordinate]
        · rw [hselector, mul_one]
        · intro c _ hne
          exact (hne (seed_answer_coordinate_eq c)).elim
        · intro h
          exact (h (mem_univ _)).elim
      change x 0 (Fintype.equivFin SeedAnswer seedAnswerCoordinate) +
        x 1 (Fintype.equivFin SeedAnswer seedAnswerCoordinate) =
        ∑ b : Fin 2, ∑ c : SeedAnswer, x b (Fintype.equivFin SeedAnswer c) *
          selectorVector (pointSelectors (seedRecord i)) c
      simp only [Fin.sum_univ_two, hsum]
  · rintro ⟨encode, _, _, _, _, answerEquation, _⟩
    have h := answerEquation 0 1 1 seedAnswerCoordinate
    rw [seed_design_answer] at h
    simp [seedScheme] at h

/-! ### A gap-one lowering in which the basis order and the projection matter

The term `τ = λ₀λ₁y₂` on three positions: answer set `a = {0, 1}`, one query set `{2}`, field
`GF(4)`, `D = 1` and `Q − D = 2`. The basis is `e₀ = 1, e₁ = θ` with `θ² = θ + 1`. -/

noncomputable section GapOnePair

/-- The answer set `{0, 1}` on three positions. -/
private abbrev pairSet : Finset (Fin 3) := {0, 1}

/-- The answer set has positive size. -/
private theorem pairSet_pos : 0 < pairSet.card := by decide

/-- The smaller position `0` of the answer set. -/
private abbrev pairLow : pairSet := ⟨0, by decide⟩

/-- The larger position `1` of the answer set. -/
private abbrev pairHigh : pairSet := ⟨1, by decide⟩

/-- The lowering field `GF(4)` of the answer set. -/
private abbrev PairField := GaloisField 2 pairSet.card

/-- The conventional generator `θ` of `GF(4)`. -/
private def pairGen : PairField := loweringGenerator pairSet

/-- The lowering basis of the answer set. -/
private abbrev pairBasis := loweringBasis pairSet pairSet_pos

/-- The increasing enumeration sends index `0` to position `0`. -/
private theorem pair_iso_low : pairSet.orderIsoOfFin rfl ⟨0, pairSet_pos⟩ = pairLow := by
  have h1 : 1 < pairSet.card := by decide
  have hlt : (pairSet.orderIsoOfFin rfl ⟨0, pairSet_pos⟩).val <
      (pairSet.orderIsoOfFin rfl ⟨1, h1⟩).val :=
    (pairSet.orderIsoOfFin rfl).strictMono
      (show (⟨0, pairSet_pos⟩ : Fin pairSet.card) < ⟨1, h1⟩ from Nat.zero_lt_one)
  have hx : (pairSet.orderIsoOfFin rfl ⟨0, pairSet_pos⟩).val = 0 ∨
      (pairSet.orderIsoOfFin rfl ⟨0, pairSet_pos⟩).val = 1 := by
    simpa only [pairSet, mem_insert, mem_singleton] using
      (pairSet.orderIsoOfFin rfl ⟨0, pairSet_pos⟩).2
  have hy : (pairSet.orderIsoOfFin rfl ⟨1, h1⟩).val = 0 ∨
      (pairSet.orderIsoOfFin rfl ⟨1, h1⟩).val = 1 := by
    simpa only [pairSet, mem_insert, mem_singleton] using (pairSet.orderIsoOfFin rfl ⟨1, h1⟩).2
  apply Subtype.ext
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp_all

/-- The increasing enumeration sends index `1` to position `1`. -/
private theorem pair_iso_high : pairSet.orderIsoOfFin rfl ⟨1, by decide⟩ = pairHigh := by
  have h1 : 1 < pairSet.card := by decide
  have hlt : (pairSet.orderIsoOfFin rfl ⟨0, pairSet_pos⟩).val <
      (pairSet.orderIsoOfFin rfl ⟨1, h1⟩).val :=
    (pairSet.orderIsoOfFin rfl).strictMono
      (show (⟨0, pairSet_pos⟩ : Fin pairSet.card) < ⟨1, h1⟩ from Nat.zero_lt_one)
  have hx : (pairSet.orderIsoOfFin rfl ⟨0, pairSet_pos⟩).val = 0 ∨
      (pairSet.orderIsoOfFin rfl ⟨0, pairSet_pos⟩).val = 1 := by
    simpa only [pairSet, mem_insert, mem_singleton] using
      (pairSet.orderIsoOfFin rfl ⟨0, pairSet_pos⟩).2
  have hy : (pairSet.orderIsoOfFin rfl ⟨1, h1⟩).val = 0 ∨
      (pairSet.orderIsoOfFin rfl ⟨1, h1⟩).val = 1 := by
    simpa only [pairSet, mem_insert, mem_singleton] using (pairSet.orderIsoOfFin rfl ⟨1, h1⟩).2
  apply Subtype.ext
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp_all

/-- The basis assigns `1` to position `0`. -/
private theorem pair_basis_low : pairBasis pairLow = 1 := by
  rw [← pair_iso_low, lowering_basis_eq_pow]
  exact pow_zero _

/-- The basis assigns `θ` to position `1`. -/
private theorem pair_basis_high : pairBasis pairHigh = pairGen := by
  rw [← pair_iso_high, lowering_basis_eq_pow]
  exact pow_one _

/-- The generator is not `1`, since the basis is injective. -/
private theorem pair_gen_ne_one : pairGen ≠ 1 := by
  intro h
  have : pairBasis pairHigh = pairBasis pairLow := by rw [pair_basis_low, pair_basis_high, h]
  exact absurd (pairBasis.injective this) (by decide)

/-- The generator is not `0`, since it is a basis vector. -/
private theorem pair_gen_ne_zero : pairGen ≠ 0 := by
  rw [← pair_basis_high]
  exact pairBasis.ne_zero pairHigh

/-- The generator satisfies `θ³ = 1` in `GF(4)`. -/
private theorem pair_gen_cube : pairGen ^ 3 = 1 := by
  let _ : Fintype PairField := Fintype.ofFinite PairField
  have hc : Fintype.card PairField = 4 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 pairSet.card (by decide)]
    decide
  have h := FiniteField.pow_card_sub_one_eq_one pairGen pair_gen_ne_zero
  rwa [hc] at h

/-- The generator satisfies `θ² = θ + 1`. -/
private theorem pair_gen_sq : pairGen ^ 2 = pairGen + 1 := by
  have h2 : (2 : PairField) = 0 := CharTwo.two_eq_zero
  have hprod : (pairGen - 1) * (pairGen ^ 2 + pairGen + 1) = 0 := by
    linear_combination pair_gen_cube
  have hq : pairGen ^ 2 + pairGen + 1 = 0 :=
    (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr pair_gen_ne_one)
  linear_combination hq - (pairGen + 1) * h2

/-- The lowering projection reads the coefficient `c₀` of `c₀ + c₁θ`. -/
private theorem pair_proj (c₀ c₁ : F2) :
    loweringProjection pairSet pairSet_pos
      (algebraMap F2 PairField c₀ + algebraMap F2 PairField c₁ * pairGen) = c₀ := by
  have hx : algebraMap F2 PairField c₀ + algebraMap F2 PairField c₁ * pairGen =
      c₀ • pairBasis pairLow + c₁ • pairBasis pairHigh := by
    rw [pair_basis_low, pair_basis_high, Algebra.smul_def, Algebra.smul_def, mul_one]
  unfold loweringProjection
  rw [hx, pair_iso_low]
  simp [Module.Basis.coord_apply]

/-- A sum over the answer set has the two summands at positions `0` and `1`. -/
private theorem pair_sum (f : pairSet → PairField) :
    ∑ p : pairSet, f p = f pairLow + f pairHigh := by
  rw [show (univ : Finset pairSet) = {pairLow, pairHigh} by decide, sum_insert (by decide),
    sum_singleton]

/-- The lowering of `λ₀λ₁y₂` is `λ₀y₀₂ + λ₁y₀₂ + λ₀y₂ + y₁₂ + λ₁y₁₂`. -/
private theorem gap_one_pair_formula (l : Fin 3 → F2) (y : Finset (Fin 3) → F2) :
    gapOneLowering pairSet pairSet_pos {{2}} l y =
      l 0 * y {0, 2} + l 1 * y {0, 2} + l 0 * y {2} + y {1, 2} + l 1 * y {1, 2} := by
  have hexp : 2 ^ pairSet.card - 1 - ({{2}} : Finset (Finset (Fin 3))).card = 2 := by decide
  have h2 : (2 : PairField) = 0 := CharTwo.two_eq_zero
  have hA : (∏ p ∈ pairSet, l p) = l 0 * l 1 := by simp [pairSet]
  simp only [gapOneLowering, gapOneFieldPolynomial, Pi.add_apply, Pi.mul_apply, Pi.pow_apply,
    prod_singleton, hexp, fieldMonomial, monomial, hA]
  rw [Lib.Lowering.packedAnswer_apply, invariantRow_apply, pair_sum, pair_sum]
  change loweringProjection pairSet pairSet_pos (algebraMap F2 PairField (l 0 * l 1 * y {2}) +
    (pairBasis pairLow * (1 + algebraMap F2 PairField (l 0)) +
      pairBasis pairHigh * (1 + algebraMap F2 PairField (l 1))) ^ 2 *
    (pairBasis pairLow * (algebraMap F2 PairField (y {0, 2}) +
        algebraMap F2 PairField (l 0) * algebraMap F2 PairField (y {2})) +
      pairBasis pairHigh * (algebraMap F2 PairField (y {1, 2}) +
        algebraMap F2 PairField (l 1) * algebraMap F2 PairField (y {2})))) = _
  rw [pair_basis_low, pair_basis_high]
  set Y2 := y {2}
  set Y02 := y {0, 2}
  set Y12 := y {1, 2}
  set b := algebraMap F2 PairField
  set θ := pairGen
  have t2 : (2 : F2) = 0 := by decide
  rcases Lib.Lowering.bit_eq_zero_or_one (l 0) with h0 | h0 <;>
    rcases Lib.Lowering.bit_eq_zero_or_one (l 1) with h1 | h1 <;> rw [h0, h1]
  · -- `λ = (0, 0)`: `Ĝ = y₁₂ + θ(y₀₂ + y₁₂)`.
    rw [show b (0 * 0 * Y2) + (1 * (1 + b 0) + θ * (1 + b 0)) ^ 2 *
        (1 * (b Y02 + b 0 * b Y2) + θ * (b Y12 + b 0 * b Y2)) = b Y12 + b (Y02 + Y12) * θ by
      simp only [b, map_zero, map_add, zero_mul, mul_zero, add_zero, zero_add, one_mul]
      linear_combination (b Y12 * θ + 3 * b Y12 + b Y02) * pair_gen_sq +
        (θ * (b Y02 + 2 * b Y12) + b Y02 + b Y12) * h2]
    rw [pair_proj]; ring
  · -- `λ = (0, 1)`: `Ĝ = y₀₂ + θ(y₁₂ + y₂)`.
    rw [show b (0 * 1 * Y2) + (1 * (1 + b 0) + θ * (1 + b 1)) ^ 2 *
        (1 * (b Y02 + b 0 * b Y2) + θ * (b Y12 + b 1 * b Y2)) = b Y02 + b (Y12 + Y2) * θ by
      simp only [b, map_zero, map_one, map_add, zero_mul, add_zero, zero_add,
        one_mul]
      linear_combination (2 * θ + 2 * θ ^ 2) * (b Y02 + θ * (b Y12 + b Y2)) * h2]
    rw [pair_proj]; linear_combination (-Y12) * t2
  · -- `λ = (1, 0)`: `Ĝ = (y₀₂ + y₂ + y₁₂) + θ(y₀₂ + y₂)`.
    rw [show b (1 * 0 * Y2) + (1 * (1 + b 1) + θ * (1 + b 0)) ^ 2 *
        (1 * (b Y02 + b 1 * b Y2) + θ * (b Y12 + b 0 * b Y2)) =
        b (Y02 + Y2 + Y12) + b (Y02 + Y2) * θ by
      simp only [b, map_zero, map_one, map_add, zero_mul, mul_zero, add_zero, zero_add,
        one_mul, mul_one]
      linear_combination (5 * b Y12 + (b Y02 + b Y2) + b Y12 * θ) * pair_gen_sq +
        (2 * (b Y02 + b Y2) + 2 * θ * (b Y02 + b Y2) + 5 * θ * b Y12 + 2 * b Y12) * h2]
    rw [pair_proj]; ring
  · -- `λ = (1, 1)`: `α = 0`, so `Ĝ = τ = y₂`.
    rw [show b (1 * 1 * Y2) + (1 * (1 + b 1) + θ * (1 + b 1)) ^ 2 *
        (1 * (b Y02 + b 1 * b Y2) + θ * (b Y12 + b 1 * b Y2)) = b Y2 + b 0 * θ by
      simp only [b, map_zero, map_one, zero_mul, mul_zero, add_zero,
        one_mul, mul_one, CharTwo.add_self_eq_zero]
      ring]
    rw [pair_proj]; linear_combination (-Y02 - Y12) * t2

/-- The lowering of `λ₀λ₁y₂` has five terms, answer sets `∅, {0}, {1}` and one row entry each. -/
example : (gapOneLowering pairSet pairSet_pos {{2}}).terms =
    {(∅, {{1, 2}}), ({0}, {{0, 2}}), ({1}, {{0, 2}}), ({0}, {{2}}), ({1}, {{1, 2}})} := by
  apply Lib.BooleanCube.terms_eq_of_eq_sum_monomial
  funext l y
  rw [gap_one_pair_formula, sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton]
  simp [monomial]
  ring

/-- The lowering of `λ₀λ₁y₂` keeps its difference `λ₀λ₁λ₂`. -/
example : diff (gapOneLowering pairSet pairSet_pos {{2}}) = diff (monomial pairSet {{2}}) := by
  funext l y
  simp only [diff, gap_one_pair_formula, monomial, shift, Pi.add_apply]
  simp [pairSet, Finset.prod_insert, Finset.prod_singleton]
  generalize l 0 = a0 at *
  generalize l 1 = a1 at *
  generalize l 2 = a2 at *
  generalize y {0, 2} = b02 at *
  generalize y {2} = b2 at *
  generalize y {1, 2} = b12 at *
  revert a0 a1 a2 b02 b2 b12
  decide

/-- At `λ = 0` and `y = 1_{{0,2}}` the unprojected value `Ĝ` is `θ`. -/
private theorem pair_field_value :
    gapOneFieldPolynomial pairSet pairSet_pos {{2}} 0 (ind {{0, 2}}) = pairGen := by
  have hexp : 2 ^ pairSet.card - 1 - ({{2}} : Finset (Finset (Fin 3))).card = 2 := by decide
  have h2 : (2 : PairField) = 0 := CharTwo.two_eq_zero
  simp only [gapOneFieldPolynomial, Pi.add_apply, Pi.mul_apply, Pi.pow_apply,
    prod_singleton, hexp, fieldMonomial, monomial]
  rw [Lib.Lowering.packedAnswer_apply, invariantRow_apply, pair_sum, pair_sum]
  change algebraMap F2 PairField ((∏ p ∈ pairSet, (0 : Fin 3 → F2) p) *
      ind ({{0, 2}} : Finset (Finset (Fin 3))) {2}) +
    (pairBasis pairLow * (1 + algebraMap F2 PairField 0) +
      pairBasis pairHigh * (1 + algebraMap F2 PairField 0)) ^ 2 *
    (pairBasis pairLow *
        (algebraMap F2 PairField (ind ({{0, 2}} : Finset (Finset (Fin 3))) {0, 2}) +
          algebraMap F2 PairField 0 *
            algebraMap F2 PairField (ind ({{0, 2}} : Finset (Finset (Fin 3))) {2})) +
      pairBasis pairHigh *
        (algebraMap F2 PairField (ind ({{0, 2}} : Finset (Finset (Fin 3))) {1, 2}) +
          algebraMap F2 PairField 0 *
            algebraMap F2 PairField (ind ({{0, 2}} : Finset (Finset (Fin 3))) {2}))) = _
  have hy02 : ind ({{0, 2}} : Finset (Finset (Fin 3))) {0, 2} = 1 := by decide
  have hy12 : ind ({{0, 2}} : Finset (Finset (Fin 3))) {1, 2} = 0 := by decide
  have hy2 : ind ({{0, 2}} : Finset (Finset (Fin 3))) {2} = 0 := by decide
  rw [hy02, hy12, hy2, pair_basis_low, pair_basis_high]
  simp only [map_zero, map_one, mul_zero, add_zero, zero_add, mul_one]
  linear_combination pair_gen_sq + (pairGen + 1) * h2

/-- At `λ = 0` and `y = 1_{{0,2}}`, `Ĝ = θ` and the lowering, its coordinate of `1`, is `0`. -/
example : gapOneFieldPolynomial pairSet pairSet_pos {{2}} 0 (ind {{0, 2}}) = pairGen ∧
    gapOneLowering pairSet pairSet_pos {{2}} 0 (ind {{0, 2}}) = 0 := by
  refine ⟨pair_field_value, ?_⟩
  rw [gapOneLowering, pair_field_value,
    show pairGen = algebraMap F2 PairField 0 + algebraMap F2 PairField 1 * pairGen by simp,
    pair_proj]

/-- Control: the coordinate of `θ` instead of `1` would give `1` at that point, not `0`. -/
example : pairBasis.coord pairHigh
    (gapOneFieldPolynomial pairSet pairSet_pos {{2}} 0 (ind {{0, 2}})) = 1 := by
  rw [pair_field_value, ← pair_basis_high, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same]

/-- Control: the reversed basis `e₀ = θ, e₁ = 1` with the coordinate of `1` would give `1`. -/
example :
    let e' := pairBasis.reindex (Equiv.swap pairLow pairHigh)
    e'.coord pairHigh ((fieldMonomial PairField (pairSet, {{2}}) +
      Lib.Lowering.packedAnswer e' ^ 2 * Lib.Lowering.invariantRow e' {2}) 0
        (ind {{0, 2}})) = 1 := by
  intro e'
  have h2 : (2 : PairField) = 0 := CharTwo.two_eq_zero
  have hlow : e' pairLow = pairGen := by
    simp only [e', Module.Basis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_left,
      pair_basis_high]
  have hhigh : e' pairHigh = 1 := by
    simp only [e', Module.Basis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_right,
      pair_basis_low]
  have hval : (fieldMonomial PairField (pairSet, {{2}}) +
      Lib.Lowering.packedAnswer e' ^ 2 * Lib.Lowering.invariantRow e' {2}) 0
        (ind {{0, 2}}) = e' pairLow + e' pairHigh := by
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, fieldMonomial, monomial, prod_singleton]
    rw [Lib.Lowering.packedAnswer_apply, invariantRow_apply, pair_sum, pair_sum]
    change algebraMap F2 PairField ((∏ p ∈ pairSet, (0 : Fin 3 → F2) p) *
        ind ({{0, 2}} : Finset (Finset (Fin 3))) {2}) +
      (e' pairLow * (1 + algebraMap F2 PairField 0) +
        e' pairHigh * (1 + algebraMap F2 PairField 0)) ^ 2 *
      (e' pairLow * (algebraMap F2 PairField (ind ({{0, 2}} : Finset (Finset (Fin 3))) {0, 2}) +
          algebraMap F2 PairField 0 *
            algebraMap F2 PairField (ind ({{0, 2}} : Finset (Finset (Fin 3))) {2})) +
        e' pairHigh * (algebraMap F2 PairField (ind ({{0, 2}} : Finset (Finset (Fin 3))) {1, 2}) +
          algebraMap F2 PairField 0 *
            algebraMap F2 PairField (ind ({{0, 2}} : Finset (Finset (Fin 3))) {2}))) = _
    have hy02 : ind ({{0, 2}} : Finset (Finset (Fin 3))) {0, 2} = 1 := by decide
    have hy12 : ind ({{0, 2}} : Finset (Finset (Fin 3))) {1, 2} = 0 := by decide
    have hy2 : ind ({{0, 2}} : Finset (Finset (Fin 3))) {2} = 0 := by decide
    rw [hy02, hy12, hy2, hlow, hhigh]
    simp only [map_zero, map_one, mul_zero, add_zero, zero_add, mul_one]
    linear_combination pair_gen_cube + pairGen ^ 2 * h2
  rw [hval, map_add, Module.Basis.coord_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
    Module.Basis.repr_self, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide)]
  simp

end GapOnePair

/-! ## The Lagrange-scheme predicate

`IsLagrangePIRScheme` alone fixes the lengths and gives `1`-privacy; with `lem:tower` (open) and the
proved `lem:shift-identity` it gives correctness, which is the universal part of
`cor:lagrange-tower`. Its seed bijection forces `|Seed| = 2^cost₂(𝒰*)`, so a scheme with a fixed
mask fails it. -/

/-- A table coordinate family on `U` has `cost₂(U)` coordinates. -/
theorem r2b_card_tableCoordinate {X : Type} [DecidableEq X] (U : Finset (Finset X)) :
    Fintype.card (TableCoordinate F2 U) = cost 2 U := by
  classical
  show Fintype.card ((u : U) × ((p : (u : Finset X)) → F2)) = _
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_coe, ZMod.card]
  rw [cost]
  exact Finset.sum_coe_sort U (fun s => 2 ^ s.card)

/-- Lengths: forced by the coordinate bijections. -/
theorem r2b_lagrange_lengths {n J : ℕ} (P : PIRScheme n 2) (h : IsLagrangePIRScheme J P) :
    ∀ b : Fin 2, P.qlen b = cost 2 (lagrangeQueryDictionary J) ∧
      P.alen b = cost 2 (lagrangeAnswerDictionary J) := by
  obtain ⟨_, _, queryCoord, answerCoord, _, _, _⟩ := h
  intro b
  constructor
  · rw [← r2b_card_tableCoordinate, Fintype.card_congr (queryCoord b), Fintype.card_fin]
  · rw [← r2b_card_tableCoordinate, Fintype.card_congr (answerCoord b), Fintype.card_fin]

/-- Privacy: the seed bijection makes each query uniform, so `1`-privacy follows from the
predicate alone. -/
theorem r2b_lagrange_private {n J : ℕ} (P : PIRScheme n 2) (h : IsLagrangePIRScheme J P) :
    P.TPrivate 1 := by
  classical
  obtain ⟨encode, seedTables, queryCoord, _, hq, _, _⟩ := h
  intro K hK i i' v
  let s : Fin n → TableCoordinate F2 (lagrangeQueryDictionary J) → F2 :=
    fun i c => selectorVector (pointSelectors (encode i)) c
  let d : TableCoordinate F2 (lagrangeQueryDictionary J) → F2 :=
    if (1 : Fin 2) ∈ K then s i + s i' else 0
  let g : P.Seed ≃ P.Seed := (seedTables.trans (Equiv.addRight d)).trans seedTables.symm
  have hg : ∀ ω, seedTables (g ω) = seedTables ω + d := by
    intro ω
    simp [g]
  have key : ∀ ω, P.coalitionQuery K i' (g ω) = P.coalitionQuery K i ω := by
    intro ω
    funext ⟨b, hb⟩
    funext k
    obtain ⟨c, rfl⟩ := (queryCoord b).surjective k
    simp only [Scheme.coalitionQuery]
    rw [hq, hq, hg]
    fin_cases b
    · -- server 0: then server 1 is not in `K`
      have h1 : (1 : Fin 2) ∉ K := by
        intro h1
        have : ({0, 1} : Finset (Fin 2)) ⊆ K := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hb
          · exact h1
        have := card_le_card this
        simp at this
        omega
      simp [d, h1]
    · have h1 : (1 : Fin 2) ∈ K := hb
      simp only [d, h1, ite_true, Pi.add_apply]
      simp only [Fin.isValue, Fin.mk_one, one_ne_zero, ite_false, s]
      have : ∀ a b : F2, a + b + b = a := by decide
      rw [add_assoc, add_assoc, ← add_assoc (selectorVector _ c), this]
  apply Finset.card_equiv g
  intro ω
  simp only [mem_filter, mem_univ, true_and]
  rw [key ω]

/-- The query sets of a design with query cap `k` lie in the capped dictionary. -/
theorem r2b_querySets_subset {w k : ℕ} (F : MLPoly (Fin w)) (h : F.HasQueryCap k) :
    F.querySets ⊆ cappedDictionary k := by
  intro u hu
  simp [cappedDictionary, h u hu]

theorem r2b_answerSets_subset {w T : ℕ} (F : MLPoly (Fin w)) (h : F.HasAnswerCap T) :
    F.answerSets ⊆ cappedDictionary T := by
  intro u hu
  simp [cappedDictionary, h u hu]

/-- The canonical field choices give the tower of “Running times”. -/
theorem lagrangeTowerWith_canonical (j : ℕ) :
    lagrangeTowerWith LagrangeFieldChoices.canonical j = lagrangeTower j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [lagrangeTowerWith, lagrangeTower, ih]
    rfl

/-- The canonical field choices give the same intermediate lowerings. -/
theorem lagrangeStagePolynomialWith_canonical (j steps : ℕ) :
    lagrangeStagePolynomialWith LagrangeFieldChoices.canonical j steps =
      lagrangeStagePolynomial j steps := by
  cases j with
  | zero => rfl
  | succ j =>
    rw [lagrangeStagePolynomialWith, lagrangeStagePolynomial, lagrangeTowerWith_canonical]
    rfl

example (j m : ℕ) :
    GeneratesFieldUnits (LagrangeFieldChoices.canonical.lowering m).val.gen ∧
    GeneratesFieldUnits (LagrangeFieldChoices.canonical.stage j).val.gen :=
  ⟨(LagrangeFieldChoices.canonical.lowering m).property,
    (LagrangeFieldChoices.canonical.stage j).property⟩

theorem lagrangeSchemeWith_canonical {n j : ℕ} (P : PIRScheme n 2) :
    IsLagrangePIRSchemeWith LagrangeFieldChoices.canonical j P ↔ IsLagrangePIRScheme j P := by
  unfold IsLagrangePIRSchemeWith IsLagrangePIRScheme
  rw [lagrangeTowerWith_canonical]

/-- Correctness at the canonical field choices, from the predicate, `lem_tower` and
`lem_shift_identity`. -/
theorem r2b_lagrange_correct (hT : Statements.lem_tower) {n J : ℕ} (P : PIRScheme n 2)
    (h : IsLagrangePIRScheme J P) : P.Correct (pirTask n) := by
  classical
  obtain ⟨encode, seedTables, queryCoord, answerCoord, hq, ha, hr⟩ := h
  obtain ⟨hDesign, hQ, hA, -⟩ := hT LagrangeFieldChoices.canonical J
  change IsDesign (lagrangeTowerWith LagrangeFieldChoices.canonical J) at hDesign
  change (lagrangeTowerWith LagrangeFieldChoices.canonical J).HasQueryCap _ at hQ
  change (lagrangeTowerWith LagrangeFieldChoices.canonical J).HasAnswerCap _ at hA
  rw [lagrangeTowerWith_canonical] at hDesign hQ hA
  intro x i ω
  change _ = x i
  let ξ : Bits (lagrangeWidth J) → F2 := fun z => ∑ i : Fin n, if encode i = z then x i else 0
  have hshift := (DesignPIR.lem_shift_identity (lagrangeWidth J) (lagrangeTower J) hDesign F2
    (lagrangeQueryDictionary J) (lagrangeAnswerDictionary J)
    (r2b_querySets_subset _ hQ) (r2b_answerSets_subset _ hA) ξ (seedTables ω) 1).2 (encode i)
  rw [hr]
  simp only [ha]
  have hY : ∀ b : Fin 2, (fun u => (P.query i ω).2 b (queryCoord b u)) =
      seedTables ω + if b = 0 then 0 else selectorVector (pointSelectors (encode i)) := by
    intro b
    funext u
    rw [hq]
    split_ifs <;> simp
  simp only [hY, Fin.sum_univ_two]
  simp only [Fin.isValue, ite_true, add_zero, one_ne_zero, ite_false]
  have hξ : ξ (encode i) = x i := by
    simp only [ξ]
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hne
      simp [encode.injective.ne hne]
    · simp
  rw [one_mul, hξ] at hshift
  rw [← hshift]
  simp only [dotProduct, one_smul, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [add_comm]

/-- The universal part of `cor_lagrange_tower`, from `lem_tower`. -/
theorem r2b_cor_lagrange_tower_universal (hT : Statements.lem_tower) :
    ∀ (n J : ℕ) (P : PIRScheme n 2), IsLagrangePIRScheme J P →
      P.Correct (pirTask n) ∧ P.TPrivate 1 ∧
        ∀ b : Fin 2, P.qlen b = cost 2 (lagrangeQueryDictionary J) ∧
          P.alen b = cost 2 (lagrangeAnswerDictionary J) :=
  fun _ _ P h => ⟨r2b_lagrange_correct hT P h, r2b_lagrange_private P h, r2b_lagrange_lengths P h⟩

/-- The seed bijection fixes the size of the seed space: `|Seed| = 2^cost₂(𝒰*)`. -/
theorem r2b_lagrange_seed_card {n j : ℕ} (P : PIRScheme n 2) (h : IsLagrangePIRScheme j P) :
    Fintype.card P.Seed = 2 ^ cost 2 (lagrangeQueryDictionary j) := by
  obtain ⟨_, seedTables, _, _, _, _, _⟩ := h
  rw [Fintype.card_congr seedTables, Fintype.card_fun, ZMod.card, r2b_card_tableCoordinate]

/-- The empty set is in every query dictionary, so `cost₂(𝒰*) ≥ 1`. -/
theorem r2b_one_le_cost (j : ℕ) : 1 ≤ cost 2 (lagrangeQueryDictionary j) := by
  classical
  have hmem : (∅ : Finset (Fin (lagrangeWidth j))) ∈ lagrangeQueryDictionary j := by
    simp [lagrangeQueryDictionary, cappedDictionary]
  unfold cost
  calc 1 = 2 ^ (∅ : Finset (Fin (lagrangeWidth j))).card := by simp
    _ ≤ _ := Finset.single_le_sum (f := fun s : Finset (Fin (lagrangeWidth j)) => 2 ^ s.card)
        (fun _ _ => Nat.zero_le _) hmem

/-- A scheme with a single seed (a fixed mask) is not a Lagrange scheme. -/
theorem r2b_not_lagrange_of_single_seed {n j : ℕ} (P : PIRScheme n 2)
    (hP : Fintype.card P.Seed = 1) : ¬ IsLagrangePIRScheme j P := by
  intro h
  have h1 := r2b_lagrange_seed_card P h
  have h2 : 2 ≤ 2 ^ cost 2 (lagrangeQueryDictionary j) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (r2b_one_le_cost j)
  omega

end DesignPIR.Sanity
