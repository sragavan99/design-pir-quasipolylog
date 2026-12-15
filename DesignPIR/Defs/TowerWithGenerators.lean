import DesignPIR.Defs.Tower

/-! # Lagrange towers for arbitrary primitive generators -/

namespace DesignPIR

open Finset
open Lib.Lowering (CubeFn fieldMonomial invariantRow packedAnswer)

noncomputable section

/-- The power basis of a degree-`m` binary field whose generator generates its units
(`lem:char2-fields`, `lem:gap-one`). -/
abbrev PrimitivePowerBasis (m : ℕ) :=
  {B : PowerBasis F2 (GaloisField 2 m) // GeneratesFieldUnits B.gen}

/-- A generator of the field's units gives its power basis. -/
def PrimitivePowerBasis.ofGenerator {m : ℕ} (θ : (GaloisField 2 m)ˣ)
    (hθ : ∀ u : (GaloisField 2 m)ˣ, u ∈ Subgroup.zpowers θ) : PrimitivePowerBasis m :=
  let h := Lib.Prelims.exists_powerBasis_of_units_generator (F := F2) θ hθ
  ⟨h.choose, θ, h.choose_spec, hθ⟩

/-- Index the increasing powers of the chosen generator by their exponents. -/
def PrimitivePowerBasis.orderedBasis {m : ℕ} (B : PrimitivePowerBasis m) (hm : 0 < m) :
    Module.Basis (Fin m) F2 (GaloisField 2 m) :=
  B.val.basis.reindex (finCongr (B.val.finrank.symm.trans (GaloisField.finrank 2 hm.ne')))

/-- The choices in `lem:gap-one` and “Stage fields”. The lowering field of degree `m`
and a stage field of the same degree may use different generators. -/
structure LagrangeFieldChoices where
  /-- The primitive power basis of each lowering field. -/
  lowering : (m : ℕ) → PrimitivePowerBasis m
  /-- The primitive power basis of each interpolation stage field. -/
  stage : (j : ℕ) → PrimitivePowerBasis (stageFieldDegree j)

/-- The field choices of “Running times”, using the generators of least primitive
polynomial. -/
def LagrangeFieldChoices.canonical : LagrangeFieldChoices where
  lowering m := ⟨(galoisPowerBasis m).val, (galoisPowerBasis m).property.1⟩
  stage j := ⟨(galoisPowerBasis (stageFieldDegree j)).val,
    (galoisPowerBasis (stageFieldDegree j)).property.1⟩

/-- The powers of the chosen generator of `E_j`, in increasing order. This generalizes
`stageFieldBasis` to all choices in “Stage fields”. -/
def LagrangeFieldChoices.stageBasis (choices : LagrangeFieldChoices) (j : ℕ) :
    Module.Basis (Fin (stageFieldDegree j)) F2 (StageField j) :=
  (choices.stage j).orderedBasis (by unfold stageFieldDegree; omega)

/-- The coefficient of `1` in the chosen power basis of `E_j`. This generalizes
`stageProjection` to all choices in “Stage fields”. -/
def LagrangeFieldChoices.stageProjection (choices : LagrangeFieldChoices) (j : ℕ) :
    StageField j →ₗ[F2] F2 :=
  (choices.stageBasis j).coord ⟨0, by unfold stageFieldDegree; omega⟩

/-- The basis `e_p` of `lem:gap-one`, assigning increasing generator powers to increasing
positions of the answer set. This generalizes `loweringBasis`. -/
def loweringBasisWith {w : ℕ} (a : Finset (Fin w)) (ha : 0 < a.card)
    (B : PrimitivePowerBasis a.card) : Module.Basis a F2 (GaloisField 2 a.card) :=
  (B.orderedBasis ha).reindex (a.orderIsoOfFin rfl).toEquiv

/-- The projection to the coordinate of the first basis element `1`, for the chosen
lowering basis. This generalizes `loweringProjection`. -/
def loweringProjectionWith {w : ℕ} (a : Finset (Fin w)) (ha : 0 < a.card)
    (B : PrimitivePowerBasis a.card) : GaloisField 2 a.card →ₗ[F2] F2 :=
  (loweringBasisWith a ha B).coord (a.orderIsoOfFin rfl ⟨0, ha⟩)

/-- The field-valued polynomial of `lem:gap-one` for the chosen generator. This
generalizes `gapOneFieldPolynomial`. -/
def gapOneFieldPolynomialWith {w : ℕ} (a : Finset (Fin w)) (ha : 0 < a.card)
    (B : PrimitivePowerBasis a.card) (S : Finset (Finset (Fin w))) :
    CubeFn (Fin w) (GaloisField 2 a.card) :=
  let e := loweringBasisWith a ha B
  fieldMonomial (GaloisField 2 a.card) (a, S) +
    packedAnswer e ^ (2 ^ a.card - 1 - S.card) * ∏ u ∈ S, invariantRow e u

/-- The projected gap-one lowering for any primitive generator, generalizing
`gapOneLowering` in `lem:gap-one`. -/
def gapOneLoweringWith {w : ℕ} (a : Finset (Fin w)) (ha : 0 < a.card)
    (B : PrimitivePowerBasis a.card) (S : Finset (Finset (Fin w))) : MLPoly (Fin w) :=
  fun l y => loweringProjectionWith a ha B (gapOneFieldPolynomialWith a ha B S l y)

/-- Simultaneous lowering at answer size `ℓ` with the chosen bases. This generalizes
`lagrangeLoweringStep` in `def:lagrange-tower`. -/
def lagrangeLoweringStepWith {w : ℕ} (choices : LagrangeFieldChoices) (ℓ : ℕ)
    (F : MLPoly (Fin w)) : MLPoly (Fin w) :=
  fun l y => ∑ m ∈ F.terms, if h : m.1.card = ℓ ∧ 0 < ℓ then
    gapOneLoweringWith m.1 (h.1 ▸ h.2) (choices.lowering m.1.card) m.2 l y
    else monomial m.1 m.2 l y

/-- Apply the first `steps` scheduled lowerings with the chosen bases, generalizing
`applyLagrangeLowerings` in `def:lagrange-tower`. -/
def applyLagrangeLoweringsWith {w : ℕ} (choices : LagrangeFieldChoices) (j steps : ℕ)
    (F : MLPoly (Fin w)) : MLPoly (Fin w) :=
  ((List.range' (j + 1) (j - 1)).reverse.take steps).foldl
    (fun G ℓ => lagrangeLoweringStepWith choices ℓ G) F

/-- The Lagrange tower of `def:lagrange-tower`, using the chosen lowering generators.
It generalizes `lagrangeTower` from the field choices of “Running times”. -/
def lagrangeTowerWith (choices : LagrangeFieldChoices) : (j : ℕ) → MLPoly (Fin (lagrangeWidth j))
  | 0 => fun _ y => y univ
  | j + 1 => applyLagrangeLoweringsWith choices (j + 1) j
      (rename (lagrangeLiftPosition j) (lift (lagrangeTowerWith choices j)))

/-- The cycle lift followed by the chosen number of lowering steps. This generalizes
`lagrangeStagePolynomial` in `def:lagrange-tower`. -/
def lagrangeStagePolynomialWith (choices : LagrangeFieldChoices) :
    (j steps : ℕ) → MLPoly (Fin (lagrangeWidth j))
  | 0, _ => lagrangeTowerWith choices 0
  | j + 1, steps => applyLagrangeLoweringsWith choices (j + 1) steps
      (rename (lagrangeLiftPosition j) (lift (lagrangeTowerWith choices j)))

/-- The scheme of the chosen stage polynomial using the full capped dictionaries.
This generalizes `IsLagrangePIRScheme` in `cor:lagrange-tower`. -/
def IsLagrangePIRSchemeWith {n : ℕ} (choices : LagrangeFieldChoices) (j : ℕ)
    (P : PIRScheme n 2) : Prop :=
  let Query := TableCoordinate F2 (lagrangeQueryDictionary j)
  let Answer := TableCoordinate F2 (lagrangeAnswerDictionary j)
  ∃ (encode : Fin n ↪ Bits (lagrangeWidth j)) (seedTables : P.Seed ≃ (Query → F2))
    (queryCoord : (b : Fin 2) → Query ≃ Fin (P.qlen b))
    (answerCoord : (b : Fin 2) → Answer ≃ Fin (P.alen b)),
    (∀ i ω b c, (P.query i ω).2 b (queryCoord b c) = seedTables ω c +
      if b = 0 then 0 else selectorVector (pointSelectors (encode i)) c) ∧
    (∀ b db (q : Bits (P.qlen b)) c,
      P.answer b db q (answerCoord b c) = designAnswer (lagrangeTowerWith choices j)
        (fun z => ∑ i : Fin n, if encode i = z then db i else 0)
        (fun u => q (queryCoord b u)) c) ∧
    ∀ i ω (x : (b : Fin 2) → Bits (P.alen b)), P.reconstruct (P.query i ω).1 x =
      ∑ b : Fin 2, ∑ c : Answer, x b (answerCoord b c) * selectorVector (pointSelectors (encode i)) c

end

end DesignPIR
