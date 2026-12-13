import DesignPIR.Defs.Truncation

/-! Coefficient-row recurrences for the weights in `lem:functionals-time`. -/

namespace DesignPIR.Lib.Summaries

open Finset Polynomial

/-- A coefficient row after multiplication by `X - C z`. An in-place implementation
updates the row from high indices down so it can use the old preceding coefficient. -/
def shiftSubtract {E : Type*} [Ring E] (z : E) (a : ℕ → E) : ℕ → E
  | 0 => - (a 0 * z)
  | i + 1 => a i - a (i + 1) * z

/-- The recurrence is exactly polynomial multiplication by one linear factor. -/
theorem shiftSubtract_coeff {E : Type*} [Ring E] (z : E) (p : Polynomial E) :
    shiftSubtract z p.coeff = (p * (X - C z)).coeff := by
  funext i
  cases i with
  | zero => simp [shiftSubtract, mul_sub]
  | succ i => exact coeff_mul_X_sub_C.symm

/-- Coefficient row of the product of the linear factors at all other nodes. -/
def nodalRow {E : Type*} [Ring E] (others : List E) : ℕ → E :=
  others.foldl (fun row z => shiftSubtract z row) (fun i => if i = 0 then 1 else 0)

private theorem foldl_shiftSubtract {E : Type*} [CommRing E] (others : List E) (p : Polynomial E) :
    others.foldl (fun row z => shiftSubtract z row) p.coeff =
      (p * (others.map (fun z => X - C z)).prod).coeff := by
  induction others generalizing p with
  | nil => simp
  | cons z zs ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    rw [shiftSubtract_coeff, ih, mul_assoc]

/-- The row includes all product coefficients, including the leading one. -/
theorem nodalRow_eq_coeff {E : Type*} [CommRing E] (others : List E) :
    nodalRow others = ((others.map (fun z => X - C z)).prod).coeff := by
  unfold nodalRow
  have h : (fun i : ℕ => if i = 0 then (1 : E) else 0) = (1 : Polynomial E).coeff := by
    funext i
    cases i <;> simp [Polynomial.coeff_one]
  rw [h, foldl_shiftSubtract, one_mul]

/-- Compute `a^ψ_x` by building a single row, multiplying the denominators once,
and summing the coefficients against the functional on powers. -/
noncomputable def interpolationWeightRow {K E : Type*} [Field K] [Field E] [Algebra F2 K]
    [Algebra F2 E] (θ : K) (ψ : K →ₗ[F2] F2) (others : List E) (x : E) : E :=
  let row := nodalRow others
  let denominator := (others.map (fun z => (x - z)⁻¹)).prod
  ∑ i ∈ range (others.length + 1), algebraMap F2 E (ψ (θ ^ i)) * (denominator * row i)

/-- Using the erased node list gives exactly the interpolation weight of the frozen trace. -/
theorem interpolationWeightRow_eq {K E : Type*} [Field K] [Field E] [Algebra F2 K]
    [Algebra F2 E] [DecidableEq E] (θ : K) (ψ : K →ₗ[F2] F2) (nodes : Finset E) (x : nodes) :
    interpolationWeightRow θ ψ (nodes.erase x).toList x = interpolationWeight θ ψ nodes x := by
  classical
  unfold interpolationWeightRow interpolationWeight
  rw [nodalRow_eq_coeff, Finset.length_toList, Finset.card_erase_add_one x.property]
  simp only [Finset.prod_map_toList]
  apply sum_congr rfl
  intro i _
  congr 1
  rw [Lagrange.basis, id_eq, ← Polynomial.coeff_C_mul]
  simp_rw [Lagrange.basisDivisor, id_eq]
  rw [prod_mul_distrib, ← map_prod]

/-- The stage weight consists of the recorded nontrivial lowering weights, multiplied
without evaluating any entry of the stage vector. -/
noncomputable def stageWeightFormula {j : ℕ} (stage : TruncationStage j)
    (β : Fin stage.expansion.count) : StageField (j + 1) := by
  classical
  let trace := (stage.expansionTrace.label β).val
  exact ∏ k : Fin j, match trace.choice k with
    | none => 1
    | some (s, x) =>
      let a := trace.current k.castSucc
      if ha : 0 < a.card then
        let α : GaloisField 2 a.card := ∑ p : a, if p.val ∈ s then 0 else loweringBasis a ha p
        interpolationWeightRow (loweringGenerator a) (loweringProjection a ha)
            ((stage.expansionTrace.lowerings k).nodes.erase x).toList x *
          evaluatePowerBasis (galoisBasis a.card ha) (x : StageField (j + 1))
            (α ^ (2 ^ a.card - 1 - 2 ^ (j + 1)))
      else 0

/-- The `FollowsFormula` fields pin every factor used in the stage weight recurrence. -/
theorem stageWeightFormula_eq {j : ℕ} (stage : TruncationStage j)
    (hstage : stage.expansionTrace.Valid) (β : Fin stage.expansion.count) :
    stageWeightFormula stage β = stage.expansion.weight β := by
  classical
  unfold stageWeightFormula
  rw [(hstage.2 β).2.2.2.1]
  refine prod_congr rfl fun k _ => ?_
  let trace := stage.expansionTrace.label β
  have hv := trace.property.2.2 k
  cases h : trace.val.choice k with
  | none => simp [trace, h] at *
  | some sx =>
    obtain ⟨s, x⟩ := sx
    simp only [h] at hv
    obtain ⟨ha, hb, hs⟩ := hv
    have hpos : 0 < (trace.val.current k.castSucc).card := by
      have := k.isLt
      omega
    have he := ((hstage.1 k).2 _ ha hpos _ hb _ hs x).1
    have hpos' : 0 < ((stage.expansionTrace.label β).val.current k.castSucc).card := hpos
    simp only [dite_eq_left hpos']
    rw [interpolationWeightRow_eq]
    exact he.symm

/-- The child multiplier obtained by applying the interpolation-row algorithm to the
selected stage functional. -/
noncomputable def childWeightFormula {j : ℕ} (stage : TruncationStage j)
    (ρ : Fin stage.childLabels.count) (right : Bool) (ζ : StageField (j + 1)) : StageField j := by
  classical
  let (_, i, leftNode, rightNode) := stage.childTrace.label ρ
  let θ := stageFieldGenerator (j + 1)
  let χ := if right then (stageProjection (j + 1)).comp
    (LinearMap.mulLeft F2 (ζ * (stageWeightFormula stage (stage.childLabels.parent ρ) * θ ^ i.val)))
    else (stageFieldBasis (j + 1)).coord i
  let x := if right then rightNode else leftNode
  exact interpolationWeightRow θ χ (stage.childTrace.nodes.erase x).toList x

/-- Each child functional is represented by a multiplier followed by the constant coordinate. -/
theorem childWeightFormula_eq {j : ℕ} (stage : TruncationStage j) (hstage : stage.expansionTrace.Valid)
    (ρ : Fin stage.childLabels.count) (right : Bool) (ζ : StageField (j + 1)) :
    (stageProjection j).comp (LinearMap.mulLeft F2 (childWeightFormula stage ρ right ζ)) =
      stage.childTrace.childFunctional ρ right
        ((stageProjection (j + 1)).comp (LinearMap.mulLeft F2 ζ)) := by
  classical
  unfold childWeightFormula TwoChildrenTrace.childFunctional
  rcases stage.childTrace.label ρ with ⟨β, i, l, r⟩
  simp only [interpolationWeightRow_eq, stageWeightFormula_eq _ hstage]
  cases right with
  | false => rfl
  | true =>
    simp only [ite_eq_left]
    have he :
        (stageProjection (j + 1)).comp (LinearMap.mulLeft F2
            (ζ * (stage.expansion.weight (stage.childLabels.parent ρ) * stageFieldGenerator (j + 1) ^ i.val))) =
          ((stageProjection (j + 1)).comp (LinearMap.mulLeft F2 ζ)).comp (LinearMap.mulLeft F2
            (stage.expansion.weight (stage.childLabels.parent ρ) * stageFieldGenerator (j + 1) ^ i.val)) := by
      ext c
      simp [LinearMap.mulLeft_apply]
    rw [he]

/-- Follow a trace branch, replacing the multiplier at each stage by the selected child's. -/
noncomputable def terminalWeightFormula {jStar : ℕ} : (depth : ℕ) →
    {stages : TruncationStages jStar depth} → TruncationTrace jStar depth stages → Fin (2 ^ depth) →
    StageField (jStar + depth) → StageField jStar
  | 0, _, _, _, ζ => ζ
  | depth + 1, (stage, _), (ρ, left, right), ν, ζ =>
    let (side, childIndex) := splitTerminalIndex depth ν
    terminalWeightFormula depth (if side then right else left) childIndex (childWeightFormula stage ρ side ζ)

end DesignPIR.Lib.Summaries
