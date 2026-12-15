import DesignPIR.Lib.TruncStagesAlt.Common
import DesignPIR.Lib.Summaries.NodeChoice

/-! # Chosen-field interpolation maps and node predicates -/

namespace DesignPIR.Lib.RTrunc

open Finset
open TruncStagesAlt (evaluatePowerBasisLinear evaluatePowerBasisLinear_apply)

noncomputable section

/-- A globally valid node choice supplies the nodes for any scheduled stage. -/
theorem validStageLowerings_of_valid {ξ : NodeChoice} (hξ : ξ.Valid) (j : ℕ) :
    ξ.ValidStageLowerings j := by
  intro k
  have hk := k.isLt
  exact hξ.1 _ _ (by omega) (by omega) (by omega)

/-- A globally valid node choice supplies the nodes at all levels of a truncation. -/
theorem validTruncation_of_valid {ξ : NodeChoice} (hξ : ξ.Valid) {j jStar : ℕ}
    (hs : 1 ≤ jStar) : ξ.ValidTruncation j jStar :=
  fun k hk _ => ⟨validStageLowerings_of_valid hξ k, hξ.2 k (hs.trans hk)⟩

/-- Each coordinate is pulled back to the child block and evaluated at its interpolation node. -/
def childEntryMapWith {j : ℕ} {stage : StageExpansionData j} {labels : TwoChildrenLabels stage}
    (choices : LagrangeFieldChoices) (trace : TwoChildrenTrace labels) (ρ : Fin labels.count) (c : Bool) :
    StageEntries (j + 1) →ₗ[F2] StageEntries j :=
  let β := labels.parent ρ
  let x : StageField j := if c then (trace.label ρ).2.2.2.val else (trace.label ρ).2.2.1.val
  LinearMap.pi fun u =>
    (evaluatePowerBasisLinear (choices.stageBasis (j + 1)) x).comp
      (((LinearMap.proj (u.image (lagrangeChildMap j (stage.pivot β) c))).comp
        (stage.entryMap β)).restrictScalars F2)

theorem childEntryMapWith_apply {j : ℕ} {stage : StageExpansionData j} {labels : TwoChildrenLabels stage}
    (choices : LagrangeFieldChoices) (trace : TwoChildrenTrace labels) (ρ : Fin labels.count) (c : Bool) (y : StageEntries (j + 1)) :
    childEntryMapWith choices trace ρ c y = trace.childEntriesWith choices ρ c y := by
  funext u
  simp only [childEntryMapWith, TwoChildrenTrace.childEntriesWith, LinearMap.pi_apply,
    LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.proj_apply,
    evaluatePowerBasisLinear_apply]

def childrenDataWith {j : ℕ} {stage : StageExpansionData j} {labels : TwoChildrenLabels stage}
    (choices : LagrangeFieldChoices) (trace : TwoChildrenTrace labels) (ψ : StageField (j + 1) →ₗ[F2] F2) : TwoChildrenData labels where
  functional ρ c := trace.childFunctionalWith choices ρ c ψ
  entryMap := childEntryMapWith choices trace

theorem childrenDataWith_matches {j : ℕ} {stage : StageExpansionData j} {labels : TwoChildrenLabels stage}
    (choices : LagrangeFieldChoices) (trace : TwoChildrenTrace labels) (ψ : StageField (j + 1) →ₗ[F2] F2) :
    trace.MatchesDataWith choices (childrenDataWith choices trace ψ) ψ :=
  fun ρ c => ⟨rfl, childEntryMapWith_apply choices trace ρ c⟩


end

end DesignPIR.Lib.RTrunc
