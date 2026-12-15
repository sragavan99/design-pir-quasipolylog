import DesignPIR.Lib.TruncStagesAlt.Geometry

/-! # Expanding the recursively recorded terminal factors -/

namespace DesignPIR.Lib.TruncStagesAlt

open Finset

noncomputable section

/-- Evaluate the product recorded by one truncation trace. -/
def traceValue {jStar d : ℕ} {stages : TruncationStages jStar d}
    (t : TruncationTrace jStar d stages) (ψ : StageField (jStar + d) →ₗ[F2] F2)
    (y : StageEntries (jStar + d)) : F2 :=
  ∏ ν : Fin (2 ^ d), (TruncationTrace.terminalFactors d t ν).1 ψ
    ((lagrangeTower jStar).evalAnswerCoefficient (TruncationTrace.terminalGeometry d t ν).1
      ((TruncationTrace.terminalFactors d t ν).2 y))

theorem traceValue_succ {jStar d : ℕ} (stage : TruncationStage (jStar + d))
    (earlier : TruncationStages jStar d) (ρ : Fin stage.childLabels.count)
    (left right : TruncationTrace jStar d earlier)
    (ψ : StageField (jStar + (d + 1)) →ₗ[F2] F2) (y : StageEntries (jStar + (d + 1))) :
    traceValue (jStar := jStar) (d := d + 1) (stages := (stage, earlier)) (ρ, left, right) ψ y =
      traceValue left (stage.childTrace.childFunctional ρ false ψ) (stage.childTrace.childEntries ρ false y) *
      traceValue right (stage.childTrace.childFunctional ρ true ψ) (stage.childTrace.childEntries ρ true y) := by
  unfold traceValue
  rw [← (terminalSumEquiv d).symm.prod_comp, Fintype.prod_sum_type]
  simp only [terminalGeometry_left, terminalGeometry_right, terminalFactors_left,
    terminalFactors_right, Function.comp_apply]

theorem sum_endingTrace (children : Legacy.Statements.lem_two_children) {jStar : ℕ} (hs : 1 ≤ jStar) :
    ∀ (d : ℕ) (stages : TruncationStages jStar d), TruncationStages.Valid d stages →
      ∀ b (ψ : StageField (jStar + d) →ₗ[F2] F2) (y : StageEntries (jStar + d)),
        ψ ((lagrangeTower (jStar + d)).evalAnswerCoefficient b y) =
          ∑ t : EndingTrace stages b, traceValue t.val ψ y := by
  classical
  intro d
  induction d with
  | zero =>
    intro stages _ b ψ y
    rw [← (endingTraceZeroEquiv jStar stages b).symm.sum_comp]
    simp [traceValue, endingTraceZeroEquiv, TruncationTrace.terminalFactors,
      TruncationTrace.terminalGeometry]
    rfl
  | succ d ih =>
    rintro ⟨stage, earlier⟩ hv b ψ y
    let k := jStar + d
    have hk : 1 ≤ k := hs.trans (Nat.le_add_right _ _)
    have hChild := ((children k hk).2 stage.expansion hv.1 stage.childLabels stage.childTrace
      hv.2.2.1 ψ (childrenData stage.childTrace ψ) (childrenData_matches stage.childTrace ψ)).expansion b y
    let this : Fintype (EndingTrace (jStar := jStar) (d := d + 1) (stage, earlier) b) :=
      endingTraceFintype (jStar := jStar) (d := d + 1) (stage, earlier) b
    rw (config := { transparency := .default })
      [hChild, ← (endingTraceSuccEquiv stage earlier b).symm.sum_comp, Fintype.sum_sigma,
      ← Finset.sum_subtype_eq_sum_filter]
    simp only [Finset.subtype_univ]
    apply Finset.sum_congr rfl
    intro ρ _
    rw [Fintype.sum_prod_type]
    simp only [childrenData, childEntryMap_apply]
    rw [ih earlier hv.2.2.2, ih earlier hv.2.2.2]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    exact (traceValue_succ stage earlier ρ.val l.val r.val ψ y).symm

end

end DesignPIR.Lib.TruncStagesAlt
