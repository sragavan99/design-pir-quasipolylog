import DesignPIR.Sanity.Tower
import DesignPIR.Sanity.GeneratorImplications
import DesignPIR.Defs.BlockSummaryWithGenerators
import DesignPIR.Statements.Truncation
import DesignPIR.Lib.Legacy.Statements.Tower
import DesignPIR.Lib.Legacy.Statements.Truncation

namespace DesignPIR.Sanity

open Finset

section Canonical

private noncomputable abbrev canonicalFields := LagrangeFieldChoices.canonical

example (h : Statements.lem_gap_one) : Legacy.Statements.lem_gap_one :=
  fun w a S ha hlo hhi hisolated => h w a S ha (canonicalFields.lowering a.card) hlo hhi hisolated

example (h : Statements.lem_tower) : Legacy.Statements.lem_tower := by
  intro j
  simpa only [lagrangeTowerWith_canonical, lagrangeStagePolynomialWith_canonical]
    using h canonicalFields j

example (h : Statements.cor_lagrange_tower) : Legacy.Statements.cor_lagrange_tower := by
  obtain ⟨hcard, K, n₀, hK, hn₀, hscheme⟩ := h
  refine ⟨hcard, K, n₀, hK, hn₀, ?_⟩
  intro n hn
  simpa only [lagrangeSchemeWith_canonical] using hscheme canonicalFields n hn

theorem loweringFormulaWith_canonical {j ℓ : ℕ} (D : LoweringInterpolationData j) :
    D.FollowsFormulaWith canonicalFields ℓ ↔ D.FollowsFormula ℓ := Iff.rfl

theorem loweringValidWith_canonical {j ℓ : ℕ} (D : LoweringInterpolationData j) :
    D.ValidWith canonicalFields ℓ ↔ D.Valid ℓ := by
  constructor <;> intro h
  · refine ⟨h.nodes_card, h.nodes_card_le, h.bound_le, h.coordinate_support, ?_⟩
    simpa only [lagrangeStagePolynomialWith_canonical] using h.expansion
  · refine ⟨h.nodes_card, h.nodes_card_le, h.bound_le, h.coordinate_support, ?_⟩
    simpa only [lagrangeStagePolynomialWith_canonical] using h.expansion

example (h : Statements.lem_lowering_interp) : Legacy.Statements.lem_lowering_interp := by
  intro j ℓ hj hlo hhi
  obtain ⟨-, hnodes, hformula⟩ := h canonicalFields j ℓ hj hlo hhi
  refine ⟨?_, ?_⟩
  · intro nodes hcard
    simpa only [loweringValidWith_canonical, loweringFormulaWith_canonical] using hnodes nodes hcard
  · intro data hcard hf
    exact (loweringValidWith_canonical data).mp
      (hformula data hcard ((loweringFormulaWith_canonical data).mpr hf))

private theorem validStageLowerings_of_valid {ξ : NodeChoice} (hξ : ξ.Valid) (j : ℕ) :
    ξ.ValidStageLowerings j := by
  intro k
  dsimp
  have hk := k.isLt
  exact hξ.1 (j + 1) _ (by omega) (by omega) (by omega)

/-- At each stage the lowering-node condition permits empty, unused child node sets. -/
example {ξ : NodeChoice} (hξ : ξ.Valid) (j : ℕ) :
    let nodes := { ξ with child := fun _ => ∅ }
    nodes.ValidStageLowerings j ∧ ¬ nodes.Valid := by
  refine ⟨validStageLowerings_of_valid hξ j, ?_⟩
  intro h
  have hchild := h.2 1 (by decide)
  change (∅ : Finset (StageField 1)).card = 1 + 2 ^ 1 * (stageFieldDegree (1 + 1) - 1) at hchild
  simp only [card_empty] at hchild
  omega

theorem stageExpansionValidWith_canonical {j : ℕ} (D : StageExpansionData j) :
    D.ValidWith canonicalFields ↔ D.Valid := by
  constructor <;> intro h
  · refine ⟨h.count_le, h.child_answer_card_le, h.answer_card_le, h.answer_subset,
      h.coordinate_support, ?_⟩
    simpa only [lagrangeTowerWith_canonical] using h.expansion
  · refine ⟨h.count_le, h.child_answer_card_le, h.answer_card_le, h.answer_subset,
      h.coordinate_support, ?_⟩
    simpa only [lagrangeTowerWith_canonical] using h.expansion

theorem stageExpansionTraceValidWith_canonical {j : ℕ} {D : StageExpansionData j}
    (trace : StageExpansionTrace D) : trace.ValidWith canonicalFields ↔ trace.Valid := by
  simp only [StageExpansionTrace.ValidWith, StageExpansionTrace.Valid,
    loweringFormulaWith_canonical, loweringValidWith_canonical]
  rfl

example (h : Statements.lem_stage_expansion) : Legacy.Statements.lem_stage_expansion := by
  refine ⟨?_, ?_⟩
  · intro ξ hξ j
    obtain ⟨data, trace, hdata, htrace, hnodes⟩ :=
      (h canonicalFields j).2.1 ξ (validStageLowerings_of_valid hξ j)
    refine ⟨data, (stageExpansionValidWith_canonical data).mp hdata, trace,
      (stageExpansionTraceValidWith_canonical trace).mp htrace, hnodes⟩
  · intro j data trace htrace
    exact (stageExpansionValidWith_canonical data).mp
      ((h canonicalFields j).2.2 data trace ((stageExpansionTraceValidWith_canonical trace).mpr htrace))

theorem childValidWith_canonical {j : ℕ} {D : StageExpansionData j} {labels : TwoChildrenLabels D}
    (data : TwoChildrenData labels) (ψ : StageField (j + 1) →ₗ[F2] F2) :
    data.ValidWith canonicalFields ψ ↔ data.Valid ψ := by
  constructor <;> intro h
  · refine ⟨h.count_le, h.coordinate_support, ?_⟩
    simpa only [lagrangeTowerWith_canonical] using h.expansion
  · refine ⟨h.count_le, h.coordinate_support, ?_⟩
    simpa only [lagrangeTowerWith_canonical] using h.expansion

theorem childMatchesDataWith_canonical {j : ℕ} {D : StageExpansionData j}
    {labels : TwoChildrenLabels D} (trace : TwoChildrenTrace labels) (data : TwoChildrenData labels)
    (ψ : StageField (j + 1) →ₗ[F2] F2) :
    trace.MatchesDataWith canonicalFields data ψ ↔ trace.MatchesData data ψ := Iff.rfl

example (h : Statements.lem_two_children) : Legacy.Statements.lem_two_children := by
  intro j hj
  obtain ⟨-, hnodes, hvalid⟩ := h canonicalFields j hj
  refine ⟨?_, ?_⟩
  · intro nodes hcard stage hstage
    obtain ⟨labels, trace, htraceNodes, ht, hf⟩ :=
      hnodes nodes hcard stage ((stageExpansionValidWith_canonical stage).mpr hstage)
    refine ⟨labels, trace, htraceNodes, ht, ?_⟩
    intro ψ
    obtain ⟨data, hd, hm⟩ := hf ψ
    exact ⟨data, (childValidWith_canonical data ψ).mp hd,
      (childMatchesDataWith_canonical trace data ψ).mp hm⟩
  · intro stage hstage labels trace ht ψ data hm
    exact (childValidWith_canonical data ψ).mp
      (hvalid stage ((stageExpansionValidWith_canonical stage).mpr hstage) labels trace ht ψ data
        ((childMatchesDataWith_canonical trace data ψ).mpr hm))

private theorem truncationStagesValidWith_canonical {jStar : ℕ} (depth : ℕ)
    (stages : TruncationStages jStar depth) :
    TruncationStages.ValidWith canonicalFields depth stages ↔ TruncationStages.Valid depth stages := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
    obtain ⟨stage, earlier⟩ := stages
    simp only [TruncationStages.ValidWith, TruncationStages.Valid,
      stageExpansionValidWith_canonical, stageExpansionTraceValidWith_canonical, ih]

theorem truncationConstructionValidWith_canonical {j jStar : ℕ}
    {labels : TruncationLabels j jStar} (construction : TruncationConstruction labels) :
    construction.ValidWith canonicalFields (fun _ _ => Equiv.refl _) ↔ construction.Valid := by
  simp only [TruncationConstruction.ValidWith, TruncationConstruction.Valid,
    truncationStagesValidWith_canonical, truncationBlocks]
  rfl

private theorem terminalFactorsWith_canonical {jStar : ℕ} (depth : ℕ)
    {stages : TruncationStages jStar depth} (trace : TruncationTrace jStar depth stages)
    (ν : Fin (2 ^ depth)) :
    TruncationTrace.terminalFactorsWith canonicalFields depth trace ν =
      TruncationTrace.terminalFactors depth trace ν := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
    obtain ⟨stage, earlier⟩ := stages
    obtain ⟨ρ, left, right⟩ := trace
    simp only [TruncationTrace.terminalFactorsWith, TruncationTrace.terminalFactors, ih]
    rfl

theorem truncationMatchesDataWith_canonical {j jStar : ℕ} {labels : TruncationLabels j jStar}
    (construction : TruncationConstruction labels) (data : TruncationData labels)
    (ψ : StageField j →ₗ[F2] F2) :
    construction.MatchesDataWith canonicalFields data ψ (fun _ _ => Equiv.refl _) ↔
      construction.MatchesData data ψ := by
  simp only [TruncationConstruction.MatchesDataWith, TruncationConstruction.MatchesData,
    terminalFactorsWith_canonical, truncationBlocks]
  rfl

example (h : Statements.prop_truncation) : Legacy.Statements.prop_truncation := by
  refine ⟨?_, ?_⟩
  · intro ξ hξ j jStar hjStar hj
    have hnodes : ξ.ValidTruncation j jStar := fun i hlo _ =>
      ⟨validStageLowerings_of_valid hξ i, hξ.2 i (hjStar.trans hlo)⟩
    obtain ⟨labels, trace, ht, hn, hf⟩ :=
      (h canonicalFields j jStar hjStar hj (fun _ _ => Equiv.refl _)).2.1 ξ hnodes
    refine ⟨labels, trace, (truncationConstructionValidWith_canonical trace).mp ht, hn, ?_⟩
    intro ψ
    obtain ⟨data, hd, hm⟩ := hf ψ
    exact ⟨data, (truncationValidWith_canonical data ψ).mp hd,
      (truncationMatchesDataWith_canonical trace data ψ).mp hm⟩
  · intro j jStar hjStar hj labels trace ht ψ data hm
    exact (truncationValidWith_canonical data ψ).mp
      ((h canonicalFields j jStar hjStar hj (fun _ _ => Equiv.refl _)).2.2 labels trace
        ((truncationConstructionValidWith_canonical trace).mpr ht) ψ data
        ((truncationMatchesDataWith_canonical trace data ψ).mpr hm))

example :
    let first : Fin (truncationBlocks 2 1) := ⟨0, by decide⟩
    let second : Fin (truncationBlocks 2 1) := ⟨1, by decide⟩
    ∃ order : TruncationBlockOrder 2 1, ∀ stages trace, order stages trace first = second :=
  ⟨fun _ _ => Equiv.swap _ _, fun _ _ => Equiv.swap_apply_left _ _⟩

end Canonical

end DesignPIR.Sanity
