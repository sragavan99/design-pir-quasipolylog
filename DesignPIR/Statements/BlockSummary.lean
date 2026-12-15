import DesignPIR.Defs.BlockSummary
import DesignPIR.Defs.BlockSummaryWithGenerators

/-! # Block summaries and tabulated answers (“Doubly-efficient PIR”) -/

namespace DesignPIR.Statements

/-- `lem:block-summary`. For every choice of generators, each factor in a stage-`jStar`
truncation at `π_j` admits a linear summary and an evaluation depending on the record
only through its terminal block, for records with a fixed shared word. The evaluation is zero on
inconsistent words and at each block word has degree at most `2^jStar` in the query bits. For
every basis of `E_jStar` over `F₂`, one layout places the coordinates in that basis of all capped
terminal entries in the summary, as in the proof. The second part says that every family with
such a layout is valid, whatever the layout and the basis, so a family built on a fixed layout is
valid as it stands. -/
def lem_block_summary : Prop :=
  ∀ (choices : LagrangeFieldChoices) (j jStar : ℕ), 1 ≤ jStar → jStar < j →
    ∀ (Alphabet : Type) [Fintype Alphabet] [DecidableEq Alphabet], 2 ≤ Fintype.card Alphabet →
    ∀ (basis : Module.Basis (Fin (stageFieldDegree jStar)) F2 (StageField jStar))
      (labels : TruncationLabels j jStar) (data : TruncationData labels),
      data.ValidWith choices (choices.stageProjection j) →
      (∃ S : BlockSummaryFamily Alphabet labels,
        S.ValidWith choices data ∧ S.HasEntryLayoutIn choices basis data) ∧
      ∀ S : BlockSummaryFamily Alphabet labels,
        S.HasEntryLayoutIn choices basis data → S.ValidWith choices data

open Classical in
/-- `lem:tabulated-answer`. For every choice of generators, each answer coordinate
is the sum of the probes assigned to it by the fixed map `(η, γ) ↦ (b_η, γ|_{b_η})`. The tabulated string depends on the array and
the address of each probe on the table family. The pairs satisfy the truncation bound and
each pair has exactly `2^(d μ(q))` stored bits. -/
def lem_tabulated_answer : Prop :=
  ∀ (choices : LagrangeFieldChoices) (j jStar : ℕ), 1 ≤ jStar → jStar < j →
    ∀ (Alphabet : Type) [Fintype Alphabet] [DecidableEq Alphabet], 2 ≤ Fintype.card Alphabet →
    ∀ (labels : TruncationLabels j jStar) (data : TruncationData labels)
      (h : data.ValidWith choices (choices.stageProjection j)) (S : BlockSummaryFamily Alphabet labels),
      S.ValidWith choices data →
    ∀ ξ : (Fin (lagrangeWidth j) → Alphabet) → F2,
      (∀ (Y : TableFamily Alphabet (lagrangeQueryDictionary j))
          (c : TableCoordinate Alphabet (lagrangeAnswerDictionary j)),
        designAnswer (lagrangeTowerWith choices j) ξ Y c =
          ∑ p ∈ Finset.univ.filter (fun p => tabulationCoordinate h.labels_valid p = c),
            tabulatedDatabase S ξ (tabulationReadAddress S Y p)) ∧
      Fintype.card (TabulationPair Alphabet labels) ≤ tabulationPairBound j jStar (Fintype.card Alphabet) ∧
      Fintype.card (Fin (truncationBlocks j jStar) → Bits (summaryLength jStar (Fintype.card Alphabet))) =
        2 ^ (truncationBlocks j jStar * summaryLength jStar (Fintype.card Alphabet))

end DesignPIR.Statements
