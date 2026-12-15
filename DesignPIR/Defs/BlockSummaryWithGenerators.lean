import DesignPIR.Defs.BlockSummary
import DesignPIR.Defs.TruncationWithGenerators

/-! # Block summaries for chosen terminal polynomials and field bases -/

namespace DesignPIR

open Finset

/-- Each summary satisfies `lem:block-summary` for the corresponding factor of
`prop:truncation`, with the record's table entries read over `E_j`. This generalizes
`BlockSummaryFamily.Valid` to the chosen field bases. -/
def BlockSummaryFamily.ValidWith {Alphabet : Type} [Fintype Alphabet] [DecidableEq Alphabet]
    {j jStar : ℕ} {labels : TruncationLabels j jStar}
    (S : BlockSummaryFamily Alphabet labels) (choices : LagrangeFieldChoices)
    (data : TruncationData labels) : Prop :=
  ∀ p ν, (S p ν).Valid ((labels.path p.1).terminalEmbedding ν) p.2
    (fun Y z => data.functional p.1 ν
      ((lagrangeTowerWith choices jStar).evalAnswerCoefficient ((labels.path p.1).terminalAnswerSet ν)
        (data.entryMap p.1 ν (EntryVector.ofBinary (tableRead Y z))))) (2 ^ jStar)

/-- Read the field value `h_u(σ')` from its stage-field basis coordinates in a summary
string (`lem:block-summary`). This generalizes
`BlockSummaryLayout.read` to the chosen field bases. -/
noncomputable def BlockSummaryLayout.readWith {Alphabet : Type} [Fintype Alphabet] {jStar : ℕ}
    (layout : BlockSummaryLayout Alphabet jStar) (choices : LagrangeFieldChoices)
    (h : Bits (summaryLength jStar (Fintype.card Alphabet)))
    (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar)) : StageField jStar :=
  (choices.stageBasis jStar).equivFun.symm fun i => h (layout (c, i))

/-- Read the entry vector `y[σ]` by restricting the block word `σ` to each capped set and
reading its field value. The entries outside the terminal query dictionary are zero
(`lem:block-summary`). This generalizes
`BlockSummaryLayout.entries` to the chosen field bases. -/
noncomputable def BlockSummaryLayout.entriesWith {Alphabet : Type} [Fintype Alphabet] {jStar : ℕ}
    (layout : BlockSummaryLayout Alphabet jStar) (choices : LagrangeFieldChoices)
    (h : Bits (summaryLength jStar (Fintype.card Alphabet)))
    (σ : Fin (lagrangeWidth jStar) → Alphabet) : StageEntries jStar :=
  fun u => if hu : u ∈ lagrangeQueryDictionary jStar then
    layout.readWith choices h ⟨⟨u, hu⟩, fun r => σ r⟩
  else 0

open Classical in
/-- The witness in the proof of `lem:block-summary` uses one layout for every path, shared word
and terminal block. A partial word that extends with the shared word reads the corresponding
field entry for every such extension. Inconsistent words and unused summary slots give zero.
The evaluation on any summary string uses these field slots at a consistent terminal word.
This generalizes `BlockSummaryFamily.HasEntryLayout` to the chosen field bases.
It is the case of `HasEntryLayoutIn` with the powers of the selected generator of `E_jStar`;
no statement uses it, and it is kept for comparison.-/
def BlockSummaryFamily.HasEntryLayoutWith {Alphabet : Type} [Fintype Alphabet]
    {j jStar : ℕ} {labels : TruncationLabels j jStar}
    (S : BlockSummaryFamily Alphabet labels) (choices : LagrangeFieldChoices)
    (data : TruncationData labels) : Prop :=
  ∃ layout : BlockSummaryLayout Alphabet jStar, ∀ p ν,
    let path := labels.path p.1
    let φ := path.terminalEmbedding ν
    let summary := S p ν
    (∀ (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar)) i Y z,
      (fun r : path.sharedPositions => z r) = p.2 →
      (fun r : (c.1 : Finset (Fin (lagrangeWidth jStar))) => z (φ r)) = c.2 →
      summary.summarize Y (layout (c, i)) = (choices.stageBasis jStar).coord i
        (data.entryMap p.1 ν (EntryVector.ofBinary (tableRead Y z)) c.1)) ∧
    (∀ (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar)) i Y,
      ¬ wordConsistent (fun r : (c.1 : Finset (Fin (lagrangeWidth jStar))) => φ r) p.2 c.2 →
      summary.summarize Y (layout (c, i)) = 0) ∧
    (∀ Y i, i ∉ Set.range layout → summary.summarize Y i = 0) ∧
    (∀ h σ, summary.evaluate h σ =
      if wordConsistent φ p.2 σ then
        data.functional p.1 ν ((lagrangeTowerWith choices jStar).evalAnswerCoefficient
          (path.terminalAnswerSet ν) (layout.entriesWith choices h σ))
      else 0)

/-- Read the field value `h_u(σ')` from its coordinates in a chosen basis of `E_jStar` over
`F₂` in a summary string (`lem:block-summary`). With the powers of the chosen generator of
`E_jStar` as the basis, this is `BlockSummaryLayout.readWith`. -/
noncomputable def BlockSummaryLayout.readIn {Alphabet : Type} [Fintype Alphabet] {jStar : ℕ}
    (layout : BlockSummaryLayout Alphabet jStar)
    (basis : Module.Basis (Fin (stageFieldDegree jStar)) F2 (StageField jStar))
    (h : Bits (summaryLength jStar (Fintype.card Alphabet)))
    (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar)) : StageField jStar :=
  basis.equivFun.symm fun i => h (layout (c, i))

/-- Read the entry vector `y[σ]` by restricting the block word `σ` to each capped set and
reading its field value in the chosen basis. The entries outside the terminal query dictionary
are zero (`lem:block-summary`). -/
noncomputable def BlockSummaryLayout.entriesIn {Alphabet : Type} [Fintype Alphabet] {jStar : ℕ}
    (layout : BlockSummaryLayout Alphabet jStar)
    (basis : Module.Basis (Fin (stageFieldDegree jStar)) F2 (StageField jStar))
    (h : Bits (summaryLength jStar (Fintype.card Alphabet)))
    (σ : Fin (lagrangeWidth jStar) → Alphabet) : StageEntries jStar :=
  fun u => if hu : u ∈ lagrangeQueryDictionary jStar then
    layout.readIn basis h ⟨⟨u, hu⟩, fun r => σ r⟩
  else 0

open Classical in
/-- The witness in the proof of `lem:block-summary`, with the field entries listed by their
coordinates over `F₂` in any chosen basis of `E_jStar`. One layout serves every path, shared
word and terminal block. A partial word that extends with the shared word reads the
corresponding field entry for every such extension. Inconsistent words and unused summary slots
give zero. The evaluation on any summary string uses these field slots at a consistent terminal
word. With the powers of the chosen generator of `E_jStar` as the basis, this is
`BlockSummaryFamily.HasEntryLayoutWith`. -/
def BlockSummaryFamily.HasEntryLayoutIn {Alphabet : Type} [Fintype Alphabet]
    {j jStar : ℕ} {labels : TruncationLabels j jStar}
    (S : BlockSummaryFamily Alphabet labels) (choices : LagrangeFieldChoices)
    (basis : Module.Basis (Fin (stageFieldDegree jStar)) F2 (StageField jStar))
    (data : TruncationData labels) : Prop :=
  ∃ layout : BlockSummaryLayout Alphabet jStar, ∀ p ν,
    let path := labels.path p.1
    let φ := path.terminalEmbedding ν
    let summary := S p ν
    (∀ (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar)) i Y z,
      (fun r : path.sharedPositions => z r) = p.2 →
      (fun r : (c.1 : Finset (Fin (lagrangeWidth jStar))) => z (φ r)) = c.2 →
      summary.summarize Y (layout (c, i)) = basis.coord i
        (data.entryMap p.1 ν (EntryVector.ofBinary (tableRead Y z)) c.1)) ∧
    (∀ (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar)) i Y,
      ¬ wordConsistent (fun r : (c.1 : Finset (Fin (lagrangeWidth jStar))) => φ r) p.2 c.2 →
      summary.summarize Y (layout (c, i)) = 0) ∧
    (∀ Y i, i ∉ Set.range layout → summary.summarize Y i = 0) ∧
    (∀ h σ, summary.evaluate h σ =
      if wordConsistent φ p.2 σ then
        data.functional p.1 ν ((lagrangeTowerWith choices jStar).evalAnswerCoefficient
          (path.terminalAnswerSet ν) (layout.entriesIn basis h σ))
      else 0)

end DesignPIR
