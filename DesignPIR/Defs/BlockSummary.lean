import DesignPIR.Defs.Truncation

/-! # Block summaries and tabulated answers (“Doubly-efficient PIR”) -/

namespace DesignPIR

open Finset

/-- A table family `Y` has one bit for each dictionary set and each word on that set
(`lem:block-summary`). -/
abbrev TableFamily (Alphabet : Type) {X : Type} (U : Finset (Finset X)) :=
  TableCoordinate Alphabet U → F2

/-- The summary length `μ(q) = m_{j_*} (w_{j_*} + 1)^{k_{j_*}} q^{k_{j_*}}`
(`lem:block-summary`). -/
def summaryLength (jStar q : ℕ) : ℕ :=
  stageFieldDegree jStar * (lagrangeWidth jStar + 1) ^ lagrangeQueryCap jStar *
    q ^ lagrangeQueryCap jStar

/-- A word on the positions given by `φ` is consistent with `γ` if the two agree on their
common positions (`lem:block-summary`). -/
def wordConsistent {Alphabet X X' : Type} (φ : X' → X) {shared : Finset X}
    (γ : shared → Alphabet) (σ : X' → Alphabet) : Prop :=
  ∀ p (hp : φ p ∈ shared), σ p = γ ⟨φ p, hp⟩

/-- A linear block summary `Y ↦ h(Y)` and its evaluation function `Φ(h, σ)`
(`lem:block-summary`). -/
structure BlockSummary (Alphabet X' : Type) {X : Type} (U : Finset (Finset X)) (μ : ℕ) where
  /-- The summary of a query table family. -/
  summarize : TableFamily Alphabet U →ₗ[F2] Bits μ
  /-- The contribution of the block word `σ` at a supplied summary string. -/
  evaluate : Bits μ → (X' → Alphabet) → F2

/-- The summary evaluates the factor on records in the `γ` fiber, vanishes on every
inconsistent block word for every summary string, and has the given degree bound in the
bits of `Y` at each fixed block word (`lem:block-summary`). -/
def BlockSummary.Valid {Alphabet X X' : Type} [Fintype Alphabet] [DecidableEq Alphabet]
    [DecidableEq X] {U : Finset (Finset X)} {μ : ℕ} (S : BlockSummary Alphabet X' U μ)
    (φ : X' → X) {shared : Finset X} (γ : shared → Alphabet)
    (factor : TableFamily Alphabet U → (X → Alphabet) → F2) (degree : ℕ) : Prop :=
  (∀ Y z, (fun p : shared => z p) = γ → factor Y z = S.evaluate (S.summarize Y) (z ∘ φ)) ∧
  (∀ h σ, ¬ wordConsistent φ γ σ → S.evaluate h σ = 0) ∧
  ∀ σ, cubeDeg (fun Y => S.evaluate (S.summarize Y) σ) ≤ (degree : WithBot ℕ)

/-- The pairs `(η, γ)` of a path label and a word on its shared positions
(`lem:block-summary`, `lem:tabulated-answer`). -/
abbrev TabulationPair (Alphabet : Type) {j jStar : ℕ} (labels : TruncationLabels j jStar) :=
  (η : Fin labels.count) × ((labels.path η).sharedPositions → Alphabet)

/-- One block summary for each pair `(η, γ)` and each terminal block `ν`
(`lem:block-summary`). -/
abbrev BlockSummaryFamily (Alphabet : Type) [Fintype Alphabet] {j jStar : ℕ}
    (labels : TruncationLabels j jStar) :=
  TabulationPair Alphabet labels → Fin (truncationBlocks j jStar) →
    BlockSummary Alphabet (Fin (lagrangeWidth jStar))
      (lagrangeQueryDictionary j)
      (summaryLength jStar (Fintype.card Alphabet))

/-- Each summary satisfies `lem:block-summary` for the corresponding factor of
`prop:truncation`, with the record's table entries read over `E_j`. -/
def BlockSummaryFamily.Valid {Alphabet : Type} [Fintype Alphabet] [DecidableEq Alphabet]
    {j jStar : ℕ} {labels : TruncationLabels j jStar}
    (S : BlockSummaryFamily Alphabet labels) (data : TruncationData labels) : Prop :=
  ∀ p ν, (S p ν).Valid ((labels.path p.1).terminalEmbedding ν) p.2
    (fun Y z => data.functional p.1 ν
      ((lagrangeTower jStar).evalAnswerCoefficient ((labels.path p.1).terminalAnswerSet ν)
        (data.entryMap p.1 ν (EntryVector.ofBinary (tableRead Y z))))) (2 ^ jStar)

/-- Each capped terminal table coordinate and stage-field basis coordinate has a distinct
slot in the block summary (`lem:block-summary`). -/
abbrev BlockSummaryLayout (Alphabet : Type) [Fintype Alphabet] (jStar : ℕ) :=
  (TableCoordinate Alphabet (lagrangeQueryDictionary jStar) × Fin (stageFieldDegree jStar)) ↪
    Fin (summaryLength jStar (Fintype.card Alphabet))

/-- Read the field value `h_u(σ')` from its stage-field basis coordinates in a summary
string (`lem:block-summary`). -/
noncomputable def BlockSummaryLayout.read {Alphabet : Type} [Fintype Alphabet] {jStar : ℕ}
    (layout : BlockSummaryLayout Alphabet jStar) (h : Bits (summaryLength jStar (Fintype.card Alphabet)))
    (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar)) : StageField jStar :=
  (stageFieldBasis jStar).equivFun.symm fun i => h (layout (c, i))

/-- Read the entry vector `y[σ]` by restricting the block word `σ` to each capped set and
reading its field value. The entries outside the terminal query dictionary are zero
(`lem:block-summary`). -/
noncomputable def BlockSummaryLayout.entries {Alphabet : Type} [Fintype Alphabet] {jStar : ℕ}
    (layout : BlockSummaryLayout Alphabet jStar) (h : Bits (summaryLength jStar (Fintype.card Alphabet)))
    (σ : Fin (lagrangeWidth jStar) → Alphabet) : EntryVector (StageField jStar) (Fin (lagrangeWidth jStar)) :=
  fun u => if hu : u ∈ lagrangeQueryDictionary jStar then
    layout.read h ⟨⟨u, hu⟩, fun r => σ r⟩
  else 0

open Classical in
/-- The witness in the proof of `lem:block-summary` uses one layout for every path, shared word
and terminal block. A partial word that extends with the shared word reads the corresponding
field entry for every such extension. Inconsistent words and unused summary slots give zero.
The evaluation on any summary string uses these field slots at a consistent terminal word. -/
def BlockSummaryFamily.HasEntryLayout {Alphabet : Type} [Fintype Alphabet]
    {j jStar : ℕ} {labels : TruncationLabels j jStar}
    (S : BlockSummaryFamily Alphabet labels) (data : TruncationData labels) : Prop :=
  ∃ layout : BlockSummaryLayout Alphabet jStar, ∀ p ν,
    let path := labels.path p.1
    let φ := path.terminalEmbedding ν
    let summary := S p ν
    (∀ (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar)) i Y z,
      (fun r : path.sharedPositions => z r) = p.2 →
      (fun r : (c.1 : Finset (Fin (lagrangeWidth jStar))) => z (φ r)) = c.2 →
      summary.summarize Y (layout (c, i)) = (stageFieldBasis jStar).coord i
        (data.entryMap p.1 ν (EntryVector.ofBinary (tableRead Y z)) c.1)) ∧
    (∀ (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar)) i Y,
      ¬ wordConsistent (fun r : (c.1 : Finset (Fin (lagrangeWidth jStar))) => φ r) p.2 c.2 →
      summary.summarize Y (layout (c, i)) = 0) ∧
    (∀ Y i, i ∉ Set.range layout → summary.summarize Y i = 0) ∧
    (∀ h σ, summary.evaluate h σ =
      if wordConsistent φ p.2 σ then
        data.functional p.1 ν ((lagrangeTower jStar).evalAnswerCoefficient
          (path.terminalAnswerSet ν) (layout.entries h σ))
      else 0)

/-- The bound on the number of pairs in `lem:tabulated-answer`, with the base-two logarithm
of the alphabet size written as a power of that size. -/
def tabulationPairBound (j jStar q : ℕ) : ℕ :=
  2 ^ (truncationConstant jStar * truncationBlocks j jStar) *
    q ^ ((2 * jStar + 3) * truncationBlocks j jStar)

/-- A position of the tabulated string `DB'` is indexed by a pair `(η, γ)` and a tuple of
summary strings, one for each terminal block (`lem:tabulated-answer`). -/
abbrev TabulationAddress (Alphabet : Type) [Fintype Alphabet] {j jStar : ℕ}
    (labels : TruncationLabels j jStar) :=
  TabulationPair Alphabet labels ×
    (Fin (truncationBlocks j jStar) → Bits (summaryLength jStar (Fintype.card Alphabet)))

/-- The query-dependent address read for a pair uses the summaries of `Y` for its terminal
blocks (`lem:tabulated-answer`). -/
def tabulationReadAddress {Alphabet : Type} [Fintype Alphabet] {j jStar : ℕ}
    {labels : TruncationLabels j jStar} (S : BlockSummaryFamily Alphabet labels)
    (Y : TableFamily Alphabet (lagrangeQueryDictionary j))
    (p : TabulationPair Alphabet labels) : TabulationAddress Alphabet labels :=
  (p, fun ν => (S p ν).summarize Y)

/-- The one answer coordinate that receives the probe for `(η, γ)` is `(b_η, γ|_{b_η})`
(`lem:tabulated-answer`). -/
def tabulationCoordinate {Alphabet : Type} {j jStar : ℕ} {labels : TruncationLabels j jStar}
    (h : labels.Valid) (p : TabulationPair Alphabet labels) :
    TableCoordinate Alphabet (lagrangeAnswerDictionary j) :=
  ⟨⟨(labels.path p.1).answerSet, by
    simpa [lagrangeAnswerDictionary, cappedDictionary] using (h.path_valid p.1).answer_card_le⟩,
    fun i => p.2 ⟨i, (h.path_valid p.1).answer_subset i.property⟩⟩

/-- The bit of `DB'_ξ` at `(η, γ, h₁, …, h_d)` is the sum over records with shared word
`γ` of `ξ_z` times the product of the block evaluations (`lem:tabulated-answer`). -/
def tabulatedDatabase {Alphabet : Type} [Fintype Alphabet] [DecidableEq Alphabet] {j jStar : ℕ}
    {labels : TruncationLabels j jStar} (S : BlockSummaryFamily Alphabet labels)
    (ξ : (Fin (lagrangeWidth j) → Alphabet) → F2) (address : TabulationAddress Alphabet labels) : F2 :=
  let p := address.1
  ∑ z ∈ univ.filter (fun z : Fin (lagrangeWidth j) → Alphabet =>
      (fun i : (labels.path p.1).sharedPositions => z i) = p.2),
    ξ z * ∏ ν, (S p ν).evaluate (address.2 ν) (z ∘ (labels.path p.1).terminalEmbedding ν)

end DesignPIR
