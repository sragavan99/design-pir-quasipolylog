import DesignPIR.Defs.TimingOrders

/-! # Block summaries and stored bit addresses in “Running times” -/

namespace DesignPIR

open Finset Classical

/-- The truncation trace at a stage uses the fixed interpolation nodes and the constant
coefficient functional in the fixed stage-field basis. -/
structure TimingTruncation (j jStar : ℕ) where
  truncation : DepirStageData j jStar
  trace : TruncationConstruction truncation.labels
  trace_valid : trace.Valid
  trace_nodes : trace.UsesNodes timingNodeChoice
  trace_matches : trace.MatchesData truncation.data (stageProjection j)

/-- A fixed-width integer field in a path label, with low bits first. -/
def timingFieldBits (width value : ℕ) : List Bool :=
  List.ofFn fun i : Fin width => value.testBit i.val

/-- The one-based positions of a child answer set in increasing order, padded with zero
positions. The parent stage is `j + 1`. -/
def timingChildSetBits (j : ℕ) (u : Finset (Fin (lagrangeWidth j))) : List Bool :=
  let positions := u.sort (· ≤ ·)
  (List.ofFn fun i : Fin j => timingFieldBits (j + 1)
    ((positions[i.val]?.map fun p => p.val + 1).getD 0)).flatten

/-- A set as an indicator on the increasing positions of the current larger set. -/
def timingSetBits {w : ℕ} (width : ℕ) (current u : Finset (Fin w)) : List Bool :=
  let positions := current.sort (· ≤ ·)
  List.ofFn fun i : Fin width => positions[i.val]?.any (fun p => decide (p ∈ u))

/-- A lowering encodes the keep flag, the two indicator vectors and the node index.
For a keep step the fields following the flag are zero. -/
noncomputable def timingLoweringBits {j : ℕ}
    {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    (trace : StageLoweringTrace j lowerings) (k : Fin j) : List Bool :=
  match trace.choice k with
  | none => true :: List.replicate (6 * (j + 1) - 1) false
  | some (s, node) => false ::
    (timingSetBits (2 * j + 1) (trace.current k.castSucc) (trace.current k.succ) ++
      timingSetBits (2 * j + 1) (trace.current k.castSucc) s ++
      timingFieldBits (2 * j + 3) (timingFieldValue (j + 1) node))

/-- The fields of a nonterminal label in `lem:labels-time` for parent stage `j + 1`. -/
noncomputable def timingStageBits {j : ℕ} (stage : TruncationStage j)
    (ρ : Fin stage.childLabels.count) : List Bool :=
  let (β, i, leftNode, rightNode) := stage.childTrace.label ρ
  let trace := (stage.expansionTrace.label β).val
  timingFieldBits (j + 2) trace.pivot.val ++
    timingChildSetBits j (trace.childAnswerSet false) ++
    timingChildSetBits j (trace.childAnswerSet true) ++
    (List.ofFn (timingLoweringBits trace)).flatten ++ timingFieldBits (j + 4) i.val ++
    timingFieldBits (2 * j + 4) (timingFieldValue j leftNode) ++
    timingFieldBits (2 * j + 4) (timingFieldValue j rightNode)

/-- The path code is the code of its nonterminal root followed by the left and right
path codes. A terminal contributes no bits. -/
noncomputable def timingTraceBits {jStar : ℕ} : (depth : ℕ) →
    {stages : TruncationStages jStar depth} → TruncationTrace jStar depth stages → List Bool
  | 0, _, _ => []
  | depth + 1, (stage, _), (ρ, left, right) =>
    timingStageBits stage ρ ++ timingTraceBits depth left ++ timingTraceBits depth right

/-- The value of the path code, with zero extension to the path field's width. -/
noncomputable def timingPathValue {j jStar : ℕ} (stage : TimingTruncation j jStar)
    (η : Fin stage.truncation.labels.count) : ℕ :=
  Nat.ofDigits 2 ((timingTraceBits (j - jStar) (stage.trace.label η).val).map Bool.toNat)

/-- A component pair uses the path code as its high field. The low field contains the
word on the shared positions in increasing order. Each field has the fixed width in
the paragraph “Layouts”. -/
noncomputable def timingPairValue {Alphabet : Type} {j jStar : ℕ}
    (stage : TimingTruncation j jStar) (q : ℕ) (letter : Alphabet → ℕ)
    (p : TabulationPair Alphabet stage.truncation.labels) : ℕ :=
  let shared := (stage.truncation.labels.path p.1).sharedPositions
  let wordWidth := (2 * jStar + 3) * truncationBlocks j jStar
  timingWordValue q letter shared p.2 + q ^ wordWidth * timingPathValue stage p.1

/-- Append the fixed-width pair code after the code of its parent component. -/
def timingChildRegion (pairBound parentCode pairCode : ℕ) : ℕ :=
  pairCode + pairBound * parentCode

/-- Summaries within a region appear in terminal block order, with the first block
at the high end. Each individual summary has its first coordinate at weight one. -/
def timingSummaryOffset {d μ : ℕ} (h : Fin d → Bits μ) : ℕ :=
  ∑ i : Fin d, timingBitValue (h (Fin.rev i)) * (2 ^ μ) ^ i.val

/-- The code of a component selects a contiguous region. Its summaries select a
position within that region. -/
def timingTabulationIndex {d μ : ℕ} (component : ℕ) (h : Fin d → Bits μ) : ℕ :=
  component * 2 ^ (d * μ) + timingSummaryOffset h

/-- A block summary uses the ordered table coordinates of the terminal stage and,
within each field entry, the ordered power-basis coordinates. The stored summary has
zero in every unused slot. -/
def BlockSummaryFamily.UsesTimingLayout {Alphabet : Type} [Fintype Alphabet] {j jStar : ℕ}
    {labels : TruncationLabels j jStar} (S : BlockSummaryFamily Alphabet labels)
    (data : TruncationData labels) (letter : Alphabet → ℕ) : Prop :=
  ∃ layout : BlockSummaryLayout Alphabet jStar,
    (∀ c i, (layout (c, i)).val =
      timingTableRank (Fintype.card Alphabet) letter c * stageFieldDegree jStar + i.val) ∧
    ∀ p ν,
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
      ∀ h σ, summary.evaluate h σ =
        if wordConsistent φ p.2 σ then
          data.functional p.1 ν ((lagrangeTower jStar).evalAnswerCoefficient
            (path.terminalAnswerSet ν) (layout.entries h σ))
        else 0

/-- Dense tabulation stores the answers in the numerical order of packed queries.
On any stored string a server returns the selected consecutive answer block. -/
def DepirStoredServer.StoresAllAnswers {DB : Type} (S : DepirStoredServer DB)
    (answer : DB → Bits S.queryLength → Bits S.answerLength) : Prop :=
  S.storedLength = 2 ^ S.queryLength * S.answerLength ∧
  ∃ address : Bits S.queryLength × Fin S.answerLength ≃ Fin S.storedLength,
    (∀ q a, (address (q, a)).val = timingBitValue q * S.answerLength + a.val) ∧
    (∀ db q a, S.prep db (address (q, a)) = answer db q a) ∧
    ∀ stored q a, S.answer stored q a = stored (address (q, a))

end DesignPIR
