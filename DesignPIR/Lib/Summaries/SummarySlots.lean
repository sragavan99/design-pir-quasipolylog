import DesignPIR.Defs.BlockSummary

/-! The word extension and consistent-slot formula in `lem:summary-time`. -/

namespace DesignPIR.Lib.Summaries

/-- Fill the shared positions first, then the active positions, using `diamond` elsewhere.
This is the record that the summary oracle reads. -/
noncomputable def completeWord {Alphabet X U : Type} (diamond : Alphabet) {shared : Finset X}
    (γ : shared → Alphabet) (φ : U ↪ X) (σ : U → Alphabet) : X → Alphabet := by
  classical
  exact fun p => if hs : p ∈ shared then γ ⟨p, hs⟩
    else if hu : p ∈ Set.range φ then σ hu.choose else diamond

/-- The completed record restricts to the shared word. -/
theorem completeWord_shared {Alphabet X U : Type} (diamond : Alphabet) {shared : Finset X}
    (γ : shared → Alphabet) (φ : U ↪ X) (σ : U → Alphabet) :
    (fun p : shared => completeWord diamond γ φ σ p) = γ := by
  classical
  funext p
  simp only [completeWord, dite_eq_left p.property]

/-- On a consistent word, filling the shared positions first also preserves the active letters. -/
theorem completeWord_active {Alphabet X U : Type} (diamond : Alphabet) {shared : Finset X}
    (γ : shared → Alphabet) (φ : U ↪ X) (σ : U → Alphabet) (h : wordConsistent φ γ σ) :
    (fun p => completeWord diamond γ φ σ (φ p)) = σ := by
  classical
  funext p
  unfold completeWord
  by_cases hs : φ p ∈ shared
  · simpa only [dite_eq_left hs] using (h p hs).symm
  · have hu : φ p ∈ Set.range φ := Set.mem_range_self _
    rw [dite_eq_right hs, dite_eq_left hu, φ.injective hu.choose_spec]

/-- A witness that a particular slot layout is the one used by the summary family. -/
def IsSummaryLayout {Alphabet : Type} [Fintype Alphabet] {j jStar : ℕ}
    {labels : TruncationLabels j jStar} (data : TruncationData labels)
    (S : BlockSummaryFamily Alphabet labels) (layout : BlockSummaryLayout Alphabet jStar) : Prop :=
  ∀ p ν,
    let path := labels.path p.1
    let φ := path.terminalEmbedding ν
    let summary := S p ν
    (∀ (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar)) i Y z,
      (fun r : path.sharedPositions => z r) = p.2 →
      (fun r : c.1.val => z (φ r)) = c.2 →
      summary.summarize Y (layout (c, i)) = (stageFieldBasis jStar).coord i
        (data.entryMap p.1 ν (EntryVector.ofBinary (tableRead Y z)) c.1)) ∧
    (∀ (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar)) i Y,
      ¬ wordConsistent (fun r : c.1.val => φ r) p.2 c.2 → summary.summarize Y (layout (c, i)) = 0) ∧
    (∀ Y i, i ∉ Set.range layout → summary.summarize Y i = 0)

/-- Any fixed layout witnessing `HasEntryLayout` also gives the slot-wise specification. -/
theorem exists_isSummaryLayout {Alphabet : Type} [Fintype Alphabet] {j jStar : ℕ}
    {labels : TruncationLabels j jStar} {data : TruncationData labels}
    {S : BlockSummaryFamily Alphabet labels} (hS : S.HasEntryLayout data) :
    ∃ layout, IsSummaryLayout data S layout := by
  obtain ⟨layout, h⟩ := hS
  exact ⟨layout, fun p ν => ⟨(h p ν).1, (h p ν).2.1, (h p ν).2.2.1⟩⟩

/-- The consistent block-summary value computed from one entry-map coordinate. -/
noncomputable def summaryEntry {Alphabet : Type} {j jStar : ℕ}
    {labels : TruncationLabels j jStar} (diamond : Alphabet) (data : TruncationData labels)
    (p : TabulationPair Alphabet labels) (ν : Fin (truncationBlocks j jStar))
    (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar))
    (Y : TableFamily Alphabet (lagrangeQueryDictionary j)) : StageField jStar := by
  classical
  let φ := (Function.Embedding.subtype fun r => r ∈ c.1.val).trans
    ((labels.path p.1).terminalEmbedding ν)
  exact if wordConsistent φ p.2 c.2 then
    let z := completeWord diamond p.2 φ c.2
    data.entryMap p.1 ν (EntryVector.ofBinary (tableRead Y z)) c.1
  else 0

/-- The consistent slot calculation of `lem:summary-time` agrees with the given summary. -/
theorem summary_summarize_slot {Alphabet : Type} [Fintype Alphabet] {j jStar : ℕ}
    {labels : TruncationLabels j jStar} (diamond : Alphabet) {data : TruncationData labels}
    {S : BlockSummaryFamily Alphabet labels} {layout : BlockSummaryLayout Alphabet jStar}
    (hS : IsSummaryLayout data S layout) (p : TabulationPair Alphabet labels)
    (ν : Fin (truncationBlocks j jStar)) (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar))
    (i : Fin (stageFieldDegree jStar)) (Y : TableFamily Alphabet (lagrangeQueryDictionary j)) :
    (S p ν).summarize Y (layout (c, i)) =
      (stageFieldBasis jStar).coord i (summaryEntry diamond data p ν c Y) := by
  classical
  let φ := (Function.Embedding.subtype fun r => r ∈ c.1.val).trans
    ((labels.path p.1).terminalEmbedding ν)
  unfold summaryEntry
  by_cases hc : wordConsistent φ p.2 c.2
  · rw [ite_eq_left hc]
    exact (hS p ν).1 c i Y _ (completeWord_shared _ _ _ _) (completeWord_active _ _ _ _ hc)
  · rw [ite_eq_right hc, map_zero]
    exact (hS p ν).2.1 c i Y hc

end DesignPIR.Lib.Summaries
