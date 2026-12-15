import DesignPIR.Lib.RTimingFacts.TreeTraceAgreement

/-! # Agreement of the timed summary circuits under path relabeling -/

namespace DesignPIR.Lib.RTimingFacts

open Finset

noncomputable section

private theorem exists_extend_word {Alphabet X R : Type} [Nonempty Alphabet]
    {shared : Finset X} (φ : R ↪ X) {γ : shared → Alphabet} {σ : R → Alphabet}
    (h : wordConsistent φ γ σ) :
    ∃ z : X → Alphabet, (fun r : shared => z r) = γ ∧ z ∘ φ = σ := by
  classical
  let z (x : X) : Alphabet :=
    if hx : x ∈ shared then γ ⟨x, hx⟩
    else if hr : ∃ r, φ r = x then σ hr.choose else Classical.arbitrary Alphabet
  refine ⟨z, funext fun r => by simp [z, r.property], funext fun r => ?_⟩
  by_cases hr : φ r ∈ shared
  · simpa only [Function.comp, z, dite_eq_left hr] using (h r hr).symm
  · have hex : ∃ r', φ r' = φ r := ⟨r, rfl⟩
    simp only [Function.comp, z, dite_eq_right hr, dite_eq_left hex]
    rw [φ.injective hex.choose_spec]

private abbrev Summary {Alphabet : Type} [Fintype Alphabet] (j jStar : ℕ) :=
  BlockSummary Alphabet (Fin (lagrangeWidth jStar)) (lagrangeQueryDictionary j)
    (summaryLength jStar (Fintype.card Alphabet))

open Classical in
private def SummaryAt {Alphabet : Type} [Fintype Alphabet] {j jStar : ℕ}
    (layout : BlockSummaryLayout Alphabet jStar) (path : TruncationPath j jStar)
    (word : path.sharedPositions → Alphabet) (ν : Fin (truncationBlocks j jStar))
    (functional : StageField jStar →ₗ[F2] F2) (entryMap : StageEntries j →ₗ[F2] StageEntries jStar)
    (summary : Summary (Alphabet := Alphabet) j jStar) : Prop :=
  let φ := path.terminalEmbedding ν
  (∀ (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar)) i Y z,
    (fun r : path.sharedPositions => z r) = word →
    (fun r : (c.1 : Finset (Fin (lagrangeWidth jStar))) => z (φ r)) = c.2 →
    summary.summarize Y (layout (c, i)) = (stageFieldBasis jStar).coord i
      (entryMap (EntryVector.ofBinary (tableRead Y z)) c.1)) ∧
  (∀ (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar)) i Y,
    ¬ wordConsistent (fun r : (c.1 : Finset (Fin (lagrangeWidth jStar))) => φ r) word c.2 →
    summary.summarize Y (layout (c, i)) = 0) ∧
  (∀ Y i, i ∉ Set.range layout → summary.summarize Y i = 0) ∧
  ∀ h σ, summary.evaluate h σ = if wordConsistent φ word σ then
    functional ((lagrangeTower jStar).evalAnswerCoefficient (path.terminalAnswerSet ν) (layout.entries h σ))
  else 0

private theorem summaryAt_transport {Alphabet : Type} [Fintype Alphabet] {j jStar : ℕ}
    {layout : BlockSummaryLayout Alphabet jStar} {a b : TruncationPath j jStar}
    (h : a = b) {word : a.sharedPositions → Alphabet} {ν : Fin (truncationBlocks j jStar)}
    {functional : StageField jStar →ₗ[F2] F2} {entryMap : StageEntries j →ₗ[F2] StageEntries jStar}
    {summary : Summary (Alphabet := Alphabet) j jStar} :
    SummaryAt layout a word ν functional entryMap summary ↔
      SummaryAt layout b (transportSharedWord h word) ν functional entryMap summary := by
  cases h
  rfl

private theorem summaryAt_unique {Alphabet : Type} [Fintype Alphabet] [Nonempty Alphabet]
    {j jStar : ℕ} {layout : BlockSummaryLayout Alphabet jStar} {path : TruncationPath j jStar}
    {word : path.sharedPositions → Alphabet} {ν : Fin (truncationBlocks j jStar)}
    {functional : StageField jStar →ₗ[F2] F2} {entryMap : StageEntries j →ₗ[F2] StageEntries jStar}
    {L R : Summary (Alphabet := Alphabet) j jStar}
    (hL : SummaryAt layout path word ν functional entryMap L)
    (hR : SummaryAt layout path word ν functional entryMap R) : L = R := by
  classical
  have hEval := funext fun h => funext fun σ =>
    (hL.2.2.2 h σ).trans (hR.2.2.2 h σ).symm
  have hSum : L.summarize = R.summarize := by
    apply LinearMap.ext
    intro Y
    funext slot
    by_cases h : slot ∈ Set.range layout
    · obtain ⟨⟨c, i⟩, rfl⟩ := h
      by_cases hc : wordConsistent (fun r : (c.1 : Finset (Fin (lagrangeWidth jStar))) =>
          path.terminalEmbedding ν r) word c.2
      · obtain ⟨z, hz, hc'⟩ := exists_extend_word
          ((Function.Embedding.subtype _).trans (path.terminalEmbedding ν)) hc
        exact (hL.1 c i Y z hz hc').trans (hR.1 c i Y z hz hc').symm
      · exact (hL.2.1 c i Y hc).trans (hR.2.1 c i Y hc).symm
    · exact (hL.2.2.1 Y slot h).trans (hR.2.2.1 Y slot h).symm
  cases L
  cases R
  simp_all

/-- Fixing the layout order and the terminal factors fixes both the summary string and
its evaluation on every summary string. -/
theorem timingSummary_agreement {Alphabet : Type} [Fintype Alphabet] [Nonempty Alphabet] {j jStar : ℕ}
    {P Q : TimingTruncation j jStar} (agreement : TimingTruncationAgreement P Q)
    {letter : Alphabet → ℕ}
    {L : BlockSummaryFamily Alphabet P.truncation.labels} {R : BlockSummaryFamily Alphabet Q.truncation.labels}
    (hL : L.UsesTimingLayout P.truncation.data letter) (hR : R.UsesTimingLayout Q.truncation.data letter)
    (p : TabulationPair Alphabet P.truncation.labels) (ν : Fin (truncationBlocks j jStar)) :
    L p ν = R (agreement.pair Alphabet p) ν := by
  obtain ⟨layout, hl, hLeft⟩ := hL
  obtain ⟨layout', hr, hRight⟩ := hR
  have hLayout : layout = layout' :=
    Function.Embedding.ext fun ⟨c, i⟩ => Fin.ext ((hl c i).trans (hr c i).symm)
  subst layout'
  have left : SummaryAt layout (P.truncation.labels.path p.1) p.2 ν
      (P.truncation.data.functional p.1 ν) (P.truncation.data.entryMap p.1 ν) (L p ν) :=
    hLeft p ν
  have right : SummaryAt layout (Q.truncation.labels.path (agreement.label p.1))
      (transportSharedWord (agreement.path p.1) p.2) ν
      (Q.truncation.data.functional (agreement.label p.1) ν)
      (Q.truncation.data.entryMap (agreement.label p.1) ν) (R (agreement.pair Alphabet p) ν) :=
    hRight (agreement.pair Alphabet p) ν
  rw [← agreement.functional, ← agreement.entryMap] at right
  exact summaryAt_unique left ((summaryAt_transport (agreement.path p.1)).mpr right)

end

end DesignPIR.Lib.RTimingFacts
