import DesignPIR.Lib.Summaries.EntryPlan
import DesignPIR.Lib.Summaries.SummarySlots

/-! The oracle plan and block summaries refer to the same frozen truncation data. -/

namespace DesignPIR.Lib.Summaries

/-- A coordinate of the entry-map plan for the selected label and terminal block. -/
noncomputable def pathEntryPlan {j jStar : ℕ} {labels : TruncationLabels j jStar}
    (construction : TruncationConstruction labels) (η : Fin labels.count)
    (ν : Fin (truncationBlocks j jStar)) (u : Finset (Fin (lagrangeWidth jStar))) :
    EntryPlan (jStar + (j - jStar)) jStar :=
  terminalPlan (j - jStar) (construction.label η).val ν EntryPlan.query u

/-- The plan computes one coordinate of `TruncationData.entryMap` on any input. -/
theorem eval_pathEntryPlan {j jStar : ℕ} {labels : TruncationLabels j jStar}
    {construction : TruncationConstruction labels} {data : TruncationData labels}
    {ψ : StageField j →ₗ[F2] F2} (hc : construction.Valid) (hd : construction.MatchesData data ψ)
    (η : Fin labels.count) (ν : Fin (truncationBlocks j jStar)) (u : Finset (Fin (lagrangeWidth jStar)))
    (y : StageEntries j) :
    (pathEntryPlan construction η ν u).eval (cast (congrArg StageEntries construction.stage_eq.symm) y) =
      data.entryMap η ν y u := by
  exact (eval_terminalPlan _ hc.1 (construction.label η).val ν EntryPlan.query _ u).trans
    (congrFun ((hd η ν).2 y) u).symm

open Classical in
/-- A valid summary slot is a coordinate of the oracle plan evaluated on the completed word;
this keeps the plan and the storage layout tied to the same witness. -/
theorem summary_slot_eq_pathEntryPlan {Alphabet : Type} [Fintype Alphabet] {j jStar : ℕ}
    {labels : TruncationLabels j jStar} {construction : TruncationConstruction labels}
    {data : TruncationData labels} {ψ : StageField j →ₗ[F2] F2}
    (hc : construction.Valid) (hd : construction.MatchesData data ψ)
    (diamond : Alphabet) {S : BlockSummaryFamily Alphabet labels} {layout : BlockSummaryLayout Alphabet jStar}
    (hs : IsSummaryLayout data S layout) (p : TabulationPair Alphabet labels)
    (ν : Fin (truncationBlocks j jStar)) (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar))
    (i : Fin (stageFieldDegree jStar)) (Y : TableFamily Alphabet (lagrangeQueryDictionary j)) :
    let φ := (Function.Embedding.subtype fun r => r ∈ c.1.val).trans
      ((labels.path p.1).terminalEmbedding ν)
    (S p ν).summarize Y (layout (c, i)) = if wordConsistent φ p.2 c.2 then
      let z := completeWord diamond p.2 φ c.2
      let y : StageEntries j := EntryVector.ofBinary (tableRead Y z)
      (stageFieldBasis jStar).coord i ((pathEntryPlan construction p.1 ν c.1).eval
        (cast (congrArg StageEntries construction.stage_eq.symm) y))
    else 0 := by
  classical
  simp only [eval_pathEntryPlan hc hd]
  rw [summary_summarize_slot diamond hs]
  unfold summaryEntry
  split <;> simp_all

end DesignPIR.Lib.Summaries
