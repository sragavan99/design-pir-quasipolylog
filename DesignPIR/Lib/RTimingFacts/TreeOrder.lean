import DesignPIR.Defs.TimingConstruction
import DesignPIR.Lib.TwoBuild.AddressFacts
import DesignPIR.Lib.TwoBuild.Summary
import DesignPIR.Lib.TwoBuild.Ranking
import DesignPIR.Lib.TreeBuild.Tasks

/-! Numbering the path labels, message entries and field coefficients of the timing layout. -/

namespace DesignPIR.Lib.RTimingFacts

open Finset

theorem timingFieldValue_eq (j : ℕ) (x : StageField j) :
    timingFieldValue j x = RamKit.stageWord j x := rfl

private theorem timingLoweringBits_eq {j : ℕ}
    {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    (trace : StageLoweringTrace j lowerings) (k : Fin j) :
    timingLoweringBits trace k = Summaries.loweringStepCode trace k := by
  unfold timingLoweringBits Summaries.loweringStepCode
  cases trace.choice k with
  | none =>
    rw [show 6 * (j + 1) - 1 = 2 * (2 * j + 1) + (2 * j + 3) by omega]
  | some v => rfl

private theorem timingStageBits_eq {j : ℕ} (stage : TruncationStage j)
    (ρ : Fin stage.childLabels.count) : timingStageBits stage ρ = Summaries.stageCode stage ρ := by
  unfold timingStageBits Summaries.stageCode
  rcases stage.childTrace.label ρ with ⟨β, i, leftNode, rightNode⟩
  dsimp only
  rw [show timingLoweringBits (stage.expansionTrace.label β).val =
    Summaries.loweringStepCode (stage.expansionTrace.label β).val from funext (timingLoweringBits_eq _)]
  rfl

private theorem timingTraceBits_eq {jStar : ℕ} (depth : ℕ) {stages : TruncationStages jStar depth}
    (trace : TruncationTrace jStar depth stages) :
    timingTraceBits depth trace = Summaries.traceCode depth trace := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
    rcases stages with ⟨stage, earlier⟩
    rcases trace with ⟨ρ, left, right⟩
    simp only [timingTraceBits, Summaries.traceCode, timingStageBits_eq, ih]

theorem timingPathValue_eq {j jStar : ℕ} (stage : TimingTruncation j jStar)
    (η : Fin stage.truncation.labels.count) :
    timingPathValue stage η = TwoBuild.listCode (Summaries.pathCode stage.trace η) := by
  simp only [timingPathValue, TwoBuild.listCode, Summaries.pathCode, timingTraceBits_eq]

theorem pairAddress_timingValue {Alphabet : Type} {j jStar m : ℕ}
    (stage : TimingTruncation j jStar) (hStar : 1 ≤ jStar)
    (hpath : Function.Injective (Summaries.pathCode stage.trace))
    (letter : Alphabet ↪ Fin (2 ^ m)) (p : TabulationPair Alphabet stage.truncation.labels) :
    (TwoBuild.pairAddress stage.trace hStar stage.truncation.valid.labels_valid hpath m letter p).val =
      timingPairValue stage (2 ^ m) (fun x => (letter x).val) p := by
  rw [TwoBuild.pairAddress_val, TwoBuild.listCode_sharedWordCode, TwoBuild.radixCode_val,
    timingPairValue, timingPathValue_eq]
  rfl

theorem timingBitValue_eq_bitCode {μ : ℕ} (h : Bits μ) :
    timingBitValue h = (TwoBuild.bitCode h).val :=
  (TwoBuild.bitCode_val h).symm

theorem timingSummaryOffset_eq_summaryTupleCode {d μ : ℕ} (h : Fin d → Bits μ) :
    timingSummaryOffset h = (TwoBuild.summaryTupleCode d μ h).val := by
  rw [TwoBuild.summaryTupleCode_val]
  simp only [timingSummaryOffset, timingBitValue_eq_bitCode]

theorem timingTableRank_eq_tableCoord {Alphabet : Type} [Fintype Alphabet] {w : ℕ}
    {U : Finset (Finset (Fin w))} (letter : Alphabet ≃ Fin (Fintype.card Alphabet))
    (c : TableCoordinate Alphabet U) :
    timingTableRank (Fintype.card Alphabet) (fun x => (letter x).val) c =
      (TwoBuild.tableCoord U letter c).val := by
  rw [TwoBuild.tableCoord_val_eq_sum, TwoBuild.wordCode_val]
  rfl

open private summaryFamily_summarize_slot slotLinear_apply slotLinear from DesignPIR.Lib.Block.Summary in
/-- The ordered summary layout keeps the chosen slot in the entry equations. This
uses the frozen summary constructor's slot lemmas because its public specification
packages the layout existentially. -/
theorem summaryFamily_usesTimingLayout {Alphabet : Type} [Fintype Alphabet] [Nonempty Alphabet]
    {j jStar : ℕ} {labels : TruncationLabels j jStar} {data : TruncationData labels}
    (h : data.Valid (stageProjection j)) (letter : Alphabet ≃ Fin (Fintype.card Alphabet))
    (hq : 1 ≤ Fintype.card Alphabet) :
    (Block.summaryFamily data (TwoBuild.summaryLayout jStar letter hq)).UsesTimingLayout
      data (fun x => (letter x).val) := by
  classical
  let layout := TwoBuild.summaryLayout jStar letter hq
  refine ⟨layout, ?_, fun p ν => ⟨?_, ?_, ?_, fun _ _ => rfl⟩⟩
  · intro c i
    rw [TwoBuild.summaryLayout_val, timingTableRank_eq_tableCoord]
    rw [Nat.mul_comm, Nat.add_comm]
  · intro c i Y z hz hc
    rw [summaryFamily_summarize_slot,
      slotLinear_apply h p ν c i Y z hz hc]
  · intro c i Y hc
    rw [summaryFamily_summarize_slot]
    let φ := (Function.Embedding.subtype fun r => r ∈ c.1.val).trans
      ((labels.path p.1).terminalEmbedding ν)
    have hc' : ¬ wordConsistent φ p.2 c.2 := hc
    rw [slotLinear, dite_eq_right hc']
    rfl
  · intro Y i hi
    change i ∉ Set.range (TwoBuild.summaryLayout jStar letter hq) at hi
    simp only [Block.summaryFamily, LinearMap.pi_apply, dite_eq_right hi, LinearMap.zero_apply]

end DesignPIR.Lib.RTimingFacts
