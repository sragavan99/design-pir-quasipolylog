import DesignPIR.Lib.RTimingFacts.TreeUniquenessStages
import DesignPIR.Lib.TruncStagesAlt.Geometry

/-! # Agreement up to relabeling of the timed truncation witnesses -/

namespace DesignPIR.Lib.RTimingFacts

open Finset
open TruncStagesAlt (terminalSumEquiv terminalGeometry_left terminalGeometry_right
  splitTerminalIndex_left splitTerminalIndex_right)

noncomputable section

private structure TraceAgreement {jStar depth : ℕ} (L R : TruncationStages jStar depth) where
  traces : TruncationTrace jStar depth L ≃ TruncationTrace jStar depth R
  valid : ∀ t, TruncationTrace.Valid depth t ↔ TruncationTrace.Valid depth (traces t)
  answer : ∀ t, TruncationTrace.answerSet depth t = TruncationTrace.answerSet depth (traces t)
  shared : ∀ t, TruncationTrace.sharedPositions depth t = TruncationTrace.sharedPositions depth (traces t)
  geometry : ∀ t ν, TruncationTrace.terminalGeometry depth t ν =
    TruncationTrace.terminalGeometry depth (traces t) ν
  factors : ∀ t ν, TruncationTrace.terminalFactors depth t ν =
    TruncationTrace.terminalFactors depth (traces t) ν
  bits : ∀ t, timingTraceBits depth t = timingTraceBits depth (traces t)

set_option maxHeartbeats 1600000 in
private def traceAgreement {jStar : ℕ} (depth : ℕ) (L R : TruncationStages jStar depth)
    (hvL : TruncationStages.Valid depth L) (hvR : TruncationStages.Valid depth R)
    (hnL : TruncationStages.UsesNodes timingNodeChoice depth L)
    (hnR : TruncationStages.UsesNodes timingNodeChoice depth R) : TraceAgreement L R := by
  induction depth with
  | zero =>
    exact ⟨Equiv.refl _, fun _ => Iff.rfl, fun _ => rfl, fun _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  | succ d ih =>
    rcases L with ⟨leftStage, leftEarlier⟩
    rcases R with ⟨rightStage, rightEarlier⟩
    let stage := timingChildAgreement leftStage rightStage hvL.2.1 hvR.2.1 hvL.2.2.1 hvR.2.2.1
      hnL.1 hnR.1 (hnL.2.1.trans hnR.2.1.symm)
    let prev := ih leftEarlier rightEarlier hvL.2.2.2 hvR.2.2.2 hnL.2.2 hnR.2.2
    let traces : TruncationTrace jStar (d + 1) (leftStage, leftEarlier) ≃
        TruncationTrace jStar (d + 1) (rightStage, rightEarlier) :=
      stage.labels.prodCongr (prev.traces.prodCongr prev.traces)
    have hm (ρ l r) : traces (ρ, l, r) = (stage.labels ρ, prev.traces l, prev.traces r) := rfl
    have hlifted (ρ) : leftStage.expansion.liftedAnswerSet (leftStage.childLabels.parent ρ) =
        rightStage.expansion.liftedAnswerSet (rightStage.childLabels.parent (stage.labels ρ)) :=
      congrArg₂ (lagrangeLiftedAnswerSet _) (stage.pivot ρ) (stage.childAnswerSet ρ)
    have hFunctional (ρ) (side : Bool) : leftStage.childTrace.childFunctional ρ side =
        rightStage.childTrace.childFunctional (stage.labels ρ) side :=
      funext (stage.childFunctional ρ side)
    refine ⟨traces, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨ρ, l, r⟩
      rw [hm]
      simp only [TruncationTrace.Valid, stage.childAnswerSet, prev.answer, prev.valid]
    · rintro ⟨ρ, l, r⟩
      rw [hm]
      exact stage.answerSet ρ
    · rintro ⟨ρ, l, r⟩
      rw [hm]
      simp only [TruncationTrace.sharedPositions, hlifted, stage.pivot, prev.shared]
    · rintro ⟨ρ, l, r⟩ ν
      rw [hm]
      obtain ⟨i | i, rfl⟩ := (terminalSumEquiv d).symm.surjective ν
      · simp only [terminalGeometry_left, stage.pivot, prev.geometry]
      · simp only [terminalGeometry_right, stage.pivot, prev.geometry]
    · rintro ⟨ρ, l, r⟩ ν
      rw [hm]
      obtain ⟨i | i, rfl⟩ := (terminalSumEquiv d).symm.surjective ν
      · simp only [TruncationTrace.terminalFactors, splitTerminalIndex_left, Bool.false_eq_true,
          ite_false, prev.factors, stage.childEntries, hFunctional]
      · simp only [TruncationTrace.terminalFactors, splitTerminalIndex_right, ite_true,
          prev.factors, stage.childEntries, hFunctional]
    · rintro ⟨ρ, l, r⟩
      rw [hm]
      simp only [timingTraceBits, stage.bits, prev.bits]

/-- The label equivalence preserves terminal geometry, linear factors, and the path code. -/
structure TimingTruncationAgreement {j jStar : ℕ} (P Q : TimingTruncation j jStar) where
  label : Fin P.truncation.labels.count ≃ Fin Q.truncation.labels.count
  path : ∀ η, P.truncation.labels.path η = Q.truncation.labels.path (label η)
  functional : ∀ η ν, P.truncation.data.functional η ν = Q.truncation.data.functional (label η) ν
  entryMap : ∀ η ν, P.truncation.data.entryMap η ν = Q.truncation.data.entryMap (label η) ν
  pathValue : ∀ η, timingPathValue P η = timingPathValue Q (label η)

private theorem path_ext {j jStar : ℕ} {P Q : TruncationPath j jStar}
    (ha : P.answerSet = Q.answerSet) (hs : P.sharedPositions = Q.sharedPositions)
    (hφ : ∀ ν x, P.terminalEmbedding ν x = Q.terminalEmbedding ν x)
    (hb : ∀ ν, P.terminalAnswerSet ν = Q.terminalAnswerSet ν) : P = Q := by
  have he : P.terminalEmbedding = Q.terminalEmbedding :=
    funext fun ν => Function.Embedding.ext fun x => hφ ν x
  have hB : P.terminalAnswerSet = Q.terminalAnswerSet := funext hb
  cases P
  cases Q
  simp_all

/-- The fixed node conventions determine a common timing truncation up to the ordering
of its finite families of labels. -/
def timingTruncation_agreement {j jStar : ℕ} (P Q : TimingTruncation j jStar) :
    TimingTruncationAgreement P Q := by
  let agreement := traceAgreement (j - jStar) P.trace.stages Q.trace.stages
    P.trace_valid.1 Q.trace_valid.1 P.trace_nodes Q.trace_nodes
  let equiv := agreement.traces.subtypeEquiv agreement.valid
  let label := P.trace.label.trans (equiv.trans Q.trace.label.symm)
  have hl (η) : (Q.trace.label (label η)).val = agreement.traces (P.trace.label η).val := by
    simp [label, equiv, Equiv.subtypeEquiv]
  refine ⟨label, ?_, ?_, ?_, ?_⟩
  · intro η
    have hp := P.trace_valid.2 η
    have hq := Q.trace_valid.2 (label η)
    dsimp only at hp hq
    refine path_ext (hp.1.trans ?_) (hp.2.1.trans ?_) (fun ν x => ((hp.2.2 ν).2 x).trans ?_)
      (fun ν => (hp.2.2 ν).1.trans ?_)
    · rw [hq.1, hl, ← agreement.answer]
    · rw [hq.2.1, hl, ← agreement.shared]
    · change Fin (2 ^ (j - jStar)) at ν
      rw [(hq.2.2 ν).2 x, hl, ← agreement.geometry]
    · change Fin (2 ^ (j - jStar)) at ν
      rw [(hq.2.2 ν).1, hl, ← agreement.geometry]
  · intro η ν
    change Fin (2 ^ (j - jStar)) at ν
    have hp := (P.trace_matches η ν).1
    have hq := (Q.trace_matches (label η) ν).1
    rw [hp, hq, hl, ← agreement.factors]
  · intro η ν
    apply LinearMap.ext
    intro y
    change Fin (2 ^ (j - jStar)) at ν
    have hp := (P.trace_matches η ν).2 y
    have hq := (Q.trace_matches (label η) ν).2 y
    rw [hp, hq, hl, ← agreement.factors]
  · intro η
    unfold timingPathValue
    rw [hl, ← agreement.bits]

/-- Move a shared word to an equal path without changing its letters. -/
def transportSharedWord {Alphabet : Type} {j jStar : ℕ} {P Q : TruncationPath j jStar}
    (h : P = Q) (word : P.sharedPositions → Alphabet) : Q.sharedPositions → Alphabet :=
  cast (congrArg (fun p : TruncationPath j jStar => ↥p.sharedPositions → Alphabet) h) word

namespace TimingTruncationAgreement

variable {j jStar : ℕ} {P Q : TimingTruncation j jStar} (agreement : TimingTruncationAgreement P Q)

/-- The matching tabulation pair retains the shared word of the matched path. -/
def pair (Alphabet : Type) :
    TabulationPair Alphabet P.truncation.labels ≃ TabulationPair Alphabet Q.truncation.labels :=
  agreement.label.sigmaCongr fun η =>
    Equiv.cast (congrArg (fun p : TruncationPath j jStar => ↥p.sharedPositions → Alphabet)
      (agreement.path η))

@[simp] theorem pair_label {Alphabet : Type} (p : TabulationPair Alphabet P.truncation.labels) :
    (agreement.pair Alphabet p).1 = agreement.label p.1 := rfl

theorem pair_word {Alphabet : Type} (p : TabulationPair Alphabet P.truncation.labels) :
    (agreement.pair Alphabet p).2 = transportSharedWord (agreement.path p.1) p.2 := rfl

theorem pairValue {Alphabet : Type} (q : ℕ) (letter : Alphabet → ℕ)
    (p : TabulationPair Alphabet P.truncation.labels) :
    timingPairValue P q letter p = timingPairValue Q q letter (agreement.pair Alphabet p) := by
  unfold timingPairValue
  simp only [pair_label, pair_word, ← agreement.pathValue]
  have hword {a b : TruncationPath j jStar} (h : a = b) (w : a.sharedPositions → Alphabet) :
      timingWordValue q letter a.sharedPositions w =
        timingWordValue q letter b.sharedPositions (transportSharedWord h w) := by
    cases h
    rfl
  rw [← hword (agreement.path p.1) p.2]

theorem pair_fiber {Alphabet : Type} (p : TabulationPair Alphabet P.truncation.labels)
    (z : Fin (lagrangeWidth j) → Alphabet) :
    (fun r : (P.truncation.labels.path p.1).sharedPositions => z r) = p.2 ↔
      (fun r : (Q.truncation.labels.path (agreement.pair Alphabet p).1).sharedPositions => z r) =
        (agreement.pair Alphabet p).2 := by
  have hword {a b : TruncationPath j jStar} (h : a = b) (w : a.sharedPositions → Alphabet) :
      (fun r : a.sharedPositions => z r) = w ↔
        (fun r : b.sharedPositions => z r) = transportSharedWord h w := by
    cases h
    rfl
  exact hword (agreement.path p.1) p.2

theorem pairCoordinate {Alphabet : Type} (p : TabulationPair Alphabet P.truncation.labels) :
    tabulationCoordinate P.truncation.valid.labels_valid p =
      tabulationCoordinate Q.truncation.valid.labels_valid (agreement.pair Alphabet p) := by
  let coordinate (path : TruncationPath j jStar) (h : path.Valid) (word : path.sharedPositions → Alphabet) :
      TableCoordinate Alphabet (lagrangeAnswerDictionary j) :=
    ⟨⟨path.answerSet, by
      simpa [lagrangeAnswerDictionary, cappedDictionary] using h.answer_card_le⟩,
      fun i => word ⟨i, h.answer_subset i.property⟩⟩
  have hword {a b : TruncationPath j jStar} (h : a = b) (ha : a.Valid) (hb : b.Valid)
      (w : a.sharedPositions → Alphabet) :
      coordinate a ha w = coordinate b hb (transportSharedWord h w) := by
    cases h
    rfl
  exact hword (agreement.path p.1) (P.truncation.valid.labels_valid.path_valid p.1)
    (Q.truncation.valid.labels_valid.path_valid (agreement.label p.1)) p.2

end TimingTruncationAgreement

end

end DesignPIR.Lib.RTimingFacts
