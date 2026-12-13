import DesignPIR.Lib.TwoServers.FoldContributions
import DesignPIR.Lib.TwoServers.ProbeEnumeration
import DesignPIR.Lib.TwoServers.RecordFold
import DesignPIR.Lib.TwoBuild.Construction

/-! # The exact contributions produced in the online and direct server scans -/

namespace DesignPIR.Lib.TwoServers

open Finset Summaries
open scoped Classical

/-- Unused pair codes emit zero at any fixed answer coordinate. -/
noncomputable def codedContribution {α : Type} {N len : ℕ} (code : α ↪ Fin N)
    (fallback : Fin len) (f : α → Contribution len) (i : ℕ) : Contribution len :=
  if hi : i < N then (pairAt code ⟨i, hi⟩).elim (fallback, 0) f else (fallback, 0)

private theorem codedContribution_sum {α : Type} [Fintype α] {N len : ℕ} (code : α ↪ Fin N)
    (fallback : Fin len) (f : α → Contribution len) (a : Fin len) :
    contributionPrefix (codedContribution code fallback f) N a =
      ∑ p, if a = (f p).1 then (f p).2 else 0 := by
  rw [contributionPrefix]
  let h := fun i : ℕ => if a = (codedContribution code fallback f i).1 then
    (codedContribution code fallback f i).2 else 0
  change (∑ i ∈ range N, h i) = _
  rw [← Fin.sum_univ_eq_sum_range h]
  rw [← sum_pairAt code (fun p => if a = (f p).1 then (f p).2 else 0)]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [h]
  rw [codedContribution, dite_eq_left i.isLt]
  cases pairAt code i with
  | none => split <;> rfl
  | some p => by_cases h : a = (f p).1 <;> simp [h]

/-- A fixed answer coordinate for zero contributions. -/
noncomputable def emptyAnswerCoord (J : ℕ) : Fin (Fintype.card (TwoBuild.AnswerCoord J)) :=
  TwoBuild.answerCoord J ⟨⟨∅, by simp [lagrangeAnswerDictionary, cappedDictionary]⟩,
    fun i => False.elim (Finset.notMem_empty _ i.property)⟩

/-- The encoded pair enumeration fixed by the concrete truncation. -/
noncomputable def canonicalPairIndex {J jStar : ℕ} (hjStar : 1 ≤ jStar) (hj : jStar < J)
    (T : TwoBuild.Truncation J jStar) : TabulationPair F2 T.labels ↪ Fin (scannedPairs J jStar) :=
  scannedPairIndex T.construction hjStar T.dataValid.labels_valid
    (pathCode_injective T.construction hj T.usesNodes)

/-- The online callback reads the stored bit at the high-first summary tuple and the current
candidate pair code, then returns the canonical answer coordinate. -/
noncomputable def onlineContribution {J jStar : ℕ} (hjStar : 1 ≤ jStar) (hj : jStar < J)
    (T : TwoBuild.Truncation J jStar) (stored : Bits (TwoBuild.paddedLength J jStar))
    (q : Bits (Fintype.card (TwoBuild.QueryCoord J))) : ℕ →
      Contribution (Fintype.card (TwoBuild.AnswerCoord J)) :=
  codedContribution (canonicalPairIndex hjStar hj T) (emptyAnswerCoord J) fun p =>
    (TwoBuild.answerCoord J (tabulationCoordinate T.dataValid.labels_valid p),
     stored (TwoBuild.canonicalAddress hjStar hj T
       (tabulationReadAddress (TwoBuild.summaries T) (fun u => q (TwoBuild.queryCoord J u)) p)))

/-- The direct callback evaluates the same bit by summing the original records in the current
pair's fiber. -/
noncomputable def directContribution {n jStar : ℕ} (hjStar : 1 ≤ jStar) (hj : jStar < firstTreeStage n)
    (T : TwoBuild.Truncation (firstTreeStage n) jStar) (db : Bits n)
    (q : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n)))) : ℕ →
      Contribution (Fintype.card (TwoBuild.AnswerCoord (firstTreeStage n))) :=
  codedContribution (canonicalPairIndex hjStar hj T) (emptyAnswerCoord (firstTreeStage n)) fun p =>
    (TwoBuild.answerCoord (firstTreeStage n) (tabulationCoordinate T.dataValid.labels_valid p),
      ∑ i : Fin n, if (recordPair p.1 (TwoBuild.record n i)).2 = p.2 then
        db i * ∏ ν, (TwoBuild.summaries T p ν).evaluate
          ((TwoBuild.summaries T p ν).summarize (fun u => q (TwoBuild.queryCoord (firstTreeStage n) u)))
          (TwoBuild.record n i ∘ (T.labels.path p.1).terminalEmbedding ν)
      else 0)

set_option maxHeartbeats 600000 in
/-- The streamed online answer equals the answer of the canonical padded storage. -/
theorem onlineContribution_fold {n jStar : ℕ} (hjStar : 1 ≤ jStar) (hj : jStar < firstTreeStage n)
    (T : TwoBuild.Truncation (firstTreeStage n) jStar) (stored : Bits (TwoBuild.paddedLength
      (firstTreeStage n) jStar)) (q : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n)))) :
    contributionPrefix (onlineContribution hjStar hj T stored q) (scannedPairs (firstTreeStage n) jStar) =
      (TwoBuild.paddedStorage n jStar (TwoBuild.summaries T) T.dataValid.labels_valid
        (TwoBuild.canonicalAddress hjStar hj T)).answer stored q := by
  funext i
  rw [onlineContribution, codedContribution_sum]
  change _ = ∑ p ∈ univ.filter (fun p => tabulationCoordinate T.dataValid.labels_valid p =
    (TwoBuild.answerCoord (firstTreeStage n)).symm i), _
  rw [sum_filter]
  apply sum_congr rfl
  intro p _
  have hc : i = TwoBuild.answerCoord (firstTreeStage n) (tabulationCoordinate T.dataValid.labels_valid p)
      ↔ tabulationCoordinate T.dataValid.labels_valid p = (TwoBuild.answerCoord (firstTreeStage n)).symm i := by
    constructor
    · intro h
      rw [h, Equiv.symm_apply_apply]
    · intro h
      rw [h, Equiv.apply_symm_apply]
  exact if_congr hc rfl rfl

/-- The streamed pair-first direct answer equals the answer of the same canonical padded storage. -/
theorem directContribution_fold {n jStar : ℕ} (hjStar : 1 ≤ jStar) (hj : jStar < firstTreeStage n)
    (T : TwoBuild.Truncation (firstTreeStage n) jStar) (db : Bits n)
    (q : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n)))) :
    contributionPrefix (directContribution hjStar hj T db q) (scannedPairs (firstTreeStage n) jStar) =
      let s := TwoBuild.paddedStorage n jStar (TwoBuild.summaries T) T.dataValid.labels_valid
        (TwoBuild.canonicalAddress hjStar hj T)
      s.answer (s.preprocess db) q := by
  let s := TwoBuild.paddedStorage n jStar (TwoBuild.summaries T) T.dataValid.labels_valid
    (TwoBuild.canonicalAddress hjStar hj T)
  have hc : directContribution hjStar hj T db q = onlineContribution hjStar hj T (s.preprocess db) q := by
    funext i
    unfold directContribution onlineContribution
    congr 1
    funext p
    congr 1
    change _ = DepirTwo.paddedTabulation (TwoBuild.summaries T) (TwoBuild.record n)
      (TwoBuild.canonicalAddress hjStar hj T) db (TwoBuild.canonicalAddress hjStar hj T _)
    rw [DepirTwo.paddedTabulation_apply_address, tabulatedDatabase_extendDatabase]
    rfl
  rw [hc]
  exact onlineContribution_fold (n := n) hjStar hj T (s.preprocess db) q

end DesignPIR.Lib.TwoServers
