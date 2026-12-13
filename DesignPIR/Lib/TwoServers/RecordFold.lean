import DesignPIR.Lib.DepirTwo.Scheme

/-! # The database scan underlying the direct two-server algorithm -/

namespace DesignPIR.Lib.TwoServers

open Finset
open scoped Classical

variable {n j jStar : ℕ} {labels : TruncationLabels j jStar}

/-- Each input record contributes to exactly one shared-word code of a fixed path. -/
def recordPair (η : Fin labels.count) (z : Bits (lagrangeWidth j)) : TabulationPair F2 labels :=
  ⟨η, fun i => z i⟩

/-- At a fixed path, scanning the original database and selecting the matching shared word gives
exactly the bit that an online server reads from the tabulated string. -/
theorem tabulatedDatabase_extendDatabase (S : BlockSummaryFamily F2 labels)
    (record : Fin n ↪ Bits (lagrangeWidth j)) (db : Bits n) (address : TabulationAddress F2 labels) :
    tabulatedDatabase S (DepirTwo.extendDatabase record db) address =
      ∑ i : Fin n, if (recordPair address.1.1 (record i)).2 = address.1.2 then
        db i * ∏ ν, (S address.1 ν).evaluate (address.2 ν)
          (record i ∘ (labels.path address.1.1).terminalEmbedding ν)
      else 0 := by
  classical
  let p := address.1
  let shared (z : Bits (lagrangeWidth j)) := (recordPair p.1 z).2
  let weight (z : Bits (lagrangeWidth j)) :=
    ∏ ν, (S p ν).evaluate (address.2 ν) (z ∘ (labels.path p.1).terminalEmbedding ν)
  rw [tabulatedDatabase, Finset.sum_filter]
  trans ∑ z : Bits (lagrangeWidth j), ∑ i : Fin n,
    if record i = z then (if shared z = p.2 then db i * weight z else 0) else 0
  · apply Finset.sum_congr rfl
    intro z _
    rw [DepirTwo.extendDatabase, Finset.sum_mul]
    by_cases hz : shared z = p.2
    · have hz' : (fun i : (labels.path address.1.1).sharedPositions => z i) = address.1.2 := hz
      rw [ite_eq_left hz']
      simp only [ite_eq_left hz]
      exact Finset.sum_congr rfl fun i _ => by split <;> simp_all [weight, p]
    · have hz' : (fun i : (labels.path address.1.1).sharedPositions => z i) ≠ address.1.2 := hz
      rw [ite_eq_right hz']
      simp [hz]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, shared, p, weight]

/-- The packed answer of the preprocessed server can be obtained by computing each addressed bit
from the original records before adding it to the same answer coordinate. -/
theorem composedAnswer_eq_recordFold {S : BlockSummaryFamily F2 labels} {h : labels.Valid}
    {P : PreprocessedPIRScheme n 2} (layout : DepirTwo.TabulatedSchemeLayout S h P)
    (b : Fin 2) (db : Bits n) (q : Bits (P.qlen b)) (c : TableCoordinate F2 (lagrangeAnswerDictionary j)) :
    P.answer b (P.prep b db) q (layout.answerCoord b c) =
      ∑ p ∈ univ.filter (fun p => tabulationCoordinate h p = c),
        ∑ i : Fin n, if (recordPair p.1 (layout.record i)).2 = p.2 then
          db i * ∏ ν, (S p ν).evaluate ((S p ν).summarize (fun u => q (layout.queryCoord b u)))
            (layout.record i ∘ (labels.path p.1).terminalEmbedding ν)
        else 0 := by
  rw [layout.answer_eq]
  apply Finset.sum_congr rfl
  intro p _
  rw [layout.prep_eq, tabulatedDatabase_extendDatabase]
  rfl

/-- The direct server may loop over records once for each path. It evaluates the summaries for
that record's shared word and adds the product to the corresponding answer coordinate. -/
theorem composedAnswer_eq_pathRecordFold {S : BlockSummaryFamily F2 labels} {h : labels.Valid}
    {P : PreprocessedPIRScheme n 2} (layout : DepirTwo.TabulatedSchemeLayout S h P)
    (b : Fin 2) (db : Bits n) (q : Bits (P.qlen b)) (c : TableCoordinate F2 (lagrangeAnswerDictionary j)) :
    P.answer b (P.prep b db) q (layout.answerCoord b c) =
      ∑ η : Fin labels.count, ∑ i : Fin n,
        let p := recordPair η (layout.record i)
        if tabulationCoordinate h p = c then
          db i * ∏ ν, (S p ν).evaluate ((S p ν).summarize (fun u => q (layout.queryCoord b u)))
            (layout.record i ∘ (labels.path η).terminalEmbedding ν)
        else 0 := by
  classical
  rw [composedAnswer_eq_recordFold, Finset.sum_filter, Fintype.sum_sigma]
  simp only [recordPair]
  apply Finset.sum_congr rfl
  intro η _
  let weight (γ : (labels.path η).sharedPositions → F2) (i : Fin n) : F2 :=
    db i * ∏ ν, (S ⟨η, γ⟩ ν).evaluate ((S ⟨η, γ⟩ ν).summarize (fun u => q (layout.queryCoord b u)))
      (layout.record i ∘ (labels.path η).terminalEmbedding ν)
  let selected (γ : (labels.path η).sharedPositions → F2) := tabulationCoordinate h ⟨η, γ⟩ = c
  let shared (i : Fin n) : (labels.path η).sharedPositions → F2 :=
    fun v => layout.record i v
  trans ∑ γ : (labels.path η).sharedPositions → F2, ∑ i : Fin n,
    if shared i = γ then (if selected γ then weight γ i else 0) else 0
  · apply Finset.sum_congr rfl
    intro γ _
    by_cases hc : selected γ
    · have hc' : tabulationCoordinate h ⟨η, γ⟩ = c := hc
      rw [ite_eq_left hc']
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : shared i = γ
      · rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left hc]
      · rw [ite_eq_right hi, ite_eq_right hi]
    · have hc' : tabulationCoordinate h ⟨η, γ⟩ ≠ c := hc
      rw [ite_eq_right hc']
      simp [hc]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single (shared i)]
    · rw [ite_eq_left rfl]
      rfl
    · intro γ _ hne
      rw [ite_eq_right (Ne.symm hne)]
    · intro hmiss
      exact (hmiss (Finset.mem_univ _)).elim

end DesignPIR.Lib.TwoServers
