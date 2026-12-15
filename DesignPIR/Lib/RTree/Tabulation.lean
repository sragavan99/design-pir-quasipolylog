import DesignPIR.Statements.BlockSummary
import DesignPIR.Lib.Block.Tabulation

/-! Regrouping the answer by shared words and counting the tabulation addresses. -/

namespace DesignPIR.Lib.RTree

open Finset

private theorem tabulationCoordinate_eq_restriction {j jStar : ℕ} {Alphabet : Type}
    {labels : TruncationLabels j jStar} (hv : labels.Valid)
    (η : Fin labels.count) (z : Fin (lagrangeWidth j) → Alphabet)
    (c : TableCoordinate Alphabet (lagrangeAnswerDictionary j)) :
    tabulationCoordinate hv ⟨η, fun r => z r⟩ = c ↔
      (labels.path η).answerSet = c.1.val ∧
      (fun r : (c.1 : Finset (Fin (lagrangeWidth j))) => z r) = c.2 := by
  rcases c with ⟨⟨b, hb⟩, γ⟩
  constructor
  · intro hc
    have he : (labels.path η).answerSet = b :=
      congrArg (fun c : TableCoordinate Alphabet (lagrangeAnswerDictionary j) => c.1.val) hc
    subst b
    exact ⟨rfl, eq_of_heq (Sigma.mk.inj hc).2⟩
  · rintro ⟨he, hz⟩
    change (labels.path η).answerSet = b at he
    subst b
    exact Sigma.ext rfl (heq_of_eq hz)

/-- Expand each answer with truncation and sum the resulting terms by their shared words. -/
theorem designAnswer_eq_sum_tabulated {j jStar : ℕ} {Alphabet : Type} [Fintype Alphabet]
    [DecidableEq Alphabet] {labels : TruncationLabels j jStar} {data : TruncationData labels}
    (choices : LagrangeFieldChoices) (h : data.ValidWith choices (choices.stageProjection j))
    (S : BlockSummaryFamily Alphabet labels) (hS : S.ValidWith choices data)
    (ξ : (Fin (lagrangeWidth j) → Alphabet) → F2)
    (Y : TableFamily Alphabet (lagrangeQueryDictionary j))
    (c : TableCoordinate Alphabet (lagrangeAnswerDictionary j)) :
    designAnswer (lagrangeTowerWith choices j) ξ Y c =
      ∑ p ∈ univ.filter (fun p => tabulationCoordinate h.labels_valid p = c),
        tabulatedDatabase S ξ (tabulationReadAddress S Y p) := by
  classical
  let matchAnswer (z : Fin (lagrangeWidth j) → Alphabet) : Prop :=
    (fun r : (c.1 : Finset (Fin (lagrangeWidth j))) => z r) = c.2
  let matchPath (η : Fin labels.count) : Prop := (labels.path η).answerSet = c.1.val
  let pair (z : Fin (lagrangeWidth j) → Alphabet) (η : Fin labels.count) : TabulationPair Alphabet labels :=
    ⟨η, fun r => z r⟩
  let factor (z : Fin (lagrangeWidth j) → Alphabet) (η : Fin labels.count) : F2 :=
    ξ z * ∏ ν, (S (pair z η) ν).evaluate ((S (pair z η) ν).summarize Y)
      (z ∘ (labels.path η).terminalEmbedding ν)
  calc
    _ = ∑ z ∈ univ.filter matchAnswer, ∑ η ∈ univ.filter matchPath, factor z η := by
      unfold designAnswer
      refine sum_congr rfl fun z _ => ?_
      rw [← h.projection_on_binary rfl, h.expansion, mul_sum]
      refine sum_congr rfl fun η _ => congrArg (ξ z * ·) ?_
      exact prod_congr rfl fun ν _ => (hS (pair z η) ν).1 Y z rfl
    _ = ∑ z, ∑ η, if tabulationCoordinate h.labels_valid (pair z η) = c then factor z η else 0 := by
      rw [sum_filter]
      refine sum_congr rfl fun z _ => ?_
      rw [sum_filter]
      simp only [pair, tabulationCoordinate_eq_restriction]
      by_cases hz : matchAnswer z <;> simp [matchAnswer, hz]
    _ = ∑ z, ∑ p ∈ univ.filter (fun p => tabulationCoordinate h.labels_valid p = c),
          if (fun r : (labels.path p.1).sharedPositions => z r) = p.2 then
            ξ z * ∏ ν, (S p ν).evaluate ((S p ν).summarize Y) (z ∘ (labels.path p.1).terminalEmbedding ν)
          else 0 := by
      refine sum_congr rfl fun z _ => ?_
      rw [sum_filter, Fintype.sum_sigma]
      refine sum_congr rfl fun η _ => ?_
      rw [sum_eq_single (fun r : (labels.path η).sharedPositions => z r)]
      · simp [pair, factor]
      · intro γ _ hγ
        by_cases hc : tabulationCoordinate h.labels_valid ⟨η, γ⟩ = c <;> simp [hc, Ne.symm hγ]
      · simp
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      simp only [tabulatedDatabase, tabulationReadAddress]
      exact (sum_filter _ _).symm


/-- The answer formula and the sizes of the tabulated address spaces. -/
theorem tabulated_answer : Statements.lem_tabulated_answer := by
  intro choices j jStar _ _ Alphabet _ _ hq labels data h S hS ξ
  refine ⟨fun Y c => designAnswer_eq_sum_tabulated choices h S hS ξ Y c,
    Block.card_tabulationPair_le h.labels_valid (by omega), ?_⟩
  simp [← pow_mul, Nat.mul_comm]

end DesignPIR.Lib.RTree
