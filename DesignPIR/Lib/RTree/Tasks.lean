import DesignPIR.Statements.DepirTree
import DesignPIR.Statements.BlockSummary
import DesignPIR.Lib.TreeTasks.Child
import DesignPIR.Lib.TreeTasks.WeightedXor

/-! The child task and the tabulation circuit for a node with chosen fields. -/

namespace DesignPIR.Lib.RTree

open Finset TreeTasks

section

variable {DB Alphabet X I O : Type} [Fintype X] [DecidableEq X]
  [DecidableEq Alphabet] {D e : ℕ}

variable [Fintype Alphabet] [Fintype I] {j jStar : ℕ}
  {labels : TruncationLabels j jStar}

/-- The masked answer expands to one weighted tabulated bit per component and pair. -/
theorem maskedAnswer_eq_sum_tabulated
    (choices : LagrangeFieldChoices) (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (hLabels : labels.Valid)
    (S : BlockSummaryFamily Alphabet labels)
    (answer : DB → (MaskCoordinate X e (lagrangeQueryCap j) → F2) →
      (O × MaskCoordinate X e j → F2))
    (hAnswer : task.isMaskedAnswer (lagrangeTowerWith choices j) hD diamond
      (lagrangeQueryDictionary j) (lagrangeAnswerDictionary j) answer)
    (hTab : ∀ ξ (Y : TableFamily Alphabet (lagrangeQueryDictionary j))
        (c : TableCoordinate Alphabet (lagrangeAnswerDictionary j)),
      designAnswer (lagrangeTowerWith choices j) ξ Y c =
        ∑ p ∈ univ.filter (fun p => tabulationCoordinate hLabels p = c),
          tabulatedDatabase S ξ (tabulationReadAddress S Y p))
    (db : DB) (query : MaskCoordinate X e (lagrangeQueryCap j) → F2)
    (o : O) (s : MaskCoordinate X e j) :
    answer db query (o, s) = ∑ κ, ∑ p : TabulationPair Alphabet labels,
      task.decodingCoefficient hD diamond o κ (tabulationCoordinate hLabels p) s.val *
        tabulatedDatabase S (padArray hD diamond (task.arrays db κ))
          (tabulationReadAddress S
            (task.maskedTable hD diamond (lagrangeQueryDictionary j) κ query) p) := by
  classical
  rw [hAnswer db query o s]
  apply sum_congr rfl
  intro κ _
  let bit : TabulationPair Alphabet labels → F2 := fun p =>
    tabulatedDatabase S (padArray hD diamond (task.arrays db κ))
      (tabulationReadAddress S
        (task.maskedTable hD diamond (lagrangeQueryDictionary j) κ query) p)
  let weight : TableCoordinate Alphabet (lagrangeAnswerDictionary j) → F2 :=
    fun a => task.decodingCoefficient hD diamond o κ a s.val
  calc
    _ = ∑ a, ∑ p ∈ univ.filter (fun p => tabulationCoordinate hLabels p = a),
        weight a * bit p := by
      apply sum_congr rfl
      intro a _
      rw [hTab, mul_sum]
    _ = ∑ a, ∑ p ∈ univ.filter (fun p => tabulationCoordinate hLabels p = a),
        weight (tabulationCoordinate hLabels p) * bit p := by
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro p hp
      rw [(mem_filter.mp hp).2]
    _ = _ := sum_fiberwise_of_maps_to (g := tabulationCoordinate hLabels) (by simp) _

end

section

variable {DB Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
  {D e j jStar : ℕ} {labels : TruncationLabels j jStar}

open Classical in
private theorem maskedChild_hasSelectorDegree
    (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet)
    (hLabels : labels.Valid) {S : BlockSummaryFamily Alphabet labels}
    (hS : ∀ p ν σ, cubeDeg (fun Y => (S p ν).evaluate ((S p ν).summarize Y) σ) ≤
      ((2 ^ jStar : ℕ) : WithBot ℕ)) :
    (maskedChild (e := e) task hD diamond hLabels S).hasSelectorDegree (2 ^ jStar) := by
  rintro ⟨κ, p⟩ ν σ
  let L : (MaskCoordinate X e (lagrangeQueryCap j) → F2) →ₗ[F2]
      TableFamily Alphabet (lagrangeQueryDictionary j) :=
    maskedTableLinear task hD diamond (lagrangeQueryDictionary j) κ
  let g : TableFamily Alphabet (lagrangeQueryDictionary j) → F2 :=
    fun Y => (S p ν).evaluate ((S p ν).summarize Y) σ
  have hDegree : cubeDeg g ≤ ((2 ^ jStar : ℕ) : WithBot ℕ) := hS p ν σ
  change cubeDeg (fun query => g (L query)) ≤ ((2 ^ jStar : ℕ) : WithBot ℕ)
  exact (Lib.BooleanCube.cubeDeg_affine g L.toAffineMap).trans hDegree

end

theorem child_task (hTabulated : Statements.lem_tabulated_answer) :
    Statements.lem_child_task := by
  classical
  intro choices DB Alphabet X I O _ _ _ _ _ _ hAlphabet e _ _ _ j jStar hStar hStages
    D hD diamond task _ Query Output U A d answer hAnswer labels data hData summaries hSummaries
    ChildAlphabet ChildComponent
  have hTab := hTabulated choices j jStar hStar hStages Alphabet hAlphabet
    labels data hData summaries hSummaries
  have hPair := (hTab 0).2.1
  refine ⟨?_, maskedChild task hD diamond hData.labels_valid summaries, ?_⟩
  · change Fintype.card (I × TabulationPair Alphabet labels) ≤
      Fintype.card I * tabulationPairBound j jStar (Fintype.card Alphabet)
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul_left _ hPair
  · refine ⟨maskedChild_hasSelectorDegree task hD diamond hData.labels_valid
        (fun p ν => (hSummaries p ν).2.2),
      ⟨groupedArrays hD diamond, rfl, groupedArrays_apply hD diamond⟩,
      fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, ?_⟩
    intro db query
    funext a
    rcases a with ⟨o, s⟩
    rw [maskedChild_value_eq_sum_tabulated]
    exact (maskedAnswer_eq_sum_tabulated choices task hD diamond hData.labels_valid summaries
      answer hAnswer (fun ξ => (hTab ξ).1) db query o s).symm

theorem leaf_table (hTabulated : Statements.lem_tabulated_answer) :
    Statements.lem_leaf_table := by
  classical
  intro choices DB Alphabet X I O _ _ _ _ _ _ hAlphabet e _ _ _ j jStar hStar hStages
    D hD diamond task _ Query Output U A answer hAnswer labels data hData summaries hSummaries
  have hTab := hTabulated choices j jStar hStar hStages Alphabet hAlphabet
    labels data hData summaries hSummaries
  let Component := I × TabulationPair Alphabet labels
  let Storage := I × TabulationAddress Alphabet labels
  let components := Fintype.card Component
  let slots := Fintype.card Storage
  let inputs := Fintype.card Query
  let outputs := Fintype.card Output
  let storedCoord : Storage ≃ Fin slots := Fintype.equivFin Storage
  let inputCoord : Component ≃ Fin components := Fintype.equivFin Component
  let queryCoord : Query ≃ Fin inputs := Fintype.equivFin Query
  let answerCoord : Output ≃ Fin outputs := Fintype.equivFin Output
  let weight : Fin outputs → Fin components → F2 := fun o i =>
    let (o, s) := answerCoord.symm o
    let (κ, p) := inputCoord.symm i
    task.decodingCoefficient hD diamond o κ (tabulationCoordinate hData.labels_valid p) s.val
  let C := weightedSumCircuit weight
  let addr : Bits inputs → Fin components → Fin slots := fun query i =>
    let (κ, p) := inputCoord.symm i
    let Y := task.maskedTable hD diamond U κ (fun s => query (queryCoord s))
    storedCoord (κ, tabulationReadAddress summaries Y p)
  let prep : DB → Bits slots := fun db i =>
    let (κ, a) := storedCoord.symm i
    tabulatedDatabase summaries (padArray hD diamond (task.arrays db κ)) a
  let server : DepirStoredServer DB :=
    ⟨slots, inputs, outputs, prep, fun stored query => C.eval (fun i => stored (addr query i))⟩
  have hWeights (input : Bits components) (o : O) (s : MaskCoordinate X e j) :
      C.eval input (answerCoord (o, s)) =
        ∑ κ, ∑ p : TabulationPair Alphabet labels,
          task.decodingCoefficient hD diamond o κ (tabulationCoordinate hData.labels_valid p)
            s.val * input (inputCoord (κ, p)) := by
    rw [weightedSumCircuit_eval]
    calc
      _ = ∑ kp : Component,
          task.decodingCoefficient hD diamond o kp.1 (tabulationCoordinate hData.labels_valid kp.2)
            s.val * input (inputCoord kp) := by
        symm
        apply Fintype.sum_equiv inputCoord
        rintro ⟨κ, p⟩
        simp only [weight, Equiv.symm_apply_apply]
      _ = _ := Fintype.sum_prod_type _
  have hStorage : slots = components *
      2 ^ (truncationBlocks j jStar * summaryLength jStar (Fintype.card Alphabet)) := by
    simp only [slots, Storage, components, Component, TabulationAddress,
      Fintype.card_prod, (hTab 0).2.2, Nat.mul_assoc]
  refine ⟨server, outputs * components, queryCoord, answerCoord, hStorage.le, ?_,
    ⟨addr, C, fun _ _ => rfl⟩⟩
  refine ⟨le_rfl, storedCoord.toEmbedding, inputCoord, C, ?_, ?_, fun _ _ => rfl, hWeights, ?_⟩
  · intro db κ a
    simp only [server, prep, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
  · intro db i hi
    exact (hi ⟨storedCoord.symm i, storedCoord.apply_symm_apply i⟩).elim
  · rintro db query ⟨o, s⟩
    change C.eval (fun i => prep db (addr (fun q => query (queryCoord.symm q)) i))
      (answerCoord (o, s)) = _
    rw [hWeights, maskedAnswer_eq_sum_tabulated choices task hD diamond hData.labels_valid summaries
      answer hAnswer (fun ξ => (hTab ξ).1)]
    apply sum_congr rfl
    intro κ _
    apply sum_congr rfl
    intro p _
    simp only [addr, prep, Equiv.symm_apply_apply, U]

end DesignPIR.Lib.RTree
