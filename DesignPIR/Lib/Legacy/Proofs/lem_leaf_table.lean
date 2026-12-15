import DesignPIR.Statements.DepirTree
import DesignPIR.Lib.Legacy.Statements.DepirTree
import DesignPIR.Lib.TreeTasks.MaskedAnswer
import DesignPIR.Lib.TreeTasks.WeightedXor
import DesignPIR.Lib.Legacy.Proofs.lem_tabulated_answer

namespace DesignPIR.Legacy

open Finset DesignPIR.Lib.TreeTasks

theorem lem_leaf_table : Legacy.Statements.lem_leaf_table := by
  classical
  intro DB Alphabet X I O _ _ _ _ _ _ hAlphabet e _ _ _ j jStar hStar hStages
    D hD diamond task _ Query Output U A answer hAnswer labels data hData summaries hSummaries
  have hTab := Legacy.lem_tabulated_answer j jStar hStar hStages Alphabet hAlphabet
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
    rw [hWeights, maskedAnswer_eq_sum_tabulated task hD diamond hData.labels_valid summaries
      answer hAnswer (fun ξ => (hTab ξ).1)]
    apply sum_congr rfl
    intro κ _
    apply sum_congr rfl
    intro p _
    simp only [addr, prep, Equiv.symm_apply_apply, U]

end DesignPIR.Legacy
