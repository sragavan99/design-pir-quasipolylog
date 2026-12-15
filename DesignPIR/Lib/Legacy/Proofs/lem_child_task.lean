import DesignPIR.Statements.DepirTree
import DesignPIR.Lib.Legacy.Statements.DepirTree
import DesignPIR.Lib.TreeTasks.Child
import DesignPIR.Lib.Legacy.Proofs.lem_tabulated_answer

namespace DesignPIR.Legacy

open DesignPIR.Lib.TreeTasks

theorem lem_child_task : Legacy.Statements.lem_child_task := by
  classical
  intro DB Alphabet X I O _ _ _ _ _ _ hAlphabet e _ _ _ j jStar hStar hStages
    D hD diamond task _ Query Output U A d answer hAnswer labels data hData summaries hSummaries
    ChildAlphabet ChildComponent
  have hTab := Legacy.lem_tabulated_answer j jStar hStar hStages Alphabet hAlphabet
    labels data hData summaries hSummaries
  have hPair := (hTab 0).2.1
  refine ⟨?_, maskedChild task hD diamond hData.labels_valid summaries, ?_⟩
  · change Fintype.card (I × TabulationPair Alphabet labels) ≤
      Fintype.card I * tabulationPairBound j jStar (Fintype.card Alphabet)
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul_left _ hPair
  · refine ⟨maskedChild_hasSelectorDegree task hD diamond hData.labels_valid hSummaries,
      ⟨groupedArrays hD diamond, rfl, groupedArrays_apply hD diamond⟩,
      fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, ?_⟩
    intro db query
    funext a
    rcases a with ⟨o, s⟩
    rw [maskedChild_value_eq_sum_tabulated]
    exact (maskedAnswer_eq_sum_tabulated task hD diamond hData.labels_valid summaries
      answer hAnswer (fun ξ => (hTab ξ).1) db query o s).symm

end DesignPIR.Legacy
