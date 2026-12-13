import DesignPIR.Lib.TreeServers.AnswerLeaf
import DesignPIR.Lib.TreeServers.DirectOracle
import DesignPIR.Lib.TreeServers.OnlineProbe

/-! Identify the flattened machine fold with the exact leaf answers in both modes. -/

namespace DesignPIR.Lib.TreeServers

open TreeBuild TwoServers Cslib.WordRAM DesignPIR.WordRAM

variable {n J j jStar e D q a c : ℕ} {Alphabet X I O : Type} [Fintype Alphabet]
  [Fintype I] [Fintype X] [DecidableEq X]

/-- The stored probe of one real padded component. -/
noncomputable def onlineLeafProbe
    (task : PolynomialSelectorTask (Bits n) Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (stage : DepirStageData j jStar)
    (summaries : BlockSummaryFamily Alphabet stage.labels)
    (layout : LeafLayout Alphabet X I O e q a c stage)
    (stored : Bits (c * 2 ^ (truncationBlocks j jStar * summaryLength jStar (Fintype.card Alphabet))))
    (query : Bits q) (p : I × TabulationPair Alphabet stage.labels) : F2 :=
  stored (leafReadAddress task hD diamond stage summaries layout query p.1 p.2)

open Classical in
/-- The equivalent read-only checksum of the original database. -/
noncomputable def directLeafProbe
    (task : PolynomialSelectorTask (Bits n) Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) {diamond : Alphabet}
    (path : TreeArrayPath n J jStar j e task diamond) (stage : DepirStageData j jStar)
    (summaries : BlockSummaryFamily Alphabet stage.labels)
    (layout : LeafLayout Alphabet X I O e q a c stage)
    (db : Bits n) (query : Bits q) (p : I × TabulationPair Alphabet stage.labels) : F2 :=
  directProbe task path summaries db p.1
    (tabulationReadAddress summaries (task.maskedTable hD diamond (lagrangeQueryDictionary j) p.1
      (fun s => query (layout.queryCoord s))) p.2)

/-- The flattened online callback visits every answer coordinate in every padded
component region, adding its weighted stored probe when used. -/
theorem flattened_online_leaf_contributions
    (task : PolynomialSelectorTask (Bits n) Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (stage : DepirStageData j jStar)
    (summaries : BlockSummaryFamily Alphabet stage.labels)
    (layout : LeafLayout Alphabet X I O e q a c stage)
    (stored : Bits (c * 2 ^ (truncationBlocks j jStar * summaryLength jStar (Fintype.card Alphabet))))
    (query : Bits q) (ha : 0 < a) :
    contributionPrefix (flattenedLeafContribution ha (componentContribution task hD diamond stage layout
      (onlineLeafProbe task hD diamond stage summaries layout stored query))) (c * a) =
      leafAnswer task hD diamond stage summaries layout stored query := by
  rw [contributionPrefix_flattenedLeafContribution]
  funext i
  exact (leaf_answer_eq_sum_components task hD diamond stage summaries layout stored query i).symm

/-- A flattened direct callback installs exactly the same packed answer on every database
and query, by using the checksum in place of the stored probe. -/
theorem flattened_direct_leaf_contributions (harrays : Statements.lem_tree_arrays)
    (task : PolynomialSelectorTask (Bits n) Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) {diamond : Alphabet}
    (path : TreeArrayPath n J jStar j e task diamond) (stage : DepirStageData j jStar)
    (summaries : BlockSummaryFamily Alphabet stage.labels)
    (layout : LeafLayout Alphabet X I O e q a c stage)
    (db : Bits n) (query : Bits q) (ha : 0 < a) :
    contributionPrefix (flattenedLeafContribution ha (componentContribution task hD diamond stage layout
      (directLeafProbe task hD path stage summaries layout db query))) (c * a) =
      leafAnswer task hD diamond stage summaries layout (leafPrep task hD diamond stage summaries layout db)
        query := by
  rw [contributionPrefix_flattenedLeafContribution]
  funext i
  delta directLeafProbe
  simpa only using
    (leaf_answer_eq_sum_direct_probes harrays task hD path stage summaries layout db query i).symm

end DesignPIR.Lib.TreeServers
