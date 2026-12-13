import DesignPIR.Lib.Summaries.SummarySlots
import DesignPIR.Lib.SummariesAlt.SelectorRowWriter
import DesignPIR.Lib.TreeServers.TerminalQuerySummaries

/-! Connect the final-stage coefficient rows to the frozen leaf read address. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM TreeBuild TreeClient Summaries SummariesAlt RamKit Finset
open Classical

section
variable {DB Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
    {D e j jStar N : ℕ} {labels : TruncationLabels j jStar}

/-- A column of terminal summary bits applies the frozen summary maps to one
column of the parent masked-table coefficient rows. -/
noncomputable def frozenTerminalQueryCoefficientRows
    (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (S : BlockSummaryFamily Alphabet labels)
    (κ : I) (p : TabulationPair Alphabet labels) (position : SelectorTarget X e j ≃ Fin N) :
    Fin (truncationBlocks j jStar) → Fin (summaryLength jStar (Fintype.card Alphabet)) → Bits N :=
  fun ν b t => (S p ν).summarize
    (fun c => maskedTableCoefficientRow task hD diamond κ position c t) b

/-- The coefficient column is the frozen summary evaluated at its unit target. -/
theorem frozen_terminal_query_coefficient_eq_unit
    (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (S : BlockSummaryFamily Alphabet labels)
    (κ : I) (p : TabulationPair Alphabet labels) (position : SelectorTarget X e j ≃ Fin N)
    (ν : Fin (truncationBlocks j jStar)) (b : Fin (summaryLength jStar (Fintype.card Alphabet)))
    (t : Fin N) :
    frozenTerminalQueryCoefficientRows task hD diamond S κ p position ν b t =
      (S p ν).summarize (task.maskedTable hD diamond (lagrangeQueryDictionary j) κ
        (Pi.single (position.symm t) 1)) b := by
  have hTable : task.maskedTable hD diamond (lagrangeQueryDictionary j) κ
        (Pi.single (position.symm t) 1) =
      fun c => maskedTableCoefficientRow task hD diamond κ position c t := by
    funext c
    exact maskedTable_unit_eq_coefficient task hD diamond κ position c t
  rw [hTable]
  rfl

/-- At an occupied summary slot, the unit-target field entry supplies the
corresponding basis coordinate of the coefficient row. -/
theorem frozen_terminal_query_coefficient_at_layout
    (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (S : BlockSummaryFamily Alphabet labels)
    (layout : BlockSummaryLayout Alphabet jStar) (κ : I) (p : TabulationPair Alphabet labels)
    (position : SelectorTarget X e j ≃ Fin N) (ν : Fin (truncationBlocks j jStar))
    (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar)) (i : Fin (stageFieldDegree jStar))
    (σ : Fin (lagrangeWidth jStar) → Alphabet) (hσ : (fun r : c.1.val => σ r) = c.2)
    (t : Fin N) :
    frozenTerminalQueryCoefficientRows task hD diamond S κ p position ν (layout (c, i)) t =
      (stageFieldBasis jStar).coord i
        (maskedSelectorEntryLinear task hD diamond S layout κ p ν σ c.1.val
          (Pi.single (position.symm t) 1)) := by
  rw [frozen_terminal_query_coefficient_eq_unit, maskedSelectorEntryLinear_apply,
    BlockSummaryLayout.entries, dite_eq_left c.1.property]
  have hc : (⟨c.1, fun r => σ r⟩ : TableCoordinate Alphabet (lagrangeQueryDictionary jStar)) = c := by
    rw [hσ]
  rw [hc, BlockSummaryLayout.read]
  change _ = ((stageFieldBasis jStar).equivFun ((stageFieldBasis jStar).equivFun.symm _)) i
  rw [LinearEquiv.apply_symm_apply]

omit [Fintype X] in
/-- Unused bits of the frozen layout have all-zero coefficient rows. -/
theorem frozen_terminal_query_coefficient_outside_layout
    (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (S : BlockSummaryFamily Alphabet labels)
    {data : TruncationData labels} {layout : BlockSummaryLayout Alphabet jStar}
    (hLayout : IsSummaryLayout data S layout)
    (κ : I) (p : TabulationPair Alphabet labels) (position : SelectorTarget X e j ≃ Fin N)
    (ν : Fin (truncationBlocks j jStar)) (b : Fin (summaryLength jStar (Fintype.card Alphabet)))
    (hb : b ∉ Set.range layout) :
    frozenTerminalQueryCoefficientRows task hD diamond S κ p position ν b = 0 := by
  funext t
  exact (hLayout p ν).2.2 _ b hb

/-- Dot products with the terminal coefficient rows give the exact summary tuple
in the frozen leaf read address. -/
theorem frozen_terminal_query_summary_eq
    (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (S : BlockSummaryFamily Alphabet labels)
    (κ : I) (p : TabulationPair Alphabet labels) (position : SelectorTarget X e j ≃ Fin N)
    (packed : Bits N) :
    terminalQuerySummary packed (frozenTerminalQueryCoefficientRows task hD diamond S κ p position) =
      (tabulationReadAddress S (task.maskedTable hD diamond (lagrangeQueryDictionary j) κ
        (fun s => packed (position s))) p).2 := by
  let column (t : Fin N) : TableFamily Alphabet (lagrangeQueryDictionary j) :=
    fun c => maskedTableCoefficientRow task hD diamond κ position c t
  have hTable : task.maskedTable hD diamond (lagrangeQueryDictionary j) κ
        (fun s => packed (position s)) = ∑ t, packed t • column t := by
    funext c
    rw [maskedTable_eq_coefficient_dot task hD diamond κ position c packed]
    simp [column, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  funext ν b
  change (∑ t, packed t * (S p ν).summarize (column t) b) =
    (S p ν).summarize (task.maskedTable hD diamond (lagrangeQueryDictionary j) κ
      (fun s => packed (position s))) b
  rw [hTable, map_sum]
  simp_rw [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

end

section
variable {DB Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
    {D e j jStar N a c W L tableBase queryBase summaryBase : ℕ} {x : Data 24}

/-- The bounded writer emits exactly the summary words used by the leaf address
with this layout's packed query coordinates. -/
theorem frozen_terminal_query_summaries_execBounded
    (task : PolynomialSelectorTask DB Alphabet X I O D) (hD : D ≤ lagrangeWidth j) (diamond : Alphabet)
    (stage : DepirStageData j jStar) (S : BlockSummaryFamily Alphabet stage.labels)
    (layout : LeafLayout Alphabet X I O e N a c stage) (κ : I)
    (p : TabulationPair Alphabet stage.labels) (packed : Bits N)
    (rowBase : Fin (truncationBlocks j jStar) → Fin (summaryLength jStar (Fintype.card Alphabet)) → ℕ) :
    let d := truncationBlocks j jStar
    let μ := summaryLength jStar (Fintype.card Alphabet)
    let coefficients := frozenTerminalQueryCoefficientRows task hD diamond S κ p layout.queryCoord
    let h := (tabulationReadAddress S (task.maskedTable hD diamond (lagrangeQueryDictionary j) κ
      (fun s => packed (layout.queryCoord s))) p).2
    0 < W → μ ≤ W →
    x.regs 0 = tableBase → x.regs 1 = queryBase → x.regs 2 = N →
    x.regs 3 = summaryBase → x.regs 4 = d → x.regs 5 = μ →
    Fits W (tableBase + d * μ) → tableBase + d * μ ≤ L →
    Fits W (queryBase + (pack W packed).length) → queryBase + (pack W packed).length ≤ L →
    Fits W (summaryBase + d) → summaryBase + d ≤ L →
    (∀ ν i, Fits W (rowBase ν i + N)) → (∀ ν i, rowBase ν i + N ≤ L) →
    (tableBase + d * μ ≤ summaryBase ∨ summaryBase + d ≤ tableBase) →
    (queryBase + (pack W packed).length ≤ summaryBase ∨ summaryBase + d ≤ queryBase) →
    (∀ ν i, rowBase ν i + N ≤ summaryBase ∨ summaryBase + d ≤ rowBase ν i) →
    (∀ (ν : Fin d) (i : Fin μ), x.mem (tableBase + ν.val * μ + i.val) = rowBase ν i) →
    Block.HoldsList queryBase (pack W packed) x.mem →
    (∀ ν i, BitsAt (rowBase ν i) x.mem (coefficients ν i)) →
      ∃ y, ExecBounded W L terminalQuerySummariesCode x y (terminalQuerySummariesCost N d μ) ∧
        (∀ ν : Fin d, y.mem (summaryBase + ν.val) = (leafSummaryCode (h ν)).val) ∧
        (∀ addr, addr < summaryBase ∨ summaryBase + d ≤ addr → y.mem addr = x.mem addr) ∧
        ∀ i : Fin 24, i.val < 6 → y.regs i = x.regs i := by
  dsimp only
  intro hW hWidth hx0 hx1 hx2 hx3 hx4 hx5 hTableFit hTableBound hQueryFit hQueryBound
    hOutputFit hOutputBound hRowFit hRowBound hTableSep hQuerySep hRowSep hTable hPacked hRow
  rw [← frozen_terminal_query_summary_eq task hD diamond S κ p layout.queryCoord packed]
  exact terminal_query_summaries_execBounded packed rowBase _ hW hWidth hx0 hx1 hx2 hx3 hx4 hx5
    hTableFit hTableBound hQueryFit hQueryBound hOutputFit hOutputBound hRowFit hRowBound
    hTableSep hQuerySep hRowSep hTable hPacked hRow

end

end DesignPIR.Lib.TreeServers
