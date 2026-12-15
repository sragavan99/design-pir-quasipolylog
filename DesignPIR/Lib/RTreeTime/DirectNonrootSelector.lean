import DesignPIR.Lib.RTreeTime.DirectNonrootProduct
import DesignPIR.Lib.RTreeTime.DirectWeightStage
import DesignPIR.Lib.TreeServers.RecursiveSelectorRows

/-! Use array-backed nonroot selection to provide exact direct decoding-weight rows. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM Finset RamKit SummariesAlt Tables TreeBuild TreeClient TreeServers

set_option autoImplicit false

/-- Prepare the native banks, select factors from the record array, and form their product. -/
def directNonrootSelectorStepCode {parent r : ℕ} (banks : RecursiveSelectorRowBanks parent r)
    (factor : Code Basis.standard banks.factor.size) : Code Basis.standard r :=
  .seq banks.prepare (nonrootArrayTableProductCode factor banks.call banks.factor.slots
    banks.selection banks.rows banks.product)

/-- The local array-backed selector supplies the exact coefficient row for a direct
weight query. The supplied factor code may call a different provider at the parent stage. -/
theorem direct_nonroot_selector_step_table_provider
    {DB Alphabet X I O : Type} [Fintype X] [DecidableEq X] [DecidableEq Alphabet]
    {D e j field m N parent r W L prepTime rowTime base span : ℕ}
    (task : PolynomialSelectorTask DB Alphabet X I O D) (hD : D ≤ lagrangeWidth j)
    (diamond : Alphabet) (κ : I) (position : X ≃ Fin N) (letter : Alphabet ≃ Fin (2 ^ m))
    (hDegree : task.hasSelectorDegree e) (regs : SelectorTableProviderRegs r)
    (banks : RecursiveSelectorRowBanks parent r) (factor : Code Basis.standard banks.factor.size)
    (regions : SelectedTableProductRegions) (ready : Data r → Prop)
    (input : Finset (Fin (lagrangeWidth j)) → (Fin (lagrangeWidth j) → Alphabet) → Data r → Prop)
    (factorReady : Data banks.factor.size → Prop)
    (hCallBank : banks.call.Injective) (hCallOutside : ∀ i, 12 ≤ (banks.call i).val)
    (hSelectionBank : banks.selection.Injective) (hRowBank : banks.rows.Injective)
    (hProductBank : banks.product.Injective)
    (hSelectionRow : ∀ i k, banks.selection i ≠ banks.rows k)
    (hSelectionProduct : ∀ i k, banks.selection i ≠ banks.product k)
    (hRowProduct : ∀ i k, banks.rows i ≠ banks.product k)
    (hRowReg : banks.product 34 = regs.row)
    (hW : stageFieldDegree field < W) :
    let limit := lagrangeQueryCap j
    let cap := e * limit
    SelectorTableProductWithin regions (lagrangeWidth j) N e cap limit base span →
    Fits W (base + span) → base + span ≤ L →
    (∀ (x : Data r) (u : Finset (Fin (lagrangeWidth j))) (_ : u ∈ lagrangeQueryDictionary j)
      (z : Fin (lagrangeWidth j) → Alphabet), ready x →
      input u z x →
      let pairs := selectorPairsOfRecord z u
      let coeff (p : Fin (lagrangeWidth j)) (a : Alphabet) :=
        (uniformPaddedSelectorFactor task hD diamond κ position 0 e field p a).coefficients
      ∃ y, ExecBounded W L banks.prepare x y prepTime ∧ FrameWords x y base span ∧
        NonrootArraySelection W L (recordCode letter z).val (x.regs regs.record) (recordPositionMask u)
          (lagrangeWidth j) m regions.factors.source (y.comap banks.selection) ∧
        SelectedFactorRowCall W L rowTime pairs.length regions.factors factor banks.factor.slots
          (fun a => (letter a).val) coeff factorReady ∧
        SelectedFactorRowsInput W L pairs.length (maskLength N e) e regions.factors
          (nonrootFactorCountInput (y.comap banks.rows) pairs.length) ∧
        PreparedSelectorProductInputs N regions.scratch regions.descriptors regions.factors.descriptors
          pairs.length regions.identity regions.rank cap field
          (nonrootProductCountInput (y.comap banks.product) pairs.length) ∧
        SelectedTableProductLayout regions N e cap pairs.length limit ∧
        factorReady ((y.comap banks.rows).comap banks.call)) →
    (∀ count ≤ limit, ∀ x y : Data banks.factor.size, factorReady x → y.regs = x.regs →
      FrameWords x y regions.factors.source (2 * count) → factorReady y) →
    (∀ count ≤ limit, ∀ x y : Data banks.factor.size, factorReady x → y.regs = x.regs →
      regions.ProductFrame N cap count limit x y → factorReady y) →
    DirectWeightStageProvider (W := W) (L := L) (base := base) (span := span)
      (cost := prepTime + nonrootTableProductTime (lagrangeWidth j) N cap limit rowTime (stageFieldDegree field))
      task hD diamond κ (selectorOrdinal position cap) regs.row
      (directNonrootSelectorStepCode banks factor) ready input := by
  intro limit cap hWithin hFit hBound hPrepare hPairReady hProductReady x u hu z hx hInput
  let a : TableCoordinate Alphabet (lagrangeQueryDictionary j) := ⟨⟨u, hu⟩, fun p => z p⟩
  let pairs := selectorPairsOfRecord z u
  have hPairs : pairs.length = u.card := selector_pairs_card letter z u
  have hCount : pairs.length ≤ limit := hPairs.trans_le (mem_filter.mp hu).2
  have hWidth : pairs.length ≤ lagrangeWidth j := hPairs.trans_le (by simpa using card_le_univ u)
  have hCap : pairs.length * e ≤ cap := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left e hCount
  have hRankFit := hFit.of_le hWithin.rank.2
  have hRankBound := hWithin.rank.2.trans hBound
  obtain ⟨v, hv, hvFrame, hvSelection, hvCall, hvRows, hvProduct, hvLayout, hvFactorReady⟩ :=
    hPrepare x u hu z hx hInput
  obtain ⟨y, hy, _, _, _, hyBase, hyEnd, hyLimit, hyRow, _, _, _, hyFrame⟩ :=
    nonroot_array_table_product_execBounded task hD diamond κ position a hDegree letter z (fun _ => rfl)
      hCallBank hCallOutside hSelectionBank hRowBank hProductBank hSelectionRow hSelectionProduct hRowProduct
      hW hvSelection hvCall hvRows hvProduct hvLayout hCount ((min_le_right ..).trans hCap) le_rfl hCap
      hRankFit hRankBound hvFactorReady (hPairReady _ hCount) (hProductReady _ hCount)
  have hFrame : FrameWords v y base span :=
    nonroot_table_product_frame_of_within hWithin hWidth hCount hyFrame
  have hyRowEnd : y.regs regs.row + maskLength N cap ≤ base + span := by
    rw [← hRowReg]
    exact hyEnd.le.trans (hyLimit.trans hWithin.rank.2)
  refine ⟨y, hv.seq hy,
    fun addr ha => (hFrame addr ha).trans (hvFrame addr ha), hFit.of_le hyRowEnd, hyRowEnd.trans hBound, ?_, ?_⟩
  · rw [← hRowReg]
    exact hyRow
  · rw [← hRowReg]
    exact hWithin.rank.1.trans hyBase

end DesignPIR.Lib.RTreeTime
