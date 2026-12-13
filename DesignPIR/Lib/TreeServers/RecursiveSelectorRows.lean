import DesignPIR.Lib.TreeServers.RecursiveSelectorCode
import DesignPIR.Lib.TreeServers.RootSelectorProduct

/-! Turn the recursive table code into the exact-row callbacks consumed by the entry oracles. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM Finset RamKit SummariesAlt Tables TreeBuild TreeClient
set_option autoImplicit false

/-- The stage provider's public inputs and output pointer. The input record
supplies the letters at the selected positions of the table coordinate. -/
structure SelectorTableProviderRegs (r : ℕ) where
  mask : Fin r
  record : Fin r
  row : Fin r

/-- Exact rows and the frame required by a parent-unit or terminal-query read. -/
def ExactSelectorTableProvider {DB Alphabet X I O : Type} [Fintype X] [DecidableEq X]
    [DecidableEq Alphabet]
    {D e k j N m r W L cost base span : ℕ}
    (task : PolynomialSelectorTask DB Alphabet X I O D) (hD : D ≤ lagrangeWidth j)
    (diamond : Alphabet) (κ : I) (coord : MaskCoordinate X e k ≃ Fin N) (letter : Alphabet ≃ Fin (2 ^ m))
    (regs : SelectorTableProviderRegs r) (code : Code Basis.standard r) (ready : Data r → Prop) : Prop :=
  ∀ (x : Data r) (u : Finset (Fin (lagrangeWidth j))) (hu : u ∈ lagrangeQueryDictionary j)
    (z : Fin (lagrangeWidth j) → Alphabet), ready x →
    x.regs regs.mask = entryMask u → x.regs regs.record = (recordCode letter z).val →
    ∃ y, ExecBounded W L code x y cost ∧ ready y ∧ FrameWords x y base span ∧
      Fits W (y.regs regs.row + N) ∧ y.regs regs.row + N ≤ L ∧
      BitsAt (y.regs regs.row) y.mem
        (maskedTableCoefficientRow task hD diamond κ coord ⟨⟨u, hu⟩, fun p => z p⟩) ∧
      base ≤ y.regs regs.row

/-- Group all work intervals in a stage into one frame for recursive calls. -/
structure SelectorTableProductWithin (regions : SelectedTableProductRegions)
    (width N e cap limit base span : ℕ) : Prop where
  pairs : base ≤ regions.factors.source ∧ regions.factors.source + 2 * width ≤ base + span
  factors : base ≤ regions.factors.rows ∧ regions.factors.rows + limit * maskLength N e ≤ base + span
  metadata : base ≤ regions.factors.descriptors ∧ regions.factors.descriptors + 2 * (limit + 1) ≤ base + span
  factorScratch : base ≤ regions.factors.scratch ∧ regions.factors.scratch + regions.factors.scratchWords ≤ base + span
  identity : base ≤ regions.identity ∧ regions.identity + 1 ≤ base + span
  productScratch : base ≤ regions.scratch ∧ regions.scratch + regions.scratchWords ≤ base + span
  descriptors : base ≤ regions.descriptors ∧ regions.descriptors + 7 * (limit + 1) ≤ base + span
  rank : base ≤ regions.rank ∧ regions.rank + selectorProductRankBound N cap (limit + 1) ≤ base + span

private theorem provider_outside {base span inner len maxLen addr : ℕ}
    (h : base ≤ inner ∧ inner + maxLen ≤ base + span) (hlen : len ≤ maxLen)
    (ha : OutsideWords base span addr) : OutsideWords inner len addr :=
  ha.imp (fun x => x.trans_le h.1) (fun x => (Nat.add_le_add_left hlen inner).trans (h.2.trans x))

/-- Bind the frame of the native stage product by the allocation of the whole call. -/
theorem nonroot_table_product_frame_of_within {r width N e cap limit count base span : ℕ}
    {x y : Data r} {regions : SelectedTableProductRegions}
    (h : SelectorTableProductWithin regions width N e cap limit base span)
    (hWidth : count ≤ width) (hLimit : count ≤ limit)
    (frame : NonrootTableProductFrame regions N e cap count limit x y) :
    FrameWords x y base span := by
  intro addr ha
  exact frame addr (provider_outside h.pairs (Nat.mul_le_mul_left 2 hWidth) ha)
    (provider_outside h.factors (Nat.mul_le_mul_right _ hLimit) ha)
    (provider_outside h.metadata (Nat.mul_le_mul_left 2 (Nat.succ_le_succ hLimit)) ha)
    (provider_outside h.factorScratch le_rfl ha) (provider_outside h.identity le_rfl ha)
    (provider_outside h.productScratch le_rfl ha) (provider_outside h.descriptors le_rfl ha)
    (provider_outside h.rank le_rfl ha)

/-- Set up the native root bank, run the root product and return the exact
row through the common provider contract. -/
theorem root_selector_table_provider {n j r W L prepTime base span pairBase rowBase metaBase oneBase scratch
    cells desc rankBase : ℕ} (regs : SelectorTableProviderRegs r)
    (bank : Fin 67 → Fin r) (hBank : bank.Injective) (hRowReg : bank 34 = regs.row)
    (prepare : Code Basis.standard r) (ready : Data r → Prop)
    (hW : stageFieldDegree j < W)
    (hLayout : RootSelectorProductWorkspace (lagrangeWidth (firstTreeStage n)) (lagrangeQueryCap (firstTreeStage n))
      pairBase rowBase metaBase oneBase scratch cells desc rankBase)
    (hWithin : base ≤ pairBase ∧ rootSelectorProductEnd (lagrangeWidth (firstTreeStage n))
      (lagrangeQueryCap (firstTreeStage n)) rankBase ≤ base + span)
    (hFit : Fits W (base + span)) (hBound : base + span ≤ L)
    (hPrepare : ∀ (x : Data r) (u : Finset (Fin (lagrangeWidth (firstTreeStage n)))) (z : Fin (lagrangeWidth (firstTreeStage n)) → F2),
      ready x → x.regs regs.mask = entryMask u → x.regs regs.record = (recordCode rootLetterCoord z).val →
      ∃ y, ExecBounded W L prepare x y prepTime ∧ ready y ∧ y.mem = x.mem ∧
        Fits W (recordCode rootLetterCoord z).val ∧ Fits W (recordPositionMask u) ∧
        RootSelectorProductInputs (recordCode rootLetterCoord z).val (recordPositionMask u) (lagrangeWidth (firstTreeStage n))
          (lagrangeQueryCap (firstTreeStage n)) pairBase rowBase metaBase oneBase scratch desc rankBase j
          (y.comap bank))
    (hReady : ∀ x y, ready x → FrameWords x y base span →
      (∀ k, (∀ i, bank i ≠ k) → y.regs k = x.regs k) → ready y) :
    ExactSelectorTableProvider (W := W) (L := L)
      (cost := prepTime + rootSelectorProductTime (lagrangeWidth (firstTreeStage n)) (lagrangeQueryCap (firstTreeStage n))
        (stageFieldDegree j)) (base := base) (span := span)
      (rootTask n) le_rfl 0 () (selectorOrdinal (Equiv.refl _) (lagrangeQueryCap (firstTreeStage n)))
      rootLetterCoord regs (.seq prepare (rootSelectorProductCode.rename bank)) ready := by
  intro x u hu z hx hMask hRecord
  have hCard : u.card ≤ lagrangeQueryCap (firstTreeStage n) := (mem_filter.mp hu).2
  let a : TableCoordinate F2 (lagrangeQueryDictionary (firstTreeStage n)) :=
    ⟨⟨u, hu⟩, fun p => z p⟩
  obtain ⟨v, hv, hvReady, hvMem, hvRecord, hvMask, hvInput⟩ := hPrepare x u z hx hMask hRecord
  obtain ⟨y, hy, ⟨_, _, hyBase, hyEnd, hyLimit, hyRow, _, hyMem⟩, hyRegs⟩ :=
    TreeMain.execBounded_rename_post hBank
      (root_selector_product_execBounded (x := v.comap bank) z a (fun _ => rfl) hCard
        hW hvRecord hvMask hLayout (hFit.of_le hWithin.2) (hWithin.2.trans hBound) hvInput)
  have hyFrame : FrameWords v y base span := by
    intro addr ha
    exact hyMem addr (ha.imp (fun h => h.trans_le hWithin.1) (fun h => hWithin.2.trans h))
  have hyRowEnd : y.regs regs.row + maskLength (lagrangeWidth (firstTreeStage n)) (lagrangeQueryCap (firstTreeStage n)) ≤
      base + span := by
    rw [← hRowReg]
    exact hyEnd.le.trans (hyLimit.trans hWithin.2)
  refine ⟨y, hv.seq hy, hReady v y hvReady hyFrame hyRegs, ?_,
    hFit.of_le hyRowEnd, hyRowEnd.trans hBound, ?_, ?_⟩
  · intro addr ha
    exact (hyFrame addr ha).trans (congrFun hvMem addr)
  · rw [← hRowReg]
    exact hyRow
  · rw [← hRowReg]
    change rankBase ≤ y.regs (bank 34) at hyBase
    have hPairs := hLayout.pairs_end
    have hRows := hLayout.rows_end
    have hMeta := hLayout.metadata_end
    have hIdentity := hLayout.identity_end
    have hScratch := hLayout.scratch_end
    have hDesc := hLayout.descriptor_end
    omega

theorem selector_pairs_card {Alphabet : Type} {width m : ℕ}
    (letter : Alphabet ≃ Fin (2 ^ m)) (record : Fin width → Alphabet) (u : Finset (Fin width)) :
    (selectorPairsOfRecord record u).length = u.card := by
  have h := congrArg List.length (selector_pair_words_of_record letter record u)
  rw [selector_pair_words_length, selected_factor_words_length,
    shared_rank_eq_card u (record_position_mask_testBit u)] at h
  omega

/-- Correct local registers, selected factor callbacks, and workspace certify
one nonroot program in the common recursive provider contract. -/
theorem recursive_selector_step_table_provider
    {DB Alphabet X I O : Type} [Fintype X] [DecidableEq X] [DecidableEq Alphabet]
    {jStar D e j field m N parent r W L prepTime rowTime base span : ℕ}
    (task : PolynomialSelectorTask DB Alphabet X I O D) (hD : D ≤ lagrangeWidth j)
    (diamond : Alphabet) (κ : I) (position : X ≃ Fin N) (letter : Alphabet ≃ Fin (2 ^ m))
    (hDegree : task.hasSelectorDegree e) (regs : SelectorTableProviderRegs r)
    (banks : RecursiveSelectorRowBanks parent r) (provider : Code Basis.standard parent)
    (regions : SelectedTableProductRegions) (ready : Data r → Prop)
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
    let factor := selectedNonrootFactorCode banks.factor.slots banks.factor.arity banks.factor.len
      banks.factor.diamond banks.factor.padding (recursiveGenuineSelectorFactorCode jStar banks.factor provider)
    SelectorTableProductWithin regions (lagrangeWidth j) N e cap limit base span →
    Fits W (base + span) → base + span ≤ L →
    (∀ (x : Data r) (u : Finset (Fin (lagrangeWidth j))) (_ : u ∈ lagrangeQueryDictionary j)
      (z : Fin (lagrangeWidth j) → Alphabet), ready x →
      x.regs regs.mask = entryMask u → x.regs regs.record = (recordCode letter z).val →
      let pairs := selectorPairsOfRecord z u
      let coeff (p : Fin (lagrangeWidth j)) (a : Alphabet) :=
        (uniformPaddedSelectorFactor task hD diamond κ position 0 e field p a).coefficients
      ∃ y, ExecBounded W L banks.prepare x y prepTime ∧ ready y ∧ FrameWords x y base span ∧
        NonrootTableProductSelection W L (recordCode letter z).val (recordPositionMask u)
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
    (∀ x y, ready x → FrameWords x y base span →
      (∀ q, (∀ i, banks.selection i ≠ q) → (∀ i, banks.rows i ≠ q) → (∀ i, banks.product i ≠ q) →
        y.regs q = x.regs q) → ready y) →
    ExactSelectorTableProvider (W := W) (L := L) (base := base) (span := span)
      (cost := prepTime + nonrootTableProductTime (lagrangeWidth j) N cap limit rowTime (stageFieldDegree field))
      task hD diamond κ (selectorOrdinal position cap) letter regs
      (recursiveSelectorStepCode jStar banks provider) ready := by
  intro limit cap factor hWithin hFit hBound hPrepare hPairReady hProductReady hReady x u hu z hx hMask hRecord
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
  obtain ⟨v, hv, hvReady, hvFrame, hvSelection, hvCall, hvRows, hvProduct, hvLayout, hvFactorReady⟩ :=
    hPrepare x u hu z hx hMask hRecord
  obtain ⟨y, hy, _, _, _, hyBase, hyEnd, hyLimit, hyRow, _, _, hyRegs, hyFrame⟩ :=
    nonroot_table_product_execBounded task hD diamond κ position a hDegree letter z (fun _ => rfl)
      hCallBank hCallOutside hSelectionBank hRowBank hProductBank hSelectionRow hSelectionProduct hRowProduct
      hW hvSelection hvCall hvRows hvProduct hvLayout hCount ((min_le_right ..).trans hCap) le_rfl hCap
      hRankFit hRankBound hvFactorReady (hPairReady _ hCount) (hProductReady _ hCount)
  have hFrame : FrameWords v y base span :=
    nonroot_table_product_frame_of_within hWithin hWidth hCount hyFrame
  have hyRowEnd : y.regs regs.row + maskLength N cap ≤ base + span := by
    rw [← hRowReg]
    exact hyEnd.le.trans (hyLimit.trans hWithin.rank.2)
  refine ⟨y, hv.seq hy, hReady v y hvReady hFrame hyRegs,
    fun addr ha => (hFrame addr ha).trans (hvFrame addr ha), hFit.of_le hyRowEnd, hyRowEnd.trans hBound, ?_, ?_⟩
  · rw [← hRowReg]
    exact hyRow
  · rw [← hRowReg]
    exact hWithin.rank.1.trans hyBase

/-- Lift the same native parent program into the term's unit oracle. The only
preparation before it runs copies the record, runtime mask, and shared header. -/
theorem recursive_parent_unit_oracle_specBounded
    {DB Alphabet X I O : Type} [Fintype X] [DecidableEq X] [DecidableEq Alphabet]
    {D e j top m W L N cap parent parentCost prepTime oracleBase oracleWords stack stackWords : ℕ}
    (hStage : top = j) (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (κ : I)
    (coord : SelectorTarget X e j ≃ Fin N) (i : Fin N)
    (letter : Alphabet ≃ Fin (2 ^ m)) (z : Fin (lagrangeWidth j) → Alphabet)
    (banks : RecursiveSelectorOracleBanks parent) (parentRegs : SelectorTableProviderRegs parent)
    (provider : Code Basis.standard parent) (parentReady : Data parent → Prop)
    (ready : Data banks.size → Prop)
    (hProvider : ExactSelectorTableProvider (W := W) (L := L) (cost := parentCost)
      (base := oracleBase) (span := oracleWords) task hD diamond κ coord letter parentRegs provider parentReady)
    (hBank : banks.bank.Injective)
    (hRow : banks.bank parentRegs.row = banks.regs.row)
    (hGuardBank : banks.regs.guardBank.Injective) (hLookupBank : banks.regs.lookupBank.Injective)
    (hGuardMask : ∀ k, banks.regs.guardBank k ≠ banks.regs.slots.mask)
    (hOrdinal : banks.regs.Fixed banks.regs.ordinal) (hRecord : banks.regs.Fixed banks.regs.record)
    (hWidthReg : banks.regs.Fixed banks.width) (hCapReg : banks.regs.Fixed banks.cap)
    (hProviderOrdinal : (Code.seq banks.prepare (provider.rename banks.bank)).Preserves banks.regs.ordinal)
    (hProviderRecord : (Code.seq banks.prepare (provider.rename banks.bank)).Preserves banks.regs.record)
    (hWidth : lagrangeWidth j ≤ W)
    (hStageRegs : ∀ x, ready x → x.regs banks.width = lagrangeWidth j ∧ x.regs banks.cap = lagrangeQueryCap j)
    (hReadyScratch : ∀ x y : Data banks.size, ready x → y.mem = x.mem →
      (∀ k, banks.regs.Fixed k → y.regs k = x.regs k) → ready y)
    (hReadyStore : ∀ (x : Data banks.size) {p v : ℕ}, ready x → stack ≤ p → p < stack + stackWords →
      Fits W v → ready (x.write p v))
    (hPrepare : ∀ (x : Data banks.size) (u : Finset (Fin (lagrangeWidth j))), ready x →
      x.regs banks.regs.slots.mask = entryMask u → x.regs banks.regs.record = (recordCode letter z).val →
      ∃ y, ExecBounded W L banks.prepare x y prepTime ∧ ready y ∧ y.mem = x.mem ∧
        parentReady (y.comap banks.bank) ∧
        y.regs (banks.bank parentRegs.mask) = entryMask u ∧
        y.regs (banks.bank parentRegs.record) = (recordCode letter z).val)
    (hReadyParent : ∀ x y, ready x → FrameWords x y oracleBase oracleWords →
      (∀ k, (∀ i, banks.bank i ≠ k) → y.regs k = x.regs k) → ready y) :
    let Y := task.maskedTable hD diamond (lagrangeQueryDictionary j) κ (Pi.single (coord.symm i) 1)
    let values := cast (congrArg StageEntries hStage.symm) (EntryVector.ofBinary (tableRead Y z))
    EntryOracleSpecBounded W L cap (parentUnitOracleTime j (prepTime + parentCost))
      oracleBase oracleWords stack stackWords
      (parentUnitOracleRuntimeCode banks.regs banks.width banks.cap (.seq banks.prepare (provider.rename banks.bank)))
      banks.regs.slots values
      (fun x => x.regs banks.regs.ordinal = i.val ∧ x.regs banks.regs.record = (recordCode letter z).val ∧ ready x) := by
  apply parent_unit_oracle_runtime_specBounded banks.width banks.cap hWidthReg hCapReg
    (fun x hx => hStageRegs x hx.2.2)
  apply parent_unit_oracle_specBounded hStage task hD diamond κ coord i letter z banks.regs
    (.seq banks.prepare (provider.rename banks.bank)) ready hGuardBank hLookupBank hGuardMask
    hOrdinal hRecord hProviderOrdinal hProviderRecord hWidth hReadyScratch hReadyStore
  intro x u hu hx hMask hRecordValue
  obtain ⟨v, hv, hvReady, hvMem, hvParent, hvMask, hvRecord⟩ := hPrepare x u hx hMask hRecordValue
  obtain ⟨y, hy, ⟨_, hyFrame, hyFit, hyBound, hyAt, _⟩, hyRegs⟩ := TreeMain.execBounded_rename_post hBank
    (hProvider (v.comap banks.bank) u hu z hvParent hvMask hvRecord)
  have hyFrame' : FrameWords v y oracleBase oracleWords := hyFrame
  refine ⟨y, hv.seq hy, hReadyParent v y hvReady hyFrame' hyRegs,
    fun addr ha => (hyFrame' addr ha).trans (congrFun hvMem addr), ?_, ?_, ?_⟩
  · simpa only [Data.comap_regs, hRow] using hyFit
  · simpa only [Data.comap_regs, hRow] using hyBound
  · simpa only [Data.comap_regs, Data.comap_mem, hRow] using hyAt

end DesignPIR.Lib.TreeServers
