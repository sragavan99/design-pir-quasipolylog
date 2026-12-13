import DesignPIR.Lib.TreeServers.FinalPackedEntryOracle
import DesignPIR.Lib.TreeServers.RecursiveSelectorRows
import DesignPIR.Lib.TreeServers.TerminalSummarySlot
import DesignPIR.Lib.TreeServers.TerminalSelectorInputs
import DesignPIR.Lib.TreeServers.TerminalCompletion
import DesignPIR.Lib.Summaries.SelectorUnitEntry
import DesignPIR.Lib.SummariesAlt.SummaryWords

/-! The final entry interpreter reads coefficient rows against the original packed query. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM Finset RamKit Summaries SummariesAlt Tables

set_option autoImplicit false

/-- The final field-entry call compiles the chosen path and looks up its entries
against the original query. -/
def finalTerminalFieldEntryCode {r : ℕ} (regs : FinalPackedEntryOracleRegs r)
    (provider : Code Basis.standard r) : Code Basis.standard (r + 82) :=
  selectorUnitEntryCode (finalPackedEntryOracleCode regs provider) regs.slots

/-- The selected record may be any completion of the shared and selected letters. -/
theorem final_terminal_summary_entry_of_completion
    {Alphabet : Type} [Fintype Alphabet] {j jStar : ℕ}
    {labels : TruncationLabels j jStar} (diamond : Alphabet)
    {construction : TruncationConstruction labels} {data : TruncationData labels}
    {ψ : StageField j →ₗ[F2] F2} (hc : construction.Valid) (hd : construction.MatchesData data ψ)
    {S : BlockSummaryFamily Alphabet labels} {layout : BlockSummaryLayout Alphabet jStar}
    (hs : IsSummaryLayout data S layout) (p : TabulationPair Alphabet labels)
    (ν : Fin (truncationBlocks j jStar)) (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar))
    (Y : TableFamily Alphabet (lagrangeQueryDictionary j)) (z : Fin (lagrangeWidth j) → Alphabet)
    (hshared : (fun a : (labels.path p.1).sharedPositions => z a) = p.2)
    (hactive : (fun a : c.1.val => z ((labels.path p.1).terminalEmbedding ν a)) = c.2) :
    summaryEntry diamond data p ν c Y =
      (pathEntryPlan construction p.1 ν c.1).eval
        (cast (congrArg StageEntries construction.stage_eq.symm) (EntryVector.ofBinary (tableRead Y z))) := by
  rw [eval_pathEntryPlan hc hd]
  apply (stageFieldBasis jStar).equivFun.injective
  funext b
  change (stageFieldBasis jStar).coord b (summaryEntry diamond data p ν c Y) =
    (stageFieldBasis jStar).coord b (data.entryMap p.1 ν (EntryVector.ofBinary (tableRead Y z)) c.1)
  rw [← summary_summarize_slot diamond hs]
  exact (hs p ν).1 c b Y z hshared hactive

open Classical in
/-- The entry generator and the packed-query oracle compute the exact frozen
field coordinate, preserving the generator inputs and fitted stack words. -/
theorem final_terminal_field_entry_execBounded
    {DB Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X] [DecidableEq Alphabet]
    {D e j jStar r W L m N providerCost oracleBase oracleWords stack stackWords queryBase : ℕ}
    {labels : TruncationLabels j jStar}
    (task : PolynomialSelectorTask DB Alphabet X I O D) (hD : D ≤ lagrangeWidth j)
    (diamond : Alphabet) (κ : I) (coord : SelectorTarget X e j ≃ Fin N)
    (packed : Bits N) (letter : Alphabet ≃ Fin (2 ^ m))
    (p : TabulationPair Alphabet labels) (ν : Fin (truncationBlocks j jStar))
    (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar)) (z : Fin (lagrangeWidth j) → Alphabet)
    (hshared : (fun a : (labels.path p.1).sharedPositions => z a) = p.2)
    (hactive : (fun a : c.1.val => z ((labels.path p.1).terminalEmbedding ν a)) = c.2)
    {construction : TruncationConstruction labels} {data : TruncationData labels}
    {ψ : StageField j →ₗ[F2] F2} (hc : construction.Valid) (hd : construction.MatchesData data ψ)
    {S : BlockSummaryFamily Alphabet labels} {layout : BlockSummaryLayout Alphabet jStar}
    (hs : IsSummaryLayout data S layout)
    (regs : FinalPackedEntryOracleRegs r) (provider : Code Basis.standard r) (ready : Data r → Prop)
    (hGuardBank : regs.guardBank.Injective) (hLookupBank : regs.lookupBank.Injective)
    (hGuardMask : ∀ k, regs.guardBank k ≠ regs.slots.mask)
    (hWidthReg : regs.Fixed regs.width) (hCapReg : regs.Fixed regs.cap) (hRecordReg : regs.Fixed regs.record)
    (hLookupQuery : ∀ k, regs.lookupBank k ≠ regs.query)
    (hLookupLength : ∀ k, regs.lookupBank k ≠ regs.length)
    (hProviderRecord : provider.Preserves regs.record)
    (hProvider : ExactSelectorTableProvider (W := W) (L := L) (cost := providerCost)
      (base := oracleBase) (span := oracleWords) task hD diamond κ coord letter
      ⟨regs.slots.mask, regs.record, regs.row⟩ provider ready)
    (hQueryFit : Fits W (queryBase + (pack W packed).length))
    (hQueryBound : queryBase + (pack W packed).length ≤ L)
    (hStageRegs : ∀ x : Data r, ready x →
      x.regs regs.width = lagrangeWidth j ∧ x.regs regs.cap = lagrangeQueryCap j)
    (hQuery : ∀ x : Data r, ready x →
      x.regs regs.query = queryBase ∧ x.regs regs.length = N ∧
        Block.HoldsList queryBase (pack W packed) x.mem)
    (hReadyScratch : ∀ x y : Data r, ready x → y.mem = x.mem →
      (∀ k, regs.Fixed k → y.regs k = x.regs k) → ready y)
    (hReadyStore : ∀ (x : Data r) {p v : ℕ}, ready x → stack ≤ p → p < stack + stackWords →
      Fits W v → ready (x.write p v))
    {ws : SelectorUnitEntryWorkspace} {x : Data (r + 82)} {tree modBase : ℕ}
    (hWs : ws = SelectorUnitEntryWorkspace.forPath j jStar ws.descriptors ws.frames ws.stream ws.streamWords)
    (hb : x.regs (selectorUnitGeneratorBank r EntryGeneratorRegs.bottom) = jStar)
    (ht : x.regs (selectorUnitGeneratorBank r EntryGeneratorRegs.top) = jStar + (j - jStar))
    (ho : x.regs (selectorUnitGeneratorBank r EntryGeneratorRegs.ordinal) = ν.val)
    (hm : x.regs (selectorUnitMask r) = entryMask c.1.val)
    (hTree : x.regs (selectorUnitGeneratorBank r EntryGeneratorRegs.treeBase) = tree)
    (hMod : x.regs (selectorUnitGeneratorBank r EntryGeneratorRegs.modulusBase) = modBase)
    (hLevel : x.regs (selectorUnitGeneratorBank r EntryGeneratorRegs.levelBase) = ws.descriptors)
    (hFrame : x.regs (selectorUnitGeneratorBank r EntryGeneratorRegs.frameBase) = ws.frames)
    (hStream : x.regs (selectorUnitGeneratorBank r EntryGeneratorRegs.streamBase) = ws.stream)
    (hStack : x.regs (selectorUnitInterpreterBank r EntryRegs.stackBase) = stack)
    (hnum : EntryLevelsFit W (jStar + (j - jStar)))
    (hWidth : lagrangeWidth (jStar + (j - jStar)) < W)
    (hpath : Block.HoldsList tree (decodedPathOfTrace (j - jStar) (construction.label p.1).val).workspaceWords x.mem)
    (hmod : EntryModuliAt modBase (jStar + (j - jStar)) x.mem)
    (hvalues : ∀ v ∈ (decodedPathOfTrace (j - jStar) (construction.label p.1).val).workspaceWords, Fits W v)
    (htf : Fits W (tree + nodeWorkspaceWords jStar (j - jStar)))
    (hmf : Fits W (modBase + jStar + (j - jStar)))
    (hdf : Fits W (ws.descriptors + ws.descriptorWords)) (hff : Fits W (ws.frames + ws.frameWords))
    (hsf : Fits W (ws.stream + ws.streamWords))
    (hsepT : DisjointWords ws.descriptors ws.descriptorWords tree (nodeWorkspaceWords jStar (j - jStar)))
    (hsepM : DisjointWords ws.descriptors ws.descriptorWords modBase (jStar + (j - jStar) + 1))
    (hsepDF : DisjointWords ws.descriptors ws.descriptorWords ws.frames ws.frameWords)
    (hsepDS : DisjointWords ws.descriptors ws.descriptorWords ws.stream ws.streamWords)
    (hsepFS : DisjointWords ws.frames ws.frameWords ws.stream ws.streamWords)
    (hTreeBound : tree + nodeWorkspaceWords jStar (j - jStar) ≤ L)
    (hModBound : modBase + jStar + (j - jStar) + 1 ≤ L)
    (hDescBound : ws.descriptors + ws.descriptorWords ≤ L)
    (hFrameBound : ws.frames + ws.frameWords ≤ L) (hStreamBound : ws.stream + ws.streamWords ≤ L)
    (hjStar : 1 ≤ jStar) (hDegree : stageFieldDegree (jStar + (j - jStar)) < W)
    (hsize : 2 * ((j - jStar) + loweringCount jStar (j - jStar)) + 1 ≤ stackWords)
    (hStackFit : Fits W (stack + stackWords)) (hStackBound : stack + stackWords ≤ L)
    (hsep : DisjointWords oracleBase oracleWords stack stackWords)
    (hMemFit : ∀ k < stackWords, Fits W (x.mem (stack + k)))
    (hSepDesc : DisjointWords ws.descriptors ws.descriptorWords stack stackWords)
    (hSepFrames : DisjointWords ws.frames ws.frameWords stack stackWords)
    (hSepStream : DisjointWords ws.stream ws.streamWords stack stackWords)
    (hSpace : 8 * (entryStream (pathEntryPlan construction p.1 ν c.1.val) 0).length ≤ ws.streamWords)
    (hSepOracle : DisjointWords oracleBase oracleWords ws.stream ws.streamWords)
    (hRecord : x.regs (selectorUnitOracleBank r regs.record) = (recordCode letter z).val)
    (hReady : ready (x.comap (selectorUnitOracleBank r)))
    (hReadyGen : ∀ a b : Data r, ready a → b.regs = a.regs →
      SelectorUnitEntryGenFrame ws a b → ready b) :
    let Y := task.maskedTable hD diamond (lagrangeQueryDictionary j) κ (fun s => packed (coord s))
    ∃ y, ExecBounded W L (finalTerminalFieldEntryCode regs provider) x y
        (entryGeneratorCost jStar (j - jStar) +
          summaryUnitPathTime j jStar (finalPackedEntryOracleTime j N providerCost) + 1) ∧
      y.regs (selectorUnitInterpreterBank r EntryRegs.result) = stageWord jStar (summaryEntry diamond data p ν c Y) ∧
      ready (y.comap (selectorUnitOracleBank r)) ∧
      (∀ k : Fin 50, k.val < 9 → y.regs (selectorUnitGeneratorBank r k) =
        x.regs (selectorUnitGeneratorBank r k)) ∧
      y.regs (selectorUnitInterpreterBank r EntryRegs.stackBase) = stack ∧
      (∀ k < stackWords, Fits W (y.mem (stack + k))) ∧
      (∀ a, OutsideWords ws.descriptors ws.descriptorWords a →
        OutsideWords ws.frames ws.frameWords a → OutsideWords ws.stream ws.streamWords a →
        OutsideWords stack stackWords a → OutsideWords oracleBase oracleWords a → y.mem a = x.mem a) := by
  dsimp only
  have hw := hWidth
  rw [construction.stage_eq] at hw
  have hOracle := final_packed_entry_oracle_specBounded (cap := 2 * (jStar + (j - jStar)) ^ 2)
    (stack := stack) (stackWords := stackWords)
    (oracleBase := oracleBase) (oracleWords := oracleWords) construction.stage_eq task hD diamond κ
    coord packed letter z regs provider ready hGuardBank hLookupBank hGuardMask hWidthReg hCapReg
    hRecordReg hLookupQuery hLookupLength hProviderRecord hw.le hQueryFit hQueryBound hStageRegs
    hQuery hReadyScratch hReadyStore (fun a u hu ha hMask hWord => by
      obtain ⟨b, hb, hbr, hbf, hbFit, hbBound, hBits⟩ := hProvider a u hu z ha hMask hWord
      exact ⟨b, hb, hbr, hbf, hbFit, hbBound, hBits.1⟩)
  have hDescWords : ws.descriptorWords = 6 * entryLevelCount jStar (j - jStar) :=
    congrArg SelectorUnitEntryWorkspace.descriptorWords hWs
  have hFrameWords : ws.frameWords = 6 * (entryLevelCount jStar (j - jStar) + 1) :=
    congrArg SelectorUnitEntryWorkspace.frameWords hWs
  have hGen := selectorUnitEntryGenerated_of_exec (x := x.comap (selectorUnitGeneratorBank r))
    hsf hStreamBound hSpace (by
    simpa only [SelectorUnitEntryGenFrame, hDescWords, hFrameWords] using
    (entry_generator_code_execBounded (x.comap (selectorUnitGeneratorBank r)) construction hc p.1 ν c.1.val
      hb ht ho hm hTree hMod hLevel hFrame hStream hnum hWidth hpath hmod hvalues htf hmf
      (hDescWords ▸ hdf) (hFrameWords ▸ hff) hsf (hDescWords ▸ hsepT) (hDescWords ▸ hsepM)
      (hDescWords ▸ hFrameWords ▸ hsepDF) (hDescWords ▸ hsepDS) (hFrameWords ▸ hsepFS)
      hTreeBound hModBound (hDescWords ▸ hDescBound) (hFrameWords ▸ hFrameBound) hStreamBound hSpace))
  have hOracleStream : DisjointWords oracleBase oracleWords ws.stream
      (8 * (entryStream (pathEntryPlan construction p.1 ν c.1.val) 0).length) :=
    hSepOracle.imp id (fun h => (Nat.add_le_add_left hSpace _).trans h)
  have hCard : c.1.val.card ≤ lagrangeQueryCap jStar := (Finset.mem_filter.mp c.1.property).2
  obtain ⟨y, hy, hyValue, hyInv, hyInputs, hyStack, hyFits, hyMem⟩ :=
    selector_unit_entry_execBounded construction p.1 ν c.1.val hGen hStream hStack hjStar hCard
      hOracle hDegree hsize hStackFit hStackBound hsep hMemFit hSepDesc hSepFrames hSepStream hSpace
      hOracleStream ⟨hRecord, hReady⟩ (fun a b ha hab hMem =>
        ⟨(congrFun hab regs.record).trans ha.1, hReadyGen a b ha.2 hab hMem⟩)
  rw [final_terminal_summary_entry_of_completion diamond hc hd hs p ν c _ z hshared hactive]
  exact ⟨y, hy, hyValue, hyInv.2, hyInputs, hyStack, hyFits, hyMem⟩


/-- Keep a projected shared letter only at terminal positions unused by the coordinate. -/
noncomputable def finalTerminalInactiveMask {w : ℕ} (m : ℕ) (u : Finset (Fin w)) : ℕ :=
  (recordCode (Equiv.refl (Fin (2 ^ m))) (fun i =>
    if i ∈ u then 0 else ⟨2 ^ m - 1, by have := Nat.two_pow_pos m; omega⟩)).val

private theorem record_digit_merge {a b mask m i : ℕ} :
    recordDigit (a ||| (b &&& mask)) m i =
      recordDigit a m i ||| (recordDigit b m i &&& recordDigit mask m i) := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [recordDigit, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight]
  cases (2 ^ m - 1).testBit k <;> simp

/-- The merged word has the selected letters and fills the other positions with
the projected shared completion. -/
theorem final_terminal_inactive_patch {Alphabet : Type} [Fintype Alphabet] {jStar m : ℕ}
    (letter : Alphabet ≃ Fin (2 ^ m))
    (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar))
    (projected : Fin (lagrangeWidth jStar) → Alphabet) :
    let hCard : Fintype.card Alphabet = 2 ^ m := (Fintype.card_congr letter).trans (Fintype.card_fin _)
    let σ := fun i => if hi : i ∈ c.1.val then c.2 ⟨i, hi⟩ else projected i
    terminalSummaryDenseLetters (letter.trans (finCongr hCard.symm)) c |||
        ((recordCode letter projected).val &&& finalTerminalInactiveMask m c.1.val) =
      (recordCode letter σ).val := by
  dsimp only
  let σ := fun i => if hi : i ∈ c.1.val then c.2 ⟨i, hi⟩ else projected i
  let dense := fun i => if hi : i ∈ c.1.val then c.2 ⟨i, hi⟩ else letter.symm ⟨0, Nat.two_pow_pos _⟩
  let packed := (recordCode letter dense).val |||
    ((recordCode letter projected).val &&& finalTerminalInactiveMask m c.1.val)
  rw [terminal_summary_dense_letters_eq_record_code letter c]
  change packed = (recordCode letter σ).val
  have hPacked : packed < 2 ^ (m * lagrangeWidth jStar) :=
    Nat.or_lt_two_pow (recordCode letter dense).isLt
      (lt_of_le_of_lt Nat.and_le_left (recordCode letter projected).isLt)
  let merged := (recordCode (w := lagrangeWidth jStar) letter).symm ⟨packed, hPacked⟩
  have hMerge : (recordCode letter merged).val = packed :=
    congrArg Fin.val ((recordCode (w := lagrangeWidth jStar) letter).apply_symm_apply _)
  suffices merged = σ by simp only [← hMerge, this]
  funext i
  apply letter.injective
  apply Fin.ext
  rw [← record_digit_code letter merged i, hMerge]
  change recordDigit ((recordCode letter dense).val |||
    ((recordCode letter projected).val &&& finalTerminalInactiveMask m c.1.val)) m i.val = _
  rw [record_digit_merge, record_digit_code, record_digit_code, finalTerminalInactiveMask, record_digit_code]
  by_cases hi : i ∈ c.1.val
  · simp [dense, σ, hi]
  · have hKeep : (letter (projected i)).val &&& (2 ^ m - 1) = (letter (projected i)).val := by
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (letter (projected i)).isLt]
    simp [dense, σ, hi, hKeep]

/-- Once inactive letters come from a shared-compatible record, the full terminal
consistency check tests precisely the selected coordinate's consistency. -/
theorem final_terminal_inactive_patch_consistent
    {Alphabet : Type} {j jStar : ℕ} {labels : TruncationLabels j jStar}
    (p : TabulationPair Alphabet labels) (ν : Fin (truncationBlocks j jStar))
    (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar))
    (shared : Fin (lagrangeWidth j) → Alphabet)
    (hShared : (fun i : (labels.path p.1).sharedPositions => shared i) = p.2) :
    let φ := (labels.path p.1).terminalEmbedding ν
    let σ : Fin (lagrangeWidth jStar) → Alphabet :=
      fun i => if hi : i ∈ c.1.val then c.2 ⟨i, hi⟩ else shared (φ i)
    wordConsistent φ p.2 σ ↔
      wordConsistent ((Function.Embedding.subtype fun i => i ∈ c.1.val).trans φ) p.2 c.2 := by
  dsimp only
  constructor
  · intro h i hi
    change c.2 i = p.2 ⟨(labels.path p.1).terminalEmbedding ν i.val, hi⟩
    have hAt := h i.val hi
    dsimp only at hAt
    rw [dite_eq_left i.property] at hAt
    exact hAt
  · intro h i hi
    dsimp only
    by_cases hu : i ∈ c.1.val
    · rw [dite_eq_left hu]
      exact h ⟨i, hu⟩ hi
    · rw [dite_eq_right hu]
      exact congrFun hShared ⟨(labels.path p.1).terminalEmbedding ν i, hi⟩



private noncomputable def finalTerminalInactiveAt (jStar m ordinal : ℕ) : ℕ :=
  let numeric := finCongr (Fintype.card_fin (2 ^ m)).symm
  match terminalSummarySlot jStar numeric ordinal with
  | none => 0
  | some (c, _) => finalTerminalInactiveMask m c.1.val

/-- Decode one field coordinate in the frozen table order. Register 7 supplies
the coordinate index. Registers 3, 6, and 8 return the subset mask, the selected
letters in their original positions, and the inactive-digit mask. -/
noncomputable def finalTerminalSummarySlotCode (jStar m depth : ℕ) : Code Basis.standard 9 :=
  .seq (.op (.const 0 (stageFieldDegree jStar))) <|
  .seq (.op (.bin .mul 0 0 7)) <|
  .seq ((canonicalTerminalSummarySlotCode jStar m depth).rename (Fin.castAdd 2))
    (fixedLookupCode 0 1 8 (finalTerminalInactiveAt jStar m) depth)

/-- The selected subset and both packed words agree with the typed coordinate. -/
theorem final_terminal_summary_slot_execBounded
    {Alphabet : Type} [Fintype Alphabet] {jStar m W L depth : ℕ}
    (letter : Alphabet ≃ Fin (2 ^ m)) (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar))
    {x : Data 9}
    (hDegree : Fits W (stageFieldDegree jStar)) (hDepth : Fits W (2 ^ depth))
    (hWidth : lagrangeWidth jStar ≤ W) (hLetters : m * lagrangeWidth jStar ≤ W) :
    let hCard : Fintype.card Alphabet = 2 ^ m := (Fintype.card_congr letter).trans (Fintype.card_fin _)
    let typed := letter.trans (finCongr hCard.symm)
    let i := (TwoBuild.tableCoord (lagrangeQueryDictionary jStar) typed c).val
    x.regs 7 = i → stageFieldDegree jStar * i < 2 ^ depth →
    ∃ y, ExecBounded W L (finalTerminalSummarySlotCode jStar m depth) x y (18 * depth + 8) ∧
      y.regs 3 = entryMask c.1.val ∧
      y.regs 6 = terminalSummaryDenseLetters typed c ∧
      y.regs 8 = finalTerminalInactiveMask m c.1.val ∧ y.mem = x.mem := by
  dsimp only
  intro hInput hRange
  let hCard : Fintype.card Alphabet = 2 ^ m := (Fintype.card_congr letter).trans (Fintype.card_fin _)
  let typed := letter.trans (finCongr hCard.symm)
  let numeric := finCongr (Fintype.card_fin (2 ^ m)).symm
  let hPos : 1 ≤ Fintype.card Alphabet := hCard.symm ▸ Nat.one_le_two_pow
  let b : Fin (stageFieldDegree jStar) := ⟨0, by simp [stageFieldDegree]⟩
  let ordinal := TwoBuild.summaryLayout jStar typed hPos (c, b)
  let cc : TableCoordinate (Fin (2 ^ m)) (lagrangeQueryDictionary jStar) :=
    ⟨c.1, fun p => letter (c.2 p)⟩
  let key : Fin (summaryLength jStar (Fintype.card (Fin (2 ^ m)))) :=
    ⟨ordinal.val, by rw [Fintype.card_fin, ← hCard]; exact ordinal.isLt⟩
  have hKey := TwoBuild.summaryLayout_val jStar typed hPos c b
  have hKeyVal : key.val = stageFieldDegree jStar *
      (TwoBuild.tableCoord (lagrangeQueryDictionary jStar) typed c).val := by
    simpa only [key, ordinal, b, Nat.zero_add] using hKey
  have hSlot : terminalSummarySlot jStar numeric key.val = some (cc, b) :=
    terminal_summary_slot_numeric_at_layout letter c b
  have hWords : terminalSummarySlotWords jStar numeric key.val =
      ⟨1, recordPositionMask c.1.val, (TwoBuild.wordCode numeric cc.1.val cc.2).val,
        b.val, terminalSummaryDenseLetters typed c⟩ := by
    unfold terminalSummarySlotWords
    rw [hSlot]
    simp [terminalSummaryDenseLetters, cc, numeric, typed, hCard]
  have hMask : recordPositionMask c.1.val = entryMask c.1.val := by
    rw [entry_mask_eq_finset_position_mask, TreeMain.finset_position_mask_eq_record_position_mask]
  have hMaskFit : Fits W (terminalSummarySlotWords jStar numeric key.val).mask := by
    rw [hWords]
    change Fits W (recordPositionMask c.1.val)
    rw [hMask]
    rw [entry_mask_eq_finset_position_mask]
    exact (finsetPositionMask_fits c.1.val).trans_le (Nat.pow_le_pow_right two_pos hWidth)
  have hCompactFit : Fits W (terminalSummarySlotWords jStar numeric key.val).letters := by
    rw [hWords]
    have hc : c.1.val.card ≤ lagrangeWidth jStar := by
      simpa only [Fintype.card_fin] using c.1.val.card_le_univ
    have hi := (TwoBuild.wordCode numeric cc.1.val cc.2).isLt
    have hi' : (TwoBuild.wordCode numeric cc.1.val cc.2).val < 2 ^ (m * c.1.val.card) :=
      hi.trans_le (by rw [Fintype.card_fin, pow_mul])
    exact hi'.trans_le (Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left m hc).trans hLetters))
  have hFieldFit : Fits W (terminalSummarySlotWords jStar numeric key.val).fieldBit := by
    rw [hWords]
    exact fits_zero W
  have hDenseFit : Fits W (terminalSummarySlotWords jStar numeric key.val).denseLetters := by
    rw [hWords]
    change Fits W (terminalSummaryDenseLetters typed c)
    rw [terminal_summary_dense_letters_eq_record_code letter c]
    exact (recordCode _ _).isLt.trans_le (Nat.pow_le_pow_right two_pos hLetters)
  have hInactive : finalTerminalInactiveAt jStar m key.val = finalTerminalInactiveMask m c.1.val := by
    dsimp only [finalTerminalInactiveAt]
    rw [show terminalSummarySlot jStar (finCongr (Fintype.card_fin (2 ^ m)).symm) key.val =
      some (cc, b) from hSlot]
  have hInactiveFit : Fits W (finalTerminalInactiveAt jStar m key.val) := by
    rw [hInactive]
    exact (recordCode _ _).isLt.trans_le (Nat.pow_le_pow_right two_pos hLetters)
  let a := x.set 0 (stageFieldDegree jStar)
  let v := a.set 0 key.val
  have ha : ExecBounded (B := Basis.standard) W L (.op (.const 0 (stageFieldDegree jStar))) x a 1 :=
    ExecBounded.const hDegree
  have hMul : BinOp.mul.eval (a.regs 0) (a.regs 7) = key.val := by
    rw [BinOp.eval, Data.set_regs_self, Data.set_regs_of_ne (by decide : (7 : Fin 9) ≠ 0), hInput, hKeyVal]
  have hBelow : key.val < 2 ^ depth := hKeyVal.symm ▸ hRange
  have hv : ExecBounded (B := Basis.standard) W L (.op (.bin .mul 0 0 7)) a v 1 := by
    have h := ExecBounded.bin (x := a) (L := L) (d := 0) (i := 0) (j := 7)
      (hMul.symm ▸ hBelow.trans hDepth)
    rw [hMul] at h
    exact h
  obtain ⟨d, hd, ⟨hdKey, _, hdMask, _, _, hdDense, hdMem⟩, _⟩ :=
    TreeMain.execBounded_rename_post (x := v) (Fin.castAdd_injective 7 2)
      (terminal_summary_slot_execBounded (x := v.comap (Fin.castAdd 2)) numeric key
        (show v.regs 0 = key.val from Data.set_regs_self ..)
        hBelow hDepth hMaskFit hCompactFit hFieldFit hDenseFit)
  change d.regs 0 = key.val at hdKey
  change d.regs 3 = _ at hdMask
  change d.regs 6 = _ at hdDense
  obtain ⟨y, hy, hyInactive, hyMem⟩ := fixed_lookup_code_execBounded (L := L)
    (key := 0) (scratch := 1) (result := 8) (by decide) (finalTerminalInactiveAt jStar m) depth
    hdKey hBelow hDepth hInactiveFit
  refine ⟨y, (ha.seq (hv.seq (hd.seq hy))).mono (by omega), ?_, ?_, hyInactive.trans hInactive, hyMem.trans hdMem⟩
  · rw [hy.regs_eq (fixedLookupCode_preserves (by decide) (by decide) _ _)]
    exact hdMask.trans (by rw [hWords]; exact hMask)
  · rw [hy.regs_eq (fixedLookupCode_preserves (by decide) (by decide) _ _), hdDense, hWords]



private abbrev finalTerminalProjectionBank : Fin 11 → Fin 14 := Fin.castAdd 3

/-- Project the shared completion onto one terminal row, and fill unused slots.
Registers 0–3 supply the projection inputs. Register 11 holds the selected
letters, 12 holds the inactive-digit mask, and 13 receives the patched word. -/
def finalTerminalPatchedRecordCode : Code Basis.standard 14 :=
  .seq (projectRecordCode.rename finalTerminalProjectionBank) <|
  .seq (.op (.bin .and 13 4 12)) (.op (.bin .or 13 11 13))

theorem final_terminal_patched_record_execBounded
    {Alphabet : Type} [Fintype Alphabet] {jStar j m W L row : ℕ}
    (letter : Alphabet ≃ Fin (2 ^ m))
    (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar))
    (shared : Fin (lagrangeWidth j) → Alphabet)
    (φ : Fin (lagrangeWidth jStar) → Fin (lagrangeWidth j)) (positions : ℕ → ℕ)
    (hPos : ∀ i : Fin (lagrangeWidth jStar), positions i.val = (φ i).val)
    {x : Data 14}
    (call : RecordProjectCall W L (recordCode letter shared).val row (lagrangeWidth jStar) m
      positions (x.comap finalTerminalProjectionBank)) :
    let hCard : Fintype.card Alphabet = 2 ^ m := (Fintype.card_congr letter).trans (Fintype.card_fin _)
    let typed := letter.trans (finCongr hCard.symm)
    let σ := fun i => if hi : i ∈ c.1.val then c.2 ⟨i, hi⟩ else shared (φ i)
    x.regs 11 = terminalSummaryDenseLetters typed c →
    x.regs 12 = finalTerminalInactiveMask m c.1.val →
    ∃ y, ExecBounded W L finalTerminalPatchedRecordCode x y (11 * lagrangeWidth jStar + 9) ∧
      y.regs 13 = (recordCode letter σ).val ∧ y.mem = x.mem := by
  dsimp only
  intro hDense hMask
  let dense := x.regs 11
  let mask := x.regs 12
  let zs := shared ∘ φ
  let proj := (recordCode letter zs).val
  obtain ⟨a, ha, ⟨haProject, haMem⟩, haKeep⟩ :=
    TreeMain.execBounded_rename_post (x := x) (Fin.castAdd_injective 11 3)
      (project_record_code_execBounded call)
  change a.regs 4 = _ at haProject
  rw [project_record_eq_record_code letter shared φ positions hPos] at haProject
  have haDense : a.regs 11 = dense := haKeep 11 (fun i he => by
    have h := congrArg Fin.val he
    change i.val = 11 at h
    omega)
  have haMask : a.regs 12 = mask := haKeep 12 (fun i he => by
    have h := congrArg Fin.val he
    change i.val = 12 at h
    omega)
  let b := a.set 13 (proj &&& mask)
  have hbFit : Fits W (proj &&& mask) :=
    Nat.and_le_left.trans_lt ((recordCode letter zs).isLt.trans_le
      (Nat.pow_le_pow_right two_pos call.word_width))
  have hbEval : BinOp.and.eval (a.regs 4) (a.regs 12) = proj &&& mask := by
    rw [BinOp.eval, haProject, haMask]
  have hb : ExecBounded (B := Basis.standard) W L (.op (.bin .and 13 4 12)) a b 1 := by
    simpa only [b, hbEval] using (ExecBounded.bin (x := a) (L := L)
      (f := .and) (d := 13) (i := 4) (j := 12) (hbEval.symm ▸ hbFit))
  let σ := fun i => if hi : i ∈ c.1.val then c.2 ⟨i, hi⟩ else shared (φ i)
  have hp : dense ||| (proj &&& mask) = (recordCode letter σ).val := by
    simpa only [dense, mask, hDense, hMask, proj, zs, σ, Function.comp_apply] using final_terminal_inactive_patch letter c zs
  let y := b.set 13 (dense ||| (proj &&& mask))
  have hyEval : BinOp.or.eval (b.regs 11) (b.regs 13) = dense ||| (proj &&& mask) := by
    rw [BinOp.eval, Data.set_regs_self, Data.set_regs_of_ne (by decide : (11 : Fin 14) ≠ 13), haDense]
  have hyFit : Fits W (dense ||| (proj &&& mask)) :=
    hp.symm ▸ (recordCode letter σ).isLt.trans_le (Nat.pow_le_pow_right two_pos call.word_width)
  have hy : ExecBounded (B := Basis.standard) W L (.op (.bin .or 13 11 13)) b y 1 := by
    simpa only [y, hyEval] using (ExecBounded.bin (x := b) (L := L)
      (f := .or) (d := 13) (i := 11) (j := 13) (hyEval.symm ▸ hyFit))
  exact ⟨y, (ha.seq (hb.seq hy)).mono (by omega), (Data.set_regs_self ..).trans hp, haMem⟩



/-- A complete coordinate callback with the prepared record and selected mask
passed into the field interpreter. Inconsistent assignments contribute zero. -/
def finalTerminalCoordinateEntryCode {r : ℕ} (prepare evaluate : Code Basis.standard r)
    (flag zero result : Fin r) : Code Basis.standard r :=
  .seq prepare <| .seq (.op (.const zero 0))
    (.branch (.eq flag zero) (.op (.const result 0)) evaluate)

/-- The preparation certificate separates control flow from the provider's
entry proof, so the same array loop works with each concrete provider. -/
structure FinalTerminalCoordinateCall
    {Alphabet : Type} {r W L j jStar N base scratch scratchWords prepTime evalTime : ℕ}
    {labels : TruncationLabels j jStar} (p : TabulationPair Alphabet labels)
    (prepare evaluate : Code Basis.standard r) (slots : SummaryWordsSlots r)
    (flag zero : Fin r) (coord : TableCoordinate Alphabet (lagrangeQueryDictionary jStar) ≃ Fin N)
    (diamond : Alphabet) (data : TruncationData labels) (Y : TableFamily Alphabet (lagrangeQueryDictionary j))
    (ready : Data r → Prop) : Prop where
  flag_ne_zero : flag ≠ zero
  exec : ∀ (x : Data r) (ν : Fin (truncationBlocks j jStar)) (i : Fin N), ready x →
    let c := coord.symm i
    let φ := (Function.Embedding.subtype fun t => t ∈ c.1.val).trans ((labels.path p.1).terminalEmbedding ν)
    let start := (x.set slots.terminal ν.val).set slots.coordinate i.val
    ∃ a, ExecBounded W L prepare start a prepTime ∧ FrameWords x a scratch scratchWords ∧
      (a.regs flag ≠ 0 ↔ wordConsistent φ p.2 c.2) ∧
      (a.regs flag = 0 → ready ((a.set zero 0).set slots.result 0)) ∧
      (a.regs flag ≠ 0 →
        ∃ y, ExecBounded W L evaluate (a.set zero 0) y evalTime ∧
          y.regs slots.result = stageWord jStar (summaryEntry diamond data p ν c Y) ∧
          ready y ∧ FrameWords a y scratch scratchWords)
  store : ∀ (x : Data r) {a v : ℕ}, ready x → base ≤ a → a < base + truncationBlocks j jStar →
    Fits W v → ready (x.write a v)

open Classical in
/-- Turn the completed coordinate's validity test and entry evaluation into one
field-valued callback for the packed summary loop. -/
theorem final_terminal_coordinate_callback
    {Alphabet : Type} [Fintype Alphabet] {r W L j jStar N base scratch scratchWords prepTime evalTime : ℕ}
    {labels : TruncationLabels j jStar} (p : TabulationPair Alphabet labels)
    (prepare evaluate : Code Basis.standard r) (slots : SummaryWordsSlots r) (flag zero : Fin r)
    (coord : TableCoordinate Alphabet (lagrangeQueryDictionary jStar) ≃ Fin N) (diamond : Alphabet)
    (data : TruncationData labels) (Y : TableFamily Alphabet (lagrangeQueryDictionary j))
    (ready : Data r → Prop)
    (h : FinalTerminalCoordinateCall (W := W) (L := L) (base := base) (scratch := scratch)
      (scratchWords := scratchWords) (prepTime := prepTime) (evalTime := evalTime)
      p prepare evaluate slots flag zero coord diamond data Y ready) :
    SummaryWordsCallback W L (prepTime + evalTime + 4) base scratch scratchWords
      (finalTerminalCoordinateEntryCode prepare evaluate flag zero slots.result) slots
      (summaryEntryRows diamond data p Y coord) ready := by
  refine ⟨?_, h.store⟩
  intro x ν i hx
  obtain ⟨a, ha, haFrame, haFlag, haZero, haEval⟩ := h.exec x ν i hx
  let b := a.set zero 0
  have hb : ExecBounded (B := Basis.standard) W L (.op (.const zero 0)) a b 1 := ExecBounded.const (fits_zero W)
  have hTest : (Cond.eq flag zero).Holds b ↔ a.regs flag = 0 := by
    rw [Cond.holds_eq, Data.set_regs_of_ne h.flag_ne_zero, Data.set_regs_self]
  by_cases hf : a.regs flag = 0
  · let y := b.set slots.result 0
    have hy : ExecBounded (B := Basis.standard) W L (.op (.const slots.result 0)) b y 1 :=
      ExecBounded.const (fits_zero W)
    have hBad : ¬ wordConsistent
        ((Function.Embedding.subtype fun t => t ∈ (coord.symm i).1.val).trans
          ((labels.path p.1).terminalEmbedding ν)) p.2 (coord.symm i).2 :=
      fun hc => haFlag.mpr hc hf
    have hyResult : y.regs slots.result = stageWord jStar (summaryEntryRows diamond data p Y coord ν i) := by
      rw [show y.regs slots.result = 0 from Data.set_regs_self ..,
        summaryEntryRows, summaryEntry, ite_eq_right hBad, stage_word_zero]
    exact ⟨y, (ha.seq (hb.seq (hy.branch_pos (hTest.mpr hf)))).mono (by omega),
      hyResult, haZero hf, haFrame⟩
  · obtain ⟨y, hy, hyResult, hyReady, hyFrame⟩ := haEval hf
    exact ⟨y, (ha.seq (hb.seq (hy.branch_neg (fun ht => hf (hTest.mp ht))))).mono (by omega),
      hyResult, hyReady, fun a ha => (hyFrame a ha).trans (haFrame a ha)⟩

/-- Fill the exact packed summary array used by both final leaf probes. -/
def finalTerminalSummaryPreparationCode {r : ℕ} (prepare evaluate : Code Basis.standard r)
    (slots : SummaryWordsSlots r) (flag zero : Fin r) : Code Basis.standard (r + 10) :=
  summaryWordsCode (finalTerminalCoordinateEntryCode prepare evaluate flag zero slots.result) slots

/-- Store the exact frozen summary at each terminal ordinal and preserve all words
outside the summary array and its supplied scratch interval. -/
theorem final_terminal_summary_preparation_execBounded
    {Alphabet : Type} [Fintype Alphabet]
    {r W L j jStar N base scratch scratchWords prepTime evalTime : ℕ}
    {labels : TruncationLabels j jStar} {x : Data (r + 10)}
    (p : TabulationPair Alphabet labels) (prepare evaluate : Code Basis.standard r)
    (slots : SummaryWordsSlots r) (flag zero : Fin r)
    (coord : TableCoordinate Alphabet (lagrangeQueryDictionary jStar) ≃ Fin N) (diamond : Alphabet)
    {data : TruncationData labels} {S : BlockSummaryFamily Alphabet labels}
    {layout : BlockSummaryLayout Alphabet jStar} (hs : IsSummaryLayout data S layout)
    (hlayout : ∀ c b, (layout (c, b)).val = b.val + stageFieldDegree jStar * (coord c).val)
    (Y : TableFamily Alphabet (lagrangeQueryDictionary j)) (ready : Data r → Prop)
    (h : FinalTerminalCoordinateCall (W := W) (L := L) (base := base) (scratch := scratch)
      (scratchWords := scratchWords) (prepTime := prepTime) (evalTime := evalTime)
      p prepare evaluate slots flag zero coord diamond data Y ready)
    (hW : 0 < W) (hwidth : summaryLength jStar (Fintype.card Alphabet) ≤ W)
    (hfit : Fits W (base + truncationBlocks j jStar)) (hbelow : base + truncationBlocks j jStar ≤ L)
    (hsep : DisjointWords scratch scratchWords base (truncationBlocks j jStar))
    (hbase : x.regs 0 = base) (hd : x.regs 1 = truncationBlocks j jStar)
    (hcoord : x.regs 2 = N) (hdeg : x.regs 3 = stageFieldDegree jStar)
    (hx : ready (x.comap (summaryWordsBank r))) :
    ∃ y, ExecBounded W L (finalTerminalSummaryPreparationCode prepare evaluate slots flag zero) x y
        (summaryWordsTime (truncationBlocks j jStar) N (prepTime + evalTime + 4)) ∧
      (∀ ν : Fin (truncationBlocks j jStar), y.mem (base + ν.val) = wordOfBits ((S p ν).summarize Y)) ∧
      SummaryWordsFrame x y base (truncationBlocks j jStar) scratch scratchWords ∧
      ready (y.comap (summaryWordsBank r)) ∧
      y.regs 0 = base ∧ y.regs 1 = truncationBlocks j jStar ∧ y.regs 2 = N ∧ y.regs 3 = stageFieldDegree jStar :=
  summary_words_for_layout_execBounded diamond hs coord hlayout p Y
    (final_terminal_coordinate_callback p prepare evaluate slots flag zero coord diamond data Y ready h)
    hW hwidth hfit hbelow hsep hbase hd hcoord hdeg hx



private abbrev terminalPrepareSelectBank : Fin 6 → Fin 87 := Fin.castAdd 81

private abbrev terminalPrepareSlotBank (i : Fin 9) : Fin 87 :=
  (i.natAdd 10).castLE (by decide)

private abbrev terminalPreparePatchBank (i : Fin 14) : Fin 87 :=
  (i.natAdd 20).castLE (by decide)

private abbrev terminalPrepareCompletionBank : Fin 52 → Fin 87 := Fin.natAdd 35

private def terminalPreparePatchArgs : Code Basis.standard 87 :=
  .seq (.op (.copy 21 4)) (.seq (.op (.copy 31 16)) (.op (.copy 32 18)))

private def terminalPrepareCompletionArgs : Code Basis.standard 87 :=
  .seq (.op (.copy 36 4)) (.op (.copy 40 33))

/-- Prepare a coordinate's completed record from the decoded terminal geometry.
The terminal and coordinate indices are in 1 and 17. The selected mask is in 13,
the completed record is in 56, and the consistency bit is in 67. -/
noncomputable def finalTerminalCoordinatePrepareCode (jStar m depth : ℕ) : Code Basis.standard 87 :=
  .seq (terminalSelectorInputsCode.rename terminalPrepareSelectBank) <|
  .seq ((finalTerminalSummarySlotCode jStar m depth).rename terminalPrepareSlotBank) <|
  .seq terminalPreparePatchArgs <|
  .seq (finalTerminalPatchedRecordCode.rename terminalPreparePatchBank) <|
  .seq terminalPrepareCompletionArgs (verifiedTerminalCompletionCode.rename terminalPrepareCompletionBank)

/-- Static inputs for the coordinate preparation bank. The shared completion
is supplied once for the selected component. -/
structure FinalTerminalCoordinatePrepareAt (j jStar m geom pairs sharedRecord sharedMask sharedWord : ℕ)
    (x : Data 87) : Prop where
  geometry : x.regs 0 = geom
  terminalCount : x.regs 2 = truncationBlocks j jStar
  terminalWidth : x.regs 3 = lagrangeWidth jStar
  sharedRecord_eq : x.regs 20 = sharedRecord
  projectCount : x.regs 22 = lagrangeWidth jStar
  projectBits : x.regs 23 = m
  pairs_eq : x.regs 35 = pairs
  completionCount : x.regs 37 = lagrangeWidth jStar
  completionWidth : x.regs 38 = lagrangeWidth j
  completionBits : x.regs 39 = m
  sharedMask_eq : x.regs 41 = sharedMask
  sharedWord_eq : x.regs 42 = sharedWord

private theorem final_terminal_bank_outside {a b off : ℕ} (reg : Fin a) (k : Fin b)
    (h : k.val < off ∨ off + a ≤ k.val) : off + reg.val ≠ k.val := by
  have := reg.isLt
  omega

/-- Select, fill and verify a capped table coordinate in the decoded component.
Only the assignment pair list is written during this preparation. -/
theorem final_terminal_coordinate_prepare_execBounded
    {Alphabet : Type} [Fintype Alphabet] {W L j jStar m geom pairs depth : ℕ}
    {labels : TruncationLabels j jStar} (letter : Alphabet ≃ Fin (2 ^ m))
    (construction : TruncationConstruction labels) (hValid : construction.Valid)
    (p : TabulationPair Alphabet labels) (ν : Fin (truncationBlocks j jStar))
    (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar))
    (shared : Fin (lagrangeWidth j) → Alphabet)
    (hShared : (fun i : (labels.path p.1).sharedPositions => shared i) = p.2)
    {x : Data 87}
    (hInputs : FinalTerminalCoordinatePrepareAt j jStar m geom pairs (recordCode letter shared).val
      (recordPositionMask (labels.path p.1).sharedPositions)
      (packedSharedCode letter (labels.path p.1).sharedPositions p.2).val x)
    (hν : x.regs 1 = ν.val)
    (hGeometry : Block.HoldsList geom
      ((decodedPathOfTrace (j - jStar) (construction.label p.1).val).geometryWords jStar) x.mem)
    (hGeomFit : Fits W (geom + truncationBlocks j jStar + truncationBlocks j jStar * lagrangeWidth jStar))
    (hGeomBound : geom + truncationBlocks j jStar + truncationBlocks j jStar * lagrangeWidth jStar ≤ L)
    (hPairFit : Fits W (pairs + 2 * (lagrangeWidth jStar + lagrangeWidth j)))
    (hPairBound : pairs + 2 * (lagrangeWidth jStar + lagrangeWidth j) ≤ L)
    (hSep : DisjointWords (terminalSelectorPositionBase geom j jStar ν.val) (lagrangeWidth jStar)
      pairs (2 * (lagrangeWidth jStar + lagrangeWidth j)))
    (hW : 0 < W) (hDegree : Fits W (stageFieldDegree jStar)) (hDepth : Fits W (2 ^ depth))
    (hWidth : lagrangeWidth jStar ≤ W) (hParent : lagrangeWidth j ≤ W)
    (hBits : m < W) (hTotal : m * max (lagrangeWidth jStar) (lagrangeWidth j) ≤ W) :
    let hCard : Fintype.card Alphabet = 2 ^ m := (Fintype.card_congr letter).trans (Fintype.card_fin _)
    let typed := letter.trans (finCongr hCard.symm)
    let i := (TwoBuild.tableCoord (lagrangeQueryDictionary jStar) typed c).val
    let φ := (labels.path p.1).terminalEmbedding ν
    let active := (Function.Embedding.subtype fun t => t ∈ c.1.val).trans φ
    x.regs 17 = i → stageFieldDegree jStar * i < 2 ^ depth →
    ∃ y, ExecBounded W L (finalTerminalCoordinatePrepareCode jStar m depth) x y
        (18 * depth + 11 * lagrangeWidth jStar + verifiedTerminalCompletionTime
          (lagrangeWidth jStar) (lagrangeWidth j) + 27) ∧
      y.regs 13 = entryMask c.1.val ∧
      (y.regs 67 ≠ 0 ↔ wordConsistent active p.2 c.2) ∧
      (y.regs 67 ≠ 0 → ∃ z : Fin (lagrangeWidth j) → Alphabet,
        (recordCode letter z).val = y.regs 56 ∧
        (fun i : (labels.path p.1).sharedPositions => z i) = p.2 ∧
        (fun i : c.1.val => z (φ i)) = c.2) ∧
      FrameWords x y pairs (2 * (lagrangeWidth jStar + lagrangeWidth j)) ∧
      FinalTerminalCoordinatePrepareAt j jStar m geom pairs (recordCode letter shared).val
        (recordPositionMask (labels.path p.1).sharedPositions)
        (packedSharedCode letter (labels.path p.1).sharedPositions p.2).val y ∧
      y.regs 1 = ν.val := by
  dsimp only
  intro hi hRange
  let row := terminalSelectorPositionBase geom j jStar ν.val
  let φ := (labels.path p.1).terminalEmbedding ν
  let positions : ℕ → ℕ := fun i => if h : i < lagrangeWidth jStar then (φ ⟨i, h⟩).val else 0
  have hPositions (i : Fin (lagrangeWidth jStar)) : positions i.val = (φ i).val := by
    simp only [positions, dite_eq_left i.isLt]
  let σ := fun i => if hi : i ∈ c.1.val then c.2 ⟨i, hi⟩ else shared (φ i)
  have hCutoffBits := (Nat.mul_le_mul_left m (le_max_left (lagrangeWidth jStar) (lagrangeWidth j))).trans hTotal
  have hParentBits := (Nat.mul_le_mul_left m (le_max_right (lagrangeWidth jStar) (lagrangeWidth j))).trans hTotal
  have hWidthFit : Fits W (lagrangeWidth j) := (show Fits W W from Nat.lt_two_pow_self).of_le hParent
  obtain ⟨a, ha, haRow, _, haPositions, haFit, haBound, haMem, haKeep⟩ :=
    terminal_selector_inputs_execBounded construction hValid p.1 ν terminalPrepareSelectBank
      (Fin.castAdd_injective 6 81) (x := x) hInputs.geometry hν hInputs.terminalCount hInputs.terminalWidth
      hGeometry hGeomFit hGeomBound
  have haReg (i : Fin 87) (h : 6 ≤ i.val) : a.regs i = x.regs i :=
    haKeep i (fun he => by
      have hval : i.val = 4 := congrArg Fin.val he
      omega) (fun he => by
      have hval : i.val = 5 := congrArg Fin.val he
      omega)
  obtain ⟨b, hb, ⟨hbMask, hbDense, hbInactive, hbMem⟩, hbKeep⟩ :=
    TreeMain.execBounded_rename_post (x := a)
      ((Fin.castLE_injective (by decide : 9 + 10 ≤ 87)).comp (Fin.natAdd_injective 9 10))
      (final_terminal_summary_slot_execBounded (x := a.comap terminalPrepareSlotBank)
        letter c hDegree hDepth hWidth hCutoffBits ((haReg 17 (by decide)).trans hi) hRange)
  change b.regs 13 = _ at hbMask
  change b.regs 16 = _ at hbDense
  change b.regs 18 = _ at hbInactive
  have hbReg (i : Fin 87) (h : i.val < 10 ∨ 19 ≤ i.val) : b.regs i = a.regs i :=
    hbKeep i (fun k he => final_terminal_bank_outside k i h (congrArg Fin.val he))
  have hbRow : b.regs 4 = row := (hbReg 4 (Or.inl (by decide))).trans haRow
  let args := ((b.set 21 (b.regs 4)).set 31 (b.regs 16)).set 32 (b.regs 18)
  have hArgs : ExecBounded W L terminalPreparePatchArgs b args 3 :=
    ExecBounded.copy.seq (ExecBounded.copy.seq ExecBounded.copy)
  have hProj : RecordProjectCall W L (recordCode letter shared).val row (lagrangeWidth jStar) m
      positions ((args.comap terminalPreparePatchBank).comap finalTerminalProjectionBank) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, (show Fits W W from Nat.lt_two_pow_self).of_le hWidth,
      haFit, haBound, Nat.pow_lt_pow_right (by decide) hBits, ?_, hCutoffBits⟩
    · change args.regs 20 = _
      simpa [args, Data.set] using (hbReg 20 (Or.inr (by decide))).trans ((haReg 20 (by decide)).trans hInputs.sharedRecord_eq)
    · change args.regs 21 = row
      simpa [args, Data.set] using hbRow
    · change args.regs 22 = _
      simpa [args, Data.set] using (hbReg 22 (Or.inr (by decide))).trans ((haReg 22 (by decide)).trans hInputs.projectCount)
    · change args.regs 23 = m
      simpa [args, Data.set] using (hbReg 23 (Or.inr (by decide))).trans ((haReg 23 (by decide)).trans hInputs.projectBits)
    · intro i h
      change b.mem (row + i) = _
      exact (congrFun hbMem _).trans ((haPositions ⟨i, h⟩).trans (hPositions ⟨i, h⟩).symm)
    · exact (recordCode letter shared).isLt.trans_le (Nat.pow_le_pow_right two_pos hParentBits)
    · intro i hi
      rw [hPositions ⟨i, hi⟩]
      exact (show Fits W W from Nat.lt_two_pow_self).of_le
        ((Nat.mul_le_mul_left _ (φ ⟨i, hi⟩).isLt.le).trans hParentBits)
  obtain ⟨u, hu, ⟨huPatch, huMem⟩, huKeep⟩ :=
    TreeMain.execBounded_rename_post (x := args)
      ((Fin.castLE_injective (by decide : 14 + 20 ≤ 87)).comp (Fin.natAdd_injective 14 20))
      (final_terminal_patched_record_execBounded letter c shared φ positions hPositions
        (x := args.comap terminalPreparePatchBank) hProj
        (by change args.regs 31 = _; simpa [args, Data.set] using hbDense)
        (by change args.regs 32 = _; simpa [args, Data.set] using hbInactive))
  change u.regs 33 = (recordCode letter σ).val at huPatch
  have huReg (i : Fin 87) (h : i.val < 20 ∨ 34 ≤ i.val) : u.regs i = args.regs i :=
    huKeep i (fun k he => final_terminal_bank_outside k i h (congrArg Fin.val he))
  have huRow : u.regs 4 = row := by
    rw [huReg 4 (Or.inl (by decide))]
    simpa [args, Data.set] using hbRow
  have huStatic (i : Fin 87) (h : 35 ≤ i.val) : u.regs i = x.regs i := by
    have hne (k : Fin 87) (hk : k.val < 35) : i ≠ k := fun he => by
      have := congrArg Fin.val he
      omega
    rw [huReg i (Or.inr (by omega))]
    simp only [args, Data.set_regs_of_ne (hne 32 (by decide)), Data.set_regs_of_ne (hne 31 (by decide)),
      Data.set_regs_of_ne (hne 21 (by decide)), hbReg i (Or.inr (by omega)), haReg i (by omega)]
  let v := (u.set 36 (u.regs 4)).set 40 (u.regs 33)
  have hv : ExecBounded W L terminalPrepareCompletionArgs u v 2 := ExecBounded.copy.seq ExecBounded.copy
  have hMem : v.mem = x.mem := huMem.trans (hbMem.trans haMem)
  have hCall := terminal_region_assignments_call letter p ν σ positions
    (x := (v.comap terminalPrepareCompletionBank).comap terminalCompletionInputBank)
    (show v.regs 35 = pairs by simpa [v, Data.set] using (huStatic 35 (by decide)).trans hInputs.pairs_eq)
    (show v.regs 36 = row by simpa [v, Data.set] using huRow)
    (show v.regs 37 = _ by simpa [v, Data.set] using (huStatic 37 (by decide)).trans hInputs.completionCount)
    (show v.regs 38 = _ by simpa [v, Data.set] using (huStatic 38 (by decide)).trans hInputs.completionWidth)
    (show v.regs 39 = m by simpa [v, Data.set] using (huStatic 39 (by decide)).trans hInputs.completionBits)
    (show v.regs 40 = _ by simpa [v, Data.set] using huPatch)
    (show v.regs 41 = _ by simpa [v, Data.set] using (huStatic 41 (by decide)).trans hInputs.sharedMask_eq)
    (show v.regs 42 = _ by simpa [v, Data.set] using (huStatic 42 (by decide)).trans hInputs.sharedWord_eq)
    (fun i => (congrFun huMem _).trans ((congrFun hbMem _).trans (haPositions i)))
    hPositions haFit hPairFit hBits hParent hTotal hSep
  obtain ⟨y, hy, ⟨hyBit, hyFlag, hyComplete, hyInputs, hyFrame⟩, hyKeep⟩ :=
    TreeMain.execBounded_rename_post (x := v) (Fin.natAdd_injective 52 35)
      (verified_terminal_completion_execBounded letter p ν σ positions hPositions
        hW hWidthFit haBound hPairBound hCall)
  change y.regs 67 < 2 at hyBit
  have hyOne : y.regs 67 ≠ 0 ↔ y.regs 67 = 1 := by omega
  have hySelected : y.regs 13 = entryMask c.1.val := by
    rw [hyKeep 13 (fun k he => final_terminal_bank_outside k 13 (Or.inl (by decide)) (congrArg Fin.val he))]
    have huSelected := huReg 13 (Or.inl (by decide))
    simpa [v, args, Data.set, huSelected] using hbMask
  have hLow (i : Fin 87) (hi : i.val < 4) : y.regs i = x.regs i := by
    have hne {k : Fin 87} (hk : 4 ≤ k.val) : i ≠ k := fun he => by
      have := congrArg Fin.val he
      omega
    rw [hyKeep i (fun k he => final_terminal_bank_outside k i (Or.inl (by omega)) (congrArg Fin.val he))]
    dsimp only [v]
    rw [Data.set_regs_of_ne (hne (by decide : 4 ≤ (40 : Fin 87).val)),
      Data.set_regs_of_ne (hne (by decide : 4 ≤ (36 : Fin 87).val)), huReg i (Or.inl (by omega))]
    dsimp only [args]
    rw [Data.set_regs_of_ne (hne (by decide : 4 ≤ (32 : Fin 87).val)),
      Data.set_regs_of_ne (hne (by decide : 4 ≤ (31 : Fin 87).val)),
      Data.set_regs_of_ne (hne (by decide : 4 ≤ (21 : Fin 87).val)), hbReg i (Or.inl (by omega))]
    exact haKeep i (hne (by decide)) (hne (by decide))
  have hProject {i : Fin 87} (hi : i = 20 ∨ i = 22 ∨ i = 23) : y.regs i = x.regs i := by
    rcases hi with rfl | rfl | rfl <;>
      rw [hyKeep _ (fun k he => final_terminal_bank_outside k _ (Or.inl (by decide)) (congrArg Fin.val he))] <;>
      simp only [v, Data.set_regs_of_ne (by decide : (20 : Fin 87) ≠ 40),
        Data.set_regs_of_ne (by decide : (20 : Fin 87) ≠ 36),
        Data.set_regs_of_ne (by decide : (22 : Fin 87) ≠ 40),
        Data.set_regs_of_ne (by decide : (22 : Fin 87) ≠ 36),
        Data.set_regs_of_ne (by decide : (23 : Fin 87) ≠ 40),
        Data.set_regs_of_ne (by decide : (23 : Fin 87) ≠ 36),
        hu.regs_eq (by decide : (finalTerminalPatchedRecordCode.rename terminalPreparePatchBank).Preserves 20),
        hu.regs_eq (by decide : (finalTerminalPatchedRecordCode.rename terminalPreparePatchBank).Preserves 22),
        hu.regs_eq (by decide : (finalTerminalPatchedRecordCode.rename terminalPreparePatchBank).Preserves 23)] <;>
      simp [args, Data.set, hbReg 20 (Or.inr (by decide)), hbReg 22 (Or.inr (by decide)),
        hbReg 23 (Or.inr (by decide)), haReg 20 (by decide), haReg 22 (by decide), haReg 23 (by decide)]
  have hStaticComp (k : Fin 8) (hk36 : k ≠ 1) (hk40 : k ≠ 5) :
      y.regs (terminalPrepareCompletionBank (k.castAdd 44)) =
        x.regs (terminalPrepareCompletionBank (k.castAdd 44)) := by
    let i := terminalPrepareCompletionBank (k.castAdd 44)
    have hStatic36 : i ≠ 36 := fun he => hk36 (Fin.ext (by
      have h := congrArg Fin.val he
      change 35 + k.val = 36 at h
      omega))
    have hStatic40 : i ≠ 40 := fun he => hk40 (Fin.ext (by
      have h := congrArg Fin.val he
      change 35 + k.val = 40 at h
      omega))
    exact (hyInputs k).trans ((Data.set_regs_of_ne hStatic40 _).trans
      ((Data.set_regs_of_ne hStatic36 _).trans (huStatic _ (by change 35 ≤ 35 + k.val; omega))))
  refine ⟨y, (ha.seq (hb.seq (hArgs.seq (hu.seq (hv.seq hy))))).mono (by omega),
    hySelected, hyOne.trans (hyFlag.trans (final_terminal_inactive_patch_consistent p ν c shared hShared)),
    ?_, ?_, ?_, (hLow 1 (by decide)).trans hν⟩
  · intro hyNonzero
    obtain ⟨z, hz, hzShared, hzTerminal⟩ := hyComplete (hyOne.mp hyNonzero)
    refine ⟨z, hz, hzShared, ?_⟩
    funext i
    have hs : z (φ i.val) = σ i.val := congrFun hzTerminal i.val
    simpa only [σ, dite_eq_left i.property] using hs
  · intro addr hAddr
    exact (hyFrame addr hAddr).trans (congrFun hMem addr)
  · exact ⟨(hLow 0 (by decide)).trans hInputs.geometry, (hLow 2 (by decide)).trans hInputs.terminalCount,
      (hLow 3 (by decide)).trans hInputs.terminalWidth, (hProject (Or.inl rfl)).trans hInputs.sharedRecord_eq,
      (hProject (Or.inr (Or.inl rfl))).trans hInputs.projectCount,
      (hProject (Or.inr (Or.inr rfl))).trans hInputs.projectBits,
      (hStaticComp 0 (by decide) (by decide)).trans hInputs.pairs_eq,
      (hStaticComp 2 (by decide) (by decide)).trans hInputs.completionCount,
      (hStaticComp 3 (by decide) (by decide)).trans hInputs.completionWidth,
      (hStaticComp 4 (by decide) (by decide)).trans hInputs.completionBits,
      (hStaticComp 6 (by decide) (by decide)).trans hInputs.sharedMask_eq,
      (hStaticComp 7 (by decide) (by decide)).trans hInputs.sharedWord_eq⟩



/-- Keep the entry generator, interpreter and oracle in their native bank. -/
abbrev finalTerminalEntryBank (r : ℕ) : Fin (r + 82) → Fin (r + 170) :=
  Fin.castAdd 88

/-- The coordinate preparation bank is disjoint from the field-entry banks. -/
abbrev finalTerminalPrepareBank (r : ℕ) (i : Fin 87) : Fin (r + 170) :=
  (i.natAdd (r + 82)).castAdd 1

private abbrev finalTerminalBranchZero (r : ℕ) : Fin (r + 170) :=
  Fin.last (r + 169)

def finalTerminalPackedSummarySlots (r : ℕ) : SummaryWordsSlots (r + 170) :=
  ⟨finalTerminalPrepareBank r 1, finalTerminalPrepareBank r 17,
    finalTerminalEntryBank r (selectorUnitInterpreterBank r EntryRegs.result),
    fun h => by
      have hval := congrArg Fin.val h
      change r + 82 + 1 = r + 82 + 17 at hval
      omega⟩

/-- Move the current terminal, selected mask and completed record to the field
entry banks. The static generator, stack and provider inputs stay in place. -/
def finalTerminalPackedEntryArgsCode {r : ℕ} (regs : FinalPackedEntryOracleRegs r) :
    Code Basis.standard (r + 170) :=
  let entry := finalTerminalEntryBank r
  let prep := finalTerminalPrepareBank r
  .seq (.op (.copy (entry (selectorUnitGeneratorBank r EntryGeneratorRegs.ordinal)) (prep 1))) <|
  .seq (.op (.copy (entry (selectorUnitMask r)) (prep 13)))
    (.op (.copy (entry (selectorUnitOracleBank r regs.record)) (prep 56)))

/-- The three copied words become the dynamic arguments of the bounded interpreter. -/
theorem final_terminal_packed_entry_args_execBounded {r W L : ℕ}
    (regs : FinalPackedEntryOracleRegs r) (x : Data (r + 170)) :
    let entry := finalTerminalEntryBank r
    let prep := finalTerminalPrepareBank r
    let ordinal := entry (selectorUnitGeneratorBank r EntryGeneratorRegs.ordinal)
    let mask := entry (selectorUnitMask r)
    let record := entry (selectorUnitOracleBank r regs.record)
    ∃ y, ExecBounded W L (finalTerminalPackedEntryArgsCode regs) x y 3 ∧
      y.regs ordinal = x.regs (prep 1) ∧ y.regs mask = x.regs (prep 13) ∧
      y.regs record = x.regs (prep 56) ∧ y.mem = x.mem ∧
      ∀ i, i ≠ ordinal → i ≠ mask → i ≠ record → y.regs i = x.regs i := by
  dsimp only
  let entry := finalTerminalEntryBank r
  let prep := finalTerminalPrepareBank r
  let ordinal := entry (selectorUnitGeneratorBank r EntryGeneratorRegs.ordinal)
  let mask := entry (selectorUnitMask r)
  let record := entry (selectorUnitOracleBank r regs.record)
  have hOrd : ordinal.val = 2 := rfl
  have hMask : mask.val = 3 := rfl
  have hRecord : record.val = 82 + regs.record.val := by
    change 32 + regs.record.val + 50 = _
    omega
  have hPrep (i : Fin 87) : (prep i).val = r + 82 + i.val := rfl
  have hOM : ordinal ≠ mask := fun h => by have := congrArg Fin.val h; omega
  have hOR : ordinal ≠ record := fun h => by have := congrArg Fin.val h; omega
  have hMR : mask ≠ record := fun h => by have := congrArg Fin.val h; omega
  have hPO : prep 13 ≠ ordinal := fun h => by
    have hv := congrArg Fin.val h
    rw [hPrep, hOrd] at hv
    omega
  have hPR (i : Fin 87) (k : Fin (r + 82)) : prep i ≠ entry k := fun h => by
    have hv := congrArg Fin.val h
    change r + 82 + i.val = k.val at hv
    have := k.isLt
    omega
  let a := x.set ordinal (x.regs (prep 1))
  let b := a.set mask (a.regs (prep 13))
  let y := b.set record (b.regs (prep 56))
  refine ⟨y, ExecBounded.copy.seq (ExecBounded.copy.seq ExecBounded.copy), ?_, ?_, ?_, rfl, ?_⟩
  · exact (Data.set_regs_of_ne hOR _).trans ((Data.set_regs_of_ne hOM _).trans (Data.set_regs_self ..))
  · exact (Data.set_regs_of_ne hMR _).trans ((Data.set_regs_self ..).trans (Data.set_regs_of_ne hPO _))
  · exact (Data.set_regs_self ..).trans
      ((Data.set_regs_of_ne (hPR 56 _) _).trans (Data.set_regs_of_ne (hPR 56 _) _))
  · intro i ho hm hr
    exact (Data.set_regs_of_ne hr _).trans ((Data.set_regs_of_ne hm _).trans (Data.set_regs_of_ne ho _))

def finalTerminalPackedEvaluateCode {r : ℕ} (regs : FinalPackedEntryOracleRegs r)
    (provider : Code Basis.standard r) : Code Basis.standard (r + 170) :=
  .seq (finalTerminalPackedEntryArgsCode regs)
    ((finalTerminalFieldEntryCode regs provider).rename (finalTerminalEntryBank r))

/-- The shared final summary construction for online and direct leaf probes. -/
noncomputable def finalTerminalPackedSummaryCode {r : ℕ} (jStar m depth : ℕ)
    (regs : FinalPackedEntryOracleRegs r) (provider : Code Basis.standard r) :
    Code Basis.standard (r + 180) :=
  finalTerminalSummaryPreparationCode
    ((finalTerminalCoordinatePrepareCode jStar m depth).rename (finalTerminalPrepareBank r))
    (finalTerminalPackedEvaluateCode regs provider) (finalTerminalPackedSummarySlots r)
    (finalTerminalPrepareBank r 67) (finalTerminalBranchZero r)



/-- The time to select and complete a coordinate in the decoded component. -/
def finalTerminalCoordinatePrepareTime (j jStar depth : ℕ) : ℕ :=
  18 * depth + 11 * lagrangeWidth jStar +
    verifiedTerminalCompletionTime (lagrangeWidth jStar) (lagrangeWidth j) + 27

/-- The time to copy dynamic arguments, emit the selected path, and run it. -/
def finalTerminalPackedEvaluateTime (j jStar queryWidth providerCost : ℕ) : ℕ :=
  3 + (entryGeneratorCost jStar (j - jStar) +
    summaryUnitPathTime j jStar (finalPackedEntryOracleTime j queryWidth providerCost) + 1)

/-- Fill the canonical array with the banked completion and packed-query interpreter. -/
theorem final_terminal_packed_summary_execBounded
    {Alphabet : Type} [Fintype Alphabet]
    {r W L j jStar m depth base scratch scratchWords queryWidth providerCost : ℕ}
    {labels : TruncationLabels j jStar} {x : Data (r + 180)}
    (p : TabulationPair Alphabet labels) (regs : FinalPackedEntryOracleRegs r)
    (provider : Code Basis.standard r) (letter : Alphabet ≃ Fin (2 ^ m)) (diamond : Alphabet)
    {data : TruncationData labels} {S : BlockSummaryFamily Alphabet labels}
    (Y : TableFamily Alphabet (lagrangeQueryDictionary j)) (ready : Data (r + 170) → Prop) :
    let hCard : Fintype.card Alphabet = 2 ^ m := (Fintype.card_congr letter).trans (Fintype.card_fin _)
    let typed := letter.trans (finCongr hCard.symm)
    let hPos : 1 ≤ Fintype.card Alphabet := hCard.symm ▸ Nat.one_le_two_pow
    let coord := TwoBuild.tableCoord (lagrangeQueryDictionary jStar) typed
    let prepTime := finalTerminalCoordinatePrepareTime j jStar depth
    let evalTime := finalTerminalPackedEvaluateTime j jStar queryWidth providerCost
    IsSummaryLayout data S (TwoBuild.summaryLayout jStar typed hPos) →
    FinalTerminalCoordinateCall (W := W) (L := L) (base := base) (scratch := scratch)
      (scratchWords := scratchWords) (prepTime := prepTime) (evalTime := evalTime)
      p ((finalTerminalCoordinatePrepareCode jStar m depth).rename (finalTerminalPrepareBank r))
      (finalTerminalPackedEvaluateCode regs provider) (finalTerminalPackedSummarySlots r)
      (finalTerminalPrepareBank r 67) (finalTerminalBranchZero r) coord diamond data Y ready →
    0 < W → summaryLength jStar (Fintype.card Alphabet) ≤ W →
    Fits W (base + truncationBlocks j jStar) → base + truncationBlocks j jStar ≤ L →
    DisjointWords scratch scratchWords base (truncationBlocks j jStar) →
    x.regs 0 = base → x.regs 1 = truncationBlocks j jStar → x.regs 2 = Fintype.card
      (TableCoordinate Alphabet (lagrangeQueryDictionary jStar)) → x.regs 3 = stageFieldDegree jStar →
    ready (x.comap (summaryWordsBank (r + 170))) →
    ∃ y, ExecBounded W L (finalTerminalPackedSummaryCode jStar m depth regs provider) x y
        (summaryWordsTime (truncationBlocks j jStar) (Fintype.card
          (TableCoordinate Alphabet (lagrangeQueryDictionary jStar))) (prepTime + evalTime + 4)) ∧
      (∀ ν : Fin (truncationBlocks j jStar), y.mem (base + ν.val) = wordOfBits ((S p ν).summarize Y)) ∧
      SummaryWordsFrame x y base (truncationBlocks j jStar) scratch scratchWords ∧
      ready (y.comap (summaryWordsBank (r + 170))) ∧
      y.regs 0 = base ∧ y.regs 1 = truncationBlocks j jStar ∧
      y.regs 2 = Fintype.card (TableCoordinate Alphabet (lagrangeQueryDictionary jStar)) ∧
      y.regs 3 = stageFieldDegree jStar := by
  dsimp only
  intro hs hCallback hW hWidth hFit hBound hSep hBase hCount hCoord hDegree hReady
  exact final_terminal_summary_preparation_execBounded p _ _ _ _ _ _ diamond hs
    (fun c b => TwoBuild.summaryLayout_val jStar _ _ c b) Y ready hCallback
    hW hWidth hFit hBound hSep hBase hCount hCoord hDegree hReady



/-- Use the checked coordinate preparation in the packed-summary loop. The
evaluator's ready-state condition is supplied by its concrete row provider. -/
theorem final_terminal_packed_coordinate_call
    {Alphabet : Type} [Fintype Alphabet]
    {r W L j jStar m depth base scratch scratchWords geom pairs queryWidth providerCost : ℕ}
    {labels : TruncationLabels j jStar}
    (construction : TruncationConstruction labels) (hValid : construction.Valid)
    (p : TabulationPair Alphabet labels) (regs : FinalPackedEntryOracleRegs r) (provider : Code Basis.standard r)
    (letter : Alphabet ≃ Fin (2 ^ m)) (diamond : Alphabet) (data : TruncationData labels)
    (Y : TableFamily Alphabet (lagrangeQueryDictionary j)) (ready : Data (r + 170) → Prop)
    (shared : Fin (lagrangeWidth j) → Alphabet)
    (hShared : (fun i : (labels.path p.1).sharedPositions => shared i) = p.2)
    (hGeomFit : Fits W (geom + truncationBlocks j jStar + truncationBlocks j jStar * lagrangeWidth jStar))
    (hGeomBound : geom + truncationBlocks j jStar + truncationBlocks j jStar * lagrangeWidth jStar ≤ L)
    (hPairFit : Fits W (pairs + 2 * (lagrangeWidth jStar + lagrangeWidth j)))
    (hPairBound : pairs + 2 * (lagrangeWidth jStar + lagrangeWidth j) ≤ L)
    (hSep : ∀ ν : Fin (truncationBlocks j jStar),
      DisjointWords (terminalSelectorPositionBase geom j jStar ν.val) (lagrangeWidth jStar)
        pairs (2 * (lagrangeWidth jStar + lagrangeWidth j)))
    (hW : 0 < W) (hDegree : Fits W (stageFieldDegree jStar)) (hDepth : Fits W (2 ^ depth))
    (hWidth : lagrangeWidth jStar ≤ W) (hParent : lagrangeWidth j ≤ W)
    (hBits : m < W) (hTotal : m * max (lagrangeWidth jStar) (lagrangeWidth j) ≤ W)
    (hWithin : scratch ≤ pairs ∧
      pairs + 2 * (lagrangeWidth jStar + lagrangeWidth j) ≤ scratch + scratchWords) :
    let hCard : Fintype.card Alphabet = 2 ^ m := (Fintype.card_congr letter).trans (Fintype.card_fin _)
    let coord := TwoBuild.tableCoord (lagrangeQueryDictionary jStar) (letter.trans (finCongr hCard.symm))
    let prep := finalTerminalPrepareBank r
    let zero := finalTerminalBranchZero r
    let slots := finalTerminalPackedSummarySlots r
    let At := FinalTerminalCoordinatePrepareAt j jStar m geom pairs (recordCode letter shared).val
      (recordPositionMask (labels.path p.1).sharedPositions)
      (packedSharedCode letter (labels.path p.1).sharedPositions p.2).val
    let evalTime := finalTerminalPackedEvaluateTime j jStar queryWidth providerCost
    (∀ x, ready x →
      Block.HoldsList geom ((decodedPathOfTrace (j - jStar) (construction.label p.1).val).geometryWords jStar) x.mem) →
    (∀ x, ready x → ∀ u v, At (((x.set slots.terminal u).set slots.coordinate v).comap prep)) →
    (∀ x a, ready x → At (a.comap prep) →
      FrameWords x a pairs (2 * (lagrangeWidth jStar + lagrangeWidth j)) →
      (∀ k, a.regs (finalTerminalEntryBank r k) = x.regs (finalTerminalEntryBank r k)) → ready a) →
    (∀ x, ready x → ready (x.set zero 0) ∧ ready ((x.set zero 0).set slots.result 0)) →
    (∀ i : Fin (Fintype.card (TableCoordinate Alphabet (lagrangeQueryDictionary jStar))),
      stageFieldDegree jStar * i.val < 2 ^ depth) →
    (∀ x (ν : Fin (truncationBlocks j jStar))
      (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar)) (z : Fin (lagrangeWidth j) → Alphabet),
      ready x → x.regs (prep 1) = ν.val → x.regs (prep 13) = entryMask c.1.val →
      x.regs (prep 56) = (recordCode letter z).val →
      (fun i : (labels.path p.1).sharedPositions => z i) = p.2 →
      (fun i : c.1.val => z ((labels.path p.1).terminalEmbedding ν i)) = c.2 →
      ∃ y, ExecBounded W L (finalTerminalPackedEvaluateCode regs provider) x y evalTime ∧
        y.regs slots.result = stageWord jStar (summaryEntry diamond data p ν c Y) ∧
        ready y ∧ FrameWords x y scratch scratchWords) →
    (∀ x {a v : ℕ}, ready x → base ≤ a → a < base + truncationBlocks j jStar →
      Fits W v → ready (x.write a v)) →
    FinalTerminalCoordinateCall (W := W) (L := L) (base := base) (scratch := scratch)
      (scratchWords := scratchWords) (prepTime := finalTerminalCoordinatePrepareTime j jStar depth)
      (evalTime := evalTime) p ((finalTerminalCoordinatePrepareCode jStar m depth).rename prep)
      (finalTerminalPackedEvaluateCode regs provider) slots (prep 67) zero coord diamond data Y ready := by
  dsimp only
  intro hGeometry hAt hReadyPrep hReadyZero hRange hEval hStore
  let prep := finalTerminalPrepareBank r
  let zero := finalTerminalBranchZero r
  let slots := finalTerminalPackedSummarySlots r
  have hPrepInj : prep.Injective := by
    intro a b h
    have hv := congrArg Fin.val h
    change r + 82 + a.val = r + 82 + b.val at hv
    exact Fin.ext (by omega)
  have hEntry (k : Fin (r + 82)) (i : Fin 87) : prep i ≠ finalTerminalEntryBank r k := by
    intro h
    have hval := congrArg Fin.val h
    change r + 82 + i.val = k.val at hval
    have := k.isLt
    omega
  have hZero (i : Fin 87) : prep i ≠ zero := by
    intro h
    have hval := congrArg Fin.val h
    change r + 82 + i.val = r + 169 at hval
    have := i.isLt
    omega
  refine ⟨hZero 67, ?_, hStore⟩
  intro x ν i hx
  let start := (x.set slots.terminal ν.val).set slots.coordinate i.val
  have startν : start.regs (prep 1) = ν.val :=
    (Data.set_regs_of_ne slots.arguments_distinct _).trans (Data.set_regs_self ..)
  have startI : start.regs (prep 17) = i.val := Data.set_regs_self ..
  have hCoord := (TwoBuild.tableCoord (lagrangeQueryDictionary jStar)
    (letter.trans (finCongr ((Fintype.card_congr letter).trans (Fintype.card_fin _)).symm))).apply_symm_apply i
  let c := (TwoBuild.tableCoord (lagrangeQueryDictionary jStar)
    (letter.trans (finCongr ((Fintype.card_congr letter).trans (Fintype.card_fin _)).symm))).symm i
  have startCoord : start.regs (prep 17) = (TwoBuild.tableCoord (lagrangeQueryDictionary jStar)
      (letter.trans (finCongr ((Fintype.card_congr letter).trans (Fintype.card_fin _)).symm)) c).val :=
    startI.trans (congrArg Fin.val hCoord).symm
  obtain ⟨a, ha, ⟨haMask, haFlag, haRecord, haFrame, haAt, haν⟩, haRegs⟩ :=
    TreeMain.execBounded_rename_post (x := start) hPrepInj
      (final_terminal_coordinate_prepare_execBounded letter construction hValid p ν c shared hShared
        (x := start.comap prep) (hAt x hx ν.val i.val) startν (hGeometry x hx)
        hGeomFit hGeomBound hPairFit hPairBound (hSep ν) hW hDegree hDepth hWidth hParent hBits hTotal
        startCoord ((congrArg Fin.val hCoord).symm ▸ hRange i))
  have haRange : FrameWords x a pairs (2 * (lagrangeWidth jStar + lagrangeWidth j)) := haFrame
  have haReady : ready a := hReadyPrep x a hx haAt haRange fun k =>
    (haRegs _ (fun i' => hEntry k i')).trans
      ((Data.set_regs_of_ne (hEntry k 17).symm _).trans (Data.set_regs_of_ne (hEntry k 1).symm _))
  refine ⟨a, ha, fun q hq => haRange q (hq.imp (fun h => h.trans_le hWithin.1)
    (fun h => hWithin.2.trans h)), haFlag, fun _ => (hReadyZero a haReady).2, ?_⟩
  intro hNonzero
  obtain ⟨z, hz, hzShared, hzActive⟩ := haRecord hNonzero
  have hzAt := hEval (a.set zero 0) ν c z (hReadyZero a haReady).1
    ((Data.set_regs_of_ne (hZero 1) _).trans haν)
    ((Data.set_regs_of_ne (hZero 13) _).trans haMask)
    ((Data.set_regs_of_ne (hZero 56) _).trans hz.symm) hzShared hzActive
  exact hzAt



/-- Run the packed field interpreter on the output of the completion bank.
The banked result preserves each preparation register and the branch register. -/
theorem final_terminal_packed_evaluate_execBounded
    {r W L cost scratch scratchWords value : ℕ} (regs : FinalPackedEntryOracleRegs r)
    (provider : Code Basis.standard r) (x : Data (r + 170))
    (ready : Data (r + 82) → Prop) :
    let entry := finalTerminalEntryBank r
    let prep := finalTerminalPrepareBank r
    let ordinal := selectorUnitGeneratorBank r EntryGeneratorRegs.ordinal
    let mask := selectorUnitMask r
    let record := selectorUnitOracleBank r regs.record
    (∀ a : Data (r + 82), a.mem = x.mem →
      a.regs ordinal = x.regs (prep 1) → a.regs mask = x.regs (prep 13) →
      a.regs record = x.regs (prep 56) →
      (∀ i, i ≠ ordinal → i ≠ mask → i ≠ record → a.regs i = x.regs (entry i)) →
      ∃ y, ExecBounded W L (finalTerminalFieldEntryCode regs provider) a y cost ∧
        y.regs (selectorUnitInterpreterBank r EntryRegs.result) = value ∧ ready y ∧
        FrameWords a y scratch scratchWords) →
    ∃ y, ExecBounded W L (finalTerminalPackedEvaluateCode regs provider) x y (3 + cost) ∧
      y.regs (finalTerminalPackedSummarySlots r).result = value ∧ ready (y.comap entry) ∧
      FrameWords x y scratch scratchWords ∧
      (∀ i : Fin 87, y.regs (prep i) = x.regs (prep i)) ∧
      y.regs (finalTerminalBranchZero r) = x.regs (finalTerminalBranchZero r) := by
  dsimp only
  intro hCall
  let entry := finalTerminalEntryBank r
  let prep := finalTerminalPrepareBank r
  have hInj : entry.Injective := Fin.castAdd_injective (r + 82) 88
  obtain ⟨a, ha, haOrdinal, haMask, haRecord, haMem, haRegs⟩ :=
    final_terminal_packed_entry_args_execBounded (W := W) (L := L) regs x
  obtain ⟨y, hy, ⟨hyResult, hyReady, hyFrame⟩, hyRegs⟩ :=
    TreeMain.execBounded_rename_post (x := a) hInj
      (hCall (a.comap entry) haMem haOrdinal haMask haRecord fun i hi hm hr =>
        haRegs _ (hInj.ne hi) (hInj.ne hm) (hInj.ne hr))
  have hOutside (i : Fin (r + 170)) (h : r + 82 ≤ i.val) : y.regs i = x.regs i := by
    have hn (k : Fin (r + 82)) : entry k ≠ i := fun he => by
      have hval : k.val = i.val := congrArg Fin.val he
      have := k.isLt
      omega
    exact (hyRegs i hn).trans (haRegs i (hn _).symm (hn _).symm (hn _).symm)
  refine ⟨y, ha.seq hy, hyResult, hyReady, ?_, fun i => hOutside _ ?_, hOutside _ ?_⟩
  · intro q hq
    exact (hyFrame q hq).trans (congrFun haMem q)
  · change r + 82 ≤ r + 82 + i.val
    omega
  · change r + 82 ≤ r + 169
    omega

end DesignPIR.Lib.TreeServers
