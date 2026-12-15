import DesignPIR.Lib.RTreeTime.DirectFinalSummaryBounds
import DesignPIR.Lib.RTreeTime.DirectFinalSummaryTime
import DesignPIR.Lib.RTreeTime.DirectFinalOracleReady
import DesignPIR.Lib.RTreeTime.DirectFinalFieldEntry
import DesignPIR.Lib.RTreeTime.DirectTreeNarrowEntryGenerator

/-! Run the prepared final TREE path and the mounted masked-table oracle. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM Finset RamKit RAddr RTwoTime
open Summaries SummariesAlt Tables TreeBuild TreeServers TwoServers

set_option autoImplicit false

/-- Select the fixed generator for the server depth. -/
def directFinalSummaryGeneratorCode (level : ℕ) : Code Basis.standard 64 :=
  if level = 0 then directCanonicalEntryGenerator else directEntryGeneratorNarrowCode

/-- Retained preorder words have a high-mask suffix only for the root. -/
def directFinalSummaryPathWords (W level _depth : ℕ) (path : DecodedPath) : List ℕ :=
  if level = 0 then wideRootWorkspaceWords W path else path.workspaceWords

theorem direct_final_summary_path_words_length {W jStar depth level : ℕ} {path : DecodedPath}
    (h : GeometryWorkspace jStar depth path) :
    (directFinalSummaryPathWords W level depth path).length =
      nodeWorkspaceWords jStar depth + if level = 0 then rootMaskSuffixSize jStar depth else 0 := by
  by_cases hLevel : level = 0
  · simpa only [directFinalSummaryPathWords, ite_eq_left hLevel] using wideRootWorkspaceWords_length (W := W) h
  · simp only [directFinalSummaryPathWords, ite_eq_right hLevel, Nat.add_zero, h.length_words]

set_option maxHeartbeats 700000 in
/-- The declared root or descendant workspace suffices for the exact path generator. -/
theorem direct_final_summary_generate {W L J jStar level H span : ℕ}
    {labels : TruncationLabels (J - level * jStar) jStar}
    (construction : TruncationConstruction labels) (hc : construction.Valid)
    (η : Fin labels.count) (ν : Fin (truncationBlocks (J - level * jStar) jStar))
    (a : Finset (Fin (lagrangeWidth jStar))) (x : Data 64) :
    let j := J - level * jStar
    let ws := directFinalSummaryWorkspace H J jStar level span
    let path := decodedPathOfTrace (j - jStar) (construction.label η).val
    DirectTreeEntryInput j jStar ν.val (entryMask a) ws.preorder ws.moduli ws.generator x →
    jStar < j → j + 1 < W → lagrangeWidth j ≤ 2 * W → lagrangeWidth (j - 1) ≤ W →
    (0 < level → lagrangeWidth j < W) → stageFieldDegree j ≤ W →
    Block.HoldsList ws.preorder (directFinalSummaryPathWords W level (j - jStar) path) x.mem →
    EntryModuliAt ws.moduli j x.mem →
    DirectGeneratorBounds W L j jStar (directFinalSummaryPreorderWords J jStar level) ws.generator.streamWords
      (directTreeEntryWorkspace ws.preorder ws.moduli ws.generator) →
    8 * (entryStream (pathEntryPlan construction η ν a) 0).length ≤ ws.generator.streamWords →
    ∃ y, ExecBounded W L (directFinalSummaryGeneratorCode level) x y (directFinalSummaryGeneratorTime j jStar level) ∧
      DirectSelectorUnitGenerated W L ws.generator (entryStream (pathEntryPlan construction η ν a) 0) x y := by
  dsimp only
  intro hx hj hBits hWidth hChildWidth hNarrow hDegree hPath hModuli hBounds hSpace
  let j := J - level * jStar
  let ws := directFinalSummaryWorkspace H J jStar level span
  let path := decodedPathOfTrace (j - jStar) (construction.label η).val
  have hSize : (directFinalSummaryPathWords W level (j - jStar) path).length =
      directFinalSummaryPreorderWords J jStar level :=
    direct_final_summary_path_words_length (geometryWorkspace_decodedPathOfTrace hc.1
      (construction.label η).val (construction.label η).property)
  have hWs : ws.generator = directSelectorUnitWorkspace j jStar ws.generator.descriptors
      ws.generator.frames ws.generator.stream ws.generator.streamWords := rfl
  by_cases hRoot : level = 0
  · have hLen : (wideRootWorkspaceWords W path).length = directFinalSummaryPreorderWords J jStar level := by
      simpa only [directFinalSummaryPathWords, ite_eq_left hRoot] using hSize
    simpa only [directFinalSummaryGeneratorCode, directFinalSummaryGeneratorTime, ite_eq_left hRoot] using
      direct_tree_root_entry_generator_execBounded construction hc η ν a hx hWs hj hBits hWidth hChildWidth hDegree
        (by simpa only [directFinalSummaryPathWords, ite_eq_left hRoot] using hPath)
        hModuli (hLen.symm ▸ hBounds) hSpace
  · have hBounds' : DirectGeneratorBounds W L j jStar (nodeWorkspaceWords jStar (j - jStar))
      ws.generator.streamWords (directTreeEntryWorkspace ws.preorder ws.moduli ws.generator) := by
      simpa only [directFinalSummaryPreorderWords, ite_eq_right hRoot, Nat.add_zero] using hBounds
    simpa only [directFinalSummaryGeneratorCode, directFinalSummaryGeneratorTime, ite_eq_right hRoot] using
      direct_tree_narrow_entry_generator_execBounded construction hc η ν a hx hWs
        (hNarrow (Nat.pos_of_ne_zero hRoot)) hDegree
        (by simpa only [directFinalSummaryPathWords, ite_eq_right hRoot] using hPath)
        hModuli hBounds' hSpace

abbrev directFinalCoordinateRegisters (level : ℕ) :=
  recursiveSelectorRegisters 7 level + 29 + 96

/-- State shared by all complete coordinate evaluations. The ordinal, mask
and completed record are set by each individual call. -/
structure DirectFinalFieldStatic {N : ℕ} (J jStar level H span W : ℕ)
    (query : Bits N) (reference : ℕ → ℕ) (x : Data (directFinalCoordinateRegisters level)) : Prop where
  oracle :
    let r := recursiveSelectorRegisters 7 level + 29
    let ws := directFinalSummaryWorkspace H J jStar level span
    DirectFinalOracleStatic level J jStar (J - level * jStar) W H span ws.readonlyEnd query reference
      (x.comap (directSelectorUnitOracleBank r))
  generator :
    let gb := directSelectorUnitGeneratorBank (recursiveSelectorRegisters 7 level + 29)
    let ws := directFinalSummaryWorkspace H J jStar level span
    DirectTreeEntryInput (J - level * jStar) jStar (x.regs (gb 2)) (x.regs (gb 3))
      ws.preorder ws.moduli ws.generator (x.comap gb)
  stack :
    x.regs (directSelectorUnitInterpreterBank (recursiveSelectorRegisters 7 level + 29) EntryRegs.stackBase) =
      (directFinalSummaryWorkspace H J jStar level span).stack
  stackFits :
    let ws := directFinalSummaryWorkspace H J jStar level span
    ∀ k < ws.stackWords, Fits W (x.mem (ws.stack + k))

theorem DirectFinalFieldStatic.frame {N J jStar level H span W : ℕ}
    {query : Bits N} {reference : ℕ → ℕ} {x y : Data (directFinalCoordinateRegisters level)}
    (hx : DirectFinalFieldStatic J jStar level H span W query reference x) :
    let r := recursiveSelectorRegisters 7 level + 29
    let ws := directFinalSummaryWorkspace H J jStar level span
    3 + (pack W query).length ≤ ws.readonlyEnd →
    (∀ k, (directFinalProviderRegs level).Fixed k →
      y.regs (directSelectorUnitOracleBank r k) = x.regs (directSelectorUnitOracleBank r k)) →
    (∀ k : Fin 64, k.val < 9 → k ≠ 2 → k ≠ 3 →
      y.regs (directSelectorUnitGeneratorBank r k) = x.regs (directSelectorUnitGeneratorBank r k)) →
    y.regs (directSelectorUnitInterpreterBank r EntryRegs.stackBase) =
      x.regs (directSelectorUnitInterpreterBank r EntryRegs.stackBase) →
    (∀ a < ws.readonlyEnd, y.mem a = x.mem a) →
    (∀ k < ws.stackWords, Fits W (y.mem (ws.stack + k))) →
    DirectFinalFieldStatic J jStar level H span W query reference y := by
  dsimp only
  intro hQuery hOracle hGen hStack hMem hFit
  refine ⟨hx.oracle.frame hQuery hOracle hMem, ?_, hStack.trans hx.stack, hFit⟩
  exact ⟨(hGen 0 (by decide) (by decide) (by decide)).trans hx.generator.bottom_reg,
    (hGen 1 (by decide) (by decide) (by decide)).trans hx.generator.top_reg,
    rfl, rfl,
    (hGen 4 (by decide) (by decide) (by decide)).trans hx.generator.tree_reg,
    (hGen 5 (by decide) (by decide) (by decide)).trans hx.generator.moduli_reg,
    (hGen 6 (by decide) (by decide) (by decide)).trans hx.generator.descriptors_reg,
    (hGen 7 (by decide) (by decide) (by decide)).trans hx.generator.frames_reg,
    (hGen 8 (by decide) (by decide) (by decide)).trans hx.generator.stream_reg⟩


/-- The field evaluator in the direct terminal summary callback. -/
def directFinalCoordinateCode (stages : DirectSelectorStages) (level : ℕ) :
    Code Basis.standard (directFinalCoordinateRegisters level) :=
  directFinalFieldEntryCode (directFinalSummaryGeneratorCode level)
    (directFinalMountedOracleCode stages level) (directFinalProviderRegs level).slots

def directFinalCoordinateTime (n J jStar level : ℕ) (prepTime rowTime : ℕ → ℕ) : ℕ :=
  let j := J - level * jStar
  directSelectorUnitTime j jStar (directFinalSummaryGeneratorTime j jStar level)
    (directFinalEntryOracleTime j (targetLength J jStar (level + 1))
      (directFinalMountedProviderTime n J jStar prepTime rowTime level)) + 1

/-- Copy the ordinal, cutoff mask and completed record before the field call. -/
def directFinalPackedCoordinateCode (stages : DirectSelectorStages) :
    (level : ℕ) → Code Basis.standard (recursiveSelectorRegisters 7 level + 29 + 184)
  | 0 => directRootFinalPackedEvaluateCode directFinalProviderRootRecordLow directFinalProviderStableHigh
      (directFinalSummaryGeneratorCode 0) (directFinalMountedOracleCode stages 0) (directFinalProviderRegs 0).slots
  | d + 1 => directNonrootFinalPackedEvaluateCode (directFinalProviderNonrootRecord d)
      (directFinalSummaryGeneratorCode (d + 1)) (directFinalMountedOracleCode stages (d + 1))
      (directFinalProviderRegs (d + 1)).slots

def directFinalPackedCoordinateTime (n J jStar level : ℕ) (prepTime rowTime : ℕ → ℕ) : ℕ :=
  (if level = 0 then 5 else 4) + directFinalCoordinateTime n J jStar level prepTime rowTime

private theorem direct_final_record_word_lt {level base width a : ℕ}
    (ha : (directFinalOracleRecordLayout level base).UsesWord width a) : a < base + width := by
  cases level with
  | zero => exact False.elim ha
  | succ d => exact ha.2

set_option maxHeartbeats 1300000 in
open Classical in
/-- Evaluate one coordinate, preserving both the fixed fields of the next call and
all memory outside the declared summary scratch. -/
theorem direct_final_coordinate_execBounded
    {n t jStar W B T : ℕ} {b : Fin (t + 1)}
    (stages : DirectSelectorStages) (prepTime rowTime : ℕ → ℕ)
    (hStar : 1 ≤ jStar) (hAdm : DirectWideAdmission n t jStar W B T b)
    (hb : DirectFinalSummaryBounds n t jStar W B b) (reference : ℕ → ℕ) :
    let J := firstTreeStage n
    let level := serverLeafLevel t b
    let j := J - level * jStar
    let H := answerLeafScratchBase .direct W n jStar level
    let span := n / answerScratchSliceCount (Nat.clog 2 (t + 1))
    let ws := directFinalSummaryWorkspace H J jStar level span
    let r := recursiveSelectorRegisters 7 level + 29
    ∀ (u : TaskAt n J jStar level j) (κ : u.I) (query : Bits (targetLength J jStar (level + 1)))
      {labels : TruncationLabels j jStar} {construction : TruncationConstruction labels}
      {data : TruncationData labels} {ψ : StageField j →ₗ[F2] F2}
      {S : BlockSummaryFamily u.Alphabet labels} {layout : BlockSummaryLayout u.Alphabet jStar},
    construction.Valid → construction.MatchesData data ψ → IsSummaryLayout data S layout →
    ∀ (p : TabulationPair u.Alphabet labels) (ν : Fin (truncationBlocks j jStar))
      (c : TableCoordinate u.Alphabet (lagrangeQueryDictionary jStar)) (z : Fin (lagrangeWidth j) → u.Alphabet)
      (x : Data (directFinalCoordinateRegisters level)),
    (fun i : (labels.path p.1).sharedPositions => z i) = p.2 →
    (fun i : c.1.val => z ((labels.path p.1).terminalEmbedding ν i)) = c.2 →
    DirectFinalFieldStatic J jStar level H span W query reference x →
    x.regs (directSelectorUnitGeneratorBank r 2) = ν.val →
    x.regs (directSelectorUnitGeneratorBank r 3) = entryMask c.1.val →
    DirectParentRecordAt W B u.letterCoord z (directFinalOracleRecordLayout level ws.pairs)
      (x.comap (directSelectorUnitOracleBank r)) →
    (∀ mem, (∀ a < ws.readonlyEnd, mem a = reference a) →
      DirectCanonicalSelectorProvider stages prepTime rowTime u κ W B H span mem) →
    (∀ k, level = k + 1 → ∀ i,
      (stages.prepare k).Preserves ((recursiveSelectorProviderSlots 7 (k + 1)).global i)) →
    (stages.code level).Preserves (directFinalProviderRecordReg level) →
    lagrangeWidth (j - 1) ≤ W →
    Block.HoldsList ws.preorder
      (directFinalSummaryPathWords W level (j - jStar)
        (decodedPathOfTrace (j - jStar) (construction.label p.1).val)) reference →
    EntryModuliAt ws.moduli j reference →
    8 * (entryStream (pathEntryPlan construction p.1 ν c.1.val) 0).length ≤ ws.generator.streamWords →
    let Y := u.task.maskedTable u.arity_le u.diamond (lagrangeQueryDictionary j) κ
      (fun s => query (u.queryCoord s))
    ∃ y, ExecBounded W B (directFinalCoordinateCode stages level) x y
        (directFinalCoordinateTime n J jStar level prepTime rowTime) ∧
      y.regs (selectorUnitInterpreterBank (r + 14) EntryRegs.result) =
        stageWord jStar (summaryEntry u.diamond data p ν c Y) ∧
      DirectFinalFieldStatic J jStar level H span W query reference y ∧
      FrameWords x y ws.pairs ws.scratchWords := by
  let J := firstTreeStage n
  let level := serverLeafLevel t b
  let j := J - level * jStar
  let H := answerLeafScratchBase .direct W n jStar level
  let span := n / answerScratchSliceCount (Nat.clog 2 (t + 1))
  let ws := directFinalSummaryWorkspace H J jStar level span
  let r := recursiveSelectorRegisters 7 level + 29
  let g := ws.generator
  let base := canonicalSelectorProviderBase H span
  let words := canonicalSelectorProviderSpan span level
  change ∀ (u : TaskAt n J jStar level j) (κ : u.I) (query : Bits (targetLength J jStar (level + 1))), _
  intro u κ query labels construction data ψ S layout hc hd hs p ν c z x hzShare hzActive hx hOrdinal hMask hRecord
    hProvider hPrepare hNativeRecord hChildWidth hSource hModuli hSpace
  have hWs : ws.Valid j jStar base words B := hb.workspace
  have hQ := direct_final_query_bounds hAdm query
  have hQueryEnd : 3 + (pack W query).length ≤ ws.readonlyEnd :=
    hQ.2.2.trans (by change H ≤ H + 3 * span; omega)
  have hRecordEnd : ws.pairs + lagrangeWidth j ≤ g.descriptors :=
    (Nat.add_le_add_left (by omega : lagrangeWidth j ≤ 2 * (lagrangeWidth jStar + lagrangeWidth j)) _).trans
      hWs.pairsEnd
  have hRecordAddress (a : ℕ) (ha : (directFinalOracleRecordLayout level ws.pairs).UsesWord (lagrangeWidth j) a) :
      a < ws.pairs + lagrangeWidth j := direct_final_record_word_lt ha
  have hRecordStack : ∀ a, (directFinalOracleRecordLayout level ws.pairs).UsesWord (lagrangeWidth j) a →
      a < ws.stack := fun a ha => (hRecordAddress a ha).trans_le
        (hRecordEnd.trans (hWs.descriptors_le_frames.trans (hWs.frames_le_stream.trans hWs.stream_le_stack)))
  have hRecordBase := fun a ha => (hRecordStack a ha).trans_le hWs.stack_le_oracle
  let invariant := DirectFinalOracleReady u W B H span ws.readonlyEnd ws.pairs query reference z
  have hOracle := direct_final_mounted_oracle_specBounded (cap := 2 * (jStar + (j - jStar)) ^ 2)
    (stackWords := ws.stackWords)
    stages prepTime rowTime u κ query reference z hProvider hPrepare hNativeRecord hb.parent_width
    (fun h => (hb.descendant_width h).le)
    (Or.inr (hRecordEnd.trans (hWs.descriptors_le_frames.trans (hWs.frames_le_stream.trans
      (hWs.stream_le_stack.trans hWs.stack_le_oracle))))) hQ.1 hQ.2.1 hQueryEnd hWs.readonly_le_stack
    (hWs.readonly_le_stack.trans hWs.stack_le_oracle) hRecordStack hRecordBase
  have hBounds : DirectGeneratorBounds W B j jStar (directFinalSummaryPreorderWords J jStar level)
      g.streamWords (directTreeEntryWorkspace ws.preorder ws.moduli g) := hb.generator
  have hGenInput : DirectTreeEntryInput j jStar ν.val (entryMask c.1.val)
      ws.preorder ws.moduli g (x.comap (directSelectorUnitGeneratorBank r)) := by
    simpa only [hOrdinal, hMask] using hx.generator
  have hPath : Block.HoldsList ws.preorder
      (directFinalSummaryPathWords W level (j - jStar)
        (decodedPathOfTrace (j - jStar) (construction.label p.1).val)) x.mem := by
    apply hSource.frame
    intro a _ ha
    apply hx.oracle.memory
    have hLen := direct_final_summary_path_words_length (W := W) (level := level)
      (geometryWorkspace_decodedPathOfTrace hc.1 (construction.label p.1).val (construction.label p.1).property)
    rw [hLen] at ha
    exact ha.trans_le (hb.preorder_end.trans ((show ws.moduli ≤ ws.moduli + j + 1 by omega).trans hWs.moduliEnd))
  have hMod : EntryModuliAt ws.moduli j x.mem := by
    intro k hk
    have ha : ws.moduli + k < ws.readonlyEnd := (Nat.add_lt_add_left (Nat.lt_succ_of_le hk) _).trans_le
      (by simpa only [Nat.succ_eq_add_one, ← Nat.add_assoc] using hWs.moduliEnd)
    exact (hx.oracle.memory _ ha).trans (hModuli k hk)
  have hGen := direct_final_summary_generate construction hc p.1 ν c.1.val _ hGenInput hb.stage hb.stage_bits
    hb.parent_width hChildWidth hb.descendant_width hb.degree.le hPath hMod hBounds hSpace
  have hStackWords : 2 * ((j - jStar) + loweringCount jStar (j - jStar)) + 1 ≤ ws.stackWords := by
    change _ ≤ canonicalSelectorStackWords jStar (j - jStar)
    rw [canonical_selector_stack_words_eq]
  have hStackBound : ws.stack + ws.stackWords ≤ B :=
    hWs.stackEnd.trans (hWs.oracle_le_scratchEnd.trans hWs.bound)
  have hGenFrame (a : ℕ) (ha : a < g.descriptors) {x' y' : Data r}
      (h : SelectorUnitEntryGenFrame g x' y') : y'.mem a = x'.mem a :=
    h a (.inl ha) (.inl (ha.trans_le hWs.descriptors_le_frames))
      (.inl (ha.trans_le (hWs.descriptors_le_frames.trans hWs.frames_le_stream)))
  have hInvGen (x' y' : Data r) (h : invariant x') (hRegs : y'.regs = x'.regs)
      (hFrame : SelectorUnitEntryGenFrame g x' y') : invariant y' :=
    h.frame hQueryEnd (fun i _ => congrFun hRegs i)
      (fun a ha => hGenFrame a (ha.trans_le (hWs.readonly_le_pairs.trans hWs.pairs_le_descriptors)) hFrame)
      (fun a ha => hGenFrame a ((hRecordAddress a ha).trans_le hRecordEnd) hFrame)
  have hStreamEnd : g.stream + 8 * (entryStream (pathEntryPlan construction p.1 ν c.1.val) 0).length ≤
      ws.stack := (Nat.add_le_add_left hSpace _).trans hWs.streamEnd
  obtain ⟨y, hy, hyValue, hyInv, hyGen, hyStack, hyFit, hyMem⟩ :=
    direct_final_field_entry_execBounded hc hd hs u.diamond p ν c _ z hzShare hzActive hGen
      hx.generator.stream_reg hx.stack hStar (direct_entry_oracle_stage_cast construction.stage_eq hOracle)
      (construction.stage_eq.symm ▸ hb.degree) hStackWords hb.stack_fit hStackBound (.inr hWs.stackEnd)
      hx.stackFits (.inl (hWs.descriptorsEnd.trans (hWs.frames_le_stream.trans hWs.stream_le_stack)))
      (.inl (hWs.framesEnd.trans hWs.stream_le_stack)) (.inl hWs.streamEnd) hSpace
      (.inr (hStreamEnd.trans hWs.stack_le_oracle)) ⟨hx.oracle, hRecord⟩ hInvGen
  refine ⟨y, hy, hyValue, ⟨hyInv.1, ?_, hyStack, hyFit⟩, ?_⟩
  · exact ⟨(hyGen 0 (by decide)).trans hx.generator.bottom_reg,
      (hyGen 1 (by decide)).trans hx.generator.top_reg, rfl, rfl,
      (hyGen 4 (by decide)).trans hx.generator.tree_reg,
      (hyGen 5 (by decide)).trans hx.generator.moduli_reg,
      (hyGen 6 (by decide)).trans hx.generator.descriptors_reg,
      (hyGen 7 (by decide)).trans hx.generator.frames_reg,
      (hyGen 8 (by decide)).trans hx.generator.stream_reg⟩
  · intro a ha
    have hOut (s w : ℕ) (hStart : ws.pairs ≤ s) (hEnd : s + w ≤ ws.scratchEnd) : OutsideWords s w a :=
      ha.imp (fun h => h.trans_le hStart) (fun h => hEnd.trans (hWs.scratch_eq ▸ h))
    apply hyMem a
    · exact hOut _ _ hWs.pairs_le_descriptors (hWs.descriptorsEnd.trans
        (hWs.frames_le_stream.trans (hWs.stream_le_stack.trans (hWs.stack_le_oracle.trans hWs.oracle_le_scratchEnd))))
    · exact hOut _ _ (hWs.pairs_le_descriptors.trans hWs.descriptors_le_frames)
        (hWs.framesEnd.trans (hWs.stream_le_stack.trans (hWs.stack_le_oracle.trans hWs.oracle_le_scratchEnd)))
    · exact hOut _ _ (hWs.pairs_le_descriptors.trans (hWs.descriptors_le_frames.trans hWs.frames_le_stream))
        (hWs.streamEnd.trans (hWs.stack_le_oracle.trans hWs.oracle_le_scratchEnd))
    · exact hOut _ _ (hWs.pairs_le_descriptors.trans (hWs.descriptors_le_frames.trans
        (hWs.frames_le_stream.trans hWs.stream_le_stack))) (hWs.stackEnd.trans hWs.oracle_le_scratchEnd)
    · exact hOut _ _ hWs.pairs_le_oracle hWs.oracleEnd

end DesignPIR.Lib.RTreeTime
