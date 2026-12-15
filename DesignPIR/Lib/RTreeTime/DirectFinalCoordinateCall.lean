import DesignPIR.Lib.RTreeTime.DirectFinalPackedCoordinate
import DesignPIR.Lib.RTreeTime.DirectFinalSummarySweep
import DesignPIR.Lib.RTreeTime.DirectNonrootSummary

/-! Couple the fixed terminal-coordinate preparation with the exact field evaluator. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit RAddr RTwoTime Summaries SummariesAlt Tables TreeBuild TreeServers

open private finalTerminalBranchZero from DesignPIR.Lib.TreeServers.FinalTerminalSummaryPreparation
open private DirectRootCoordinateStatic.frame from DesignPIR.Lib.RTreeTime.DirectFinalSummary

set_option autoImplicit false

/-- The field evaluator and the coordinate preparation have disjoint static registers. -/
structure DirectFinalSweepReady {N : ℕ} (J jStar level H span W : ℕ)
    (query : Bits N) (reference : ℕ → ℕ) (coordinate : Data 87 → Prop)
    (x : Data (directFinalPackedCoordinatesRegisters level)) : Prop where
  field : DirectFinalFieldStatic J jStar level H span W query reference
    (x.comap (directFinalPackedCoordinateEntryBank level))
  preparation : coordinate (x.comap (directFinalPackedCoordinatePrepBank level))

/-- Initialization gives the complete ready state for the selected coordinate loop. -/
theorem DirectFinalSummaryInitAt.sweepReady {r level J jStar H span W : ℕ}
    {native : Fin (directFinalSummaryOracleRegisters level + 194) → Fin r}
    {query : Bits (targetLength J jStar (level + 1))} {coordinate : Data 87 → Prop} {x y : Data r}
    (h : DirectFinalSummaryInitAt (W := W) (H := H) (stride := span) native query coordinate x y)
    (hStack : let ws := directFinalSummaryWorkspace H J jStar level span
      ∀ k < ws.stackWords, Fits W (x.mem (ws.stack + k))) :
    DirectFinalSweepReady J jStar level H span W query x.mem coordinate
      (y.comap (directFinalSummaryCallbackBank native)) := by
  exact ⟨⟨⟨h.selector.registers, h.width, h.cap, h.query, fun a _ => congrFun h.mem a⟩,
    ⟨h.generator.bottom_reg, h.generator.top_reg, rfl, rfl,
      h.generator.tree_reg, h.generator.moduli_reg, h.generator.descriptors_reg, h.generator.frames_reg,
      h.generator.stream_reg⟩, h.stack, h.mem.symm ▸ hStack⟩, h.coordinate⟩

/-- Clearing the interpreter stack preserves the installed callback and the
packed query as long as its retained prefix and callback registers are framed. -/
theorem DirectFinalSummaryInitAt.sweepReady_after_stack_clear {r level J jStar H span W : ℕ}
    {native : Fin (directFinalSummaryOracleRegisters level + 194) → Fin r}
    {query : Bits (targetLength J jStar (level + 1))} {coordinate : Data 87 → Prop} {x y z : Data r}
    (h : DirectFinalSummaryInitAt (W := W) (H := H) (stride := span) native query coordinate x y)
    (hCoordinate : ∀ a b : Data 87, coordinate a → b.regs = a.regs → coordinate b)
    (hRegs : ∀ k, z.regs (directFinalSummaryCallbackBank native k) = y.regs (directFinalSummaryCallbackBank native k))
    (hMem : let ws := directFinalSummaryWorkspace H J jStar level span
      ∀ a < ws.readonlyEnd, z.mem a = y.mem a)
    (hQueryEnd : 3 + (pack W query).length ≤ (directFinalSummaryWorkspace H J jStar level span).readonlyEnd)
    (hStack : let ws := directFinalSummaryWorkspace H J jStar level span
      ∀ k < ws.stackWords, Fits W (z.mem (ws.stack + k))) :
    DirectFinalSweepReady J jStar level H span W query x.mem coordinate
      (z.comap (directFinalSummaryCallbackBank native)) := by
  exact ⟨⟨⟨fun i => (hRegs _).trans (h.selector.registers i),
    (hRegs _).trans h.width, (hRegs _).trans h.cap,
    h.query.frame_below (hRegs _) (hRegs _) hQueryEnd hMem,
    fun a ha => (hMem a ha).trans (congrFun h.mem a)⟩,
    ⟨(hRegs _).trans h.generator.bottom_reg, (hRegs _).trans h.generator.top_reg, rfl, rfl,
      (hRegs _).trans h.generator.tree_reg, (hRegs _).trans h.generator.moduli_reg,
      (hRegs _).trans h.generator.descriptors_reg, (hRegs _).trans h.generator.frames_reg,
      (hRegs _).trans h.generator.stream_reg⟩, (hRegs _).trans h.stack, hStack⟩,
    hCoordinate _ _ h.coordinate (funext fun k => hRegs _)⟩

private theorem final_sweep_memory_frame {N J jStar level H span W : ℕ}
    {query : Bits N} {ref : ℕ → ℕ} {coord : Data 87 → Prop}
    {x y : Data (directFinalPackedCoordinatesRegisters level)}
    (hx : DirectFinalSweepReady J jStar level H span W query ref coord x)
    (hy : coord (y.comap (directFinalPackedCoordinatePrepBank level))) :
    let ws := directFinalSummaryWorkspace H J jStar level span
    3 + (pack W query).length ≤ ws.readonlyEnd →
    (∀ k, y.regs (directFinalPackedCoordinateEntryBank level k) =
      x.regs (directFinalPackedCoordinateEntryBank level k)) →
    (∀ a < ws.readonlyEnd, y.mem a = x.mem a) →
    (∀ k < ws.stackWords, y.mem (ws.stack + k) = x.mem (ws.stack + k)) →
    DirectFinalSweepReady J jStar level H span W query ref coord y := by
  dsimp only
  intro hQuery hEntry hRead hStack
  exact ⟨hx.field.frame hQuery (fun k _ => hEntry _) (fun k _ _ _ => hEntry _) (hEntry _) hRead
    (fun k hk => (hStack k hk).symm ▸ hx.field.stackFits k hk), hy⟩

private theorem final_sweep_prep_ne_entry (level : ℕ) (i : Fin 87)
    (k : Fin (directFinalCoordinateRegisters level)) :
    directFinalPackedCoordinatePrepBank level i ≠ directFinalPackedCoordinateEntryBank level k := by
  intro h
  have hv := congrArg Fin.val h
  change directFinalCoordinateRegisters level + i.val = k.val at hv
  have := k.isLt
  omega

private theorem final_sweep_prep_inj (level : ℕ) : (directFinalPackedCoordinatePrepBank level).Injective := by
  intro i k h
  have hv := congrArg Fin.val h
  change directFinalCoordinateRegisters level + i.val = directFinalCoordinateRegisters level + k.val at hv
  exact Fin.ext (by omega)

private theorem final_sweep_prep_sets {level : ℕ} {x : Data (directFinalPackedCoordinatesRegisters level)}
    (terminal ordinal : ℕ) (k : Fin 87) (h1 : k ≠ 1) (h17 : k ≠ 17) :
    let r := recursiveSelectorRegisters 7 level + 29 + 14
    let slots := finalTerminalPackedSummarySlots r
    (((x.set slots.terminal terminal).set slots.coordinate ordinal).comap
      (directFinalPackedCoordinatePrepBank level)).regs k = (x.comap (directFinalPackedCoordinatePrepBank level)).regs k :=
  (Data.set_regs_of_ne ((final_sweep_prep_inj level).ne h17) _).trans
    (Data.set_regs_of_ne ((final_sweep_prep_inj level).ne h1) _)

private theorem final_sweep_zero_result_ready {N J jStar level H span W : ℕ} {query : Bits N}
    {ref : ℕ → ℕ} {coord : Data 87 → Prop} {x : Data (directFinalPackedCoordinatesRegisters level)}
    (hx : DirectFinalSweepReady J jStar level H span W query ref coord x)
    (hq : 3 + (pack W query).length ≤ (directFinalSummaryWorkspace H J jStar level span).readonlyEnd) :
    let r := recursiveSelectorRegisters 7 level + 29 + 14
    DirectFinalSweepReady J jStar level H span W query ref coord (x.set (finalTerminalBranchZero r) 0) ∧
      DirectFinalSweepReady J jStar level H span W query ref coord
        ((x.set (finalTerminalBranchZero r) 0).set (finalTerminalPackedSummarySlots r).result 0) := by
  let r := recursiveSelectorRegisters 7 level + 29
  let zero := finalTerminalBranchZero (r + 14)
  let out := (finalTerminalPackedSummarySlots (r + 14)).result
  let entry := directFinalPackedCoordinateEntryBank level
  let prep := directFinalPackedCoordinatePrepBank level
  let a := x.set zero 0
  let b := a.set out 0
  have hZero (k : Fin (directFinalPackedCoordinatesRegisters level)) (hk : k.val < r + 183) : k ≠ zero := by
    intro hk'
    have hv : k.val = r + 183 := congrArg Fin.val hk'
    omega
  have hBefore (k : Fin (r + 96)) : entry k ≠ zero := hZero _
    (by change k.val < r + 183; have := k.isLt; omega)
  have hPrep (k : Fin 87) : prep k ≠ zero :=
    hZero _ (by change r + 96 + k.val < r + 183; have := k.isLt; omega)
  have haPrep : a.comap prep = x.comap prep :=
    Data.comap_set_of_forall_ne _ _ _ hPrep
  have ha := final_sweep_memory_frame hx (haPrep.symm ▸ hx.preparation) hq
    (fun k => Data.set_regs_of_ne (hBefore k) _) (fun _ _ => rfl) (fun _ _ => rfl)
  have hbPrep : b.comap prep = a.comap prep :=
    Data.comap_set_of_forall_ne _ _ _ (fun k => final_sweep_prep_ne_entry level k _)
  have hResult (k : Fin (directFinalCoordinateRegisters level)) (hk : k.val ≠ 53) : entry k ≠ out :=
    fun h => hk (congrArg Fin.val h)
  have hbField : DirectFinalFieldStatic J jStar level H span W query ref (b.comap entry) := by
    apply ha.field.frame hq
    · intro i _
      exact Data.set_regs_of_ne (hResult (directSelectorUnitOracleBank r i) (by
        change 32 + i.val + 64 ≠ 53
        omega)) 0
    · intro k hk _ _
      exact Data.set_regs_of_ne (hResult _ (by change k.val ≠ 53; omega)) 0
    · exact Data.set_regs_of_ne (hResult (directSelectorUnitInterpreterBank r EntryRegs.stackBase) (by change 66 ≠ 53; decide)) 0
    · intro _ _
      rfl
    · exact ha.field.stackFits
  exact ⟨ha, hbField, hbPrep.symm ▸ ha.preparation⟩

private theorem final_sweep_store_ready {N J jStar level H span W p word : ℕ}
    {query : Bits N} {ref : ℕ → ℕ} {coord : Data 87 → Prop}
    {x : Data (directFinalPackedCoordinatesRegisters level)}
    (hx : DirectFinalSweepReady J jStar level H span W query ref coord x)
    (hq : 3 + (pack W query).length ≤ (directFinalSummaryWorkspace H J jStar level span).readonlyEnd)
    (hCoord : ∀ a b : Data 87, coord a → b.regs = a.regs → coord b)
    (hRead : (directFinalSummaryWorkspace H J jStar level span).readonlyEnd ≤ p)
    (hStack : p < (directFinalSummaryWorkspace H J jStar level span).stack) :
    DirectFinalSweepReady J jStar level H span W query ref coord (x.write p word) :=
  final_sweep_memory_frame hx (hCoord _ _ hx.preparation rfl) hq (fun _ => rfl)
    (fun _ ha => Data.write_mem_of_ne (ha.trans_le hRead).ne _)
    (fun k _ => Data.write_mem_of_ne (hStack.trans_le (Nat.le_add_right _ k)).ne.symm _)

/-- A generated field call on a completed record, with no assumptions on its
unused scratch registers. -/
def DirectFinalFieldAction {Alphabet : Type} [Fintype Alphabet] {m N j : ℕ}
    (n J jStar level H span W L : ℕ) (stages : DirectSelectorStages) (prepTime rowTime : ℕ → ℕ)
    {labels : TruncationLabels j jStar} (data : TruncationData labels)
    (diamond : Alphabet) (letter : Alphabet ≃ Fin (2 ^ m)) (p : TabulationPair Alphabet labels)
    (Y : TableFamily Alphabet (lagrangeQueryDictionary j))
    (query : Bits N) (reference : ℕ → ℕ) : Prop :=
  let r := recursiveSelectorRegisters 7 level + 29
  let ws := directFinalSummaryWorkspace H J jStar level span
  ∀ (ν : Fin (truncationBlocks j jStar)) (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar))
    (z : Fin (lagrangeWidth j) → Alphabet) (x : Data (directFinalCoordinateRegisters level)),
    (fun i : (labels.path p.1).sharedPositions => z i) = p.2 →
    (fun i : c.1.val => z ((labels.path p.1).terminalEmbedding ν i)) = c.2 →
    DirectFinalFieldStatic J jStar level H span W query reference x →
    x.regs (directSelectorUnitGeneratorBank r 2) = ν.val →
    x.regs (directSelectorUnitGeneratorBank r 3) = entryMask c.1.val →
    DirectParentRecordAt W L letter z (directFinalOracleRecordLayout level ws.pairs)
      (x.comap (directSelectorUnitOracleBank r)) →
    ∃ y, ExecBounded W L (directFinalCoordinateCode stages level) x y
        (directFinalCoordinateTime n J jStar level prepTime rowTime) ∧
      y.regs (selectorUnitInterpreterBank (r + 14) EntryRegs.result) = stageWord jStar (summaryEntry diamond data p ν c Y) ∧
      DirectFinalFieldStatic J jStar level H span W query reference y ∧
      FrameWords x y ws.pairs ws.scratchWords

private theorem directFinalPackedAction {Alphabet : Type} [Fintype Alphabet] {m N n J jStar level H span W L j : ℕ}
    {stages : DirectSelectorStages} {prepTime rowTime : ℕ → ℕ}
    {labels : TruncationLabels j jStar} {data : TruncationData labels}
    {diamond : Alphabet} {letter : Alphabet ≃ Fin (2 ^ m)} {p : TabulationPair Alphabet labels}
    {Y : TableFamily Alphabet (lagrangeQueryDictionary j)}
    {query : Bits N} {reference : ℕ → ℕ} {coord : Data 87 → Prop}
    (hCoord : ∀ a b : Data 87, coord a → b.regs = a.regs → coord b)
    (hAction : DirectFinalFieldAction n J jStar level H span W L stages prepTime rowTime data diamond letter p
      Y query reference) :
    let ws := directFinalSummaryWorkspace H J jStar level span
    let prep := directFinalPackedCoordinatePrepBank level
    let slots := finalTerminalPackedSummarySlots (recursiveSelectorRegisters 7 level + 29 + 14)
    ∀ (x : Data (directFinalPackedCoordinatesRegisters level)) (ν : Fin (truncationBlocks j jStar))
      (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar)) (z : Fin (lagrangeWidth j) → Alphabet),
    DirectFinalSweepReady J jStar level H span W query reference coord x →
    x.regs (prep 1) = ν.val → x.regs (prep 13) = entryMask c.1.val →
    DirectParentRecordAt W L letter z (directFinalCompletedRecordLayout level ws.pairs) (x.comap prep) →
    (fun i : (labels.path p.1).sharedPositions => z i) = p.2 →
    (fun i : c.1.val => z ((labels.path p.1).terminalEmbedding ν i)) = c.2 →
    ∃ y, ExecBounded W L (directFinalPackedCoordinateCode stages level) x y
        (directFinalPackedCoordinateTime n J jStar level prepTime rowTime) ∧
      y.regs slots.result = stageWord jStar (summaryEntry diamond data p ν c Y) ∧
      DirectFinalSweepReady J jStar level H span W query reference coord y ∧
      FrameWords x y ws.pairs ws.scratchWords := by
  dsimp only
  intro x ν c z hx hOrdinal hMask hRecord hShared hActive
  obtain ⟨y, hy, hyValue, hyField, hyMem, hyPrep, _⟩ :=
    direct_final_packed_coordinate_execBounded stages prepTime rowTime letter z x ν.val (entryMask c.1.val)
      (stageWord jStar (summaryEntry diamond data p ν c Y)) hx.field hOrdinal hMask hRecord
      (fun a ha hν hMask hRecord => hAction ν c z a hShared hActive ha hν hMask hRecord)
  exact ⟨y, hy, hyValue, ⟨hyField, hCoord _ _ hx.preparation (funext hyPrep)⟩, hyMem⟩

private theorem directNonrootCoordinateAt_frame {j jStar m geom base mask word : ℕ} {x y : Data 87}
    (hx : DirectNonrootCoordinatePrepareAt j jStar m geom base mask word x)
    (h : ∀ k : Fin 87, k.val ∈ [0, 2, 3, 38, 39, 41, 42, 56] → y.regs k = x.regs k) :
    DirectNonrootCoordinatePrepareAt j jStar m geom base mask word y :=
  ⟨(h 0 (by decide)).trans hx.geometry, (h 2 (by decide)).trans hx.terminalCount,
    (h 3 (by decide)).trans hx.terminalWidth, (h 38 (by decide)).trans hx.parentWidth,
    (h 39 (by decide)).trans hx.letterWidth, (h 41 (by decide)).trans hx.sharedMask_eq,
    (h 42 (by decide)).trans hx.sharedWord_eq, (h 56 (by decide)).trans hx.recordBase⟩

private theorem final_sweep_geometry {N J jStar level H span W j : ℕ} {query : Bits N}
    {reference : ℕ → ℕ} {coord : Data 87 → Prop} {words : List ℕ}
    {x : Data (directFinalPackedCoordinatesRegisters level)}
    (hx : DirectFinalSweepReady J jStar level H span W query reference coord x)
    (hReference : Block.HoldsList (directFinalSummaryWorkspace H J jStar level span).geometry words reference)
    (hSize : words.length ≤ truncationBlocks j jStar + truncationBlocks j jStar * lagrangeWidth jStar)
    (hBound : let ws := directFinalSummaryWorkspace H J jStar level span
      ws.geometry + truncationBlocks j jStar + truncationBlocks j jStar * lagrangeWidth jStar ≤ ws.readonlyEnd) :
    Block.HoldsList (directFinalSummaryWorkspace H J jStar level span).geometry words x.mem := by
  apply hReference.frame
  intro a _ ha
  exact hx.field.oracle.memory a (ha.trans_le (by omega))

set_option maxHeartbeats 700000 in
/-- A root coordinate uses the two split record words and the wide evaluator. -/
theorem direct_final_root_coordinate_call {n J jStar H span W L N depth j : ℕ}
    {labels : TruncationLabels j jStar}
    (construction : TruncationConstruction labels) (hc : construction.Valid)
    (p : TabulationPair F2 labels) (diamond : F2) (data : TruncationData labels)
    (Y : TableFamily F2 (lagrangeQueryDictionary j))
    (stages : DirectSelectorStages) (prepTime rowTime : ℕ → ℕ) (query : Bits N) (reference : ℕ → ℕ) :
    let r := recursiveSelectorRegisters 7 0 + 29 + 14
    let ws := directFinalSummaryWorkspace H J jStar 0 span
    let coord := TwoBuild.tableCoord (lagrangeQueryDictionary jStar)
      (TwoBuild.binaryLetter.trans (finCongr ((Fintype.card_congr TwoBuild.binaryLetter).trans (Fintype.card_fin _)).symm))
    let prep := directFinalPackedCoordinatePrepBank 0
    let ready := DirectFinalSweepReady J jStar 0 H span W query reference (DirectRootCoordinateStatic p W ws.geometry)
    3 + (pack W query).length ≤ ws.readonlyEnd →
    ws.Valid j jStar (canonicalSelectorProviderBase H span) (canonicalSelectorProviderSpan span 0) L →
    0 < W → Fits W (stageFieldDegree jStar) → Fits W (2 ^ depth) →
    lagrangeWidth jStar ≤ W → lagrangeWidth j ≤ 2 * W →
    Fits W (ws.geometry + truncationBlocks j jStar + truncationBlocks j jStar * lagrangeWidth jStar) →
    Block.HoldsList ws.geometry
      ((decodedPathOfTrace (j - jStar) (construction.label p.1).val).geometryWords jStar) reference →
    (∀ i : Fin (Fintype.card (TableCoordinate F2 (lagrangeQueryDictionary jStar))),
      stageFieldDegree jStar * i.val < 2 ^ depth) →
    DirectFinalFieldAction (m := 1) n J jStar 0 H span W L stages prepTime rowTime data diamond TwoBuild.binaryLetter p
      Y query reference →
    FinalTerminalCoordinateCall (W := W) (L := L) (base := ws.summaries) (scratch := ws.pairs)
      (scratchWords := ws.scratchWords) (prepTime := directRootCoordinatePrepareTime jStar depth)
      (evalTime := directFinalPackedCoordinateTime n J jStar 0 prepTime rowTime)
      p ((directRootCoordinatePrepareCode jStar depth).rename prep) (directFinalPackedCoordinateCode stages 0)
      (finalTerminalPackedSummarySlots r) (prep 67) (finalTerminalBranchZero r) coord diamond data Y ready := by
  dsimp only
  intro hQuery hWs hW hDegree hDepth hWidth hParent hGeomFit hGeometry hOrdinal hAction
  let ws := directFinalSummaryWorkspace H J jStar 0 span
  let coord := DirectRootCoordinateStatic p W ws.geometry
  have hCoord (a b : Data 87) (ha : coord a) (hRegs : b.regs = a.regs) : coord b :=
    DirectRootCoordinateStatic.frame ha fun k _ => congrFun hRegs k
  have hShape := geometryWorkspace_decodedPathOfTrace hc.1 (construction.label p.1).val
    (construction.label p.1).property
  refine direct_root_packed_coordinate_call construction hc p diamond data Y
    (DirectFinalSweepReady J jStar 0 H span W query reference coord) _ hW hDegree hDepth hWidth hParent hGeomFit
    (hWs.geometryEnd.trans (hWs.readonly_le_stack.trans (hWs.stack_le_oracle.trans
      (hWs.oracle_le_scratchEnd.trans hWs.bound)))) ?_ ?_ ?_ (fun _ hx => final_sweep_zero_result_ready hx hQuery)
    hOrdinal ?_ ?_
  · intro x hx
    exact final_sweep_geometry hx hGeometry (by rw [hShape.geometry_length]; exact le_rfl) hWs.geometryEnd
  · intro x hx terminal ordinal
    apply DirectRootCoordinateStatic.frame hx.preparation
    intro k hk
    exact final_sweep_prep_sets terminal ordinal k
      (by intro h; subst k; contradiction)
      (by intro h; subst k; contradiction)
  · intro x a hx ha hMem hRegs
    exact final_sweep_memory_frame hx ha hQuery hRegs (fun _ _ => congrFun hMem _) (fun _ _ => congrFun hMem _)
  · intro x ν c z hx hν hMask hLo hHi hRecord hShared hActive
    exact directFinalPackedAction hCoord hAction x ν c z hx hν hMask ⟨hRecord, hLo, hHi⟩ hShared hActive
  · intro x a v hx hA hAbove _
    exact final_sweep_store_ready hx hQuery hCoord (hWs.summaryStart.trans hA)
      (hAbove.trans_le (hWs.pairsStart.trans (hWs.pairs_le_descriptors.trans
        (hWs.descriptors_le_frames.trans (hWs.frames_le_stream.trans hWs.stream_le_stack)))))

set_option maxHeartbeats 900000 in
/-- A descendant coordinate uses the completed field-letter array and the narrow generator. -/
theorem direct_final_nonroot_coordinate_call {Alphabet : Type} [Fintype Alphabet]
    {n J jStar d H span W L N m depth j : ℕ}
    {labels : TruncationLabels j jStar}
    (construction : TruncationConstruction labels) (hc : construction.Valid)
    (p : TabulationPair Alphabet labels) (diamond : Alphabet) (data : TruncationData labels)
    (Y : TableFamily Alphabet (lagrangeQueryDictionary j))
    (letter : Alphabet ≃ Fin (2 ^ m)) (stages : DirectSelectorStages) (prepTime rowTime : ℕ → ℕ)
    (query : Bits N) (reference : ℕ → ℕ) :
    let level := d + 1
    let r := recursiveSelectorRegisters 7 level + 29 + 14
    let ws := directFinalSummaryWorkspace H J jStar level span
    let coord := TwoBuild.tableCoord (lagrangeQueryDictionary jStar)
      (letter.trans (finCongr ((Fintype.card_congr letter).trans (Fintype.card_fin _)).symm))
    let prep := directFinalPackedCoordinatePrepBank level
    let atCoord := DirectNonrootCoordinatePrepareAt j jStar m ws.geometry ws.pairs
      (recordPositionMask (labels.path p.1).sharedPositions)
      (packedSharedCode letter (labels.path p.1).sharedPositions p.2).val
    let ready := DirectFinalSweepReady J jStar level H span W query reference atCoord
    3 + (pack W query).length ≤ ws.readonlyEnd →
    ws.Valid j jStar (canonicalSelectorProviderBase H span) (canonicalSelectorProviderSpan span level) L →
    Fits W (stageFieldDegree jStar) → Fits W (2 ^ depth) →
    lagrangeWidth jStar ≤ W → lagrangeWidth j ≤ W → m < W → m * lagrangeWidth jStar ≤ W →
    Fits W (packedSharedCode letter (labels.path p.1).sharedPositions p.2).val →
    Fits W (ws.geometry + truncationBlocks j jStar + truncationBlocks j jStar * lagrangeWidth jStar) →
    Fits W (ws.pairs + lagrangeWidth j) →
    (∀ ν, DisjointWords ws.pairs (lagrangeWidth j)
      (terminalSelectorPositionBase ws.geometry j jStar (ν : Fin (truncationBlocks j jStar)).val)
      (lagrangeWidth jStar)) →
    Block.HoldsList ws.geometry
      ((decodedPathOfTrace (j - jStar) (construction.label p.1).val).geometryWords jStar) reference →
    (∀ i : Fin (Fintype.card (TableCoordinate Alphabet (lagrangeQueryDictionary jStar))),
      stageFieldDegree jStar * i.val < 2 ^ depth) →
    DirectFinalFieldAction n J jStar level H span W L stages prepTime rowTime data diamond letter p
      Y query reference →
    FinalTerminalCoordinateCall (W := W) (L := L) (base := ws.summaries) (scratch := ws.pairs)
      (scratchWords := ws.scratchWords) (prepTime := directNonrootCoordinatePrepareTime j jStar depth)
      (evalTime := directFinalPackedCoordinateTime n J jStar level prepTime rowTime)
      p ((directNonrootCoordinatePrepareCode jStar m depth).rename prep) (directFinalPackedCoordinateCode stages level)
      (finalTerminalPackedSummarySlots r) (prep 67) (finalTerminalBranchZero r) coord diamond data Y ready := by
  dsimp only
  intro hQuery hWs hDegree hDepth hWidth hParent hBits hCutBits hSharedFit hGeomFit hRecordFit
    hSep hGeometry hOrdinal hAction
  let level := d + 1
  let ws := directFinalSummaryWorkspace H J jStar level span
  let coord := DirectNonrootCoordinatePrepareAt j jStar m ws.geometry ws.pairs
    (recordPositionMask (labels.path p.1).sharedPositions)
    (packedSharedCode letter (labels.path p.1).sharedPositions p.2).val
  have hCoord (a b : Data 87) (ha : coord a) (hRegs : b.regs = a.regs) : coord b :=
    directNonrootCoordinateAt_frame ha fun k _ => congrFun hRegs k
  have hShape := geometryWorkspace_decodedPathOfTrace hc.1 (construction.label p.1).val
    (construction.label p.1).property
  have hReadStack := hWs.descriptors_le_frames.trans (hWs.frames_le_stream.trans hWs.stream_le_stack)
  have hRecordEnd : ws.pairs + lagrangeWidth j ≤ ws.stack :=
    ((Nat.add_le_add_left (by omega : lagrangeWidth j ≤ 2 * (lagrangeWidth jStar + lagrangeWidth j)) _).trans
      hWs.pairsEnd).trans hReadStack
  have hStackBound : ws.stack ≤ L :=
    hWs.stack_le_oracle.trans (hWs.oracle_le_scratchEnd.trans hWs.bound)
  have hRecordBound := hRecordEnd.trans hStackBound
  refine direct_nonroot_packed_coordinate_call construction hc p _ letter diamond data Y
    (DirectFinalSweepReady J jStar level H span W query reference coord) hGeomFit
    (hWs.geometryEnd.trans (hWs.readonly_le_stack.trans hStackBound)) hRecordFit hRecordBound hSep
    hDegree hDepth hWidth hParent hBits hCutBits hSharedFit
    ⟨le_rfl, hRecordEnd.trans (hWs.stack_le_oracle.trans (hWs.oracle_le_scratchEnd.trans hWs.scratch_eq.ge))⟩
    ?_ ?_ ?_ (fun _ hx => final_sweep_zero_result_ready hx hQuery) hOrdinal ?_ ?_
  · intro x hx
    exact final_sweep_geometry hx hGeometry (by rw [hShape.geometry_length]; exact le_rfl) hWs.geometryEnd
  · intro x hx terminal ordinal
    apply directNonrootCoordinateAt_frame hx.preparation
    intro k hk
    exact final_sweep_prep_sets terminal ordinal k
      (by intro h; subst k; contradiction)
      (by intro h; subst k; contradiction)
  · intro x a hx ha hMem hRegs
    exact final_sweep_memory_frame hx ha hQuery hRegs
      (fun a ha => hMem a (.inl (ha.trans_le hWs.readonly_le_pairs)))
      (fun k _ => hMem _ (.inr (hRecordEnd.trans (Nat.le_add_right _ k))))
  · intro x ν c z hx hν hMask hPointer hRecord hShared hActive
    exact directFinalPackedAction hCoord hAction x ν c z hx hν hMask
      ⟨hPointer, hRecordFit, hRecordBound, hRecord⟩ hShared hActive
  · intro x a v hx hA hAbove _
    exact final_sweep_store_ready hx hQuery hCoord (hWs.summaryStart.trans hA)
      (hAbove.trans_le (hWs.pairsStart.trans (hWs.pairs_le_descriptors.trans hReadStack)))


private theorem direct_record_at_of_letter_cast {Alphabet : Type} {r m m' width W L : ℕ}
    {letter : Alphabet ≃ Fin (2 ^ m)} {z : Fin width → Alphabet} {layout : DirectParentRecordLayout r}
    {x : Data r} (e : m = m')
    (h : DirectParentRecordAt W L (letter.trans (finCongr (congrArg (2 ^ ·) e))) z layout x) :
    DirectParentRecordAt W L letter z layout x := by
  subst m'
  exact h

set_option maxHeartbeats 900000 in
open Classical in
/-- The retained paths and selector provider give the actual coordinate action
used by both arms of the summary loop. -/
theorem direct_final_field_action
    {n t jStar W B T : ℕ} {b : Fin (t + 1)}
    (stages : DirectSelectorStages) (prepTime rowTime : ℕ → ℕ)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (hAdm : DirectWideAdmission n t jStar W B T b) (hb : DirectFinalSummaryBounds n t jStar W B b)
    (reference : ℕ → ℕ) :
    let J := firstTreeStage n
    let level := serverLeafLevel t b
    let H := answerLeafScratchBase .direct W n jStar level
    let span := n / answerScratchSliceCount (Nat.clog 2 (t + 1))
    let ws := directFinalSummaryWorkspace H J jStar level span
    let cfg := configuration tower trunc hStar
    ∀ {j : ℕ} (u : TaskAt n J jStar level j) (hj : jStar < j) (κ : u.I)
      (p : TabulationPair u.Alphabet (cfg.stage j hj).labels) (query : Bits (targetLength J jStar (level + 1))),
    (∀ mem, (∀ a < ws.readonlyEnd, mem a = reference a) →
      DirectCanonicalSelectorProvider stages prepTime rowTime u κ W B H span mem) →
    (∀ k, level = k + 1 → ∀ i,
      (stages.prepare k).Preserves ((recursiveSelectorProviderSlots 7 (k + 1)).global i)) →
    (stages.code level).Preserves (directFinalProviderRecordReg level) →
    lagrangeWidth (j - 1) ≤ W →
    Block.HoldsList ws.preorder
      (directFinalSummaryPathWords W level (j - jStar)
        (decodedPathOfTrace (j - jStar) ((certifiedStage trunc hStar hj).trace.label p.1).val)) reference →
    EntryModuliAt ws.moduli j reference →
    DirectFinalFieldAction n J jStar level H span W B stages prepTime rowTime (cfg.stage j hj).data
      u.diamond (directFinalSummaryLetter u) p
      (u.task.maskedTable u.arity_le u.diamond (lagrangeQueryDictionary j) κ
        (fun s => query (u.queryCoord s))) query reference := by
  dsimp only
  intro j u hj κ p query hProvider hPrepare hRecord hChildWidth hSource hModuli
  have hStage := u.stage_eq
  subst j
  let J := firstTreeStage n
  let level := serverLeafLevel t b
  let j := J - level * jStar
  let cfg := configuration tower trunc hStar
  let stage := certifiedStage trunc hStar hj
  have hSummary := canonical_leaf_summary_layout tower trunc hStar u hj
  have hSize (ν : Fin (truncationBlocks j jStar)) (c : TableCoordinate u.Alphabet (lagrangeQueryDictionary jStar)) :
      8 * (entryStream (pathEntryPlan stage.trace p.1 ν c.1.val) 0).length ≤
        (directLeafFinalSummaryWorkspace n t jStar W b).generator.streamWords :=
    canonical_selector_stream_fits stage.trace p.1 ν c.1.val (hStar.trans hj.le) hj.le
      ((canonical_selector_summary_slot_le (Nat.sub_le ..)).trans hAdm.room.summary)
  intro ν c z s hShared hActive hs hOrdinal hMask hRec
  have hRec' := direct_record_at_of_letter_cast (alphabet_bits_eq J jStar level) hRec
  exact direct_final_coordinate_execBounded stages prepTime rowTime hStar hAdm hb reference u κ query
    stage.trace_valid stage.trace_matches hSummary p ν c z s hShared hActive hs hOrdinal hMask hRec'
    hProvider hPrepare hRecord hChildWidth hSource hModuli (hSize ν c)

end DesignPIR.Lib.RTreeTime
