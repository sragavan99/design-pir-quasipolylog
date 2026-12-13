import DesignPIR.Lib.TreeServers.LeafTerminalProvider

/-! Keep the packed query, terminal geometry, and entry scratch ready between summary calls. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM RamKit Summaries SummariesAlt Tables TreeBuild TreeMain

set_option autoImplicit false

/-- The summary writer owns a separate array and contiguous scratch interval. -/
structure LeafTerminalSummaryWorkspace where
  readonlyEnd : ℕ
  summaries : ℕ
  pairs : ℕ
  geometry : ℕ
  preorder : ℕ
  moduli : ℕ
  generator : SelectorUnitEntryWorkspace
  stack : ℕ
  stackWords : ℕ
  scratchEnd : ℕ

def LeafTerminalSummaryWorkspace.scratchWords (ws : LeafTerminalSummaryWorkspace) : ℕ :=
  ws.scratchEnd - ws.pairs

/-- The coordinate completion, entry generator, stack, and provider use
ordered, disjoint regions of the scratch interval. -/
structure LeafTerminalSummaryWorkspace.Valid (ws : LeafTerminalSummaryWorkspace)
    (j jStar oracleBase oracleWords L : ℕ) : Prop where
  summaryStart : ws.readonlyEnd ≤ ws.summaries
  pairsStart : ws.summaries + truncationBlocks j jStar ≤ ws.pairs
  geometryEnd : ws.geometry + truncationBlocks j jStar +
    truncationBlocks j jStar * lagrangeWidth jStar ≤ ws.readonlyEnd
  preorderEnd : ws.preorder + nodeWorkspaceWords jStar (j - jStar) ≤ ws.readonlyEnd
  moduliEnd : ws.moduli + j + 1 ≤ ws.readonlyEnd
  pairsEnd : ws.pairs + 2 * (lagrangeWidth jStar + lagrangeWidth j) ≤ ws.generator.descriptors
  descriptorsEnd : ws.generator.descriptors + ws.generator.descriptorWords ≤ ws.generator.frames
  framesEnd : ws.generator.frames + ws.generator.frameWords ≤ ws.generator.stream
  streamEnd : ws.generator.stream + ws.generator.streamWords ≤ ws.stack
  stackEnd : ws.stack + ws.stackWords ≤ oracleBase
  oracleEnd : oracleBase + oracleWords ≤ ws.scratchEnd
  bound : ws.scratchEnd ≤ L

namespace LeafTerminalSummaryWorkspace.Valid

variable {ws : LeafTerminalSummaryWorkspace} {j jStar oracleBase oracleWords L : ℕ}
variable (h : ws.Valid j jStar oracleBase oracleWords L)
include h

theorem readonly_le_pairs : ws.readonlyEnd ≤ ws.pairs := h.summaryStart.trans (by
  have := h.pairsStart
  omega)

theorem pairs_le_descriptors : ws.pairs ≤ ws.generator.descriptors :=
  (Nat.le_add_right ..).trans h.pairsEnd

theorem descriptors_le_frames : ws.generator.descriptors ≤ ws.generator.frames :=
  (Nat.le_add_right ..).trans h.descriptorsEnd

theorem frames_le_stream : ws.generator.frames ≤ ws.generator.stream :=
  (Nat.le_add_right ..).trans h.framesEnd

theorem stream_le_stack : ws.generator.stream ≤ ws.stack := (Nat.le_add_right ..).trans h.streamEnd

theorem stack_le_oracle : ws.stack ≤ oracleBase := (Nat.le_add_right ..).trans h.stackEnd

theorem oracle_le_scratchEnd : oracleBase ≤ ws.scratchEnd := (Nat.le_add_right ..).trans h.oracleEnd

theorem pairs_le_oracle : ws.pairs ≤ oracleBase :=
  h.pairs_le_descriptors.trans (h.descriptors_le_frames.trans (h.frames_le_stream.trans
    (h.stream_le_stack.trans h.stack_le_oracle)))

theorem scratch_eq : ws.pairs + ws.scratchWords = ws.scratchEnd :=
  Nat.add_sub_of_le (h.pairs_le_oracle.trans h.oracle_le_scratchEnd)

theorem readonly_le_stack : ws.readonlyEnd ≤ ws.stack :=
  h.readonly_le_pairs.trans (h.pairs_le_descriptors.trans (h.descriptors_le_frames.trans
    (h.frames_le_stream.trans h.stream_le_stack)))

end LeafTerminalSummaryWorkspace.Valid

private abbrev leafEntryBank (depth : ℕ) := finalTerminalEntryBank (leafPackedOracleRegisters depth)

private abbrev leafEntryGenerator (depth : ℕ) := selectorUnitGeneratorBank (leafPackedOracleRegisters depth)

private abbrev leafEntryInterpreter (depth : ℕ) := selectorUnitInterpreterBank (leafPackedOracleRegisters depth)

private abbrev leafEntryOracle (depth : ℕ) := selectorUnitOracleBank (leafPackedOracleRegisters depth)

/-- Static inputs preserved by one field entry evaluation. The ordinal and the
record are supplied by the current terminal coordinate call. -/
structure LeafTerminalEntryAt (depth j jStar W queryBase N : ℕ) (ws : LeafTerminalSummaryWorkspace)
    (words : Fin 7 → ℕ) (reference : ℕ → ℕ) (x : Data (leafPackedOracleRegisters depth + 82)) : Prop where
  oracle : LeafPackedOracleReady depth j queryBase N words (fun a => a < ws.readonlyEnd) reference
    (x.comap (leafEntryOracle depth))
  bottom : x.regs (leafEntryGenerator depth EntryGeneratorRegs.bottom) = jStar
  top : x.regs (leafEntryGenerator depth EntryGeneratorRegs.top) = jStar + (j - jStar)
  tree : x.regs (leafEntryGenerator depth EntryGeneratorRegs.treeBase) = ws.preorder
  moduli : x.regs (leafEntryGenerator depth EntryGeneratorRegs.modulusBase) = ws.moduli
  descriptors : x.regs (leafEntryGenerator depth EntryGeneratorRegs.levelBase) = ws.generator.descriptors
  frames : x.regs (leafEntryGenerator depth EntryGeneratorRegs.frameBase) = ws.generator.frames
  stream : x.regs (leafEntryGenerator depth EntryGeneratorRegs.streamBase) = ws.generator.stream
  stack : x.regs (leafEntryInterpreter depth EntryRegs.stackBase) = ws.stack
  stackFits : ∀ k < ws.stackWords, Fits W (x.mem (ws.stack + k))

/-- Transport the field-entry state when a terminal coordinate routine changes
its own bank and the assignment list. -/
theorem LeafTerminalEntryAt.frame {depth j jStar W queryBase N : ℕ} {ws : LeafTerminalSummaryWorkspace}
    {words : Fin 7 → ℕ} {reference : ℕ → ℕ} {x y : Data (leafPackedOracleRegisters depth + 82)}
    (hx : LeafTerminalEntryAt depth j jStar W queryBase N ws words reference x)
    (hOracle : LeafPackedOracleReady depth j queryBase N words (fun a => a < ws.readonlyEnd) reference
      (y.comap (leafEntryOracle depth)))
    (hRegs : ∀ k : Fin 50, k.val < 9 → y.regs (leafEntryGenerator depth k) = x.regs (leafEntryGenerator depth k))
    (hStack : y.regs (leafEntryInterpreter depth EntryRegs.stackBase) = ws.stack)
    (hFits : ∀ k < ws.stackWords, Fits W (y.mem (ws.stack + k))) :
    LeafTerminalEntryAt depth j jStar W queryBase N ws words reference y :=
  ⟨hOracle, (hRegs _ (by decide)).trans hx.bottom, (hRegs _ (by decide)).trans hx.top,
    (hRegs _ (by decide)).trans hx.tree, (hRegs _ (by decide)).trans hx.moduli,
    (hRegs _ (by decide)).trans hx.descriptors, (hRegs _ (by decide)).trans hx.frames,
    (hRegs _ (by decide)).trans hx.stream, hStack, hFits⟩

set_option maxHeartbeats 1000000 in
open Classical in
/-- Evaluate one compatible coordinate against the packed query, using the
native recursive selector provider on each requested subset. -/
theorem leaf_terminal_entry_execBounded
    {DB Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X] [DecidableEq Alphabet]
    {D e j jStar m depth N W L queryBase oracleBase oracleWords cost : ℕ}
    {labels : TruncationLabels j jStar} {construction : TruncationConstruction labels}
    {data : TruncationData labels} {ψ : StageField j →ₗ[F2] F2}
    (hc : construction.Valid) (hd : construction.MatchesData data ψ)
    {S : BlockSummaryFamily Alphabet labels} {layout : BlockSummaryLayout Alphabet jStar}
    (hs : IsSummaryLayout data S layout)
    (task : PolynomialSelectorTask DB Alphabet X I O D) (hD : D ≤ lagrangeWidth j)
    (diamond : Alphabet) (κ : I) (coord : SelectorTarget X e j ≃ Fin N) (query : Bits N)
    (letter : Alphabet ≃ Fin (2 ^ m)) (p : TabulationPair Alphabet labels)
    (ν : Fin (truncationBlocks j jStar)) (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar))
    (z : Fin (lagrangeWidth j) → Alphabet)
    (hShared : (fun a : (labels.path p.1).sharedPositions => z a) = p.2)
    (hActive : (fun a : c.1.val => z ((labels.path p.1).terminalEmbedding ν a)) = c.2)
    (provider : Code Basis.standard (leafPackedOracleRegisters depth))
    (hRecord : provider.Preserves (leafPackedOracleRegs depth).record)
    (ws : LeafTerminalSummaryWorkspace) (words : Fin 7 → ℕ) (reference : ℕ → ℕ) :
    let r := leafPackedOracleRegisters depth
    let regs := leafPackedOracleRegs depth
    let ready := LeafPackedOracleReady depth j queryBase N words (fun a => a < ws.readonlyEnd) reference
    ExactSelectorTableProvider (W := W) (L := L) (cost := cost) (base := oracleBase) (span := oracleWords)
      task hD diamond κ coord letter ⟨regs.slots.mask, regs.record, regs.row⟩ provider ready →
    ws.Valid j jStar oracleBase oracleWords L →
    ws.generator = SelectorUnitEntryWorkspace.forPath j jStar ws.generator.descriptors ws.generator.frames
      ws.generator.stream ws.generator.streamWords →
    1 ≤ jStar → lagrangeWidth (jStar + (j - jStar)) < W → stageFieldDegree (jStar + (j - jStar)) < W →
    EntryLevelsFit W (jStar + (j - jStar)) → Fits W L →
    2 * ((j - jStar) + loweringCount jStar (j - jStar)) + 1 ≤ ws.stackWords →
    8 * (entryStream (pathEntryPlan construction p.1 ν c.1.val) 0).length ≤ ws.generator.streamWords →
    (∀ v ∈ (decodedPathOfTrace (j - jStar) (construction.label p.1).val).workspaceWords, Fits W v) →
    Block.HoldsList ws.preorder (decodedPathOfTrace (j - jStar) (construction.label p.1).val).workspaceWords
      reference →
    ws.preorder + (decodedPathOfTrace (j - jStar) (construction.label p.1).val).workspaceWords.length ≤ ws.readonlyEnd →
    EntryModuliAt ws.moduli (jStar + (j - jStar)) reference →
    queryBase + (pack W query).length ≤ ws.readonlyEnd →
    Block.HoldsList queryBase (pack W query) reference →
    ∀ {x : Data (r + 82)}, LeafTerminalEntryAt depth j jStar W queryBase N ws words reference x →
    x.regs (leafEntryGenerator depth EntryGeneratorRegs.ordinal) = ν.val →
    x.regs (selectorUnitMask r) = entryMask c.1.val →
    x.regs (leafEntryOracle depth regs.record) = (recordCode letter z).val →
    let Y := task.maskedTable hD diamond (lagrangeQueryDictionary j) κ (fun s => query (coord s))
    ∃ y, ExecBounded W L (finalTerminalFieldEntryCode regs provider) x y
        (entryGeneratorCost jStar (j - jStar) + summaryUnitPathTime j jStar (finalPackedEntryOracleTime j N cost) + 1) ∧
      y.regs (leafEntryInterpreter depth EntryRegs.result) = stageWord jStar (summaryEntry diamond data p ν c Y) ∧
      LeafTerminalEntryAt depth j jStar W queryBase N ws words reference y ∧
      FrameWords x y ws.pairs ws.scratchWords := by
  dsimp only
  intro hProvider hValid hWs hStar hWidth hDegree hLevels hFit hStack hStream hValues hPath hPathSize hModuli
    hQueryEnd hQuery x hx hOrdinal hMask hz
  let r := leafPackedOracleRegisters depth
  let regs := leafPackedOracleRegs depth
  let w := ws.generator
  have hTop : jStar + (j - jStar) = j := construction.stage_eq
  have hRefEnd : ws.readonlyEnd ≤ L := hValid.readonly_le_pairs.trans
    (hValid.pairs_le_oracle.trans (hValid.oracle_le_scratchEnd.trans hValid.bound))
  have hQueryBound := hQueryEnd.trans hRefEnd
  have hDesc : w.descriptors + w.descriptorWords ≤ L := hValid.descriptorsEnd.trans
    (hValid.frames_le_stream.trans (hValid.stream_le_stack.trans
      (hValid.stack_le_oracle.trans (hValid.oracle_le_scratchEnd.trans hValid.bound))))
  have hFrame : w.frames + w.frameWords ≤ L := hValid.framesEnd.trans
    (hValid.stream_le_stack.trans (hValid.stack_le_oracle.trans (hValid.oracle_le_scratchEnd.trans hValid.bound)))
  have hStreamBound : w.stream + w.streamWords ≤ L := hValid.streamEnd.trans
    (hValid.stack_le_oracle.trans (hValid.oracle_le_scratchEnd.trans hValid.bound))
  have hStackBound : ws.stack + ws.stackWords ≤ L :=
    hValid.stackEnd.trans (hValid.oracle_le_scratchEnd.trans hValid.bound)
  have hPreBound := hValid.preorderEnd.trans hRefEnd
  have hModBound : ws.moduli + (jStar + (j - jStar)) + 1 ≤ L := hTop.symm ▸ hValid.moduliEnd.trans hRefEnd
  have hPathAt : Block.HoldsList ws.preorder _ x.mem :=
    hPath.frame fun a _ ha => hx.oracle.memory _ (ha.trans_le hPathSize)
  have hModAt : EntryModuliAt ws.moduli (jStar + (j - jStar)) x.mem := by
    intro i hi
    exact (hx.oracle.memory _ (by have := hValid.moduliEnd; omega)).trans (hModuli i hi)
  have hLookupQuery : ∀ i, regs.lookupBank i ≠ regs.query :=
    (leaf_packed_oracle_fixed_of_value depth (by change 2 ≤ 3; decide) (Or.inl (by change 3 < 6; decide))).lookup
  have hLookupLength : ∀ i, regs.lookupBank i ≠ regs.length := by
    intro i h
    have hv : 13 + i.val = recursiveSelectorOracleRegisters 7 (recursiveSelectorRegisters 7 depth) :=
      congrArg Fin.val h
    unfold recursiveSelectorOracleRegisters at hv
    omega
  have hDsep : w.descriptors + w.descriptorWords ≤ ws.stack :=
    hValid.descriptorsEnd.trans (hValid.frames_le_stream.trans hValid.stream_le_stack)
  have hFsep : w.frames + w.frameWords ≤ ws.stack := hValid.framesEnd.trans hValid.stream_le_stack
  have hModSep : ws.moduli + (jStar + (j - jStar) + 1) ≤ w.descriptors := by
    rw [hTop, ← Nat.add_assoc]
    exact hValid.moduliEnd.trans (hValid.readonly_le_pairs.trans hValid.pairs_le_descriptors)
  have hPathSep : ws.preorder + nodeWorkspaceWords jStar (j - jStar) ≤ w.descriptors :=
    hValid.preorderEnd.trans (hValid.readonly_le_pairs.trans hValid.pairs_le_descriptors)
  have hBefore {a : ℕ} (ha : a < ws.readonlyEnd) : a < w.descriptors ∧ a < w.frames ∧ a < w.stream := by
    have h := ha.trans_le (hValid.readonly_le_pairs.trans hValid.pairs_le_descriptors)
    exact ⟨h, h.trans_le hValid.descriptors_le_frames, h.trans_le
      (hValid.descriptors_le_frames.trans hValid.frames_le_stream)⟩
  obtain ⟨y, hy, hyResult, hyOracle, hyArgs, hyStack, hyFits, hyMem⟩ :=
    final_terminal_field_entry_execBounded task hD diamond κ coord query letter p ν c z hShared hActive hc hd hs
      regs provider _ (leaf_packed_oracle_guard_injective depth) (leaf_packed_oracle_lookup_injective depth)
      (leaf_packed_oracle_guard_mask depth)
      (leaf_packed_oracle_fixed_of_value depth (by change 2 ≤ 4; decide) (Or.inl (by change 4 < 6; decide)))
      (leaf_packed_oracle_fixed_of_value depth (by change 2 ≤ 5; decide) (Or.inl (by change 5 < 6; decide)))
      (leaf_packed_oracle_fixed_of_value depth (by change 2 ≤ 2; decide) (Or.inl (by change 2 < 6; decide)))
      hLookupQuery hLookupLength hRecord hProvider (hFit.of_le hQueryBound) hQueryBound
      (fun _ h => ⟨h.width, h.cap⟩)
      (fun _ h => ⟨h.query, h.length_eq, hQuery.frame fun a _ ha => h.memory a (ha.trans_le hQueryEnd)⟩)
      (fun _ _ h hm hr => h.frame hr (fun a _ => congrFun hm a))
      (by
        intro a addr v h hlo _ _
        exact h.frame (fun _ _ => rfl) (fun q hq =>
          Data.write_mem_of_ne ((hq.trans_le (hValid.readonly_le_stack.trans hlo)).ne) _))
      (x := x) hWs hx.bottom hx.top hOrdinal hMask hx.tree hx.moduli hx.descriptors hx.frames hx.stream hx.stack
      hLevels hWidth hPathAt hModAt hValues (hFit.of_le hPreBound)
      (hFit.of_le (by omega))
      (hFit.of_le hDesc) (hFit.of_le hFrame) (hFit.of_le hStreamBound)
      (Or.inr hPathSep) (Or.inr hModSep) (Or.inl hValid.descriptorsEnd)
      (Or.inl (hValid.descriptorsEnd.trans hValid.frames_le_stream)) (Or.inl hValid.framesEnd)
      hPreBound (by omega) hDesc hFrame hStreamBound hStar hDegree hStack (hFit.of_le hStackBound) hStackBound
      (Or.inr hValid.stackEnd) hx.stackFits (Or.inl hDsep) (Or.inl hFsep) (Or.inl hValid.streamEnd)
      hStream (Or.inr (hValid.streamEnd.trans hValid.stack_le_oracle)) hz hx.oracle
      (fun _ _ h hr hm => h.frame (fun k _ => congrFun hr k) fun addr ha =>
        let hs := hBefore ha
        hm addr (.inl hs.1) (.inl hs.2.1) (.inl hs.2.2))
  refine ⟨y, hy, hyResult, hx.frame hyOracle hyArgs hyStack hyFits, ?_⟩
  intro addr hAddr
  change addr < ws.pairs ∨ ws.pairs + ws.scratchWords ≤ addr at hAddr
  rw [hValid.scratch_eq] at hAddr
  have hFrom (b : ℕ) (hb : ws.pairs ≤ b) (s : ℕ) (hs : b + s ≤ ws.scratchEnd) :
      OutsideWords b s addr :=
    hAddr.imp (fun ha => ha.trans_le hb) (fun ha => hs.trans ha)
  have hPd := hValid.pairs_le_descriptors
  have hPf := hPd.trans hValid.descriptors_le_frames
  have hPs := hPf.trans hValid.frames_le_stream
  have hStay := hValid.stack_le_oracle.trans hValid.oracle_le_scratchEnd
  exact hyMem addr (hFrom _ hPd _ (hDsep.trans hStay)) (hFrom _ hPf _ (hFsep.trans hStay))
    (hFrom _ hPs _ (hValid.streamEnd.trans hStay))
    (hFrom _ (hPs.trans hValid.stream_le_stack) _ (hValid.stackEnd.trans hValid.oracle_le_scratchEnd))
    (hFrom _ hValid.pairs_le_oracle _ hValid.oracleEnd)

private def leafTerminalEntryStatic {r : ℕ} (i : Fin (r + 82)) : Prop :=
  (i.val < 9 ∧ i.val ≠ 2 ∧ i.val ≠ 3) ∨ i.val = 52 ∨ (82 ≤ i.val ∧ i.val ≠ 84)

private theorem LeafTerminalEntryAt.frame_static {depth j jStar W queryBase N : ℕ}
    {ws : LeafTerminalSummaryWorkspace} {words : Fin 7 → ℕ} {reference : ℕ → ℕ}
    {x y : Data (leafPackedOracleRegisters depth + 82)}
    (hx : LeafTerminalEntryAt depth j jStar W queryBase N ws words reference x)
    (hRegs : ∀ i, leafTerminalEntryStatic i → y.regs i = x.regs i)
    (hMem : ∀ a < ws.readonlyEnd, y.mem a = x.mem a)
    (hStack : ∀ k < ws.stackWords, y.mem (ws.stack + k) = x.mem (ws.stack + k)) :
    LeafTerminalEntryAt depth j jStar W queryBase N ws words reference y := by
  have hKeep (k : Fin (leafPackedOracleRegisters depth)) (hk : k.val ≠ 2) :
      y.regs (leafEntryOracle depth k) = x.regs (leafEntryOracle depth k) := by
    apply hRegs
    right
    right
    change 82 ≤ 32 + k.val + 50 ∧ 32 + k.val + 50 ≠ 84
    omega
  have hGenerator (i : Fin 50) (hi : i.val < 9 ∧ i.val ≠ 2 ∧ i.val ≠ 3) :
      y.regs (leafEntryGenerator depth i) = x.regs (leafEntryGenerator depth i) :=
    hRegs _ (.inl hi)
  have hLength : (leafPackedOracleRegs depth).length.val ≠ 2 := by
    change recursiveSelectorOracleRegisters 7 (recursiveSelectorRegisters 7 depth) ≠ 2
    unfold recursiveSelectorOracleRegisters
    omega
  refine ⟨⟨fun i => (hKeep _ (by change 25 + i.val ≠ 2; omega)).trans (hx.oracle.header i),
    (hKeep _ (by change 4 ≠ 2; decide)).trans hx.oracle.width,
    (hKeep _ (by change 5 ≠ 2; decide)).trans hx.oracle.cap,
    (hKeep _ (by change 3 ≠ 2; decide)).trans hx.oracle.query,
    (hKeep _ hLength).trans hx.oracle.length_eq,
    fun a ha => (hMem a ha).trans (hx.oracle.memory a ha)⟩,
    (hGenerator EntryGeneratorRegs.bottom (by decide)).trans hx.bottom, (hGenerator EntryGeneratorRegs.top (by decide)).trans hx.top,
    (hGenerator EntryGeneratorRegs.treeBase (by decide)).trans hx.tree, (hGenerator EntryGeneratorRegs.modulusBase (by decide)).trans hx.moduli,
    (hGenerator EntryGeneratorRegs.levelBase (by decide)).trans hx.descriptors, (hGenerator EntryGeneratorRegs.frameBase (by decide)).trans hx.frames,
    (hGenerator EntryGeneratorRegs.streamBase (by decide)).trans hx.stream, (hRegs _ (.inr (.inl rfl))).trans hx.stack,
    fun k hk => (hStack k hk).symm ▸ hx.stackFits k hk⟩

private theorem FinalTerminalCoordinatePrepareAt.frame_static {j jStar m geometry pairs record mask shared : ℕ}
    {x y : Data 87} (hx : FinalTerminalCoordinatePrepareAt j jStar m geometry pairs record mask shared x)
    (hRegs : ∀ i : Fin 87, i.val ∈ [0, 2, 3, 20, 22, 23, 35, 37, 38, 39, 41, 42] → y.regs i = x.regs i) :
    FinalTerminalCoordinatePrepareAt j jStar m geometry pairs record mask shared y :=
  ⟨(hRegs 0 (by decide)).trans hx.geometry, (hRegs 2 (by decide)).trans hx.terminalCount,
    (hRegs 3 (by decide)).trans hx.terminalWidth, (hRegs 20 (by decide)).trans hx.sharedRecord_eq,
    (hRegs 22 (by decide)).trans hx.projectCount, (hRegs 23 (by decide)).trans hx.projectBits,
    (hRegs 35 (by decide)).trans hx.pairs_eq, (hRegs 37 (by decide)).trans hx.completionCount,
    (hRegs 38 (by decide)).trans hx.completionWidth, (hRegs 39 (by decide)).trans hx.completionBits,
    (hRegs 41 (by decide)).trans hx.sharedMask_eq, (hRegs 42 (by decide)).trans hx.sharedWord_eq⟩

/-- The reusable portion of a terminal-coordinate call. -/
structure LeafTerminalSummaryReady
    (depth j jStar m W queryBase N record mask shared : ℕ)
    (ws : LeafTerminalSummaryWorkspace) (words : Fin 7 → ℕ) (reference : ℕ → ℕ)
    (x : Data (leafPackedOracleRegisters depth + 170)) : Prop where
  prepare : FinalTerminalCoordinatePrepareAt j jStar m ws.geometry ws.pairs record mask shared
    (x.comap (finalTerminalPrepareBank (leafPackedOracleRegisters depth)))
  entry : LeafTerminalEntryAt depth j jStar W queryBase N ws words reference (x.comap (leafEntryBank depth))

private theorem LeafTerminalSummaryReady.frame {depth j jStar m W queryBase N record mask shared : ℕ}
    {ws : LeafTerminalSummaryWorkspace} {words : Fin 7 → ℕ} {reference : ℕ → ℕ}
    {x y : Data (leafPackedOracleRegisters depth + 170)}
    (hx : LeafTerminalSummaryReady depth j jStar m W queryBase N record mask shared ws words reference x)
    (hPrep : ∀ i : Fin 87, i.val ∈ [0, 2, 3, 20, 22, 23, 35, 37, 38, 39, 41, 42] →
      y.regs (finalTerminalPrepareBank (leafPackedOracleRegisters depth) i) =
        x.regs (finalTerminalPrepareBank (leafPackedOracleRegisters depth) i))
    (hRegs : ∀ i, leafTerminalEntryStatic i → y.regs (leafEntryBank depth i) = x.regs (leafEntryBank depth i))
    (hMem : ∀ a < ws.readonlyEnd, y.mem a = x.mem a)
    (hStack : ∀ k < ws.stackWords, y.mem (ws.stack + k) = x.mem (ws.stack + k)) :
    LeafTerminalSummaryReady depth j jStar m W queryBase N record mask shared ws words reference y :=
  ⟨hx.prepare.frame_static hPrep, hx.entry.frame_static hRegs hMem hStack⟩

set_option maxHeartbeats 1300000 in
open Classical in
/-- Complete and evaluate every terminal coordinate with an exact selector
provider in the packed-query oracle's native bank. -/
theorem leaf_terminal_coordinate_call
    {DB Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X] [DecidableEq Alphabet]
    {D e j jStar m depth lookupDepth N W L queryBase oracleBase oracleWords cost : ℕ}
    {labels : TruncationLabels j jStar} {construction : TruncationConstruction labels}
    {data : TruncationData labels} {ψ : StageField j →ₗ[F2] F2}
    (hc : construction.Valid) (hd : construction.MatchesData data ψ)
    {S : BlockSummaryFamily Alphabet labels} {layout : BlockSummaryLayout Alphabet jStar}
    (hs : IsSummaryLayout data S layout)
    (task : PolynomialSelectorTask DB Alphabet X I O D) (hD : D ≤ lagrangeWidth j)
    (diamond : Alphabet) (κ : I) (coord : SelectorTarget X e j ≃ Fin N) (query : Bits N)
    (letter : Alphabet ≃ Fin (2 ^ m)) (p : TabulationPair Alphabet labels)
    (shared : Fin (lagrangeWidth j) → Alphabet)
    (hShared : (fun a : (labels.path p.1).sharedPositions => shared a) = p.2)
    (provider : Code Basis.standard (leafPackedOracleRegisters depth))
    (hRecord : provider.Preserves (leafPackedOracleRegs depth).record)
    (ws : LeafTerminalSummaryWorkspace) (words : Fin 7 → ℕ) (reference : ℕ → ℕ) :
    let r := leafPackedOracleRegisters depth
    let regs := leafPackedOracleRegs depth
    let prep := finalTerminalPrepareBank r
    let hCard : Fintype.card Alphabet = 2 ^ m := (Fintype.card_congr letter).trans (Fintype.card_fin _)
    let terminalCoord := TwoBuild.tableCoord (lagrangeQueryDictionary jStar) (letter.trans (finCongr hCard.symm))
    let ready := LeafTerminalSummaryReady depth j jStar m W queryBase N (recordCode letter shared).val
      (recordPositionMask (labels.path p.1).sharedPositions)
      (packedSharedCode letter (labels.path p.1).sharedPositions p.2).val ws words reference
    let Y := task.maskedTable hD diamond (lagrangeQueryDictionary j) κ (fun s => query (coord s))
    ExactSelectorTableProvider (W := W) (L := L) (cost := cost) (base := oracleBase) (span := oracleWords)
      task hD diamond κ coord letter ⟨regs.slots.mask, regs.record, regs.row⟩ provider
        (LeafPackedOracleReady depth j queryBase N words (fun a => a < ws.readonlyEnd) reference) →
    ws.Valid j jStar oracleBase oracleWords L →
    ws.generator = SelectorUnitEntryWorkspace.forPath j jStar ws.generator.descriptors ws.generator.frames
      ws.generator.stream ws.generator.streamWords →
    1 ≤ jStar → lagrangeWidth (jStar + (j - jStar)) < W → stageFieldDegree (jStar + (j - jStar)) < W →
    EntryLevelsFit W (jStar + (j - jStar)) → 0 < W → Fits W L →
    Fits W (stageFieldDegree jStar) → Fits W (2 ^ lookupDepth) →
    lagrangeWidth jStar ≤ W → m < W → m * max (lagrangeWidth jStar) (lagrangeWidth j) ≤ W →
    (∀ i : Fin (Fintype.card (TableCoordinate Alphabet (lagrangeQueryDictionary jStar))),
      stageFieldDegree jStar * i.val < 2 ^ lookupDepth) →
    2 * ((j - jStar) + loweringCount jStar (j - jStar)) + 1 ≤ ws.stackWords →
    (∀ ν u, 8 * (entryStream (pathEntryPlan construction p.1 ν u) 0).length ≤ ws.generator.streamWords) →
    (∀ v ∈ (decodedPathOfTrace (j - jStar) (construction.label p.1).val).workspaceWords, Fits W v) →
    Block.HoldsList ws.preorder (decodedPathOfTrace (j - jStar) (construction.label p.1).val).workspaceWords
      reference →
    ws.preorder + (decodedPathOfTrace (j - jStar) (construction.label p.1).val).workspaceWords.length ≤ ws.readonlyEnd →
    EntryModuliAt ws.moduli (jStar + (j - jStar)) reference →
    queryBase + (pack W query).length ≤ ws.readonlyEnd →
    Block.HoldsList queryBase (pack W query) reference →
    Block.HoldsList ws.geometry ((decodedPathOfTrace (j - jStar) (construction.label p.1).val).geometryWords jStar)
      reference →
    ((decodedPathOfTrace (j - jStar) (construction.label p.1).val).geometryWords jStar).length ≤
      truncationBlocks j jStar + truncationBlocks j jStar * lagrangeWidth jStar →
    FinalTerminalCoordinateCall (W := W) (L := L) (base := ws.summaries)
      (scratch := ws.pairs) (scratchWords := ws.scratchWords)
      (prepTime := finalTerminalCoordinatePrepareTime j jStar lookupDepth)
      (evalTime := finalTerminalPackedEvaluateTime j jStar N cost) p
      ((finalTerminalCoordinatePrepareCode jStar m lookupDepth).rename prep)
      (finalTerminalPackedEvaluateCode regs provider) (finalTerminalPackedSummarySlots r)
      (prep 67) (Fin.last (r + 169)) terminalCoord diamond data Y ready := by
  let r := leafPackedOracleRegisters depth
  let regs := leafPackedOracleRegs depth
  let prep := finalTerminalPrepareBank r
  let entry := leafEntryBank depth
  let slots := finalTerminalPackedSummarySlots r
  let zero := Fin.last (r + 169)
  let ready := LeafTerminalSummaryReady depth j jStar m W queryBase N (recordCode letter shared).val
    (recordPositionMask (labels.path p.1).sharedPositions)
    (packedSharedCode letter (labels.path p.1).sharedPositions p.2).val ws words reference
  dsimp only
  intro hProvider hValid hWs hStar hWidth hDegree hLevels hW hFit hCutDegree hDepth hCutWidth hBits hTotal
    hOrdinalRange hStack hStream hValues hPath hPreorder hModuli hQueryEnd hQuery hGeometry hGeometryLength
  have hTop : jStar + (j - jStar) = j := construction.stage_eq
  have hHead : lagrangeWidth j ≤ W := hTop ▸ hWidth.le
  have hPairBound := hValid.pairsEnd.trans (hValid.descriptors_le_frames.trans
    (hValid.frames_le_stream.trans (hValid.stream_le_stack.trans (hValid.stack_le_oracle.trans
      (hValid.oracle_le_scratchEnd.trans hValid.bound)))))
  have hGeometryBound := hValid.geometryEnd.trans (hValid.readonly_le_pairs.trans
    (hValid.pairs_le_oracle.trans (hValid.oracle_le_scratchEnd.trans hValid.bound)))
  have hPairsStack := hValid.pairsEnd.trans (hValid.descriptors_le_frames.trans
    (hValid.frames_le_stream.trans hValid.stream_le_stack))
  have hSep (ν : Fin (truncationBlocks j jStar)) :
      DisjointWords (terminalSelectorPositionBase ws.geometry j jStar ν.val) (lagrangeWidth jStar)
        ws.pairs (2 * (lagrangeWidth jStar + lagrangeWidth j)) := by
    left
    have hν := Nat.mul_le_mul_right (lagrangeWidth jStar) (Nat.succ_le_of_lt ν.isLt)
    rw [Nat.succ_mul] at hν
    unfold terminalSelectorPositionBase
    have hG := hValid.geometryEnd
    have hP := hValid.readonly_le_pairs
    omega
  have hWithin : ws.pairs ≤ ws.pairs ∧
      ws.pairs + 2 * (lagrangeWidth jStar + lagrangeWidth j) ≤ ws.pairs + ws.scratchWords :=
    ⟨le_rfl, by rw [hValid.scratch_eq]
                exact hPairsStack.trans (hValid.stack_le_oracle.trans hValid.oracle_le_scratchEnd)⟩
  apply final_terminal_packed_coordinate_call construction hc p regs provider letter diamond data _ ready shared hShared
    (hFit.of_le hGeometryBound) hGeometryBound (hFit.of_le hPairBound) hPairBound hSep hW hCutDegree hDepth
    hCutWidth hHead hBits hTotal hWithin
  · intro x hx
    exact hGeometry.frame fun a _ ha => hx.entry.oracle.memory a (by
      have h := hValid.geometryEnd
      omega)
  · intro x hx u v
    apply hx.prepare.frame_static
    intro i hi
    have hne1 : prep i ≠ slots.terminal := by
      intro he
      have hv : r + 82 + i.val = r + 82 + 1 := congrArg Fin.val he
      have hOne : i.val = 1 := by omega
      simp [hOne] at hi
    have hne2 : prep i ≠ slots.coordinate := by
      intro he
      have hv : r + 82 + i.val = r + 82 + 17 := congrArg Fin.val he
      have hSeventeen : i.val = 17 := by omega
      simp [hSeventeen] at hi
    exact (Data.set_regs_of_ne hne2 _).trans (Data.set_regs_of_ne hne1 _)
  · intro x a hx ha haMem haRegs
    refine ⟨ha, hx.entry.frame_static (fun i _ => haRegs i) (fun q hq => haMem q (.inl ?_))
      (fun k _ => haMem (ws.stack + k) (.inr (hPairsStack.trans (Nat.le_add_right ..))))⟩
    exact hq.trans_le hValid.readonly_le_pairs
  · intro x hx
    have hPrepZero (i : Fin 87) : prep i ≠ zero := by
      intro he
      have hv : r + 82 + i.val = r + 169 := congrArg Fin.val he
      omega
    have hPrepResult (i : Fin 87) : prep i ≠ slots.result := by
      intro he
      have hv : r + 82 + i.val = 53 := congrArg Fin.val he
      omega
    have hEntryZero (i : Fin (r + 82)) : entry i ≠ zero := by
      intro he
      have hv : i.val = r + 169 := congrArg Fin.val he
      omega
    have hEntryResult (i : Fin (r + 82)) (hi : leafTerminalEntryStatic i) : entry i ≠ slots.result := by
      intro he
      have hv : i.val = 53 := congrArg Fin.val he
      unfold leafTerminalEntryStatic at hi
      omega
    exact ⟨hx.frame (fun i _ => Data.set_regs_of_ne (hPrepZero i) _)
      (fun i _ => Data.set_regs_of_ne (hEntryZero i) _) (fun _ _ => rfl) (fun _ _ => rfl),
      hx.frame (fun i _ => (Data.set_regs_of_ne (hPrepResult i) _).trans (Data.set_regs_of_ne (hPrepZero i) _))
        (fun i hi => (Data.set_regs_of_ne (hEntryResult i hi) _).trans (Data.set_regs_of_ne (hEntryZero i) _))
        (fun _ _ => rfl) (fun _ _ => rfl)⟩
  · exact hOrdinalRange
  · intro x ν c z hx hν hcMask hz hShared' hActive
    let Y := task.maskedTable hD diamond (lagrangeQueryDictionary j) κ (fun s => query (coord s))
    obtain ⟨y, hy, hyWord, hyEntry, hyFrame, hyPrep, _⟩ :=
      final_terminal_packed_evaluate_execBounded regs provider x
        (LeafTerminalEntryAt depth j jStar W queryBase N ws words reference)
        (value := stageWord jStar (summaryEntry diamond data p ν c Y)) (by
        intro a haMem haOrdinal haMask haRecord haRegs
        have ha : LeafTerminalEntryAt depth j jStar W queryBase N ws words reference a :=
          hx.entry.frame_static (fun i hi => by
            have haOrd : i ≠ leafEntryGenerator depth EntryGeneratorRegs.ordinal := by
              intro he
              have hv : i.val = 2 := congrArg Fin.val he
              unfold leafTerminalEntryStatic at hi
              omega
            have haMask : i ≠ selectorUnitMask r := by
              intro he
              have hv : i.val = 3 := congrArg Fin.val he
              unfold leafTerminalEntryStatic at hi
              omega
            have haRec : i ≠ leafEntryOracle depth regs.record := by
              intro he
              have hv : i.val = 84 := congrArg Fin.val he
              unfold leafTerminalEntryStatic at hi
              omega
            exact haRegs i haOrd haMask haRec)
            (fun a _ => congrFun haMem a) (fun k _ => congrFun haMem _)
        exact leaf_terminal_entry_execBounded hc hd hs task hD diamond κ coord query letter p ν c z hShared' hActive
          provider hRecord ws words reference hProvider hValid hWs hStar hWidth hDegree hLevels hFit hStack
          (hStream ν c.1.val) hValues hPath hPreorder hModuli hQueryEnd hQuery ha
          (haOrdinal.trans hν) (haMask.trans hcMask) (haRecord.trans hz))
    exact ⟨y, hy, hyWord, ⟨hx.prepare.frame_static (fun i _ => hyPrep i), hyEntry⟩, hyFrame⟩
  · intro x addr v hx hlo _ _
    refine hx.frame (fun _ _ => rfl) (fun _ _ => rfl)
      (fun a ha => Data.write_mem_of_ne ((ha.trans_le (hValid.summaryStart.trans hlo)).ne) _)
      (fun k _ => Data.write_mem_of_ne ?_ _)
    have := hValid.pairsStart
    have hStack := hValid.pairs_le_descriptors.trans (hValid.descriptors_le_frames.trans
      (hValid.frames_le_stream.trans hValid.stream_le_stack))
    omega

end DesignPIR.Lib.TreeServers
