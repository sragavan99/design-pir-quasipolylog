import DesignPIR.Lib.TreeServers.NonrootEntryArgs
import DesignPIR.Lib.TreeServers.NonrootUnitEntry
import DesignPIR.Lib.TreeServers.SelectorLinearTermCall

/-! Marshal the exact recursive selector unit calls from the retained ancestor path. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM Finset RamKit Summaries SummariesAlt Tables

set_option autoImplicit false

/-- The preexisting path and moduli stay disjoint from the native entry generator's
three output regions. Logical lengths determine the bounds of capacities. -/
structure SelectorUnitGeneratorBounds (W L j jStar preorder moduli desc frames stream streamWords : ℕ) : Prop where
  levels : EntryLevelsFit W (jStar + (j - jStar))
  width : lagrangeWidth (jStar + (j - jStar)) < W
  preorder_fit : Fits W (preorder + nodeWorkspaceWords jStar (j - jStar))
  modulus_fit : Fits W (moduli + jStar + (j - jStar))
  descriptors_fit : Fits W (desc + 6 * entryLevelCount jStar (j - jStar))
  frames_fit : Fits W (frames + 6 * (entryLevelCount jStar (j - jStar) + 1))
  stream_fit : Fits W (stream + streamWords)
  descriptors_path : DisjointWords desc (6 * entryLevelCount jStar (j - jStar))
    preorder (nodeWorkspaceWords jStar (j - jStar))
  descriptors_moduli : DisjointWords desc (6 * entryLevelCount jStar (j - jStar))
    moduli (jStar + (j - jStar) + 1)
  descriptors_frames : DisjointWords desc (6 * entryLevelCount jStar (j - jStar))
    frames (6 * (entryLevelCount jStar (j - jStar) + 1))
  descriptors_stream : DisjointWords desc (6 * entryLevelCount jStar (j - jStar)) stream streamWords
  frames_stream : DisjointWords frames (6 * (entryLevelCount jStar (j - jStar) + 1)) stream streamWords
  preorder_below : preorder + nodeWorkspaceWords jStar (j - jStar) ≤ L
  modulus_below : moduli + jStar + (j - jStar) + 1 ≤ L
  descriptors_below : desc + 6 * entryLevelCount jStar (j - jStar) ≤ L
  frames_below : frames + 6 * (entryLevelCount jStar (j - jStar) + 1) ≤ L
  stream_below : stream + streamWords ≤ L

/-- Turn the copied ABI and the verified ancestor path into the bounded
generator result consumed by the unit entry interpreter. -/
theorem selector_unit_path_generator_execBounded
    {j jStar r W L preorder moduli desc frames stream streamWords stack : ℕ}
    {labels : TruncationLabels j jStar} (construction : TruncationConstruction labels)
    (hValid : construction.Valid) (η : Fin labels.count) (ν : Fin (truncationBlocks j jStar))
    (u : Finset (Fin (lagrangeWidth jStar))) {x : Data (r + 82)}
    (hBounds : SelectorUnitGeneratorBounds W L j jStar preorder moduli desc frames stream streamWords)
    (hArgs : NonrootEntryArgsAt (id : Fin (r + 82) → Fin (r + 82))
      jStar (j - jStar) ν.val preorder moduli
      (SelectorUnitEntryWorkspace.forPath j jStar desc frames stream streamWords) stack x)
    (hMask : x.regs (selectorUnitMask r) = finsetPositionMask u)
    (hPath : Block.HoldsList preorder
      (decodedPathOfTrace (j - jStar) (construction.label η).val).workspaceWords x.mem)
    (hModuli : EntryModuliAt moduli (jStar + (j - jStar)) x.mem)
    (hWords : ∀ v ∈ (decodedPathOfTrace (j - jStar) (construction.label η).val).workspaceWords, Fits W v)
    (hSpace : 8 * (entryStream (pathEntryPlan construction η ν u) 0).length ≤ streamWords) :
    let ws := SelectorUnitEntryWorkspace.forPath j jStar desc frames stream streamWords
    ∃ y, ExecBounded W L entryGeneratorCode (x.comap (selectorUnitGeneratorBank r)) y
        (entryGeneratorCost jStar (j - jStar)) ∧
      SelectorUnitEntryGenerated W L ws (entryStream (pathEntryPlan construction η ν u) 0)
        (x.comap (selectorUnitGeneratorBank r)) y := by
  apply selectorUnitEntryGenerated_of_exec hBounds.stream_fit hBounds.stream_below hSpace
  apply entry_generator_code_execBounded _ construction hValid η ν u hArgs.bottom hArgs.top
    hArgs.ordinal_eq (hMask.trans (entry_mask_eq_finset_position_mask u).symm)
    hArgs.preorder_eq hArgs.modulus_eq hArgs.descriptors hArgs.frames hArgs.stream hBounds.levels
    hBounds.width hPath hModuli hWords hBounds.preorder_fit hBounds.modulus_fit hBounds.descriptors_fit
    hBounds.frames_fit hBounds.stream_fit hBounds.descriptors_path hBounds.descriptors_moduli
    hBounds.descriptors_frames hBounds.descriptors_stream hBounds.frames_stream hBounds.preorder_below
    hBounds.modulus_below hBounds.descriptors_below hBounds.frames_below hBounds.stream_below hSpace

/-- Every mask emitted for a matching term lies in the cutoff query dictionary. -/
theorem terminal_term_factor_mem_query (tower : Legacy.Statements.lem_tower)
    {j : ℕ} {answer : Finset (Fin (lagrangeWidth j))} (term : SelectorMatchingTerm j answer)
    (i : Fin (2 ^ j)) :
    (terminalTermFactorEquiv tower term i).val ∈ lagrangeQueryDictionary j := by
  let u := terminalTermFactorEquiv tower term i
  have hu : u.val ∈ (lagrangeTower j).querySets :=
    mem_biUnion.mpr ⟨term.val, (mem_filter.mp term.property).1, u.property⟩
  have hCard : u.val.card ≤ lagrangeQueryCap j := (tower j).2.1 u.val hu
  exact mem_filter.mpr ⟨mem_univ _, hCard⟩

/-- Each unit call may write its generator, stack and ancestor provider regions.
The outer linear factor builder reserves one workspace that contains all five. -/
structure SelectorUnitInterpreterBounds (W L j jStar stack stackWords oracleBase oracleWords
    outer span : ℕ) (ws : SelectorUnitEntryWorkspace) : Prop where
  stack_size : 2 * ((j - jStar) + loweringCount jStar (j - jStar)) + 1 ≤ stackWords
  stack_fit : Fits W (stack + stackWords)
  stack_below : stack + stackWords ≤ L
  oracle_stack : DisjointWords oracleBase oracleWords stack stackWords
  descriptors_stack : DisjointWords ws.descriptors ws.descriptorWords stack stackWords
  frames_stack : DisjointWords ws.frames ws.frameWords stack stackWords
  stream_stack : DisjointWords ws.stream ws.streamWords stack stackWords
  oracle_stream : DisjointWords oracleBase oracleWords ws.stream ws.streamWords
  descriptor_frame : outer ≤ ws.descriptors ∧ ws.descriptors + ws.descriptorWords ≤ outer + span
  frame_frame : outer ≤ ws.frames ∧ ws.frames + ws.frameWords ≤ outer + span
  stream_frame : outer ≤ ws.stream ∧ ws.stream + ws.streamWords ≤ outer + span
  stack_frame : outer ≤ stack ∧ stack + stackWords ≤ outer + span
  oracle_frame : outer ≤ oracleBase ∧ oracleBase + oracleWords ≤ outer + span

private theorem entry_workspace_outside {outer span base words a : ℕ}
    (h : outer ≤ base ∧ base + words ≤ outer + span) (ha : OutsideWords outer span a) :
    OutsideWords base words a :=
  ha.imp (fun hh => hh.trans_le h.1) (fun hh => h.2.trans hh)

set_option maxHeartbeats 1000000 in
open Classical in
/-- A matching term calls the native generator and interpreter for its selected
cutoff masks and colex unit ordinals. The computed values are the frozen
nonroot entry linear forms. -/
theorem recursive_selector_linear_units_of_path
    {DB Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
    {D e j jStar r W L cost oracleBase oracleWords stack stackWords N preorder moduli
      desc frames stream streamWords : ℕ}
    {labels : TruncationLabels j jStar}
    (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet)
    (S : BlockSummaryFamily Alphabet labels) (layout : BlockSummaryLayout Alphabet jStar)
    (κ : I) (p : TabulationPair Alphabet labels) (ν : Fin (truncationBlocks j jStar))
    (σ : Fin (lagrangeWidth jStar) → Alphabet) (z : Fin (lagrangeWidth j) → Alphabet)
    (hshared : (fun a : (labels.path p.1).sharedPositions => z a) = p.2)
    (hterminal : z ∘ (labels.path p.1).terminalEmbedding ν = σ)
    (position : SelectorTarget X e j ≃ Fin N)
    {construction : TruncationConstruction labels} {data : TruncationData labels}
    {ψ : StageField j →ₗ[F2] F2} (hc : construction.Valid) (hd : construction.MatchesData data ψ)
    (hs : IsSummaryLayout data S layout) (tower : Legacy.Statements.lem_tower) (hjStar : 1 ≤ jStar)
    (term : SelectorMatchingTerm jStar ((labels.path p.1).terminalAnswerSet ν))
    (regions : SelectorFactorRegions) (oracle : Code Basis.standard r) (slots : EntryOracleRegs r)
    (ordinal : Fin r) (ready : Data (r + 82) → Prop) (invariant : Fin N → Data r → Prop)
    (hGenerator : SelectorUnitGeneratorBounds W L j jStar preorder moduli desc frames stream streamWords) :
    let ws := SelectorUnitEntryWorkspace.forPath j jStar desc frames stream streamWords
    let terms := terminalTermFactorEquiv tower term
    let unitSlots := selectorUnitEntrySlots ordinal
    SelectorUnitInterpreterBounds W L j jStar stack stackWords oracleBase oracleWords
      regions.scratch regions.scratchWords ws →
    stageFieldDegree (jStar + (j - jStar)) < W →
    (∀ a, 8 * (entryStream (pathEntryPlan construction p.1 ν (terms a).val) 0).length ≤ streamWords) →
    (∀ v ∈ (decodedPathOfTrace (j - jStar) (construction.label p.1).val).workspaceWords, Fits W v) →
    (∀ x, ready x →
      NonrootEntryArgsAt (id : Fin (r + 82) → Fin (r + 82)) jStar (j - jStar) ν.val preorder moduli ws stack x ∧
      Block.HoldsList preorder (decodedPathOfTrace (j - jStar) (construction.label p.1).val).workspaceWords x.mem ∧
      EntryModuliAt moduli (jStar + (j - jStar)) x.mem ∧
      ∀ k < stackWords, Fits W (x.mem (stack + k))) →
    (∀ q, EntryOracleSpecBounded W L (2 * (jStar + (j - jStar)) ^ 2) cost
      oracleBase oracleWords stack stackWords oracle slots
      (cast (congrArg StageEntries construction.stage_eq.symm) (EntryVector.ofBinary
        (tableRead (task.maskedTable hD diamond (lagrangeQueryDictionary j) κ
          (Pi.single (position.symm q) 1)) z))) (invariant q)) →
    (∀ x a, ready x → ready (x.set (selectorUnitMask r) (finsetPositionMask (terms a).val))) →
    (∀ x q, ready x →
      let y := x.set unitSlots.ordinal q.val
      ready y ∧ invariant q (y.comap (selectorUnitOracleBank r))) →
    (∀ q (a b : Data r), invariant q a → b.regs = a.regs →
      SelectorUnitEntryGenFrame ws a b → invariant q b) →
    (∀ (x y : Data (r + 82)) (q : Fin N), ready x →
      invariant q (y.comap (selectorUnitOracleBank r)) →
      (∀ k : Fin 50, k.val < 9 → y.regs (selectorUnitGeneratorBank r k) =
        x.regs (selectorUnitGeneratorBank r k)) →
      y.regs (selectorUnitInterpreterBank r EntryRegs.stackBase) = stack →
      (∀ k < stackWords, Fits W (y.mem (stack + k))) →
      FrameWords x y regions.scratch regions.scratchWords → ready y) →
    (∀ x {addr value : ℕ}, ready x → regions.rows ≤ addr →
      addr < regions.rows + 2 ^ jStar * (N + 1) → Fits W value → ready (x.write addr value)) →
    (∀ x y, ready x → y.regs = x.regs →
      FrameWords x y regions.descriptors (2 * 2 ^ jStar) → ready y) →
    SelectorLinearFactorUnits W L (entryGeneratorCost jStar (j - jStar) + summaryUnitPathTime j jStar cost + 1)
      regions (selectorUnitEntryCode oracle slots) unitSlots (selectorUnitMask r)
      (fun a => finsetPositionMask (terms a).val)
      (fun a q => maskedSelectorEntryLinear task hD diamond S layout κ p ν σ (terms a).val
        (Pi.single (position.symm q) 1)) ready := by
  intro ws terms unitSlots hInterp hW hStream hWords hInput hOracle hChoose hOrdinal hInvGen hRestore hRow hDesc
  apply selector_linear_factor_units_of_entries regions oracle slots ordinal _ _ ready hChoose _ hRow hDesc
  intro x a q hx hMask
  let y := x.set unitSlots.ordinal q.val
  let u := (terms a).val
  have hMaskSep : selectorUnitMask r ≠ unitSlots.ordinal := by
    intro h
    have hv : 3 = 32 + ordinal.val + 50 := congrArg Fin.val h
    omega
  have hyMask : y.regs (selectorUnitMask r) = finsetPositionMask u :=
    (Data.set_regs_of_ne hMaskSep _).trans hMask
  obtain ⟨hyReady, hyOracle⟩ := hOrdinal x q hx
  obtain ⟨hyArgs, hyPath, hyMod, hyStack⟩ := hInput y hyReady
  have hGen := selector_unit_path_generator_execBounded construction hc p.1 ν u hGenerator
    hyArgs hyMask hyPath hyMod hWords (hStream a)
  have hOracleStream : DisjointWords oracleBase oracleWords ws.stream
      (8 * (entryStream (pathEntryPlan construction p.1 ν u) 0).length) := by
    exact hInterp.oracle_stream.imp id (fun h => (Nat.add_le_add_left (hStream a) _).trans h)
  obtain ⟨b, hb, hbValue, hbOracle, hbArgs, hbStackBase, hbStack, hbFrame⟩ :=
    nonroot_unit_entry_execBounded task hD diamond S layout κ p ν σ z hshared hterminal
      position q u (terminal_term_factor_mem_query tower term a) hc hd hs hGen hyArgs.stream hyArgs.stack_eq
      hjStar (hOracle q) hW hInterp.stack_size hInterp.stack_fit hInterp.stack_below hInterp.oracle_stack
      hyStack hInterp.descriptors_stack hInterp.frames_stack hInterp.stream_stack (hStream a)
      hOracleStream hyOracle (hInvGen q)
  have hFrame : FrameWords y b regions.scratch regions.scratchWords := by
    intro addr ha
    exact hbFrame addr (entry_workspace_outside hInterp.descriptor_frame ha)
      (entry_workspace_outside hInterp.frame_frame ha) (entry_workspace_outside hInterp.stream_frame ha)
      (entry_workspace_outside hInterp.stack_frame ha) (entry_workspace_outside hInterp.oracle_frame ha)
  exact ⟨b, hb, hRestore y b q hyReady hbOracle hbArgs hbStackBase hbStack hFrame, hbArgs _ (by decide),
    hbValue, hFrame⟩

end DesignPIR.Lib.TreeServers
