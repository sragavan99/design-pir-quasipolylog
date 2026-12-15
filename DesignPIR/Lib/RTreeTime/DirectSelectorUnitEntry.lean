import DesignPIR.Lib.TreeServers.RecursiveSelectorEntries
import DesignPIR.Lib.RTwoTime.DirectEntryInterpreter

/-! Evaluate matching-term selector entries with two-word parent oracle masks. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM Finset RamKit RTwoTime Summaries SummariesAlt Tables TreeServers

set_option autoImplicit false

/-- The generator keeps its native input registers at the front of the complete routine. -/
abbrev directSelectorUnitGeneratorBank (r : ℕ) : Fin 64 → Fin (r + 96) :=
  Fin.castLE (by omega)

/-- The interpreter starts after the generator's 64 registers. -/
def directSelectorUnitInterpreterBank (r : ℕ) (i : Fin (r + 32)) : Fin (r + 96) :=
  ⟨i.val + 64, by have := i.isLt; omega⟩

abbrev directSelectorUnitOracleBank (r : ℕ) : Fin r → Fin (r + 96) :=
  directSelectorUnitInterpreterBank r ∘ entryOracleBank r

/-- The factor writer passes the ambient subset mask at this register. -/
abbrev directSelectorUnitMask (r : ℕ) : Fin (r + 96) :=
  directSelectorUnitGeneratorBank r 3

/-- The factor writer passes the target ordinal in the existing oracle bank. -/
def directSelectorUnitSlots {r : ℕ} (ordinal : Fin r) : SummaryUnitSlots (r + 96) :=
  ⟨directSelectorUnitOracleBank r ordinal, directSelectorUnitInterpreterBank r EntryRegs.result⟩

private theorem direct_selector_unit_interpreter_bank_injective (r : ℕ) :
    Function.Injective (directSelectorUnitInterpreterBank r) := by
  intro i k h
  exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))

private theorem direct_selector_unit_banks_disjoint (r : ℕ) (i : Fin 64) (k : Fin (r + 32)) :
    directSelectorUnitGeneratorBank r i ≠ directSelectorUnitInterpreterBank r k := by
  intro h
  have hi : i.val = k.val + 64 := congrArg Fin.val h
  have := i.isLt
  omega

private def directSelectorUnitStart (r : ℕ) : Code Basis.standard (r + 96) :=
  .seq (.op (.copy (directSelectorUnitInterpreterBank r EntryRegs.cursor)
      (directSelectorUnitGeneratorBank r 8)))
    (.op (.copy (directSelectorUnitInterpreterBank r EntryRegs.streamEnd)
      (directSelectorUnitGeneratorBank r 9)))

/-- The caller presets generator inputs 0–8 and the interpreter's stack and oracle
state. Each call generates a fresh stream for the current ambient subset mask. -/
def directSelectorUnitCode {r : ℕ} (gen : Code Basis.standard 64) (oracle : Code Basis.standard r)
    (slots : DirectEntryOracleRegs r) : Code Basis.standard (r + 96) :=
  .seq (gen.rename (directSelectorUnitGeneratorBank r)) <|
  .seq (directSelectorUnitStart r)
    ((directEntryInterpreterCode oracle slots).rename (directSelectorUnitInterpreterBank r))

/-- The write regions of a direct path generator. -/
def directSelectorUnitWorkspace (j jStar descriptors frames stream streamWords : ℕ) :
    SelectorUnitEntryWorkspace :=
  ⟨descriptors, directEntryDescriptorWords jStar (j - jStar), frames,
    directEntryFrameWords jStar (j - jStar), stream, streamWords⟩

/-- Generate the stream, copy its endpoints, and interpret the entry plan. -/
def directSelectorUnitTime (j jStar genTime oracleTime : ℕ) : ℕ :=
  let top := jStar + (j - jStar)
  let branch := (j - jStar) + loweringCount jStar (j - jStar)
  let calls := (2 * top) ^ (top ^ 2 / 2)
  genTime + (2 + ((branch + 1) * calls * entryInstructionCost top + calls * oracleTime + 6))

/-- The generator emitted the selected terminal's stream below the frontier and preserved
its input registers and memory outside its write regions. -/
def DirectSelectorUnitGenerated {top : ℕ} (W L : ℕ) (ws : SelectorUnitEntryWorkspace)
    (stream : List (EntryInstruction top)) (x y : Data 64) : Prop :=
  y.regs 9 = ws.stream + 8 * stream.length ∧
  Fits W (ws.stream + 8 * stream.length) ∧ ws.stream + 8 * stream.length ≤ L ∧
  DirectEntryStreamAt W y ws.stream stream ∧
  (∀ k : Fin 64, k.val < 9 → y.regs k = x.regs k) ∧
  SelectorUnitEntryGenFrame ws x y

/-- Evaluate the path entry plan against the given parent oracle and preserve the generator inputs. -/
theorem direct_selector_unit_execBounded {r W L j jStar genTime cost oracleBase oracleWords stack stackWords : ℕ}
    {labels : TruncationLabels j jStar} (construction : TruncationConstruction labels)
    (η : Fin labels.count) (ν : Fin (truncationBlocks j jStar))
    (u : Finset (Fin (lagrangeWidth jStar)))
    {gen : Code Basis.standard 64} {oracle : Code Basis.standard r} {slots : DirectEntryOracleRegs r}
    {values : StageEntries (jStar + (j - jStar))} {invariant : Data r → Prop}
    {ws : SelectorUnitEntryWorkspace} {x : Data (r + 96)}
    (hgen : ∃ y, ExecBounded W L gen (x.comap (directSelectorUnitGeneratorBank r)) y genTime ∧
      DirectSelectorUnitGenerated W L ws (entryStream (pathEntryPlan construction η ν u) 0)
        (x.comap (directSelectorUnitGeneratorBank r)) y)
    (hpc : x.regs (directSelectorUnitGeneratorBank r 8) = ws.stream)
    (hStack : x.regs (directSelectorUnitInterpreterBank r EntryRegs.stackBase) = stack)
    (hjStar : 1 ≤ jStar) (hu : u.card ≤ lagrangeQueryCap jStar)
    (horacle : DirectEntryOracleSpecBounded W L (2 * (jStar + (j - jStar)) ^ 2) cost
      oracleBase oracleWords stack stackWords oracle slots values invariant)
    (hW : stageFieldDegree (jStar + (j - jStar)) < W)
    (hsize : 2 * ((j - jStar) + loweringCount jStar (j - jStar)) + 1 ≤ stackWords)
    (hStackFit : Fits W (stack + stackWords)) (hStackBound : stack + stackWords ≤ L)
    (hsep : DisjointWords oracleBase oracleWords stack stackWords)
    (hMemFit : ∀ k < stackWords, Fits W (x.mem (stack + k)))
    (hSepDesc : DisjointWords ws.descriptors ws.descriptorWords stack stackWords)
    (hSepFrames : DisjointWords ws.frames ws.frameWords stack stackWords)
    (hSepStream : DisjointWords ws.stream ws.streamWords stack stackWords)
    (hSpace : 8 * (entryStream (pathEntryPlan construction η ν u) 0).length ≤ ws.streamWords)
    (hSepOracle : DisjointWords oracleBase oracleWords ws.stream
      (8 * (entryStream (pathEntryPlan construction η ν u) 0).length))
    (hInv : invariant (x.comap (directSelectorUnitOracleBank r)))
    (hInvGen : ∀ a b : Data r, invariant a → b.regs = a.regs →
      SelectorUnitEntryGenFrame ws a b → invariant b) :
    ∃ y, ExecBounded W L (directSelectorUnitCode gen oracle slots) x y
        (directSelectorUnitTime j jStar genTime cost) ∧
      y.regs (directSelectorUnitInterpreterBank r EntryRegs.result) =
        stageWord jStar ((pathEntryPlan construction η ν u).eval values) ∧
      invariant (y.comap (directSelectorUnitOracleBank r)) ∧
      (∀ k : Fin 64, k.val < 9 → y.regs (directSelectorUnitGeneratorBank r k) =
        x.regs (directSelectorUnitGeneratorBank r k)) ∧
      y.regs (directSelectorUnitInterpreterBank r EntryRegs.stackBase) = stack ∧
      (∀ k < stackWords, Fits W (y.mem (stack + k))) ∧
      (∀ p, OutsideWords ws.descriptors ws.descriptorWords p →
        OutsideWords ws.frames ws.frameWords p → OutsideWords ws.stream ws.streamWords p →
        OutsideWords stack stackWords p → OutsideWords oracleBase oracleWords p →
        y.mem p = x.mem p) := by
  let ib := directSelectorUnitInterpreterBank r
  let gb := directSelectorUnitGeneratorBank r
  let ob := directSelectorUnitOracleBank r
  let stream := entryStream (pathEntryPlan construction η ν u) 0
  let words := 8 * stream.length
  obtain ⟨a, ha, ⟨haEnd, haFit, haBound, haSrc, haInputs, haFrame⟩, haKeep⟩ :=
    TreeMain.execBounded_rename_post (x := x) (f := gb) (Fin.castLE_injective (by omega)) hgen
  have haInputs' (k : Fin 64) (hk : k.val < 9) : a.regs (gb k) = x.regs (gb k) := haInputs k hk
  have haPC := (haInputs' 8 (by decide)).trans hpc
  have haStack : a.regs (ib EntryRegs.stackBase) = stack :=
    (haKeep _ (fun k => direct_selector_unit_banks_disjoint r k _)).trans hStack
  have haInv : invariant (a.comap ob) := by
    apply hInvGen (x.comap ob) _ hInv
    · funext k
      exact haKeep _ (fun i => direct_selector_unit_banks_disjoint r i (entryOracleBank r k))
    · exact haFrame
  let b := a.set (ib EntryRegs.cursor) (a.regs (gb 8))
  let c := b.set (ib EntryRegs.streamEnd) (b.regs (gb 9))
  have hb : ExecBounded (B := Basis.standard) W L
      (.op (.copy (ib EntryRegs.cursor) (gb 8))) a b 1 := ExecBounded.copy
  have hc : ExecBounded (B := Basis.standard) W L
      (.op (.copy (ib EntryRegs.streamEnd) (gb 9))) b c 1 := ExecBounded.copy
  have hcPC : (c.comap ib).regs EntryRegs.cursor = ws.stream := by
    change c.regs (ib EntryRegs.cursor) = _
    have hne : EntryRegs.cursor (r := r) ≠ EntryRegs.streamEnd := by
      intro he
      exact (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val he)
    rw [Data.set_regs_of_ne ((direct_selector_unit_interpreter_bank_injective r).ne hne), Data.set_regs_self, haPC]
  have hcEnd : (c.comap ib).regs EntryRegs.streamEnd = ws.stream + words := by
    change c.regs (ib EntryRegs.streamEnd) = _
    rw [Data.set_regs_self, Data.set_regs_of_ne (direct_selector_unit_banks_disjoint r _ _)]
    exact haEnd
  have hcStack : (c.comap ib).regs EntryRegs.stackBase = stack := by
    change c.regs (ib EntryRegs.stackBase) = _
    have hEnd : EntryRegs.stackBase (r := r) ≠ EntryRegs.streamEnd := by
      intro he
      exact (by decide : (2 : ℕ) ≠ 1) (congrArg Fin.val he)
    have hCursor : EntryRegs.stackBase (r := r) ≠ EntryRegs.cursor := by
      intro he
      exact (by decide : (2 : ℕ) ≠ 0) (congrArg Fin.val he)
    rw [Data.set_regs_of_ne ((direct_selector_unit_interpreter_bank_injective r).ne hEnd),
      Data.set_regs_of_ne ((direct_selector_unit_interpreter_bank_injective r).ne hCursor), haStack]
  have hcGen (k : Fin 64) (hk : k.val < 9) : c.regs (gb k) = x.regs (gb k) := by
    rw [Data.set_regs_of_ne (direct_selector_unit_banks_disjoint r k _),
      Data.set_regs_of_ne (direct_selector_unit_banks_disjoint r k _), haInputs' k hk]
  have hcOracle : (c.comap ib).comap (entryOracleBank r) = a.comap ob := by
    apply Data.ext
    · funext k
      change c.regs (ib (entryOracleBank r k)) = a.regs (ib (entryOracleBank r k))
      have hEnd := entry_oracle_bank_ne (i := EntryRegs.streamEnd) (show (1 : ℕ) < 32 by decide) k
      have hCursor := entry_oracle_bank_ne (i := EntryRegs.cursor) (show (0 : ℕ) < 32 by decide) k
      rw [Data.set_regs_of_ne ((direct_selector_unit_interpreter_bank_injective r).ne hEnd),
        Data.set_regs_of_ne ((direct_selector_unit_interpreter_bank_injective r).ne hCursor)]
    · rfl
  have hcMemFit (k : ℕ) (hk : k < stackWords) : Fits W (c.mem (stack + k)) := by
    change Fits W (a.mem (stack + k))
    have hKeep : a.mem (stack + k) = x.mem (stack + k) :=
      haFrame _ (outside_words_of_disjoint hSepDesc hk) (outside_words_of_disjoint hSepFrames hk)
        (outside_words_of_disjoint hSepStream hk)
    exact hKeep.symm ▸ hMemFit k hk
  have hSepStream' : DisjointWords stack stackWords ws.stream words := by
    have h := hSepStream.symm
    unfold DisjointWords at h ⊢
    exact h.imp id (fun hb => (Nat.add_le_add_left hSpace _).trans hb)
  have hcSrc : DirectEntryStreamAt W (c.comap ib) ws.stream stream := haSrc
  obtain ⟨y, hy, ⟨hyResult, hyInv, hyMem, _, hyStack, hyFit⟩, hyKeep⟩ :=
    TreeMain.execBounded_rename_post (x := c) (f := ib) (direct_selector_unit_interpreter_bank_injective r)
      (direct_entry_path_plan_interpreter_execBounded construction η ν u hjStar hu horacle hW hsize
        hcPC hcStack hStackFit hStackBound hsep hcMemFit (hcOracle.symm ▸ haInv)
        ⟨hcEnd, haFit, haBound, hSepStream', hSepOracle, hcSrc⟩)
  refine ⟨y, ha.seq ((hb.seq hc).seq hy), hyResult, hyInv, ?_, hyStack.trans hcStack, hyFit, ?_⟩
  · intro k hk
    exact (hyKeep _ (fun i => (direct_selector_unit_banks_disjoint r k i).symm)).trans (hcGen k hk)
  · intro p hd hf hs hst ho
    exact (hyMem p hst ho).trans (haFrame p hd hf hs)

open Classical in
/-- The generator and interpreter compute a coefficient input of the frozen
nonroot selector. The bounded oracle reads the parent table for the completed word. -/
theorem direct_nonroot_unit_entry_execBounded
    {DB Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
    {D e j jStar r W L genTime cost oracleBase oracleWords stack stackWords N : ℕ}
    {labels : TruncationLabels j jStar}
    (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet)
    (S : BlockSummaryFamily Alphabet labels) (layout : BlockSummaryLayout Alphabet jStar)
    (κ : I) (p : TabulationPair Alphabet labels)
    (ν : Fin (truncationBlocks j jStar)) (σ : Fin (lagrangeWidth jStar) → Alphabet)
    (z : Fin (lagrangeWidth j) → Alphabet)
    (hshared : (fun a : (labels.path p.1).sharedPositions => z a) = p.2)
    (hterminal : z ∘ (labels.path p.1).terminalEmbedding ν = σ)
    (position : SelectorTarget X e j ≃ Fin N) (q : Fin N)
    (u : Finset (Fin (lagrangeWidth jStar))) (hu : u ∈ lagrangeQueryDictionary jStar)
    {construction : TruncationConstruction labels} {data : TruncationData labels}
    {ψ : StageField j →ₗ[F2] F2} (hc : construction.Valid) (hd : construction.MatchesData data ψ)
    (hs : IsSummaryLayout data S layout)
    {gen : Code Basis.standard 64} {oracle : Code Basis.standard r} {slots : DirectEntryOracleRegs r}
    {invariant : Data r → Prop}
    {ws : SelectorUnitEntryWorkspace} {x : Data (r + 96)}
    (hgen : ∃ y, ExecBounded W L gen (x.comap (directSelectorUnitGeneratorBank r)) y genTime ∧
      DirectSelectorUnitGenerated W L ws (entryStream (pathEntryPlan construction p.1 ν u) 0)
        (x.comap (directSelectorUnitGeneratorBank r)) y)
    (hpc : x.regs (directSelectorUnitGeneratorBank r 8) = ws.stream)
    (hStack : x.regs (directSelectorUnitInterpreterBank r EntryRegs.stackBase) = stack)
    (hjStar : 1 ≤ jStar)
    (horacle : DirectEntryOracleSpecBounded W L (2 * (jStar + (j - jStar)) ^ 2) cost
      oracleBase oracleWords stack stackWords oracle slots
        (cast (congrArg StageEntries construction.stage_eq.symm) (EntryVector.ofBinary
          (tableRead (task.maskedTable hD diamond (lagrangeQueryDictionary j) κ
            (Pi.single (position.symm q) 1)) z))) invariant)
    (hW : stageFieldDegree (jStar + (j - jStar)) < W)
    (hsize : 2 * ((j - jStar) + loweringCount jStar (j - jStar)) + 1 ≤ stackWords)
    (hStackFit : Fits W (stack + stackWords)) (hStackBound : stack + stackWords ≤ L)
    (hsep : DisjointWords oracleBase oracleWords stack stackWords)
    (hMemFit : ∀ k < stackWords, Fits W (x.mem (stack + k)))
    (hSepDesc : DisjointWords ws.descriptors ws.descriptorWords stack stackWords)
    (hSepFrames : DisjointWords ws.frames ws.frameWords stack stackWords)
    (hSepStream : DisjointWords ws.stream ws.streamWords stack stackWords)
    (hSpace : 8 * (entryStream (pathEntryPlan construction p.1 ν u) 0).length ≤ ws.streamWords)
    (hSepOracle : DisjointWords oracleBase oracleWords ws.stream
      (8 * (entryStream (pathEntryPlan construction p.1 ν u) 0).length))
    (hInv : invariant (x.comap (directSelectorUnitOracleBank r)))
    (hInvGen : ∀ a b : Data r, invariant a → b.regs = a.regs →
      SelectorUnitEntryGenFrame ws a b → invariant b) :
    ∃ y, ExecBounded W L (directSelectorUnitCode gen oracle slots) x y
        (directSelectorUnitTime j jStar genTime cost) ∧
      y.regs (directSelectorUnitInterpreterBank r EntryRegs.result) = stageWord jStar
        (maskedSelectorEntryLinear task hD diamond S layout κ p ν σ u (Pi.single (position.symm q) 1)) ∧
      invariant (y.comap (directSelectorUnitOracleBank r)) ∧
      (∀ k : Fin 64, k.val < 9 → y.regs (directSelectorUnitGeneratorBank r k) =
        x.regs (directSelectorUnitGeneratorBank r k)) ∧
      y.regs (directSelectorUnitInterpreterBank r EntryRegs.stackBase) = stack ∧
      (∀ k < stackWords, Fits W (y.mem (stack + k))) ∧
      (∀ addr, OutsideWords ws.descriptors ws.descriptorWords addr →
        OutsideWords ws.frames ws.frameWords addr → OutsideWords ws.stream ws.streamWords addr →
        OutsideWords stack stackWords addr → OutsideWords oracleBase oracleWords addr →
        y.mem addr = x.mem addr) := by
  have hCard : u.card ≤ lagrangeQueryCap jStar := (Finset.mem_filter.mp hu).2
  obtain ⟨y, hy, hValue, hInvariant, hInputs, hStackOut, hStackWords, hFrame⟩ :=
    direct_selector_unit_execBounded construction p.1 ν u hgen hpc hStack hjStar hCard
      horacle hW hsize hStackFit hStackBound hsep hMemFit hSepDesc hSepFrames hSepStream hSpace
      hSepOracle hInv hInvGen
  rw [masked_selector_entry_eq_path_plan_of_extension task hD diamond S layout κ p ν σ
    z hshared hterminal u hu hc hd hs]
  exact ⟨y, hy, hValue, hInvariant, hInputs, hStackOut, hStackWords, hFrame⟩


private theorem outside_of_selector_workspace {outer span base words addr : ℕ}
    (h : outer ≤ base ∧ base + words ≤ outer + span) (ha : OutsideWords outer span addr) :
    OutsideWords base words addr :=
  ha.imp (fun hl => hl.trans_le h.1) (fun hr => h.2.trans hr)

set_option maxHeartbeats 1000000 in
open Classical in
/-- The factor writer evaluates each matching-term mask on every colex unit ordinal. -/
theorem direct_recursive_selector_linear_units_of_path
    {DB Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
    {D e j jStar r W L genTime cost oracleBase oracleWords stack stackWords N : ℕ}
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
    (regions : SelectorFactorRegions) (ws : SelectorUnitEntryWorkspace)
    (gen : Code Basis.standard 64) (oracle : Code Basis.standard r) (slots : DirectEntryOracleRegs r)
    (ordinal : Fin r) (ready : Data (r + 96) → Prop) (invariant : Fin N → Data r → Prop)
    (hInterp : SelectorUnitInterpreterBounds W L j jStar stack stackWords oracleBase oracleWords
      regions.scratch regions.scratchWords ws)
    (hW : stageFieldDegree (jStar + (j - jStar)) < W) :
    let terms := terminalTermFactorEquiv tower term
    let unitSlots := directSelectorUnitSlots ordinal
    (∀ a, 8 * (entryStream (pathEntryPlan construction p.1 ν (terms a).val) 0).length ≤ ws.streamWords) →
    (∀ x, ready x →
      x.regs (directSelectorUnitGeneratorBank r 8) = ws.stream ∧
      x.regs (directSelectorUnitInterpreterBank r EntryRegs.stackBase) = stack ∧
      ∀ k < stackWords, Fits W (x.mem (stack + k))) →
    (∀ x a, ready x → x.regs (directSelectorUnitMask r) = finsetPositionMask (terms a).val →
      let input := x.comap (directSelectorUnitGeneratorBank r)
      let stream := entryStream (pathEntryPlan construction p.1 ν (terms a).val) 0
      ∃ y, ExecBounded W L gen input y genTime ∧ DirectSelectorUnitGenerated W L ws stream input y) →
    (∀ q, DirectEntryOracleSpecBounded W L (2 * (jStar + (j - jStar)) ^ 2) cost
      oracleBase oracleWords stack stackWords oracle slots
      (cast (congrArg StageEntries construction.stage_eq.symm) (EntryVector.ofBinary
        (tableRead (task.maskedTable hD diamond (lagrangeQueryDictionary j) κ
          (Pi.single (position.symm q) 1)) z))) (invariant q)) →
    (∀ x a, ready x → ready (x.set (directSelectorUnitMask r) (finsetPositionMask (terms a).val))) →
    (∀ x q, ready x →
      let y := x.set unitSlots.ordinal q.val
      ready y ∧ invariant q (y.comap (directSelectorUnitOracleBank r))) →
    (∀ q (a b : Data r), invariant q a → b.regs = a.regs →
      SelectorUnitEntryGenFrame ws a b → invariant q b) →
    (∀ (x y : Data (r + 96)) (q : Fin N), ready x →
      invariant q (y.comap (directSelectorUnitOracleBank r)) →
      (∀ k : Fin 64, k.val < 9 → y.regs (directSelectorUnitGeneratorBank r k) =
        x.regs (directSelectorUnitGeneratorBank r k)) →
      y.regs (directSelectorUnitInterpreterBank r EntryRegs.stackBase) = stack →
      (∀ k < stackWords, Fits W (y.mem (stack + k))) →
      FrameWords x y regions.scratch regions.scratchWords → ready y) →
    (∀ x {addr value : ℕ}, ready x → regions.rows ≤ addr →
      addr < regions.rows + 2 ^ jStar * (N + 1) → Fits W value → ready (x.write addr value)) →
    (∀ x y, ready x → y.regs = x.regs →
      FrameWords x y regions.descriptors (2 * 2 ^ jStar) → ready y) →
    SelectorLinearFactorUnits W L (directSelectorUnitTime j jStar genTime cost)
      regions (directSelectorUnitCode gen oracle slots) unitSlots (directSelectorUnitMask r)
      (fun a => finsetPositionMask (terms a).val)
      (fun a q => maskedSelectorEntryLinear task hD diamond S layout κ p ν σ (terms a).val
        (Pi.single (position.symm q) 1)) ready := by
  intro terms unitSlots hStream hInput hGen hOracle hChoose hOrdinal hInvGen hRestore hRow hDesc
  refine ⟨hChoose, ?_, hRow, hDesc⟩
  intro x a q hx hMask
  let y := x.set unitSlots.ordinal q.val
  let u := (terms a).val
  have hMaskSep : directSelectorUnitMask r ≠ unitSlots.ordinal := by
    intro h
    have hv : 3 = 32 + ordinal.val + 64 := congrArg Fin.val h
    omega
  have hyMask : y.regs (directSelectorUnitMask r) = finsetPositionMask u :=
    (Data.set_regs_of_ne hMaskSep _).trans hMask
  obtain ⟨hyReady, hyOracle⟩ := hOrdinal x q hx
  obtain ⟨hyPC, hyStackBase, hyStack⟩ := hInput y hyReady
  have hOracleStream : DisjointWords oracleBase oracleWords ws.stream
      (8 * (entryStream (pathEntryPlan construction p.1 ν u) 0).length) :=
    hInterp.oracle_stream.imp id (fun h => (Nat.add_le_add_left (hStream a) _).trans h)
  obtain ⟨b, hb, hbValue, hbOracle, hbArgs, hbStackBase, hbStack, hbFrame⟩ :=
    direct_nonroot_unit_entry_execBounded task hD diamond S layout κ p ν σ z hshared hterminal
      position q u (terminal_term_factor_mem_query tower term a) hc hd hs
      (hGen y a hyReady hyMask) hyPC hyStackBase hjStar (hOracle q) hW hInterp.stack_size
      hInterp.stack_fit hInterp.stack_below hInterp.oracle_stack hyStack hInterp.descriptors_stack
      hInterp.frames_stack hInterp.stream_stack (hStream a) hOracleStream hyOracle (hInvGen q)
  have hFrame : FrameWords y b regions.scratch regions.scratchWords := by
    intro addr ha
    exact hbFrame addr (outside_of_selector_workspace hInterp.descriptor_frame ha)
      (outside_of_selector_workspace hInterp.frame_frame ha)
      (outside_of_selector_workspace hInterp.stream_frame ha)
      (outside_of_selector_workspace hInterp.stack_frame ha)
      (outside_of_selector_workspace hInterp.oracle_frame ha)
  exact ⟨b, hb, hRestore y b q hyReady hbOracle hbArgs hbStackBase hbStack hFrame,
    (hbArgs 3 (by decide)).trans hyMask, hbValue, hFrame⟩

end DesignPIR.Lib.RTreeTime
