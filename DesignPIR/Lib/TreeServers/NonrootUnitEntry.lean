import DesignPIR.Lib.TreeServers.SelectorCompletedWord
import DesignPIR.Lib.Summaries.SelectorUnitEntry
import DesignPIR.Lib.Summaries.SelectorLinearFactors

/-! Evaluate a nonroot selector entry on one colex unit query using its parent oracle. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM RamKit Tables Summaries SummariesAlt

open Classical in
/-- The generator and interpreter compute a coefficient input of the frozen
nonroot selector. The bounded oracle reads the parent table for the completed word. -/
theorem nonroot_unit_entry_execBounded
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
    {oracle : Code Basis.standard r} {slots : EntryOracleRegs r} {invariant : Data r → Prop}
    {ws : SelectorUnitEntryWorkspace} {x : Data (r + 82)}
    (hgen : ∃ y, ExecBounded W L entryGeneratorCode (x.comap (selectorUnitGeneratorBank r)) y genTime ∧
      SelectorUnitEntryGenerated W L ws (entryStream (pathEntryPlan construction p.1 ν u) 0)
        (x.comap (selectorUnitGeneratorBank r)) y)
    (hpc : x.regs (selectorUnitGeneratorBank r EntryGeneratorRegs.streamBase) = ws.stream)
    (hStack : x.regs (selectorUnitInterpreterBank r EntryRegs.stackBase) = stack)
    (hjStar : 1 ≤ jStar)
    (horacle : EntryOracleSpecBounded W L (2 * (jStar + (j - jStar)) ^ 2) cost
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
    (hInv : invariant (x.comap (selectorUnitOracleBank r)))
    (hInvGen : ∀ a b : Data r, invariant a → b.regs = a.regs →
      SelectorUnitEntryGenFrame ws a b → invariant b) :
    ∃ y, ExecBounded W L (selectorUnitEntryCode oracle slots) x y
        (genTime + summaryUnitPathTime j jStar cost + 1) ∧
      y.regs (selectorUnitInterpreterBank r EntryRegs.result) = stageWord jStar
        (maskedSelectorEntryLinear task hD diamond S layout κ p ν σ u (Pi.single (position.symm q) 1)) ∧
      invariant (y.comap (selectorUnitOracleBank r)) ∧
      (∀ k : Fin 50, k.val < 9 → y.regs (selectorUnitGeneratorBank r k) =
        x.regs (selectorUnitGeneratorBank r k)) ∧
      y.regs (selectorUnitInterpreterBank r EntryRegs.stackBase) = stack ∧
      (∀ k < stackWords, Fits W (y.mem (stack + k))) ∧
      (∀ addr, OutsideWords ws.descriptors ws.descriptorWords addr →
        OutsideWords ws.frames ws.frameWords addr → OutsideWords ws.stream ws.streamWords addr →
        OutsideWords stack stackWords addr → OutsideWords oracleBase oracleWords addr →
        y.mem addr = x.mem addr) := by
  have hCard : u.card ≤ lagrangeQueryCap jStar := (Finset.mem_filter.mp hu).2
  obtain ⟨y, hy, hValue, hInvariant, hInputs, hStackOut, hStackWords, hFrame⟩ :=
    selector_unit_entry_execBounded construction p.1 ν u hgen hpc hStack hjStar hCard
      horacle hW hsize hStackFit hStackBound hsep hMemFit hSepDesc hSepFrames hSepStream hSpace
      hSepOracle hInv hInvGen
  rw [masked_selector_entry_eq_path_plan_of_extension task hD diamond S layout κ p ν σ
    z hshared hterminal u hu hc hd hs]
  exact ⟨y, hy, hValue, hInvariant, hInputs, hStackOut, hStackWords, hFrame⟩

/-- Adapt the completed entry call to the row builder's selected mask and unit ordinal.
The factor writer sets these two inputs before invoking its callback. -/
theorem selector_linear_factor_units_of_entries {r F N jStar W L cost : ℕ}
    (regions : SelectorFactorRegions) (oracle : Code Basis.standard r) (slots : EntryOracleRegs r)
    (ordinal : Fin r) (sets : Fin F → Finset (Fin (lagrangeWidth jStar)))
    (values : Fin F → Fin N → StageField jStar) (ready : Data (r + 82) → Prop)
    (hChoose : ∀ x i, ready x → ready (x.set (selectorUnitMask r) (finsetPositionMask (sets i))))
    (hRun : ∀ (x : Data (r + 82)) (i : Fin F) (t : Fin N), ready x →
      x.regs (selectorUnitMask r) = finsetPositionMask (sets i) →
      let y := x.set (selectorUnitEntrySlots ordinal).ordinal t.val
      ∃ z, ExecBounded W L (selectorUnitEntryCode oracle slots) y z cost ∧
        ready z ∧ z.regs (selectorUnitMask r) = y.regs (selectorUnitMask r) ∧
        z.regs (selectorUnitEntrySlots ordinal).result = stageWord jStar (values i t) ∧
        FrameWords y z regions.scratch regions.scratchWords)
    (hRow : ∀ x {addr value : ℕ}, ready x → regions.rows ≤ addr →
      addr < regions.rows + F * (N + 1) → Fits W value → ready (x.write addr value))
    (hDesc : ∀ x y, ready x → y.regs = x.regs →
      FrameWords x y regions.descriptors (2 * F) → ready y) :
    SelectorLinearFactorUnits W L cost regions (selectorUnitEntryCode oracle slots)
      (selectorUnitEntrySlots ordinal) (selectorUnitMask r) (fun i => finsetPositionMask (sets i))
      values ready := by
  refine ⟨hChoose, ?_, hRow, hDesc⟩
  intro x i t hx hi
  obtain ⟨y, hy, hyReady, hyMask, hyValue, hyFrame⟩ := hRun x i t hx hi
  have hSep : selectorUnitMask r ≠ (selectorUnitEntrySlots ordinal).ordinal := by
    intro he
    have h := congrArg Fin.val he
    change 3 = 32 + ordinal.val + 50 at h
    omega
  exact ⟨y, hy, hyReady, hyMask.trans ((Data.set_regs_of_ne hSep _).trans hi), hyValue, hyFrame⟩

end DesignPIR.Lib.TreeServers
