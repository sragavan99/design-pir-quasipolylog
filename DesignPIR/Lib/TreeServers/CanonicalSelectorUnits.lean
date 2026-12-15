import DesignPIR.Lib.TreeServers.CanonicalRecursiveSelector
import DesignPIR.Lib.TreeServers.RecursiveSelectorEntries

/-! Preserve the native parent entry inputs through the matching-term factor sweep. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM Finset RamKit Summaries SummariesAlt Tables

set_option autoImplicit false

private theorem selectorUnitOracleBank_injective (r : ℕ) : (selectorUnitOracleBank r).Injective := by
  intro a b h
  have hv : 32 + a.val + 50 = 32 + b.val + 50 := congrArg Fin.val h
  exact Fin.ext (by omega)

/-- The path inputs and completed record remain available for the current
terminal. The interpreter may update the stack with fitted words. -/
structure CanonicalSelectorUnitReady {header parent : ℕ}
    (native : RecursiveSelectorProviderSlots header parent) (words : Fin header → ℕ)
    (memory : ℕ → ℕ) (readOnlyEnd j jStar ν preorder moduli stack stackWords record W : ℕ)
    (ws : SelectorUnitEntryWorkspace) (x : Data (recursiveSelectorOracleRegisters header parent + 82)) : Prop where
  entry : NonrootEntryArgsAt id jStar (j - jStar) ν preorder moduli ws stack x
  oracle : SelectorOracleHeaderReady native words readOnlyEnd memory j
    (x.comap (selectorUnitOracleBank (recursiveSelectorOracleRegisters header parent)))
  record_eq : (x.comap (selectorUnitOracleBank (recursiveSelectorOracleRegisters header parent))).regs
    (recursiveSelectorOracleBanks native).regs.record = record
  stack_fit : ∀ k < stackWords, Fits W (x.mem (stack + k))

private theorem selector_unit_generator_args_of_frame {r s jStar depth ordinal preorder moduli stack : ℕ}
    {bank : Fin (r + 82) → Fin s} {ws : SelectorUnitEntryWorkspace} {x y : Data s}
    (h : NonrootEntryArgsAt bank jStar depth ordinal preorder moduli ws stack x)
    (hGen : ∀ k : Fin 50, k.val < 9 → k ≠ EntryGeneratorRegs.inputMask →
      y.regs (bank (selectorUnitGeneratorBank r k)) = x.regs (bank (selectorUnitGeneratorBank r k)))
    (hStack : y.regs (bank (selectorUnitInterpreterBank r EntryRegs.stackBase)) = stack) :
    NonrootEntryArgsAt bank jStar depth ordinal preorder moduli ws stack y :=
  ⟨(hGen _ (by decide) (by decide)).trans h.bottom, (hGen _ (by decide) (by decide)).trans h.top,
    (hGen _ (by decide) (by decide)).trans h.ordinal_eq, (hGen _ (by decide) (by decide)).trans h.preorder_eq,
    (hGen _ (by decide) (by decide)).trans h.modulus_eq, (hGen _ (by decide) (by decide)).trans h.descriptors,
    (hGen _ (by decide) (by decide)).trans h.frames, (hGen _ (by decide) (by decide)).trans h.stream, hStack⟩

/-- A term product changes its own three intervals. Keep the entry inputs when
those intervals start after both the retained prefix and the interpreter stack. -/
theorem CanonicalSelectorUnitReady.of_memory_frame {header parent : ℕ}
    {native : RecursiveSelectorProviderSlots header parent} {words : Fin header → ℕ}
    {memory : ℕ → ℕ} {readOnlyEnd j jStar ν preorder moduli stack stackWords record W : ℕ}
    {ws : SelectorUnitEntryWorkspace} {x y : Data (recursiveSelectorOracleRegisters header parent + 82)}
    (hx : CanonicalSelectorUnitReady native words memory readOnlyEnd j jStar ν preorder moduli stack stackWords record W ws x)
    (hRegs : y.regs = x.regs) (hMem : ∀ a < readOnlyEnd, y.mem a = x.mem a)
    (hStack : ∀ k < stackWords, y.mem (stack + k) = x.mem (stack + k)) :
    CanonicalSelectorUnitReady native words memory readOnlyEnd j jStar ν preorder moduli stack stackWords record W ws y := by
  have hKeep k : (y.comap (selectorUnitOracleBank (recursiveSelectorOracleRegisters header parent))).regs k =
      (x.comap (selectorUnitOracleBank (recursiveSelectorOracleRegisters header parent))).regs k :=
    congrFun hRegs _
  exact ⟨selector_unit_generator_args_of_frame hx.entry (fun k _ _ => congrFun hRegs _)
    ((congrFun hRegs _).trans hx.entry.stack_eq),
    ⟨hx.oracle.header.of_frame (fun k => hKeep _) hMem, (hKeep _).trans hx.oracle.width,
      (hKeep _).trans hx.oracle.cap⟩, (hKeep _).trans hx.record_eq,
    fun k hk => (hStack k hk).symm ▸ hx.stack_fit k hk⟩

set_option maxHeartbeats 1000000 in
open Classical in
/-- Instantiate every unit call of one matching term using the fixed parent code
and the retained preorder and modulus tables. -/
theorem canonical_recursive_selector_units
    {DB Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
    {D e j jStar m header parent W L parentCost oracleBase oracleWords stack stackWords N preorder moduli
      desc frames stream streamWords readOnlyEnd : ℕ}
    {labels : TruncationLabels j jStar}
    (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet)
    (S : BlockSummaryFamily Alphabet labels) (layout : BlockSummaryLayout Alphabet jStar)
    (κ : I) (p : TabulationPair Alphabet labels) (ν : Fin (truncationBlocks j jStar))
    (σ : Fin (lagrangeWidth jStar) → Alphabet) (z : Fin (lagrangeWidth j) → Alphabet)
    (letter : Alphabet ≃ Fin (2 ^ m))
    (hshared : (fun a : (labels.path p.1).sharedPositions => z a) = p.2)
    (hterminal : z ∘ (labels.path p.1).terminalEmbedding ν = σ)
    (position : SelectorTarget X e j ≃ Fin N)
    {construction : TruncationConstruction labels} {data : TruncationData labels}
    {ψ : StageField j →ₗ[F2] F2} (hc : construction.Valid) (hd : construction.MatchesData data ψ)
    (hs : IsSummaryLayout data S layout) (tower : Legacy.Statements.lem_tower) (hjStar : 1 ≤ jStar)
    (term : SelectorMatchingTerm jStar ((labels.path p.1).terminalAnswerSet ν))
    (regions : SelectorFactorRegions) (native : RecursiveSelectorProviderSlots header parent)
    (provider : Code Basis.standard parent) (words : Fin header → ℕ) (memory : ℕ → ℕ)
    (hProvider : ExactSelectorTableProvider (W := W) (L := L) (cost := parentCost)
      (base := oracleBase) (span := oracleWords) task hD diamond κ position letter native.tableRegs provider
      (SelectorHeaderReady native.global words readOnlyEnd memory))
    (hGen : SelectorUnitGeneratorBounds W L j jStar preorder moduli desc frames stream streamWords) :
    let ws := SelectorUnitEntryWorkspace.forPath j jStar desc frames stream streamWords
    let terms := terminalTermFactorEquiv tower term
    let banks := recursiveSelectorOracleBanks native
    let cost := parentUnitOracleTime j (header + 3 + parentCost)
    let ready := CanonicalSelectorUnitReady native words memory readOnlyEnd j jStar ν.val preorder moduli
      stack stackWords (recordCode letter z).val W ws
    SelectorUnitInterpreterBounds W L j jStar stack stackWords oracleBase oracleWords
      regions.scratch regions.scratchWords ws →
    stageFieldDegree (jStar + (j - jStar)) < W →
    (∀ a, 8 * (entryStream (pathEntryPlan construction p.1 ν (terms a).val) 0).length ≤ streamWords) →
    (∀ v ∈ (decodedPathOfTrace (j - jStar) (construction.label p.1).val).workspaceWords, Fits W v) →
    Block.HoldsList preorder (decodedPathOfTrace (j - jStar) (construction.label p.1).val).workspaceWords memory →
    EntryModuliAt moduli (jStar + (j - jStar)) memory →
    preorder + (decodedPathOfTrace (j - jStar) (construction.label p.1).val).workspaceWords.length ≤ readOnlyEnd →
    moduli + jStar + (j - jStar) + 1 ≤ readOnlyEnd →
    readOnlyEnd ≤ oracleBase → readOnlyEnd ≤ stack →
    readOnlyEnd ≤ ws.descriptors → readOnlyEnd ≤ ws.frames → readOnlyEnd ≤ ws.stream →
    max readOnlyEnd (stack + stackWords) ≤ regions.rows →
    max readOnlyEnd (stack + stackWords) ≤ regions.descriptors →
    SelectorLinearFactorUnits W L (entryGeneratorCost jStar (j - jStar) + summaryUnitPathTime j jStar cost + 1)
      regions (recursiveParentUnitCode banks provider) (selectorUnitEntrySlots banks.regs.ordinal)
      (selectorUnitMask banks.size) (fun a => finsetPositionMask (terms a).val)
      (fun a q => maskedSelectorEntryLinear task hD diamond S layout κ p ν σ (terms a).val
        (Pi.single (position.symm q) 1)) ready := by
  intro ws terms banks cost ready hInterp hW hStream hWords hPath hModuli hPathEnd hModEnd
    hOracleBase hStack hDesc hFrames hStreamBase hRow hMeta
  let r := banks.size
  let ob := selectorUnitOracleBank r
  let target := (selectorUnitEntrySlots banks.regs.ordinal).ordinal
  let invariant (q : Fin N) (x : Data r) :=
    x.regs banks.regs.ordinal = q.val ∧ x.regs banks.regs.record = (recordCode letter z).val ∧
      SelectorOracleHeaderReady native words readOnlyEnd memory j x
  have hStackWord {x : Data (r + 82)} (hx : ready x) :
      x.regs (selectorUnitInterpreterBank r EntryRegs.stackBase) = stack := hx.entry.stack_eq
  have hArgsKeep (x y : Data (r + 82)) (hx : ready x)
      (hGen : ∀ k : Fin 50, k.val < 9 → k ≠ EntryGeneratorRegs.inputMask →
        y.regs (selectorUnitGeneratorBank r k) =
        x.regs (selectorUnitGeneratorBank r k))
      (hStackBase : y.regs (selectorUnitInterpreterBank r EntryRegs.stackBase) = stack)
      (hy : SelectorOracleHeaderReady native words readOnlyEnd memory j (y.comap ob))
      (hr : (y.comap ob).regs banks.regs.record = (recordCode letter z).val)
      (hm : ∀ k < stackWords, Fits W (y.mem (stack + k))) : ready y :=
    ⟨selector_unit_generator_args_of_frame hx.entry hGen hStackBase, hy, hr, hm⟩
  have hTop : jStar + (j - jStar) = j := construction.stage_eq
  have hParentWidth : lagrangeWidth j ≤ W := hTop ▸ hGen.width.le
  apply recursive_selector_linear_units_of_path task hD diamond S layout κ p ν σ z hshared hterminal
    position hc hd hs tower hjStar term regions _ banks.regs.slots banks.regs.ordinal ready invariant hGen
    hInterp hW hStream hWords
  · intro x hx
    refine ⟨hx.entry, hPath.frame ?_, ?_, hx.stack_fit⟩
    · intro addr _ ha
      exact hx.oracle.header.memory_eq addr (ha.trans_le hPathEnd)
    · intro i hi
      exact (hx.oracle.header.memory_eq (moduli + i) (by omega)).trans (hModuli i hi)
  · intro q
    exact canonical_recursive_parent_unit_oracle_specBounded hTop task hD diamond κ position q letter z
      native provider words memory hProvider hParentWidth hOracleBase hStack
  · intro x a hx
    let y := x.set (selectorUnitMask r) (finsetPositionMask (terms a).val)
    have hv : ∀ i : Fin r, ob i ≠ selectorUnitMask r := by
      intro i h
      have hh : 32 + i.val + 50 = 3 := congrArg Fin.val h
      omega
    have hyOb : y.comap ob = x.comap ob := Data.comap_set_of_forall_ne _ _ _ hv
    apply hArgsKeep x y hx _ _ (hyOb.symm ▸ hx.oracle) (hyOb.symm ▸ hx.record_eq) hx.stack_fit
    · intro k _ hk
      apply Data.set_regs_of_ne
      intro he
      exact hk (Fin.ext (congrArg (fun i : Fin (r + 82) => i.val) he))
    · exact (Data.set_regs_of_ne (by
        intro h
        exact (by decide : (52 : ℕ) ≠ 3) (congrArg Fin.val h)) _).trans (hStackWord hx)
  · intro x q hx
    let y := x.set target q.val
    have hyOb : y.comap ob = (x.comap ob).set banks.regs.ordinal q.val :=
      Data.comap_set (selectorUnitOracleBank_injective r) _ _ _
    have hSetOracle : SelectorOracleHeaderReady native words readOnlyEnd memory j
        ((x.comap ob).set banks.regs.ordinal q.val) := by
      refine ⟨hx.oracle.header.of_frame ?_ (fun _ _ => rfl), ?_, ?_⟩
      · intro i
        exact Data.set_regs_of_ne (by
          intro h
          have hv : 25 + i.val = 3 := congrArg Fin.val h
          omega) _
      · exact (Data.set_regs_of_ne (by
          intro h
          exact (by decide : (4 : ℕ) ≠ 3) (congrArg Fin.val h)) _).trans hx.oracle.width
      · exact (Data.set_regs_of_ne (by
          intro h
          exact (by decide : (5 : ℕ) ≠ 3) (congrArg Fin.val h)) _).trans hx.oracle.cap
    have hyOracle : SelectorOracleHeaderReady native words readOnlyEnd memory j (y.comap ob) :=
      hyOb.symm ▸ hSetOracle
    have hyRecord : (y.comap ob).regs banks.regs.record = (recordCode letter z).val := by
      rw [hyOb]
      exact (Data.set_regs_of_ne (by
        intro h
        exact (by decide : (2 : ℕ) ≠ 3) (congrArg Fin.val h)) _).trans hx.record_eq
    refine ⟨hArgsKeep x y hx ?_ ?_ hyOracle hyRecord hx.stack_fit, ?_, hyRecord, hyOracle⟩
    · intro k hk _
      apply Data.set_regs_of_ne
      intro h
      have hv : k.val = 32 + banks.regs.ordinal.val + 50 := congrArg Fin.val h
      omega
    · exact (Data.set_regs_of_ne (by
        intro h
        have hv : (52 : ℕ) = 32 + banks.regs.ordinal.val + 50 := congrArg Fin.val h
        omega) _).trans (hStackWord hx)
    · change (y.comap ob).regs banks.regs.ordinal = q.val
      exact (congrArg (fun b => b.regs banks.regs.ordinal) hyOb).trans (Data.set_regs_self ..)
  · intro q a b ha hRegs hFrame
    obtain ⟨hOrdinal, hRecord, hReady⟩ := ha
    exact ⟨(congrFun hRegs _).trans hOrdinal, (congrFun hRegs _).trans hRecord,
      ⟨hReady.header.of_frame (fun i => congrFun hRegs _) (fun addr hAddr =>
        hFrame addr (.inl (hAddr.trans_le hDesc)) (.inl (hAddr.trans_le hFrames)) (.inl (hAddr.trans_le hStreamBase))),
        (congrFun hRegs _).trans hReady.width, (congrFun hRegs _).trans hReady.cap⟩⟩
  · intro x y q hx hy hArgs hStackBase hFits _
    exact hArgsKeep x y hx (fun k hk _ => hArgs k hk) hStackBase hy.2.2 hy.2.1 hFits
  · intro x addr value hx hAddr _ _
    refine hx.of_memory_frame rfl (fun a ha => Data.write_mem_of_ne ?_ _)
      (fun k hk => Data.write_mem_of_ne ?_ _)
    · have := le_max_left readOnlyEnd (stack + stackWords)
      omega
    · have := le_max_right readOnlyEnd (stack + stackWords)
      omega
  · intro x y hx hRegs hFrame
    refine hx.of_memory_frame hRegs (fun a ha => hFrame a (.inl ?_))
      (fun k hk => hFrame _ (.inl ?_))
    · have := le_max_left readOnlyEnd (stack + stackWords)
      omega
    · have := le_max_right readOnlyEnd (stack + stackWords)
      omega

end DesignPIR.Lib.TreeServers
