import DesignPIR.Lib.TreeServers.CanonicalMatchingTerms

/-! The persistent inputs of a selected factor are independent of its letter and position. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM Finset RamKit Summaries SummariesAlt Tables TreeBuild TreeClient

set_option autoImplicit false

/-- Entry state common to all selected terminals at one ancestor. -/
structure CanonicalFactorUnitState {parent : ℕ} (native : RecursiveSelectorProviderSlots 7 parent)
    (words : Fin 7 → ℕ) (memory : ℕ → ℕ)
    (readOnlyEnd j jStar preorder moduli stack stackWords W : ℕ)
    (ws : SelectorUnitEntryWorkspace) (x : Data (recursiveSelectorOracleRegisters 7 parent + 82)) : Prop where
  entry : ∃ ν, NonrootEntryArgsAt id jStar (j - jStar) ν preorder moduli ws stack x
  oracle : SelectorOracleHeaderReady native words readOnlyEnd memory j
    (x.comap (selectorUnitOracleBank (recursiveSelectorOracleRegisters 7 parent)))
  stack_fit : ∀ k < stackWords, Fits W (x.mem (stack + k))

theorem CanonicalFactorUnitState.with_terminal {parent : ℕ} {native : RecursiveSelectorProviderSlots 7 parent}
    {words : Fin 7 → ℕ} {memory : ℕ → ℕ}
    {readOnlyEnd j jStar preorder moduli stack stackWords W ν record : ℕ}
    {ws : SelectorUnitEntryWorkspace} {x : Data (recursiveSelectorOracleRegisters 7 parent + 82)}
    (h : CanonicalFactorUnitState native words memory readOnlyEnd j jStar preorder moduli stack stackWords W ws x)
    (hOrdinal : x.regs (selectorUnitGeneratorBank (recursiveSelectorOracleRegisters 7 parent)
      EntryGeneratorRegs.ordinal) = ν)
    (hRecord : (x.comap (selectorUnitOracleBank (recursiveSelectorOracleRegisters 7 parent))).regs
      (recursiveSelectorOracleBanks native).regs.record = record) :
    CanonicalSelectorUnitReady native words memory readOnlyEnd j jStar ν preorder moduli stack stackWords record W ws x := by
  obtain ⟨_, hEntry⟩ := h.entry
  exact ⟨{ hEntry with ordinal_eq := hOrdinal }, h.oracle, hRecord, h.stack_fit⟩

theorem CanonicalSelectorUnitReady.toFactorUnitState {parent : ℕ} {native : RecursiveSelectorProviderSlots 7 parent}
    {words : Fin 7 → ℕ} {memory : ℕ → ℕ}
    {readOnlyEnd j jStar ν preorder moduli stack stackWords record W : ℕ}
    {ws : SelectorUnitEntryWorkspace} {x : Data (recursiveSelectorOracleRegisters 7 parent + 82)}
    (h : CanonicalSelectorUnitReady native words memory readOnlyEnd j jStar ν preorder moduli stack stackWords record W ws x) :
    CanonicalFactorUnitState native words memory readOnlyEnd j jStar preorder moduli stack stackWords W ws x :=
  ⟨⟨ν, h.entry⟩, h.oracle, h.stack_fit⟩

/-- Carry the selected ancestor's static state across changes to the terminal and record slots. -/
theorem CanonicalFactorUnitState.frame {parent : ℕ} {native : RecursiveSelectorProviderSlots 7 parent}
    {words : Fin 7 → ℕ} {memory : ℕ → ℕ} {readOnlyEnd j jStar preorder moduli stack stackWords W : ℕ}
    {ws : SelectorUnitEntryWorkspace} {x y : Data (recursiveSelectorOracleRegisters 7 parent + 82)}
    (h : CanonicalFactorUnitState native words memory readOnlyEnd j jStar preorder moduli stack stackWords W ws x)
    (hGen : ∀ k : Fin 50, k.val < 9 → k ≠ EntryGeneratorRegs.ordinal →
      y.regs (selectorUnitGeneratorBank _ k) = x.regs (selectorUnitGeneratorBank _ k))
    (hStackBase : y.regs (selectorUnitInterpreterBank _ EntryRegs.stackBase) =
      x.regs (selectorUnitInterpreterBank _ EntryRegs.stackBase))
    (hHeader : ∀ i, y.regs (selectorUnitOracleBank _ (recursiveSelectorOracleGlobal 7 parent i)) =
      x.regs (selectorUnitOracleBank _ (recursiveSelectorOracleGlobal 7 parent i)))
    (hWidth : y.regs (selectorUnitOracleBank _ (recursiveSelectorOracleBanks native).width) =
      x.regs (selectorUnitOracleBank _ (recursiveSelectorOracleBanks native).width))
    (hCap : y.regs (selectorUnitOracleBank _ (recursiveSelectorOracleBanks native).cap) =
      x.regs (selectorUnitOracleBank _ (recursiveSelectorOracleBanks native).cap))
    (hMem : ∀ a < readOnlyEnd, y.mem a = x.mem a)
    (hStack : ∀ k < stackWords, y.mem (stack + k) = x.mem (stack + k)) :
    CanonicalFactorUnitState native words memory readOnlyEnd j jStar preorder moduli stack stackWords W ws y := by
  obtain ⟨_, hEntry⟩ := h.entry
  exact ⟨⟨_, (hGen _ (by decide) (by decide)).trans hEntry.bottom,
    (hGen _ (by decide) (by decide)).trans hEntry.top, rfl,
    (hGen _ (by decide) (by decide)).trans hEntry.preorder_eq,
    (hGen _ (by decide) (by decide)).trans hEntry.modulus_eq,
    (hGen _ (by decide) (by decide)).trans hEntry.descriptors,
    (hGen _ (by decide) (by decide)).trans hEntry.frames,
    (hGen _ (by decide) (by decide)).trans hEntry.stream,
    hStackBase.trans hEntry.stack_eq⟩,
    ⟨h.oracle.header.of_frame hHeader hMem, hWidth.trans h.oracle.width, hCap.trans h.oracle.cap⟩,
    fun k hk => (hStack k hk).symm ▸ h.stack_fit k hk⟩

/-- Numerical positions of the initialized factor registers outside the term bank. -/
def canonicalFactorFixedReg (i : ℕ) : Prop :=
  i ∈ ([3, 4, 5, 6, 13, 15, 16, 20, 26, 28, 29, 30, 32, 33] : List ℕ)

def canonicalFactorWriterReg (i : ℕ) : Prop := i ∈ ([3, 18, 19] : List ℕ)

/-- A single shared setup supplies the inputs retained across factor calls. -/
structure CanonicalFactorState {parent : ℕ} (native : RecursiveSelectorProviderSlots 7 parent)
    (words : Fin 7 → ℕ) (memory : ℕ → ℕ)
    (readOnlyEnd j jStar preorder moduli stack stackWords W base stride level N : ℕ)
    (ws : SelectorUnitEntryWorkspace)
    (model x : Data (recursiveSelectorFactorRegisters 7 parent)) : Prop where
  fixed : ∀ i, canonicalFactorFixedReg i.val → x.regs i = model.regs i
  writer : ∀ i : Fin 56, canonicalFactorWriterReg i.val →
    x.regs ((recursiveSelectorFactorBanks native).writer i) =
      model.regs ((recursiveSelectorFactorBanks native).writer i)
  inputs : ∀ i, x.regs ((recursiveSelectorFactorBanks native).term
        (selectorTermSetupInputBank (recursiveSelectorOracleRegisters 7 parent + 82) i)) =
    canonicalSelectorTermInputValues base stride level jStar N i
  identity : x.mem (canonicalSelectorTermWorkspace base stride level).one = stageWord jStar 1
  unit : CanonicalFactorUnitState native words memory readOnlyEnd j jStar preorder moduli stack stackWords W ws
    (x.comap (recursiveSelectorUnitBank (recursiveSelectorFactorBanks native)))

/-- Registers that have to survive the nonroot factor's setup and padding passes. -/
def canonicalFactorPersistentReg (parent i : ℕ) : Prop :=
  canonicalFactorFixedReg i ∨ i ∈ ([81, 96, 97] : List ℕ) ∨
    (150 ≤ i ∧ i < 159 ∧ i ≠ 152) ∨ i = 202 ∨ i = 236 ∨ i = 237 ∨
    (257 ≤ i ∧ i < 264) ∨ parent + 320 ≤ i

private theorem canonical_factor_persistent_above_padding {parent i : ℕ}
    (h : canonicalFactorPersistentReg parent i) :
    (3 ≤ i ∧ i ≤ 6) ∨ 13 ≤ i := by
  unfold canonicalFactorPersistentReg canonicalFactorFixedReg at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega

theorem CanonicalFactorState.frame {parent : ℕ} {native : RecursiveSelectorProviderSlots 7 parent}
    {words : Fin 7 → ℕ} {memory : ℕ → ℕ}
    {readOnlyEnd j jStar preorder moduli stack stackWords W base stride level N : ℕ}
    {ws : SelectorUnitEntryWorkspace} {model x y : Data (recursiveSelectorFactorRegisters 7 parent)}
    (h : CanonicalFactorState native words memory readOnlyEnd j jStar preorder moduli stack stackWords W
      base stride level N ws model x)
    (hReg : ∀ i, canonicalFactorPersistentReg parent i.val → y.regs i = x.regs i)
    (hMem : ∀ a < readOnlyEnd, y.mem a = x.mem a)
    (hStack : ∀ k < stackWords, y.mem (stack + k) = x.mem (stack + k))
    (hOne : y.mem (canonicalSelectorTermWorkspace base stride level).one =
      x.mem (canonicalSelectorTermWorkspace base stride level).one) :
    CanonicalFactorState native words memory readOnlyEnd j jStar preorder moduli stack stackWords W
      base stride level N ws model y := by
  refine ⟨fun i hi => (hReg i (.inl hi)).trans (h.fixed i hi), ?_, ?_, hOne.trans h.identity, ?_⟩
  · intro i hi
    refine (hReg _ (.inr (.inl ?_))).trans (h.writer i hi)
    change 78 + i.val ∈ ([81, 96, 97] : List ℕ)
    simp [canonicalFactorWriterReg] at hi ⊢
    omega
  · intro i
    refine (hReg _ ?_).trans (h.inputs i)
    change canonicalFactorPersistentReg parent
      (134 + (i.val + ((parent + 7 + 25 + 82) + 72)))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))
  · apply h.unit.frame _ _ _ _ _ hMem hStack
    · intro k hk hne
      apply hReg
      change canonicalFactorPersistentReg parent (134 + (k.val + 5 + 11))
      exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, fun h' =>
        hne (Fin.ext (by change k.val = 2; omega))⟩))
    · exact hReg _ (by change canonicalFactorPersistentReg parent 202; exact .inr (.inr (.inr (.inl rfl))))
    · intro i
      apply hReg
      change canonicalFactorPersistentReg parent (134 + ((32 + (25 + i.val) + 50) + 5 + 11))
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by have := i.isLt; omega⟩))))))
    · exact hReg _ (by change canonicalFactorPersistentReg parent 236; exact .inr (.inr (.inr (.inr (.inl rfl)))))
    · exact hReg _ (by change canonicalFactorPersistentReg parent 237; exact .inr (.inr (.inr (.inr (.inr (.inl rfl))))))

end DesignPIR.Lib.TreeServers
