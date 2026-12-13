import DesignPIR.Lib.TreeServers.CanonicalSelectorProgram
import DesignPIR.Lib.TreeServers.FinalTerminalSummaryPreparation
import DesignPIR.Lib.TreeMain.BoundedCalls

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM RamKit Summaries SummariesAlt Tables TreeBuild TreeClient TreeMain

/-- Apply the native provider with the current memory as its read-only reference.
The surrounding call may update its own workspace between provider entries. -/
theorem canonical_selector_provider_of_leaf_frame
    {DB Alphabet X I O : Type} [Fintype X] [DecidableEq X] [DecidableEq Alphabet]
    {D e k j N m J jStar count depth H span component moduli W L cost : ℕ}
    (task : PolynomialSelectorTask DB Alphabet X I O D) (hD : D ≤ lagrangeWidth j)
    (diamond : Alphabet) (κ : I) (coord : MaskCoordinate X e k ≃ Fin N) (letter : Alphabet ≃ Fin (2 ^ m)) :
    let r := recursiveSelectorRegisters 7 depth
    let native := recursiveSelectorProviderSlots 7 depth
    let words := canonicalSelectorHeaderWords J jStar H span component moduli
    let base := canonicalSelectorProviderBase H span
    let size := canonicalSelectorProviderSpan span depth
    let code := canonicalSelectorTableCode jStar count depth
    ∀ (retained : (ℕ → ℕ) → Prop) (ready : Data r → Prop),
    (∀ x, ready x → retained x.mem ∧ ∀ i, x.regs (native.global i) = words i) →
    (∀ x y, ready x → FrameWords x y base size →
      (∀ i, y.regs (native.global i) = words i) → ready y) →
    (∀ mem, retained mem → ExactSelectorTableProvider (W := W) (L := L) (cost := cost)
      (base := base) (span := size) task hD diamond κ coord letter native.tableRegs code
      (SelectorHeaderReady native.global words base mem)) →
    ExactSelectorTableProvider (W := W) (L := L) (cost := cost)
      (base := base) (span := size) task hD diamond κ coord letter native.tableRegs code ready := by
  dsimp only
  intro retained ready hInput hFrame hExact x u hu z hx hm hr
  obtain ⟨hRetained, hHeader⟩ := hInput x hx
  obtain ⟨y, hy, hyHeader, hyFrame, hyFits, hyBound, hyRows, hyBase⟩ :=
    hExact x.mem hRetained x u hu z ⟨hHeader, fun _ _ => rfl⟩ hm hr
  exact ⟨y, hy, hFrame x y hx hyFrame hyHeader.registers, hyFrame, hyFits, hyBound, hyRows, hyBase⟩

/-- The packed query reader reuses the recursive parent-call banks and retains
one additional word for the packed query's logical length. -/
abbrev leafPackedOracleRegisters (depth : ℕ) : ℕ :=
  recursiveSelectorOracleRegisters 7 (recursiveSelectorRegisters 7 depth) + 1

private abbrev leafPackedOracleBank (depth : ℕ) :
    Fin (recursiveSelectorOracleRegisters 7 (recursiveSelectorRegisters 7 depth)) →
      Fin (leafPackedOracleRegisters depth) :=
  Fin.castAdd 1

abbrev leafPackedOracleGlobal (depth : ℕ) : Fin 7 → Fin (leafPackedOracleRegisters depth) :=
  leafPackedOracleBank depth ∘ recursiveSelectorOracleGlobal 7 (recursiveSelectorRegisters 7 depth)

def leafPackedOracleRegs (depth : ℕ) : FinalPackedEntryOracleRegs (leafPackedOracleRegisters depth) :=
  let b := recursiveSelectorOracleBanks (recursiveSelectorProviderSlots 7 depth)
  let mount := leafPackedOracleBank depth
  { slots := ⟨mount b.regs.slots.mask, mount b.regs.slots.result⟩
    record := mount b.regs.record
    width := mount b.width
    cap := mount b.cap
    row := mount b.regs.row
    query := mount b.regs.ordinal
    length := Fin.last _
    guardBank := mount ∘ b.regs.guardBank
    lookupBank := mount ∘ b.regs.lookupBank }

/-- Copy the prepared record and selected mask into the native provider. -/
noncomputable def leafPackedOracleProviderCode (jStar count depth : ℕ) :
    Code Basis.standard (leafPackedOracleRegisters depth) :=
  let b := recursiveSelectorOracleBanks (recursiveSelectorProviderSlots 7 depth)
  (Code.seq b.prepare ((canonicalSelectorTableCode jStar count depth).rename b.bank)).rename
    (leafPackedOracleBank depth)

theorem leaf_packed_oracle_guard_injective (depth : ℕ) :
    (leafPackedOracleRegs depth).guardBank.Injective :=
  (Fin.castAdd_injective _ 1).comp (recursive_selector_oracle_placement
    (recursiveSelectorProviderSlots 7 depth)).guard

theorem leaf_packed_oracle_lookup_injective (depth : ℕ) :
    (leafPackedOracleRegs depth).lookupBank.Injective :=
  (Fin.castAdd_injective _ 1).comp (recursive_selector_oracle_placement
    (recursiveSelectorProviderSlots 7 depth)).lookup

theorem leaf_packed_oracle_guard_mask (depth : ℕ) (i : Fin 7) :
    (leafPackedOracleRegs depth).guardBank i ≠ (leafPackedOracleRegs depth).slots.mask :=
  (Fin.castAdd_injective _ 1).ne ((recursive_selector_oracle_placement
    (recursiveSelectorProviderSlots 7 depth)).guard_mask i)

theorem leaf_packed_oracle_fixed_of_value (depth : ℕ) {k : Fin (leafPackedOracleRegisters depth)}
    (hLow : 2 ≤ k.val) (hGap : k.val < 6 ∨ 25 ≤ k.val) :
    (leafPackedOracleRegs depth).Fixed k := by
  constructor
  · intro h
    have he : k.val = 0 := congrArg Fin.val h
    omega
  · intro h
    have he : k.val = 1 := congrArg Fin.val h
    omega
  · intro i h
    have he : 6 + i.val = k.val := congrArg Fin.val h
    omega
  · intro i h
    have he : 13 + i.val = k.val := congrArg Fin.val h
    omega

theorem leaf_packed_oracle_record_preserved (jStar count depth : ℕ) :
    (leafPackedOracleProviderCode jStar count depth).Preserves (leafPackedOracleRegs depth).record :=
  Code.preserves_rename (Fin.castAdd_injective _ 1)
    (recursive_selector_oracle_provider_preserves (recursiveSelectorProviderSlots 7 depth)
      (canonicalSelectorTableCode jStar count depth)
      (k := (recursiveSelectorOracleBanks (recursiveSelectorProviderSlots 7 depth)).regs.record)
      (by change 2 < 25 + 7; decide))

/-- The outer oracle remembers the packed query inputs and seven-word header.
Only memory needed by the outer callback stays tied to the initial reference. -/
structure LeafPackedOracleReady (depth j base N : ℕ) (words : Fin 7 → ℕ)
    (readOnly : ℕ → Prop) (reference : ℕ → ℕ) (x : Data (leafPackedOracleRegisters depth)) : Prop where
  header : ∀ i, x.regs (leafPackedOracleGlobal depth i) = words i
  width : x.regs (leafPackedOracleRegs depth).width = lagrangeWidth j
  cap : x.regs (leafPackedOracleRegs depth).cap = lagrangeQueryCap j
  query : x.regs (leafPackedOracleRegs depth).query = base
  length_eq : x.regs (leafPackedOracleRegs depth).length = N
  memory : ∀ a, readOnly a → x.mem a = reference a

theorem LeafPackedOracleReady.frame {depth j base N : ℕ} {words : Fin 7 → ℕ}
    {readOnly : ℕ → Prop} {reference : ℕ → ℕ} {x y : Data (leafPackedOracleRegisters depth)}
    (hx : LeafPackedOracleReady depth j base N words readOnly reference x)
    (hRegs : ∀ k, (leafPackedOracleRegs depth).Fixed k → y.regs k = x.regs k)
    (hMem : ∀ a, readOnly a → y.mem a = x.mem a) :
    LeafPackedOracleReady depth j base N words readOnly reference y := by
  refine ⟨fun k => (hRegs _ (leaf_packed_oracle_fixed_of_value depth ?_ ?_)).trans (hx.header k),
    (hRegs _ (leaf_packed_oracle_fixed_of_value depth (by change 2 ≤ 4; decide)
      (Or.inl (by change 4 < 6; decide)))).trans hx.width,
    (hRegs _ (leaf_packed_oracle_fixed_of_value depth (by change 2 ≤ 5; decide)
      (Or.inl (by change 5 < 6; decide)))).trans hx.cap,
    (hRegs _ (leaf_packed_oracle_fixed_of_value depth (by change 2 ≤ 3; decide)
      (Or.inl (by change 3 < 6; decide)))).trans hx.query,
    (hRegs _ (leaf_packed_oracle_fixed_of_value depth ?_ ?_)).trans hx.length_eq,
    fun a ha => (hMem a ha).trans (hx.memory a ha)⟩
  · change 2 ≤ 25 + k.val
    omega
  · right
    exact Nat.le_add_right ..
  · change 2 ≤ recursiveSelectorOracleRegisters 7 (recursiveSelectorRegisters 7 depth)
    unfold recursiveSelectorOracleRegisters
    omega
  · right
    change 25 ≤ recursiveSelectorOracleRegisters 7 (recursiveSelectorRegisters 7 depth)
    unfold recursiveSelectorOracleRegisters
    omega

/-- Embed the exact selector provider in the packed-query oracle's bank. The
header is copied for every query, and the current RAM serves as the provider's
read-only reference. -/
theorem leaf_packed_oracle_exact_provider
    {DB Alphabet X I O : Type} [Fintype X] [DecidableEq X] [DecidableEq Alphabet]
    {D e k j N m J jStar count depth H span component moduli W L cost queryBase : ℕ}
    (task : PolynomialSelectorTask DB Alphabet X I O D) (hD : D ≤ lagrangeWidth j)
    (diamond : Alphabet) (κ : I) (coord : MaskCoordinate X e k ≃ Fin N) (letter : Alphabet ≃ Fin (2 ^ m))
    (readOnly : ℕ → Prop) (reference : ℕ → ℕ) :
    let native := recursiveSelectorProviderSlots 7 depth
    let words := canonicalSelectorHeaderWords J jStar H span component moduli
    let base := canonicalSelectorProviderBase H span
    let size := canonicalSelectorProviderSpan span depth
    (∀ a, readOnly a → a < base) →
    (∀ mem, (∀ a, readOnly a → mem a = reference a) →
      ExactSelectorTableProvider (W := W) (L := L) (cost := cost) (base := base) (span := size)
        task hD diamond κ coord letter native.tableRegs (canonicalSelectorTableCode jStar count depth)
        (SelectorHeaderReady native.global words base mem)) →
    ExactSelectorTableProvider (W := W) (L := L) (cost := (10 + cost)) (base := base) (span := size)
      task hD diamond κ coord letter
      ⟨(leafPackedOracleRegs depth).slots.mask, (leafPackedOracleRegs depth).record, (leafPackedOracleRegs depth).row⟩
      (leafPackedOracleProviderCode jStar count depth)
      (LeafPackedOracleReady depth j queryBase N words readOnly reference) := by
  let native := recursiveSelectorProviderSlots 7 depth
  let words := canonicalSelectorHeaderWords J jStar H span component moduli
  let base := canonicalSelectorProviderBase H span
  let size := canonicalSelectorProviderSpan span depth
  let b := recursiveSelectorOracleBanks native
  let code := canonicalSelectorTableCode jStar count depth
  let mount := leafPackedOracleBank depth
  dsimp only
  intro hBefore hProvider x u hu z hx hm hr
  have hNative : ∃ y, ExecBounded W L (.seq b.prepare (code.rename b.bank)) (x.comap mount) y (10 + cost) ∧
      FrameWords x (y.extend mount x) base size ∧
      (∀ k : Fin b.size, k.val < 25 + 7 → y.regs k = x.regs (mount k)) ∧
      Fits W (y.regs b.regs.row + N) ∧ y.regs b.regs.row + N ≤ L ∧
      BitsAt (y.regs b.regs.row) y.mem (maskedTableCoefficientRow task hD diamond κ coord
        ⟨⟨u, hu⟩, fun p => z p⟩) ∧ base ≤ y.regs b.regs.row := by
    obtain ⟨a, ha, haMem, haRecord, haMask, haHeader, haKeep⟩ :=
      recursive_selector_oracle_prepare_execBounded (W := W) (L := L) native (x.comap mount)
    have haReady : SelectorHeaderReady native.global words base a.mem (a.comap b.bank) :=
      ⟨fun i => (haHeader i).trans (hx.header i), fun _ _ => rfl⟩
    have haReadOnly (q : ℕ) (hq : readOnly q) : a.mem q = reference q :=
      (congrFun haMem q).trans (hx.memory q hq)
    obtain ⟨y, hy, ⟨_, hyFrame, hyFit, hyBound, hyBits, hyBase⟩, hyKeep⟩ :=
      execBounded_rename_post (x := a) (recursive_selector_oracle_placement native).provider
        (hProvider a.mem haReadOnly (a.comap b.bank) u hu z haReady (haMask.trans hm) (haRecord.trans hr))
    refine ⟨y, ha.seq hy, ?_, ?_, hyFit, hyBound, hyBits, hyBase⟩
    · intro q hq
      exact (hyFrame q hq).trans (congrFun haMem q)
    · intro k hk
      exact (hyKeep _ (recursive_selector_oracle_provider_outside native hk)).trans (haKeep _ hk)
  obtain ⟨y, hy, ⟨hyFrame, hyKeep, hyFit, hyBound, hyBits, hyBase⟩, hyOutside⟩ :=
    execBounded_rename_post (x := x) (Fin.castAdd_injective _ 1) hNative
  have hFrame : FrameWords x y base size := hyFrame
  have hyReady : LeafPackedOracleReady depth j queryBase N words readOnly reference y := by
    refine ⟨fun i => (hyKeep _ (by change 25 + i.val < 25 + 7; omega)).trans (hx.header i),
      (hyKeep b.width (by change 4 < 25 + 7; decide)).trans hx.width,
      (hyKeep b.cap (by change 5 < 25 + 7; decide)).trans hx.cap,
      (hyKeep b.regs.ordinal (by change 3 < 25 + 7; decide)).trans hx.query,
      (hyOutside _ ?_).trans hx.length_eq, fun a ha => (hFrame a (.inl (hBefore a ha))).trans (hx.memory a ha)⟩
    intro i hi
    have he : i.val = b.size := congrArg Fin.val hi
    exact i.isLt.ne he
  exact ⟨y, hy, hyReady, hFrame, hyFit, hyBound, hyBits, hyBase⟩

end DesignPIR.Lib.TreeServers
