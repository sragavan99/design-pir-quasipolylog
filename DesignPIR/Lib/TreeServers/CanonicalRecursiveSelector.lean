import DesignPIR.Lib.TreeServers.RecursiveSelectorBanks
import DesignPIR.Lib.TreeServers.RecursiveSelectorRows

/-! Keep the common seven-word header and the read-only ancestor memory through recursive calls. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM Finset RamKit Summaries SummariesAlt Tables

set_option autoImplicit false

def RecursiveSelectorProviderSlots.tableRegs {header r : ℕ}
    (native : RecursiveSelectorProviderSlots header r) : SelectorTableProviderRegs r :=
  ⟨native.mask, native.record, native.row⟩

/-- A provider receives the common header and retains the prefix before its work area. -/
structure SelectorHeaderReady {header r : ℕ} (global : Fin header → Fin r)
    (words : Fin header → ℕ) (readOnlyEnd : ℕ) (memory : ℕ → ℕ) (x : Data r) : Prop where
  registers : ∀ i, x.regs (global i) = words i
  memory_eq : ∀ addr < readOnlyEnd, x.mem addr = memory addr

theorem SelectorHeaderReady.of_frame {header r : ℕ} {global : Fin header → Fin r}
    {words : Fin header → ℕ} {readOnlyEnd : ℕ} {memory : ℕ → ℕ} {x y : Data r}
    (hx : SelectorHeaderReady global words readOnlyEnd memory x)
    (hRegs : ∀ i, y.regs (global i) = x.regs (global i))
    (hMem : ∀ addr < readOnlyEnd, y.mem addr = x.mem addr) :
    SelectorHeaderReady global words readOnlyEnd memory y :=
  ⟨fun i => (hRegs i).trans (hx.registers i), fun addr ha => (hMem addr ha).trans (hx.memory_eq addr ha)⟩

/-- The nested oracle remembers the parent dimensions in its own protected registers. -/
structure SelectorOracleHeaderReady {header parent : ℕ} (native : RecursiveSelectorProviderSlots header parent)
    (words : Fin header → ℕ) (readOnlyEnd : ℕ) (memory : ℕ → ℕ) (j : ℕ)
    (x : Data (recursiveSelectorOracleRegisters header parent)) : Prop where
  header : SelectorHeaderReady (recursiveSelectorOracleGlobal header parent) words readOnlyEnd memory x
  width : x.regs (recursiveSelectorOracleBanks native).width = lagrangeWidth j
  cap : x.regs (recursiveSelectorOracleBanks native).cap = lagrangeQueryCap j

private theorem recursive_selector_oracle_global_fixed {header parent : ℕ}
    (native : RecursiveSelectorProviderSlots header parent) (i : Fin header) :
    (recursiveSelectorOracleBanks native).regs.Fixed (recursiveSelectorOracleGlobal header parent i) := by
  constructor
  · intro h
    have hValue : 25 + i.val = 0 := congrArg Fin.val h
    omega
  · intro h
    have hValue : 25 + i.val = 1 := congrArg Fin.val h
    omega
  · intro k h
    have hValue : 6 + k.val = 25 + i.val := congrArg Fin.val h
    have hk := k.isLt
    omega
  · intro k h
    have hValue : 13 + k.val = 25 + i.val := congrArg Fin.val h
    have hk := k.isLt
    omega

/-- A parent provider on the native bank gives a bounded unit oracle.
The retained rows remain available because both nested allocation intervals lie above them. -/
theorem canonical_recursive_parent_unit_oracle_specBounded
    {DB Alphabet X I O : Type} [Fintype X] [DecidableEq X] [DecidableEq Alphabet]
    {D e j top m W L N cap header parent parentCost base span stack stackWords readOnlyEnd : ℕ}
    (hStage : top = j) (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (κ : I)
    (coord : SelectorTarget X e j ≃ Fin N) (i : Fin N)
    (letter : Alphabet ≃ Fin (2 ^ m)) (z : Fin (lagrangeWidth j) → Alphabet)
    (native : RecursiveSelectorProviderSlots header parent) (provider : Code Basis.standard parent)
    (words : Fin header → ℕ) (memory : ℕ → ℕ)
    (hProvider : ExactSelectorTableProvider (W := W) (L := L) (cost := parentCost)
      (base := base) (span := span) task hD diamond κ coord letter native.tableRegs provider
      (SelectorHeaderReady native.global words readOnlyEnd memory))
    (hWidth : lagrangeWidth j ≤ W) (hBase : readOnlyEnd ≤ base) (hStack : readOnlyEnd ≤ stack) :
    let banks := recursiveSelectorOracleBanks native
    let Y := task.maskedTable hD diamond (lagrangeQueryDictionary j) κ (Pi.single (coord.symm i) 1)
    let values := cast (congrArg StageEntries hStage.symm) (EntryVector.ofBinary (tableRead Y z))
    EntryOracleSpecBounded W L cap (parentUnitOracleTime j ((header + 3) + parentCost)) base span stack stackWords
      (parentUnitOracleRuntimeCode banks.regs banks.width banks.cap
        (.seq banks.prepare (provider.rename banks.bank))) banks.regs.slots values
      (fun x => x.regs banks.regs.ordinal = i.val ∧ x.regs banks.regs.record = (recordCode letter z).val ∧
        SelectorOracleHeaderReady native words readOnlyEnd memory j x) := by
  let banks := recursiveSelectorOracleBanks native
  let place := recursive_selector_oracle_placement native
  have hFixed := recursive_selector_oracle_global_fixed native
  have hPresOrd := recursive_selector_oracle_provider_preserves native provider
    (k := banks.regs.ordinal) (by change 3 < 25 + header; omega)
  have hPresRec := recursive_selector_oracle_provider_preserves native provider
    (k := banks.regs.record) (by change 2 < 25 + header; omega)
  apply recursive_parent_unit_oracle_specBounded hStage task hD diamond κ coord i letter z banks native.tableRegs
    provider _ _ hProvider place.provider (recursive_selector_oracle_row_eq native).symm
    place.guard place.lookup place.guard_mask place.ordinal place.record place.width place.cap hPresOrd hPresRec
    hWidth (fun _ hx => ⟨hx.width, hx.cap⟩)
  · intro x y hx hMem hRegs
    refine ⟨hx.header.of_frame (fun k => hRegs _ (hFixed k)) (fun addr _ => congrFun hMem addr),
      (hRegs _ place.width).trans hx.width, (hRegs _ place.cap).trans hx.cap⟩
  · intro x p v hx hLo _ _
    exact ⟨hx.header.of_frame (fun _ => rfl) (fun addr ha =>
      Data.write_mem_of_ne ((ha.trans_le (hStack.trans hLo)).ne) _), hx.width, hx.cap⟩
  · intro x u hx hMask hRecord
    obtain ⟨y, hy, hyMemory, hyRecord, hyMask, hyHeader, hyKeep⟩ :=
      recursive_selector_oracle_prepare_execBounded (W := W) (L := L) native x
    have hyGlobals (k : Fin header) : y.regs (recursiveSelectorOracleGlobal header parent k) =
        x.regs (recursiveSelectorOracleGlobal header parent k) := by
      apply hyKeep
      change 25 + k.val < 25 + header
      omega
    have hyReady : SelectorOracleHeaderReady native words readOnlyEnd memory j y :=
      ⟨hx.header.of_frame hyGlobals (fun addr _ => congrFun hyMemory addr),
        (hyKeep _ (by change 4 < 25 + header; omega)).trans hx.width,
        (hyKeep _ (by change 5 < 25 + header; omega)).trans hx.cap⟩
    refine ⟨y, hy, hyReady, hyMemory, ?_, hyMask.trans hMask, hyRecord.trans hRecord⟩
    exact ⟨fun k => (hyHeader k).trans (hx.header.registers k), hyReady.header.memory_eq⟩
  · intro x y hx hFrame hRegs
    have hKeep (k : Fin banks.size) (hk : k.val < 25 + header) : y.regs k = x.regs k :=
      hRegs k (recursive_selector_oracle_provider_outside native hk)
    refine ⟨hx.header.of_frame (fun k => hKeep _ (by change 25 + k.val < 25 + header; omega))
      (fun addr ha => hFrame addr (.inl (ha.trans_le hBase))),
      (hKeep _ (by change 4 < 25 + header; omega)).trans hx.width,
      (hKeep _ (by change 5 < 25 + header; omega)).trans hx.cap⟩

private theorem selector_ordinal_mask_coord_symm_val {X : Type} {N e k : ℕ}
    (position : X ≃ Fin N) (i : Fin (TreeClient.maskLength N (e * k))) :
    ((selectorOrdinal position (e * k)).symm i).val = ((TreeBuild.maskCoord position e k).symm i).val := by
  let q := (TreeBuild.maskCoord position e k).symm i
  let q' : MaskCoordinate X 1 (e * k) := ⟨q.val, by simpa using q.property⟩
  have hEq : selectorOrdinal position (e * k) q' = TreeBuild.maskCoord position e k q := by
    apply Fin.ext
    change (TreeClient.maskCoord N 1 (e * k) (TreeBuild.renameMask position 1 (e * k) q')).val =
      (TreeClient.maskCoord N e k (TreeBuild.renameMask position e k q)).val
    rw [maskCoord_val_eq_rankPositions, maskCoord_val_eq_rankPositions]
    rfl
  have hi : (selectorOrdinal position (e * k)).symm i = q' := by
    apply (selectorOrdinal position (e * k)).injective
    rw [Equiv.apply_symm_apply, hEq]
    exact ((TreeBuild.maskCoord position e k).apply_symm_apply i).symm
  exact congrArg Subtype.val hi

/-- Change only the colex coordinate interface of the provider.
The native stage product and the task query give every subset the same ordinal. -/
theorem exact_selector_table_provider_for_task
    {n J jStar level j r W L cost base span : ℕ}
    (u : TreeBuild.TaskAt n J jStar level j) [DecidableEq u.Alphabet]
    (κ : u.I) (regs : SelectorTableProviderRegs r) (provider : Code Basis.standard r)
    (ready : Data r → Prop)
    (h : ExactSelectorTableProvider (W := W) (L := L) (cost := cost) (base := base) (span := span)
      u.task u.arity_le u.diamond κ
      (selectorOrdinal u.targetCoord (TreeBuild.selectorDegree jStar level * lagrangeQueryCap j))
      u.letterCoord regs provider ready) :
    ExactSelectorTableProvider (W := W) (L := L) (cost := cost) (base := base) (span := span)
      u.task u.arity_le u.diamond κ u.queryCoord u.letterCoord regs provider ready := by
  let e := TreeBuild.selectorDegree jStar level
  let k := lagrangeQueryCap j
  let η := selectorOrdinal u.targetCoord (e * k)
  let θ := TreeBuild.maskCoord u.targetCoord e k
  have hLen : TreeClient.maskLength (TreeBuild.targetLength J jStar level) (e * k) =
      TreeBuild.targetLength J jStar (level + 1) := by
    rw [TreeBuild.targetLength]
    simp only [e, k, u.stage_eq]
  intro x a ha z hx hm hr
  obtain ⟨y, hy, hyReady, hyFrame, hyFit, hyBound, hyAt, hyBase⟩ := h x a ha z hx hm hr
  refine ⟨y, hy, hyReady, hyFrame, hLen ▸ hyFit, hLen ▸ hyBound, ?_, hyBase⟩
  intro i
  let t := Fin.cast hLen.symm i
  have hi : (u.queryCoord.symm i).val = (θ.symm t).val := rfl
  have hValue : (η.symm t).val = (u.queryCoord.symm i).val :=
    (selector_ordinal_mask_coord_symm_val u.targetCoord t).trans hi.symm
  change y.mem (y.regs regs.row + t.val) = _
  rw [hyAt t]
  exact congrArg (fun s => (cubeCoeff
    (fun q => selectorVector (padSelectors u.arity_le u.diamond (u.task.selectors q κ))
      (⟨⟨a, ha⟩, fun p => z p⟩ : TableCoordinate u.Alphabet (lagrangeQueryDictionary j))) s).val) hValue

end DesignPIR.Lib.TreeServers
