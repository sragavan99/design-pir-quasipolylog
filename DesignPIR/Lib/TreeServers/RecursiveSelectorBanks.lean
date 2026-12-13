import DesignPIR.Lib.TreeServers.RecursiveSelectorCode

/-! Register placement for the fixed-depth TREE selector provider. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM Summaries SummariesAlt

private def registerBank {n size : ℕ} (start : ℕ) (h : start + n ≤ size)
    (i : Fin n) : Fin size :=
  ⟨start + i.val, (Nat.add_lt_add_left i.isLt _).trans_le h⟩

private theorem registerBank_injective {n size : ℕ} (start : ℕ) (h : start + n ≤ size) :
    (registerBank start h : Fin n → Fin size).Injective := by
  intro i k he
  exact Fin.ext (Nat.add_left_cancel (congrArg (fun j : Fin size => j.val) he))

/-- The part of the native provider ABI used by a parent unit oracle. The
remaining inputs are installed by the stage's setup from its header. -/
structure RecursiveSelectorProviderSlots (header size : ℕ) where
  record : Fin size
  mask : Fin size
  row : Fin size
  global : Fin header → Fin size
  record_ne_mask : record ≠ mask
  global_injective : global.Injective
  global_ne_record : ∀ i, global i ≠ record
  global_ne_mask : ∀ i, global i ≠ mask

/-- The native root provider occupies registers 0–66, followed by its header. -/
def recursiveSelectorRootSlots (header : ℕ) : RecursiveSelectorProviderSlots header (67 + header) where
  record := ⟨56, by omega⟩
  mask := ⟨57, by omega⟩
  row := ⟨34, by omega⟩
  global := registerBank 67 le_rfl
  record_ne_mask := by
    intro he
    have hv : (56 : ℕ) = 57 := congrArg Fin.val he
    omega
  global_injective := registerBank_injective _ _
  global_ne_record i he := by
    have hv : 67 + i.val = 56 := congrArg Fin.val he
    omega
  global_ne_mask i he := by
    have hv : 67 + i.val = 57 := congrArg Fin.val he
    omega

/-- The native root bank retains its register numbering. -/
def recursiveSelectorRootBank (header : ℕ) : Fin 67 → Fin (67 + header) :=
  registerBank 0 (by omega)

theorem recursive_selector_root_bank_injective (header : ℕ) :
    (recursiveSelectorRootBank header).Injective :=
  registerBank_injective _ _

theorem recursive_selector_root_global_disjoint (header : ℕ) (i : Fin header) (k : Fin 67) :
    (recursiveSelectorRootSlots header).global i ≠ recursiveSelectorRootBank header k := by
  intro he
  have hv : 67 + i.val = 0 + k.val := congrArg Fin.val he
  have hk := k.isLt
  omega

def recursiveSelectorRootCode (header : ℕ) (root : Code Basis.standard 67) :
    Code Basis.standard (67 + header) :=
  root.rename (recursiveSelectorRootBank header)

def recursiveSelectorOracleRegisters (header parent : ℕ) : ℕ := parent + header + 25

def recursiveSelectorFactorRegisters (header parent : ℕ) : ℕ := parent + header + 323

def recursiveSelectorChildRegisters (header parent : ℕ) : ℕ := parent + header + header + 411

/-- Each level adds fixed-size helper banks and one copy of the common header in
the row provider and in its parent oracle. -/
def recursiveSelectorRegisters (header : ℕ) : ℕ → ℕ
  | 0 => 67 + header
  | d + 1 => recursiveSelectorChildRegisters header (recursiveSelectorRegisters header d)

private def oracleFixed (header parent : ℕ) : Fin 25 → Fin (recursiveSelectorOracleRegisters header parent) :=
  registerBank 0 (by unfold recursiveSelectorOracleRegisters; omega)

private def oracleProvider (header parent : ℕ) :
    Fin parent → Fin (recursiveSelectorOracleRegisters header parent) :=
  registerBank (25 + header) (by unfold recursiveSelectorOracleRegisters; omega)

/-- The incoming common header, kept outside the provider and the guard and
lookup scratch. -/
def recursiveSelectorOracleGlobal (header parent : ℕ) :
    Fin header → Fin (recursiveSelectorOracleRegisters header parent) :=
  registerBank 25 (by unfold recursiveSelectorOracleRegisters; omega)

private def oracleGuard (header parent : ℕ) :
    Fin 7 → Fin (recursiveSelectorOracleRegisters header parent) :=
  registerBank 6 (by unfold recursiveSelectorOracleRegisters; omega)

private def oracleLookup (header parent : ℕ) :
    Fin 12 → Fin (recursiveSelectorOracleRegisters header parent) :=
  registerBank 13 (by unfold recursiveSelectorOracleRegisters; omega)

private def oracleSlots {header parent : ℕ} (native : RecursiveSelectorProviderSlots header parent) :
    ParentUnitOracleRegs (recursiveSelectorOracleRegisters header parent) where
  slots := ⟨oracleFixed header parent 0, oracleFixed header parent 1⟩
  record := oracleFixed header parent 2
  ordinal := oracleFixed header parent 3
  row := oracleProvider header parent native.row
  guardBank := oracleGuard header parent
  lookupBank := oracleLookup header parent

/-- The parent output slot aliases the row lookup's input. The only copied inputs
are the completed record, the current mask, and the common header. -/
def recursiveSelectorOracleBanks {header parent : ℕ}
    (native : RecursiveSelectorProviderSlots header parent) : RecursiveSelectorOracleBanks parent where
  size := recursiveSelectorOracleRegisters header parent
  bank := oracleProvider header parent
  regs := oracleSlots native
  width := oracleFixed header parent 4
  cap := oracleFixed header parent 5
  prepare :=
    .seq (.op (.copy (oracleProvider header parent native.record) (oracleFixed header parent 2))) <|
    .seq (.op (.copy (oracleProvider header parent native.mask) (oracleFixed header parent 0))) <|
      copyBank (recursiveSelectorOracleGlobal header parent)
        (oracleProvider header parent ∘ native.global) (oracleProvider header parent native.record)

private def factorFixed (header parent : ℕ) : Fin 13 → Fin (recursiveSelectorFactorRegisters header parent) :=
  registerBank 0 (by unfold recursiveSelectorFactorRegisters; omega)

private def factorGeometry (header parent : ℕ) : Fin 6 → Fin (recursiveSelectorFactorRegisters header parent) :=
  registerBank 13 (by unfold recursiveSelectorFactorRegisters; omega)

private def factorEmitter (header parent : ℕ) : Fin 7 → Fin (recursiveSelectorFactorRegisters header parent) :=
  registerBank 19 (by unfold recursiveSelectorFactorRegisters; omega)

private def factorCompletion (header parent : ℕ) : Fin 52 → Fin (recursiveSelectorFactorRegisters header parent) :=
  registerBank 26 (by unfold recursiveSelectorFactorRegisters; omega)

private def factorWriter (header parent : ℕ) : Fin 56 → Fin (recursiveSelectorFactorRegisters header parent) :=
  registerBank 78 (by unfold recursiveSelectorFactorRegisters; omega)

private def factorTerm (header parent : ℕ) :
    Fin ((recursiveSelectorOracleRegisters header parent + 82) + 82) →
      Fin (recursiveSelectorFactorRegisters header parent) :=
  registerBank 134 (by unfold recursiveSelectorOracleRegisters recursiveSelectorFactorRegisters; omega)

private def paddingSlots : Fin 8 → Fin 13 := ![2, 7, 1, 8, 9, 10, 11, 12]

private def factorPadding (header parent : ℕ) : Fin 8 → Fin (recursiveSelectorFactorRegisters header parent) :=
  factorFixed header parent ∘ paddingSlots

/-- Access the parent oracle's register file through the term and entry evaluator banks. -/
def RecursiveSelectorFactorBanks.oracleRegister {parent : ℕ} (banks : RecursiveSelectorFactorBanks parent)
    (i : Fin banks.oracle.size) : Fin banks.size :=
  recursiveSelectorUnitBank banks (selectorUnitOracleBank banks.oracle.size i)

/-- The genuine branch copies the selected position and letter and the output
base and length to the native geometry, completion and writer arguments. -/
def recursiveSelectorFactorBanks {header parent : ℕ}
    (native : RecursiveSelectorProviderSlots header parent) : RecursiveSelectorFactorBanks parent where
  oracle := recursiveSelectorOracleBanks native
  size := recursiveSelectorFactorRegisters header parent
  geometry := factorGeometry header parent
  emitter := factorEmitter header parent
  completion := factorCompletion header parent
  writer := factorWriter header parent
  term := factorTerm header parent
  stride := factorFixed header parent 3
  arity := factorFixed header parent 4
  len := factorFixed header parent 5
  diamond := factorFixed header parent 6
  padding := factorPadding header parent
  slots := ⟨factorFixed header parent 0, factorFixed header parent 1, factorFixed header parent 2⟩
  prepare :=
    .seq (.op (.copy (factorGeometry header parent 1) (factorFixed header parent 0))) <|
    .seq (.op (.copy (factorCompletion header parent 5) (factorFixed header parent 1))) <|
    .seq (.op (.copy (factorWriter header parent 6) (factorFixed header parent 2)))
      (.op (.copy (factorWriter header parent 2) (factorFixed header parent 5)))

private def childProduct (header parent : ℕ) : Fin 64 → Fin (recursiveSelectorChildRegisters header parent) :=
  registerBank 0 (by unfold recursiveSelectorChildRegisters; omega)

private def childSelection (header parent : ℕ) : Fin 12 → Fin (recursiveSelectorChildRegisters header parent) :=
  registerBank 64 (by unfold recursiveSelectorChildRegisters; omega)

/-- The common register header starts at 76 in every nonroot provider. -/
def recursiveSelectorChildGlobal (header parent : ℕ) :
    Fin header → Fin (recursiveSelectorChildRegisters header parent) :=
  registerBank 76 (by unfold recursiveSelectorChildRegisters; omega)

private def childRows (header parent : ℕ) :
    Fin (recursiveSelectorFactorRegisters header parent + 12) →
      Fin (recursiveSelectorChildRegisters header parent) :=
  registerBank (76 + header) (by unfold recursiveSelectorFactorRegisters recursiveSelectorChildRegisters; omega)

private def childCall (header parent : ℕ) :
    Fin (recursiveSelectorFactorRegisters header parent) → Fin (recursiveSelectorFactorRegisters header parent + 12) :=
  registerBank 12 (by omega)

/-- Fixed registers of the row-emission loop, before the factor callback bank. -/
def recursiveSelectorRowRegister (header parent : ℕ) (i : Fin 12) :
    Fin (recursiveSelectorFactorRegisters header parent + 12) :=
  registerBank 0 (by omega) i

/-- Use a fixed product bank at the front, so its row base uses the same
register 34 at the root and at all later levels. -/
def recursiveSelectorChildSlots (header parent : ℕ) :
    RecursiveSelectorProviderSlots header (recursiveSelectorChildRegisters header parent) where
  record := childSelection header parent 0
  mask := childSelection header parent 1
  row := childProduct header parent 34
  global := recursiveSelectorChildGlobal header parent
  record_ne_mask := (registerBank_injective _ _).ne (by decide)
  global_injective := registerBank_injective _ _
  global_ne_record i he := by
    have hv : 76 + i.val = 64 + 0 := congrArg Fin.val he
    omega
  global_ne_mask i he := by
    have hv : 76 + i.val = 64 + 1 := congrArg Fin.val he
    omega

/-- The register copies restart the scan at the pair base and point the
prepared product at the ordinary factor descriptors. -/
def recursiveSelectorRowBanks {header parent : ℕ} (native : RecursiveSelectorProviderSlots header parent) :
    RecursiveSelectorRowBanks parent (recursiveSelectorChildRegisters header parent) where
  factor := recursiveSelectorFactorBanks native
  rowSize := recursiveSelectorFactorRegisters header parent
  call := childCall header parent
  selection := childSelection header parent
  rows := childRows header parent
  product := childProduct header parent
  prepare :=
    .seq (.op (.copy (childSelection header parent 4) (childRows header parent (recursiveSelectorRowRegister header parent 0)))) <|
    .seq (.op (.copy (childProduct header parent 59) (childRows header parent (recursiveSelectorRowRegister header parent 3)))) <|
    copyBank (recursiveSelectorChildGlobal header parent)
      (childRows header parent ∘ childCall header parent ∘ (recursiveSelectorFactorBanks native).oracleRegister ∘
        recursiveSelectorOracleGlobal header parent)
      (childSelection header parent 4)

/-- Access the nested oracle's register file from the nonroot provider bank. -/
def RecursiveSelectorRowBanks.oracleRegister {parent size : ℕ}
    (banks : RecursiveSelectorRowBanks parent size) (i : Fin banks.factor.oracle.size) : Fin size :=
  banks.rows (banks.call (banks.factor.oracleRegister i))

/-- The interface to the provider at any fixed level. -/
def recursiveSelectorProviderSlots (header : ℕ) :
    (d : ℕ) → RecursiveSelectorProviderSlots header (recursiveSelectorRegisters header d)
  | 0 => recursiveSelectorRootSlots header
  | d + 1 => recursiveSelectorChildSlots header (recursiveSelectorRegisters header d)

/-- The concrete layouts accepted by the fixed-depth code generator. -/
def recursiveSelectorLevelBanks (header d : ℕ) :
    RecursiveSelectorRowBanks (recursiveSelectorRegisters header d) (recursiveSelectorRegisters header (d + 1)) :=
  recursiveSelectorRowBanks (recursiveSelectorProviderSlots header d)

private theorem oracle_fixed {header parent : ℕ} (native : RecursiveSelectorProviderSlots header parent)
    (k : Fin 25) (hlo : 2 ≤ k.val) (hhi : k.val < 6) :
    (oracleSlots native).Fixed (oracleFixed header parent k) := by
  constructor
  · intro he
    have hv : 0 + k.val = 0 + 0 := congrArg Fin.val he
    omega
  · intro he
    have hv : 0 + k.val = 0 + 1 := congrArg Fin.val he
    omega
  · intro i he
    have hv : 6 + i.val = 0 + k.val := congrArg Fin.val he
    omega
  · intro i he
    have hv : 13 + i.val = 0 + k.val := congrArg Fin.val he
    omega

/-- The native provider bank and the two local oracle banks are injective. The
guard cannot change the mask, and guard and lookup retain the restored inputs. -/
structure RecursiveSelectorOraclePlacement {parent : ℕ} (banks : RecursiveSelectorOracleBanks parent) : Prop where
  provider : banks.bank.Injective
  guard : banks.regs.guardBank.Injective
  lookup : banks.regs.lookupBank.Injective
  guard_mask : ∀ i, banks.regs.guardBank i ≠ banks.regs.slots.mask
  ordinal : banks.regs.Fixed banks.regs.ordinal
  record : banks.regs.Fixed banks.regs.record
  width : banks.regs.Fixed banks.width
  cap : banks.regs.Fixed banks.cap

theorem recursive_selector_oracle_placement {header parent : ℕ}
    (native : RecursiveSelectorProviderSlots header parent) :
    RecursiveSelectorOraclePlacement (recursiveSelectorOracleBanks native) := by
  refine ⟨registerBank_injective _ (by unfold recursiveSelectorOracleRegisters; omega),
    registerBank_injective _ (by unfold recursiveSelectorOracleRegisters; omega),
    registerBank_injective _ (by unfold recursiveSelectorOracleRegisters; omega), ?_,
    oracle_fixed native 3 (by decide) (by decide), oracle_fixed native 2 (by decide) (by decide),
    oracle_fixed native 4 (by decide) (by decide), oracle_fixed native 5 (by decide) (by decide)⟩
  intro i he
  have hv : 6 + i.val = 0 + 0 := congrArg Fin.val he
  omega

theorem recursive_selector_oracle_provider_outside {header parent : ℕ}
    (native : RecursiveSelectorProviderSlots header parent)
    {k : Fin (recursiveSelectorOracleRegisters header parent)} (hk : k.val < 25 + header) :
    ∀ i, (recursiveSelectorOracleBanks native).bank i ≠ k := by
  intro i he
  have hv : 25 + header + i.val = k.val := congrArg Fin.val he
  omega

theorem recursive_selector_oracle_global_injective (header parent : ℕ) :
    (recursiveSelectorOracleGlobal header parent).Injective :=
  registerBank_injective _ _

theorem recursive_selector_oracle_row_eq {header parent : ℕ}
    (native : RecursiveSelectorProviderSlots header parent) :
    (recursiveSelectorOracleBanks native).regs.row =
      (recursiveSelectorOracleBanks native).bank native.row :=
  rfl

private theorem copyBank_preserves_register {n r : ℕ} (src dst : Fin n → Fin r)
    (idle k : Fin r) (hi : idle ≠ k) (hd : ∀ i, dst i ≠ k) :
    (copyBank (B := Basis.standard) src dst idle).Preserves k := by
  induction n with
  | zero => simpa [copyBank, Code.Preserves, Op.dest] using hi
  | succ n ih =>
    exact ⟨by simpa [Code.Preserves, Op.dest] using hd 0,
      ih (fun i => src i.succ) (fun i => dst i.succ) (fun i => hd i.succ)⟩

/-- An embedded provider with its argument copies leaves the parent oracle's
separate inputs and header registers untouched. -/
theorem recursive_selector_oracle_provider_preserves {header parent : ℕ}
    (native : RecursiveSelectorProviderSlots header parent) (provider : Code Basis.standard parent)
    {k : Fin (recursiveSelectorOracleRegisters header parent)} (hk : k.val < 25 + header) :
    let banks := recursiveSelectorOracleBanks native
    (Code.seq banks.prepare (provider.rename banks.bank)).Preserves k := by
  dsimp only
  have h := recursive_selector_oracle_provider_outside native hk
  refine ⟨⟨?_, ?_, ?_⟩, Code.preserves_rename_of_forall_ne provider _ k h⟩
  · simpa [recursiveSelectorOracleBanks, Code.Preserves, Op.dest] using h native.record
  · simpa [recursiveSelectorOracleBanks, Code.Preserves, Op.dest] using h native.mask
  · exact copyBank_preserves_register _ _ _ k (h native.record) fun i => h (native.global i)

/-- The single shared record is explicitly copied by the completed-word
adapter. All of the factor's register banks therefore remain disjoint. -/
structure RecursiveSelectorFactorPlacement {parent : ℕ} (banks : RecursiveSelectorFactorBanks parent) : Prop where
  geometry : banks.geometry.Injective
  emitter : banks.emitter.Injective
  completion : banks.completion.Injective
  writer : banks.writer.Injective
  term : banks.term.Injective
  padding : banks.padding.Injective
  geometry_emitter : ∀ i k, banks.geometry i ≠ banks.emitter k
  geometry_completion : ∀ i k, banks.geometry i ≠ banks.completion k
  geometry_writer : ∀ i k, banks.geometry i ≠ banks.writer k
  geometry_term : ∀ i k, banks.geometry i ≠ banks.term k
  emitter_completion : ∀ i k, banks.emitter i ≠ banks.completion k
  emitter_writer : ∀ i k, banks.emitter i ≠ banks.writer k
  emitter_term : ∀ i k, banks.emitter i ≠ banks.term k
  completion_writer : ∀ i k, banks.completion i ≠ banks.writer k
  completion_term : ∀ i k, banks.completion i ≠ banks.term k
  writer_term : ∀ i k, banks.writer i ≠ banks.term k
  pad_row : banks.padding 0 = banks.slots.row
  pad_letter : banks.padding 2 = banks.slots.letter
  pad_diamond : banks.diamond ≠ banks.padding 1

theorem recursive_selector_factor_placement {header parent : ℕ}
    (native : RecursiveSelectorProviderSlots header parent) :
    RecursiveSelectorFactorPlacement (recursiveSelectorFactorBanks native) := by
  have hp : paddingSlots.Injective := by decide
  have hd : (recursiveSelectorFactorBanks native).diamond ≠ (recursiveSelectorFactorBanks native).padding 1 := by
    intro he
    have hv : 0 + 6 = 0 + 7 := congrArg Fin.val he
    omega
  have hFixed : (factorFixed header parent).Injective := registerBank_injective _ _
  have hTerm : (factorTerm header parent).Injective := registerBank_injective _ _
  refine ⟨registerBank_injective _ (by unfold recursiveSelectorFactorRegisters; omega),
    registerBank_injective _ (by unfold recursiveSelectorFactorRegisters; omega),
    registerBank_injective _ (by unfold recursiveSelectorFactorRegisters; omega),
    registerBank_injective _ (by unfold recursiveSelectorFactorRegisters; omega),
    hTerm, hFixed.comp hp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, hd⟩
  all_goals
    intro i k he
    have hv := congrArg Fin.val he
    simp only [recursiveSelectorFactorBanks, factorGeometry, factorEmitter, factorCompletion, factorWriter,
      factorTerm, registerBank] at hv
    have hi := i.isLt
    have hk := k.isLt
    omega

theorem recursive_selector_factor_fixed {header parent : ℕ}
    (native : RecursiveSelectorProviderSlots header parent)
    (k : Fin (recursiveSelectorFactorRegisters header parent)) (hk : k.val < 13) :
    let banks := recursiveSelectorFactorBanks native
    (∀ i, banks.geometry i ≠ k) ∧ (∀ i, banks.emitter i ≠ k) ∧
      (∀ i, banks.completion i ≠ k) ∧ (∀ i, banks.writer i ≠ k) ∧ (∀ i, banks.term i ≠ k) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro i he
  all_goals
    have hv := congrArg Fin.val he
    simp only [recursiveSelectorFactorBanks, factorGeometry, factorEmitter, factorCompletion, factorWriter,
      factorTerm, registerBank] at hv
    omega

/-- The nesting of the unit-target routine inside the factor does not merge
any two registers of the parent oracle. -/
theorem RecursiveSelectorFactorBanks.oracleRegister_injective {parent : ℕ}
    (banks : RecursiveSelectorFactorBanks parent) (hterm : banks.term.Injective) :
    banks.oracleRegister.Injective := by
  intro i k he
  have hv := congrArg Fin.val (hterm he)
  change 32 + i.val + 50 + 5 + 11 = 32 + k.val + 50 + 5 + 11 at hv
  exact Fin.ext (by omega)

theorem RecursiveSelectorRowBanks.oracleRegister_injective {parent size : ℕ}
    (banks : RecursiveSelectorRowBanks parent size) (hrows : banks.rows.Injective)
    (hcall : banks.call.Injective) (hterm : banks.factor.term.Injective) :
    banks.oracleRegister.Injective :=
  hrows.comp (hcall.comp (banks.factor.oracleRegister_injective hterm))

/-- The row, product, and record scan are in disjoint banks. The row's internal
state is also separate from the factor callback bank. -/
structure RecursiveSelectorRowPlacement {parent size : ℕ} (banks : RecursiveSelectorRowBanks parent size) : Prop where
  call : banks.call.Injective
  call_outside : ∀ i, 12 ≤ (banks.call i).val
  selection : banks.selection.Injective
  rows : banks.rows.Injective
  product : banks.product.Injective
  selection_rows : ∀ i k, banks.selection i ≠ banks.rows k
  selection_product : ∀ i k, banks.selection i ≠ banks.product k
  rows_product : ∀ i k, banks.rows i ≠ banks.product k

theorem recursive_selector_row_placement {header parent : ℕ}
    (native : RecursiveSelectorProviderSlots header parent) :
    RecursiveSelectorRowPlacement (recursiveSelectorRowBanks native) := by
  have hCall : (childCall header parent).Injective := registerBank_injective _ _
  have hRows : (childRows header parent).Injective := registerBank_injective _ _
  refine ⟨hCall, (fun i => Nat.le_add_right 12 i.val),
    registerBank_injective _ (by unfold recursiveSelectorChildRegisters; omega), hRows,
    registerBank_injective _ (by unfold recursiveSelectorChildRegisters; omega), ?_, ?_, ?_⟩
  all_goals
    intro i k he
    have hv := congrArg Fin.val he
    simp only [recursiveSelectorRowBanks, childSelection, childRows, childProduct, registerBank] at hv
    have hi := i.isLt
    have hk := k.isLt
    omega

theorem recursive_selector_child_global_disjoint {header parent : ℕ}
    (native : RecursiveSelectorProviderSlots header parent) (i : Fin header) :
    let banks := recursiveSelectorRowBanks native
    (∀ k, recursiveSelectorChildGlobal header parent i ≠ banks.selection k) ∧
      (∀ k, recursiveSelectorChildGlobal header parent i ≠ banks.rows k) ∧
      (∀ k, recursiveSelectorChildGlobal header parent i ≠ banks.product k) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> intro k he
  all_goals
    have hv := congrArg Fin.val he
    simp only [recursiveSelectorChildGlobal, recursiveSelectorRowBanks, childSelection, childRows,
      childProduct, registerBank] at hv
    have hi := i.isLt
    have hk := k.isLt
    omega

/-- The provider's base-row result has one position at every depth. -/
theorem recursive_selector_provider_row_value (header d : ℕ) :
    ((recursiveSelectorProviderSlots header d).row).val = 34 := by
  cases d <;> rfl

/-- The oracle argument setup copies the runtime record, mask, and common
header while preserving the oracle's separate inputs and all memory. -/
theorem recursive_selector_oracle_prepare_execBounded {header parent W L : ℕ}
    (native : RecursiveSelectorProviderSlots header parent)
    (x : Data (recursiveSelectorOracleRegisters header parent)) :
    let banks := recursiveSelectorOracleBanks native
    ∃ y, ExecBounded W L banks.prepare x y (header + 3) ∧ y.mem = x.mem ∧
      y.regs (banks.bank native.record) = x.regs banks.regs.record ∧
      y.regs (banks.bank native.mask) = x.regs banks.regs.slots.mask ∧
      (∀ i, y.regs (banks.bank (native.global i)) = x.regs (recursiveSelectorOracleGlobal header parent i)) ∧
      ∀ k : Fin banks.size, k.val < 25 + header → y.regs k = x.regs k := by
  let banks := recursiveSelectorOracleBanks native
  let a := x.set (banks.bank native.record) (x.regs banks.regs.record)
  let b := a.set (banks.bank native.mask) (a.regs banks.regs.slots.mask)
  have ha : ExecBounded (B := Basis.standard) W L
      (.op (.copy (banks.bank native.record) banks.regs.record)) x a 1 := ExecBounded.copy
  have hb : ExecBounded (B := Basis.standard) W L
      (.op (.copy (banks.bank native.mask) banks.regs.slots.mask)) a b 1 := ExecBounded.copy
  have hInj := (recursive_selector_oracle_placement native).provider
  have hOutside (k : Fin banks.size) (hk : k.val < 25 + header) :
      ∀ i, banks.bank i ≠ k := recursive_selector_oracle_provider_outside native hk
  have hGlobal (i : Fin header) : (recursiveSelectorOracleGlobal header parent i).val < 25 + header :=
    Nat.add_lt_add_left i.isLt _
  obtain ⟨y, hy, hyMem, hyCopy, hyFrame⟩ := copyBank_execBounded (B := Basis.standard)
    (recursiveSelectorOracleGlobal header parent) (banks.bank ∘ native.global) (banks.bank native.record)
    (hInj.comp native.global_injective) (fun i k => (hOutside _ (hGlobal i) (native.global k)).symm) W L b
  have hbKeep (k : Fin banks.size) (hk : k.val < 25 + header) : b.regs k = x.regs k :=
    (Data.set_regs_of_ne (hOutside k hk native.mask).symm _).trans
      (Data.set_regs_of_ne (hOutside k hk native.record).symm _)
  have hbRecord : b.regs (banks.bank native.record) = x.regs banks.regs.record :=
    (Data.set_regs_of_ne (hInj.ne native.record_ne_mask) _).trans (Data.set_regs_self ..)
  have hMaskVal : banks.regs.slots.mask.val < 25 + header := by
    change 0 + 0 < 25 + header
    omega
  have hbMask : b.regs (banks.bank native.mask) = x.regs banks.regs.slots.mask :=
    (Data.set_regs_self ..).trans (Data.set_regs_of_ne (hOutside _ hMaskVal native.record).symm _)
  refine ⟨y, (ha.seq (hb.seq hy)).mono (by omega), hyMem, ?_, ?_, ?_, ?_⟩
  · exact (hyFrame _ (fun i => hInj.ne (native.global_ne_record i))).trans hbRecord
  · exact (hyFrame _ (fun i => hInj.ne (native.global_ne_mask i))).trans hbMask
  · intro i
    exact (hyCopy i).trans (hbKeep _ (hGlobal i))
  · intro k hk
    exact (hyFrame k (fun i => hOutside k hk (native.global i))).trans (hbKeep k hk)

/-- The genuine factor setup installs the position, terminal word and
destination from the selected-pair arguments. -/
theorem recursive_selector_factor_prepare_execBounded {header parent W L : ℕ}
    (native : RecursiveSelectorProviderSlots header parent)
    (x : Data (recursiveSelectorFactorRegisters header parent)) :
    let banks := recursiveSelectorFactorBanks native
    ∃ y, ExecBounded W L banks.prepare x y 4 ∧ y.mem = x.mem ∧
      y.regs (banks.geometry 1) = x.regs banks.slots.position ∧
      y.regs (banks.completion 5) = x.regs banks.slots.letter ∧
      y.regs (banks.writer 6) = x.regs banks.slots.row ∧
      y.regs (banks.writer 2) = x.regs banks.len ∧
      ∀ k, k ≠ banks.geometry 1 → k ≠ banks.completion 5 → k ≠ banks.writer 6 →
        k ≠ banks.writer 2 → y.regs k = x.regs k := by
  let banks := recursiveSelectorFactorBanks native
  let a := x.set (banks.geometry 1) (x.regs banks.slots.position)
  let b := a.set (banks.completion 5) (a.regs banks.slots.letter)
  let c := b.set (banks.writer 6) (b.regs banks.slots.row)
  let y := c.set (banks.writer 2) (c.regs banks.len)
  refine ⟨y, ExecBounded.copy.seq (ExecBounded.copy.seq (ExecBounded.copy.seq ExecBounded.copy)),
    rfl, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | intro k h₀ h₁ h₂ h₃
      exact (Data.set_regs_of_ne h₃ _).trans ((Data.set_regs_of_ne h₂ _).trans
        ((Data.set_regs_of_ne h₁ _).trans (Data.set_regs_of_ne h₀ _)))
    | simp [y, c, b, a, banks, Data.set_regs, recursiveSelectorFactorBanks,
        factorGeometry, factorCompletion, factorFixed, factorWriter, registerBank, Fin.ext_iff]

/-- Restart the selection scan and copy the common header into the next oracle.
The factor descriptor pointer is shared by the row emitter and the product. -/
theorem recursive_selector_row_prepare_execBounded {header parent W L : ℕ}
    (native : RecursiveSelectorProviderSlots header parent)
    (x : Data (recursiveSelectorChildRegisters header parent)) :
    let banks := recursiveSelectorRowBanks native
    ∃ y, ExecBounded W L banks.prepare x y (header + 3) ∧ y.mem = x.mem ∧
      y.regs (banks.selection 4) = x.regs (banks.rows (recursiveSelectorRowRegister header parent 0)) ∧
      y.regs (banks.product 59) = x.regs (banks.rows (recursiveSelectorRowRegister header parent 3)) ∧
      (∀ i, y.regs (banks.oracleRegister (recursiveSelectorOracleGlobal header parent i)) =
        x.regs (recursiveSelectorChildGlobal header parent i)) ∧
      ∀ k, k ≠ banks.selection 4 → k ≠ banks.product 59 →
        (∀ i, banks.oracleRegister (recursiveSelectorOracleGlobal header parent i) ≠ k) →
        y.regs k = x.regs k := by
  let banks := recursiveSelectorRowBanks native
  let a := x.set (banks.selection 4) (x.regs (banks.rows (recursiveSelectorRowRegister header parent 0)))
  let b := a.set (banks.product 59) (a.regs (banks.rows (recursiveSelectorRowRegister header parent 3)))
  let dest := banks.oracleRegister ∘ recursiveSelectorOracleGlobal header parent
  have ha : ExecBounded (B := Basis.standard) W L
      (.op (.copy (banks.selection 4) (banks.rows (recursiveSelectorRowRegister header parent 0)))) x a 1 := ExecBounded.copy
  have hb : ExecBounded (B := Basis.standard) W L
      (.op (.copy (banks.product 59) (banks.rows (recursiveSelectorRowRegister header parent 3)))) a b 1 := ExecBounded.copy
  have h := recursive_selector_row_placement native
  have hFactor := recursive_selector_factor_placement native
  have hInjective : dest.Injective :=
    (banks.oracleRegister_injective h.rows h.call hFactor.term).comp (recursive_selector_oracle_global_injective header parent)
  have hDestRow (i : Fin header) : dest i = banks.rows
      (banks.call (banks.factor.oracleRegister (recursiveSelectorOracleGlobal header parent i))) := rfl
  have hSourceDest (i k : Fin header) :
      recursiveSelectorChildGlobal header parent i ≠ dest k := by
    rw [hDestRow]
    exact (recursive_selector_child_global_disjoint native i).2.1 _
  obtain ⟨y, hy, hyMem, hyCopy, hyKeep⟩ := copyBank_execBounded (B := Basis.standard)
    (recursiveSelectorChildGlobal header parent) dest (banks.selection 4) hInjective hSourceDest W L b
  refine ⟨y, (ha.seq (hb.seq hy)).mono (by omega), hyMem, ?_, ?_, ?_, ?_⟩
  · have hbSelection : b.regs (banks.selection 4) = x.regs (banks.rows (recursiveSelectorRowRegister header parent 0)) :=
      (Data.set_regs_of_ne (h.selection_product 4 59) _).trans (Data.set_regs_self ..)
    exact (hyKeep _ (fun i => by rw [hDestRow]; exact (h.selection_rows 4 _).symm)).trans hbSelection
  · have hbProduct : b.regs (banks.product 59) = x.regs (banks.rows (recursiveSelectorRowRegister header parent 3)) :=
      (Data.set_regs_self ..).trans (Data.set_regs_of_ne (h.selection_rows 4 _).symm _)
    exact (hyKeep _ (fun i => by rw [hDestRow]; exact h.rows_product _ 59)).trans hbProduct
  · intro i
    have hGlobal := recursive_selector_child_global_disjoint native i
    exact (hyCopy i).trans ((Data.set_regs_of_ne (hGlobal.2.2 59) _).trans
      (Data.set_regs_of_ne (hGlobal.1 4) _))
  · intro k hSelection hProduct hHeader
    exact (hyKeep k hHeader).trans ((Data.set_regs_of_ne hProduct _).trans (Data.set_regs_of_ne hSelection _))

end DesignPIR.Lib.TreeServers
