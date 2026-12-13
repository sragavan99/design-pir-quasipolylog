import DesignPIR.Lib.TreeServers.NonrootGeometryMasks
import DesignPIR.Lib.TreeServers.NonrootSelectorRow
import DesignPIR.Lib.TreeServers.NonrootTableProduct
import DesignPIR.Lib.TreeServers.NonrootUnitEntry
import DesignPIR.Lib.TreeServers.PaddedSelectorRow
import DesignPIR.Lib.TreeServers.ParentUnitOracle
import DesignPIR.Lib.TreeServers.SelectorLinearTermCall

/-! Compile one fixed-depth selector table program from its parent provider. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM Summaries SummariesAlt

/-- Locations of the parent unit reader inside a child factor callback.
The parent stage width and query cap are supplied at runtime. -/
structure RecursiveSelectorOracleBanks (parent : ℕ) where
  size : ℕ
  bank : Fin parent → Fin size
  regs : ParentUnitOracleRegs size
  width : Fin size
  cap : Fin size
  prepare : Code Basis.standard size

/-- Locations of the subcalls that compute a genuine child selector row. -/
structure RecursiveSelectorFactorBanks (parent : ℕ) where
  oracle : RecursiveSelectorOracleBanks parent
  size : ℕ
  geometry : Fin 6 → Fin size
  emitter : Fin 7 → Fin size
  completion : Fin 52 → Fin size
  writer : Fin 56 → Fin size
  term : Fin ((oracle.size + 82) + 82) → Fin size
  stride : Fin size
  arity : Fin size
  len : Fin size
  diamond : Fin size
  padding : Fin 8 → Fin size
  slots : SelectedFactorRowSlots size
  prepare : Code Basis.standard size

/-- One child level's table product and the initial setup for its row banks. -/
structure RecursiveSelectorRowBanks (parent size : ℕ) where
  factor : RecursiveSelectorFactorBanks parent
  rowSize : ℕ
  call : Fin factor.size → Fin (rowSize + 12)
  selection : Fin 12 → Fin size
  rows : Fin (rowSize + 12) → Fin size
  product : Fin 64 → Fin size
  prepare : Code Basis.standard size

/-- The interpreter calls a parent table provider on its selected runtime mask.
The result of its exact row lookup is an entry of the current terminal plan. -/
def recursiveParentUnitCode {parent : ℕ} (banks : RecursiveSelectorOracleBanks parent)
    (provider : Code Basis.standard parent) : Code Basis.standard (banks.size + 82) :=
  selectorUnitEntryCode
    (parentUnitOracleRuntimeCode banks.regs banks.width banks.cap
      (.seq banks.prepare (provider.rename banks.bank))) banks.regs.slots

/-- The unit evaluator is nested in the core of the matching-term loop. -/
abbrev recursiveSelectorUnitBank {parent : ℕ} (banks : RecursiveSelectorFactorBanks parent) :
    Fin (banks.oracle.size + 82) → Fin banks.size :=
  banks.term ∘ selectorTermSetupCoreBank (banks.oracle.size + 82) ∘
    selectorTermUnitBank (banks.oracle.size + 82)

/-- The parent oracle consumes the completed record from the current child factor. -/
abbrev recursiveSelectorRecordRegister {parent : ℕ} (banks : RecursiveSelectorFactorBanks parent) :
    Fin banks.size :=
  recursiveSelectorUnitBank banks (selectorUnitOracleBank banks.oracle.size banks.oracle.regs.record)

def recursiveSelectorCompletedRecordCode {parent : ℕ} (banks : RecursiveSelectorFactorBanks parent) :
    Code Basis.standard banks.size :=
  .op (.copy (recursiveSelectorRecordRegister banks) (banks.completion 21))

/-- The generator's terminal position comes from the current selected factor. -/
abbrev recursiveSelectorEntryOrdinal {parent : ℕ} (banks : RecursiveSelectorFactorBanks parent) :
    Fin banks.size :=
  recursiveSelectorUnitBank banks (selectorUnitGeneratorBank banks.oracle.size EntryGeneratorRegs.ordinal)

def recursiveSelectorFactorEntryCode {parent : ℕ} (banks : RecursiveSelectorFactorBanks parent) :
    Code Basis.standard banks.size :=
  .seq (recursiveSelectorCompletedRecordCode banks)
    (.op (.copy (recursiveSelectorEntryOrdinal banks) banks.slots.position))

def recursiveMatchingTermCode {parent : ℕ} (banks : RecursiveSelectorFactorBanks parent)
    (provider : Code Basis.standard parent) : Code Basis.standard banks.size :=
  selectorMatchingTermCallCode banks.writer banks.term (banks.emitter 1) banks.stride
    (recursiveParentUnitCode banks.oracle provider) (selectorUnitEntrySlots banks.oracle.regs.ordinal)
    (selectorUnitMask banks.oracle.size)

/-- On a genuine child position, decode the selected geometry, prepare the
term masks, complete the record and compute the exact selector row. -/
noncomputable def recursiveGenuineSelectorFactorCode {parent : ℕ} (jStar : ℕ)
    (banks : RecursiveSelectorFactorBanks parent) (provider : Code Basis.standard parent) :
    Code Basis.standard banks.size :=
  .seq banks.prepare <|
  .seq (nonrootGeometryMasksCode jStar banks.geometry (banks.completion 1) banks.emitter banks.writer)
    (nonrootSelectorRowPreparedCode banks.completion banks.writer
      (recursiveSelectorFactorEntryCode banks) (recursiveMatchingTermCode banks provider))

/-- Supply the packed completed record to the nested parent oracle without
changing the row writer's registers. -/
theorem recursive_selector_completed_record_execBounded {parent W L : ℕ}
    (banks : RecursiveSelectorFactorBanks parent) (x : Data banks.size)
    (hSep : ∀ i, banks.writer i ≠ recursiveSelectorRecordRegister banks) :
    ∃ y, ExecBounded W L (recursiveSelectorCompletedRecordCode banks) x y 1 ∧
      y.regs (recursiveSelectorRecordRegister banks) = x.regs (banks.completion 21) ∧
      y.comap banks.writer = x.comap banks.writer ∧ y.mem = x.mem ∧
      ∀ i, i ≠ recursiveSelectorRecordRegister banks → y.regs i = x.regs i := by
  let y := x.set (recursiveSelectorRecordRegister banks) (x.regs (banks.completion 21))
  refine ⟨y, ExecBounded.copy, Data.set_regs_self .., ?_, rfl, fun i hi => Data.set_regs_of_ne hi _⟩
  apply Data.ext
  · funext i
    exact Data.set_regs_of_ne (hSep i) _
  · rfl

/-- The native generator and oracle see the selected terminal and its completed record. -/
theorem recursive_selector_factor_entry_execBounded {parent W L : ℕ}
    (banks : RecursiveSelectorFactorBanks parent) (x : Data banks.size)
    (hRecordSep : ∀ i, banks.writer i ≠ recursiveSelectorRecordRegister banks)
    (hOrdinalSep : ∀ i, banks.writer i ≠ recursiveSelectorEntryOrdinal banks)
    (hDistinct : recursiveSelectorRecordRegister banks ≠ recursiveSelectorEntryOrdinal banks)
    (hPosition : banks.slots.position ≠ recursiveSelectorRecordRegister banks) :
    ∃ y, ExecBounded W L (recursiveSelectorFactorEntryCode banks) x y 2 ∧
      y.regs (recursiveSelectorRecordRegister banks) = x.regs (banks.completion 21) ∧
      y.regs (recursiveSelectorEntryOrdinal banks) = x.regs banks.slots.position ∧
      y.comap banks.writer = x.comap banks.writer ∧ y.mem = x.mem ∧
      ∀ i, i ≠ recursiveSelectorRecordRegister banks → i ≠ recursiveSelectorEntryOrdinal banks →
        y.regs i = x.regs i := by
  obtain ⟨v, hv, hvRecord, hvWriter, hvMem, hvRegs⟩ :=
    recursive_selector_completed_record_execBounded (W := W) (L := L) banks x hRecordSep
  let y := v.set (recursiveSelectorEntryOrdinal banks) (v.regs banks.slots.position)
  have hy : ExecBounded (B := Basis.standard) W L
      (.op (.copy (recursiveSelectorEntryOrdinal banks) banks.slots.position)) v y 1 :=
    ExecBounded.copy
  have hWriter : y.comap banks.writer = v.comap banks.writer := by
    apply Data.ext
    · funext i
      exact Data.set_regs_of_ne (hOrdinalSep i) _
    · rfl
  exact ⟨y, hv.seq hy, (Data.set_regs_of_ne hDistinct _).trans hvRecord,
    (Data.set_regs_self ..).trans (hvRegs _ hPosition), hWriter.trans hvWriter, hvMem,
    fun i hr ho => (Data.set_regs_of_ne ho _).trans (hvRegs i hr)⟩

/-- A complete nonroot table provider runs the guarded selected factor callback
and multiplies the resulting rows. The selected record and all stage sizes
arrive through the setup registers and decoded component memory. -/
noncomputable def recursiveSelectorStepCode {parent size : ℕ} (jStar : ℕ)
    (banks : RecursiveSelectorRowBanks parent size) (provider : Code Basis.standard parent) :
    Code Basis.standard size :=
  .seq banks.prepare <|
    nonrootTableProductCode
      (selectedNonrootFactorCode banks.factor.slots banks.factor.arity banks.factor.len
        banks.factor.diamond banks.factor.padding (recursiveGenuineSelectorFactorCode jStar banks.factor provider))
      banks.call banks.factor.slots banks.selection banks.rows banks.product

/-- Unroll the parent calls to the fixed tree depth. The code generator depends
on the cutoff and bank layouts, while each stage ordinal is read at runtime. -/
noncomputable def recursiveSelectorTableCode (jStar : ℕ) (registers : ℕ → ℕ)
    (root : Code Basis.standard (registers 0))
    (levels : ∀ d, RecursiveSelectorRowBanks (registers d) (registers (d + 1))) :
    (d : ℕ) → Code Basis.standard (registers d)
  | 0 => root
  | d + 1 => recursiveSelectorStepCode jStar (levels d)
      (recursiveSelectorTableCode jStar registers root levels d)

/-- For a given compiled layout, bounded correctness propagates through the
same recursive code at every fixed depth. -/
theorem recursive_selector_table_of_stages {jStar : ℕ} {registers : ℕ → ℕ}
    (root : Code Basis.standard (registers 0))
    (levels : ∀ d, RecursiveSelectorRowBanks (registers d) (registers (d + 1)))
    (valid : ∀ d, Code Basis.standard (registers d) → Prop)
    (hRoot : valid 0 root)
    (hChild : ∀ d parent, valid d parent → valid (d + 1) (recursiveSelectorStepCode jStar (levels d) parent))
    (d : ℕ) :
    valid d (recursiveSelectorTableCode jStar registers root levels d) := by
  induction d with
  | zero => exact hRoot
  | succ d ih => exact hChild d _ ih

end DesignPIR.Lib.TreeServers
