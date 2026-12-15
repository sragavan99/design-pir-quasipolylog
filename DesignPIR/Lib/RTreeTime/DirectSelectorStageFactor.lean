import DesignPIR.Lib.RTreeTime.DirectSelectedFactor
import DesignPIR.Lib.RTreeTime.DirectSelectorParentCall
import DesignPIR.Lib.RTreeTime.DirectSelectorMatchingTerm
import DesignPIR.Lib.RTreeTime.DirectFinalFieldEntry

/-! Native selected-factor banks and retained-stage execution for direct TREE. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM Finset RamKit RAddr RTwoTime Summaries SummariesAlt
  Tables TreeBuild TreeClient TreeMain TreeServers

set_option autoImplicit false

/-- The selected-factor callback retains the original outer register allocation. -/
abbrev DirectStageFactorSize (d : ℕ) : ℕ :=
  (recursiveSelectorLevelBanks 7 d).factor.size

/-- The direct oracle adds mask, record and scratch slots in front of the parent provider. -/
abbrev directStageFactorOracleRegs (d : ℕ) : ℕ := recursiveSelectorRegisters 7 d + 31

/-- The widened generator and interpreter run with the native direct parent oracle. -/
abbrev directStageFactorUnitRegs (d : ℕ) : ℕ := directStageFactorOracleRegs d + 96

private def stageFactorReg (d k : ℕ) (hk : k < 330) : Fin (DirectStageFactorSize d) :=
  ⟨k, Nat.lt_of_lt_of_le hk (Nat.le_add_left 330 (recursiveSelectorRegisters 7 d))⟩

/-- Keep the direct unit contiguous at register 150. Twenty-four term scratch
registers after the unit use slots 34–57 of the completion bank. -/
def directStageFactorTermBank (d : ℕ) (i : Fin (directStageFactorUnitRegs d + 82)) :
    Fin (DirectStageFactorSize d) :=
  ⟨if i.val < directStageFactorUnitRegs d + 16 then 134 + i.val
   else if i.val < directStageFactorUnitRegs d + 40 then 34 + (i.val - (directStageFactorUnitRegs d + 16))
   else 110 + i.val, by
    change _ < recursiveSelectorRegisters 7 d + 330
    have hi := i.isLt
    dsimp only [directStageFactorUnitRegs, directStageFactorOracleRegs] at hi ⊢
    split <;> first | omega | split <;> omega⟩

/-- The writer, mask base and stride use the original native registers. -/
def directStageFactorMatchingBanks (d : ℕ) :
    DirectMatchingTermBanks (directStageFactorUnitRegs d) (DirectStageFactorSize d) where
  writer := (recursiveSelectorLevelBanks 7 d).factor.writer
  term := directStageFactorTermBank d
  masks := (recursiveSelectorLevelBanks 7 d).factor.emitter 1
  stride := (recursiveSelectorLevelBanks 7 d).factor.stride

private theorem stage_term_range (d : ℕ) (i : Fin (directStageFactorUnitRegs d + 82)) :
    (34 ≤ (directStageFactorTermBank d i).val ∧ (directStageFactorTermBank d i).val < 58) ∨
      134 ≤ (directStageFactorTermBank d i).val := by
  unfold directStageFactorTermBank
  dsimp
  split
  · omega
  · split <;> omega

theorem direct_stage_factor_matching_placement (d : ℕ) :
    DirectMatchingTermPlacement (directStageFactorMatchingBanks d) := by
  have hWriter (i : Fin 56) : ((directStageFactorMatchingBanks d).writer i).val = 78 + i.val := rfl
  have hMask : (directStageFactorMatchingBanks d).masks.val = 20 := rfl
  have hStride : (directStageFactorMatchingBanks d).stride.val = 3 := rfl
  constructor
  · intro i k he
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))
  · intro i k he
    apply Fin.ext
    have hv := congrArg Fin.val he
    simp only [directStageFactorMatchingBanks, directStageFactorTermBank] at hv
    by_cases hi : i.val < directStageFactorUnitRegs d + 16 <;>
      by_cases hk : k.val < directStageFactorUnitRegs d + 16 <;>
      by_cases hi' : i.val < directStageFactorUnitRegs d + 40 <;>
      by_cases hk' : k.val < directStageFactorUnitRegs d + 40 <;>
      simp only [hi, hk, hi', hk', ite_true, ite_false] at hv <;> omega
  · intro i k he
    have hv := congrArg Fin.val he
    rw [hWriter i] at hv
    change 78 + i.val = (directStageFactorTermBank d k).val at hv
    have hi := i.isLt
    rcases stage_term_range d k with h | h <;> omega
  · intro i he
    have hv := congrArg Fin.val he
    rw [hMask, hWriter i] at hv
    omega
  · intro k he
    have hv := congrArg Fin.val he
    rw [hMask] at hv
    change 20 = (directStageFactorTermBank d k).val at hv
    rcases stage_term_range d k with h | h <;> omega
  · intro i he
    have hv := congrArg Fin.val he
    rw [hStride, hWriter i] at hv
    omega
  · intro k he
    have hv := congrArg Fin.val he
    rw [hStride] at hv
    change 3 = (directStageFactorTermBank d k).val at hv
    rcases stage_term_range d k with h | h <;> omega

/-- Access the direct unit inside the native factor bank. -/
abbrev directStageFactorUnitBank (d : ℕ) : Fin (directStageFactorUnitRegs d) → Fin (DirectStageFactorSize d) :=
  directMatchingTermUnitBank (directStageFactorMatchingBanks d)

theorem direct_stage_factor_unit_bank_val (d : ℕ) (i : Fin (directStageFactorUnitRegs d)) :
    (directStageFactorUnitBank d i).val = 150 + i.val := by
  change (directStageFactorTermBank d (selectorTermSetupCoreBank _ (selectorTermUnitBank _ i))).val = _
  unfold directStageFactorTermBank
  dsimp only
  have hi := i.isLt
  change (if i.val + 5 + 11 < directStageFactorUnitRegs d + 16 then 134 + (i.val + 5 + 11)
    else if i.val + 5 + 11 < directStageFactorUnitRegs d + 40 then
      34 + (i.val + 5 + 11 - (directStageFactorUnitRegs d + 16))
    else 110 + (i.val + 5 + 11)) = 150 + i.val
  rw [ite_eq_left (by omega)]
  omega

/-- Access the direct oracle's registers from the native callback. -/
abbrev directStageFactorOracleBank (d : ℕ) :
    Fin (directStageFactorOracleRegs d) → Fin (DirectStageFactorSize d) :=
  directStageFactorUnitBank d ∘ directSelectorUnitOracleBank (directStageFactorOracleRegs d)

theorem direct_stage_factor_oracle_bank_val (d : ℕ) (i : Fin (directStageFactorOracleRegs d)) :
    (directStageFactorOracleBank d i).val = 246 + i.val := by
  change (directStageFactorUnitBank d (directSelectorUnitOracleBank _ i)).val = _
  rw [direct_stage_factor_unit_bank_val]
  change 150 + (32 + i.val + 64) = _
  omega

/-- The binary completion writes its split record directly into the unit's oracle. -/
def directStageRootLiftBank : Fin 40 → Fin (DirectStageFactorSize 0) :=
  fun i => if i = 8 then directStageFactorOracleBank 0 6 else
    if i = 9 then directStageFactorOracleBank 0 7 else
    if i = 31 then stageFactorReg 0 67 (by decide) else stageFactorReg 0 (26 + i.val) (by omega)

private theorem directStageRootLiftBank_injective : directStageRootLiftBank.Injective := by decide

/-- The descendant completion uses the oracle's retained base for its record array. -/
def directStageNonrootLiftBank (d : ℕ) : Fin 20 → Fin (DirectStageFactorSize (d + 1)) :=
  fun i => if i = 0 then directStageFactorOracleBank (d + 1) 6
    else stageFactorReg (d + 1) (26 + i.val) (by omega)

private theorem directStageNonrootLiftBank_injective (d : ℕ) :
    (directStageNonrootLiftBank d).Injective := by
  intro i k he
  have hv := congrArg Fin.val he
  unfold directStageNonrootLiftBank at hv
  split at hv <;> split at hv
  · apply Fin.ext
    simp_all
  · rw [direct_stage_factor_oracle_bank_val] at hv
    change 246 + 6 = 26 + k.val at hv
    have := k.isLt
    omega
  · rw [direct_stage_factor_oracle_bank_val] at hv
    change 26 + i.val = 246 + 6 at hv
    have := i.isLt
    omega
  · exact Fin.ext (Nat.add_left_cancel hv)

/-- The position row loaded by the geometry code is the input of the parent lift. -/
def directStageFactorPositions : (d : ℕ) → Fin (DirectStageFactorSize d)
  | 0 => directStageRootLiftBank 30
  | d + 1 => directStageNonrootLiftBank d 5

/-- The selected factor's packed terminal letter is copied into the lift's dense word slot. -/
def directStageFactorDense : (d : ℕ) → Fin (DirectStageFactorSize d)
  | 0 => directStageRootLiftBank 34
  | d + 1 => directStageNonrootLiftBank d 8

/-- The lift exposes the same compatibility branch to the native writer at every depth. -/
def directStageFactorFlag : (d : ℕ) → Fin (DirectStageFactorSize d)
  | 0 => directStageRootLiftBank 10
  | d + 1 => directStageNonrootLiftBank d 9

/-- The root is held in two registers, and descendants retain one array per genuine factor. -/
def directStageFactorRecord (d base : ℕ) : DirectParentRecordLayout (DirectStageFactorSize d) :=
  match d with
  | 0 => .split (directStageFactorOracleBank 0 6) (directStageFactorOracleBank 0 7)
  | d + 1 => .array (directStageFactorOracleBank (d + 1) 6) base

/-- A fixed cutoff determines the mask installed by either record lift. -/
def directStageFactorLiftCode (jStar : ℕ) : (d : ℕ) → Code Basis.standard (DirectStageFactorSize d)
  | 0 => directRootParentRecordLiftCode jStar directStageRootLiftBank
  | d + 1 => directNonrootParentRecordLiftCode jStar (directStageNonrootLiftBank d)

def directStageFactorLiftTime (j jStar : ℕ) : ℕ → ℕ
  | 0 => 24 * lagrangeWidth jStar + 43
  | _ + 1 => directNonrootCompletionTime (lagrangeWidth j) (lagrangeWidth jStar) + 1

/-- Slot 73 points to the retained multiplier row of the selected ancestor. -/
def directStageFactorScalarBase (d : ℕ) : Fin (DirectStageFactorSize d) :=
  stageFactorReg d 73 (by decide)

private def directStageFactorScratch (d : ℕ) : Fin (DirectStageFactorSize d) :=
  stageFactorReg d 74 (by decide)

private def directStageFactorOrdinal (d : ℕ) : Fin (DirectStageFactorSize d) :=
  directStageFactorUnitBank d (directSelectorUnitGeneratorBank _ 2)

private def directStageFactorArgSources (d : ℕ) : Fin 5 → Fin (DirectStageFactorSize d) :=
  let banks := (recursiveSelectorLevelBanks 7 d).factor
  ![banks.slots.position, banks.slots.row, banks.len, banks.slots.letter, banks.slots.position]

def directStageFactorArgTargets (d : ℕ) : Fin 5 → Fin (DirectStageFactorSize d) :=
  let banks := (recursiveSelectorLevelBanks 7 d).factor
  ![banks.geometry 1, banks.writer 6, banks.writer 2, directStageFactorDense d, directStageFactorOrdinal d]

private def directStageFactorScalarCode (d : ℕ) : Code Basis.standard (DirectStageFactorSize d) :=
  let banks := (recursiveSelectorLevelBanks 7 d).factor
  .seq (.op (.bin .add (directStageFactorScratch d) (directStageFactorScalarBase d) banks.slots.position))
    (.op (.load (banks.writer 12) (directStageFactorScratch d)))

/-- Set the selected ordinal and letter, load the terminal geometry and scalar,
and complete the physical parent record. -/
noncomputable def directStageFactorSetupCode (jStar d : ℕ) :
    Code Basis.standard (DirectStageFactorSize d) :=
  let banks := (recursiveSelectorLevelBanks 7 d).factor
  .seq (copyBank (directStageFactorArgSources d) (directStageFactorArgTargets d) (directStageFactorScratch d)) <|
  .seq (nonrootGeometryMasksCode jStar banks.geometry (directStageFactorPositions d) banks.emitter banks.writer)
    (directStageFactorScalarCode d)

noncomputable def directStageFactorSetupTime (jStar : ℕ) : ℕ :=
  6 + (5 + (1 + (1 + (terminalTermMasksTime jStar + 1)))) + 2

/-- Complete the parent record after setting the terminal-specific inputs. -/
noncomputable def directStageFactorCompleteCode (jStar d : ℕ) :
    Code Basis.standard (DirectStageFactorSize d) :=
  .seq (directStageFactorSetupCode jStar d) (directStageFactorLiftCode jStar d)

noncomputable def directStageFactorCompleteTime (j jStar d : ℕ) : ℕ :=
  directStageFactorSetupTime jStar + directStageFactorLiftTime j jStar d

/-- The fixed selected-factor program combines the native writer, matching
term evaluator, and direct parent provider. -/
noncomputable def directStageFactorCode (jStar d : ℕ) (gen : Code Basis.standard 64)
    (oracle : Code Basis.standard (directStageFactorOracleRegs d))
    (slots : RTwoTime.DirectEntryOracleRegs (directStageFactorOracleRegs d)) :
    Code Basis.standard (DirectStageFactorSize d) :=
  let banks := (recursiveSelectorLevelBanks 7 d).factor
  let term := directMatchingTermCode (directStageFactorMatchingBanks d)
    (directSelectorUnitCode gen oracle slots) (directSelectorUnitSlots 3) (directSelectorUnitMask _)
  directSelectedFactorCode banks.slots banks.arity banks.len banks.diamond banks.padding
    (directStageFactorCompleteCode jStar d) term banks.writer (directStageFactorFlag d)


/-- The native oracle reads the preceding selector's exact row at runtime. -/
def directStageFactorOracleCode (d : ℕ)
    (provider : Code Basis.standard (recursiveSelectorRegisters 7 d)) :
    Code Basis.standard (directStageFactorOracleRegs d) :=
  let regs := directSelectorParentRegs (decodingWeightProviderRegs d).row
  directParentUnitOracleRuntimeCode regs (directSelectorParentWidth _) (directSelectorParentCap _)
    (directSelectorParentCallCode d provider)

/-- The direct factor with the preceding selector mounted in its unit oracle. -/
noncomputable def directNativeStageFactorCode (jStar d : ℕ) (gen : Code Basis.standard 64)
    (provider : Code Basis.standard (recursiveSelectorRegisters 7 d)) :
    Code Basis.standard (DirectStageFactorSize d) :=
  directStageFactorCode jStar d gen (directStageFactorOracleCode d provider)
    (directSelectorParentRegs (decodingWeightProviderRegs d).row).slots

/-- Fixed native stage family using the builder's preparation and per-depth generator. -/
noncomputable def directNativeSelectorStages (jStar : ℕ)
    (prepare : (d : ℕ) → Code Basis.standard (recursiveSelectorRegisters 7 (d + 1)))
    (gen : ℕ → Code Basis.standard 64) : DirectSelectorStages where
  prepare := prepare
  factor d := directNativeStageFactorCode jStar d (gen d)

/-- Time for one matching-term call, including all direct unit entries. -/
noncomputable def directStageFactorTermTime (j jStar d N genTime parentCost : ℕ) : ℕ :=
  selectorLinearTermCallTime jStar N
    (directSelectorUnitTime j jStar genTime (directParentUnitOracleTime j
      (directSelectorParentCallTime d parentCost))) + 2

/-- Uniform bound over the genuine and padding factors at one stage. -/
noncomputable def directStageFactorRowTime (j jStar d N genTime parentCost : ℕ) : ℕ :=
  let C := maskLength N (2 ^ jStar)
  max (directStageFactorCompleteTime j jStar d + 4 +
    selectorRowWriterTime jStar C (lagrangeTower jStar).terms.card
      (directStageFactorTermTime j jStar d N genTime parentCost)) (4 * C + 8) + 2

private theorem direct_stage_positions_val (d : ℕ) :
    (directStageFactorPositions d).val = if d = 0 then 56 else 31 := by
  cases d <;> rfl

private theorem direct_stage_dense_val (d : ℕ) :
    (directStageFactorDense d).val = if d = 0 then 60 else 34 := by
  cases d <;> rfl

private theorem direct_stage_flag_val (d : ℕ) :
    (directStageFactorFlag d).val = if d = 0 then 36 else 35 := by
  cases d <;> rfl

private theorem direct_stage_ordinal_val (d : ℕ) : (directStageFactorOrdinal d).val = 152 := by
  rw [directStageFactorOrdinal, direct_stage_factor_unit_bank_val]
  rfl

private theorem direct_stage_arg_target_val (d : ℕ) (i : Fin 5) :
    (directStageFactorArgTargets d i).val = (![14, 84, 80, if d = 0 then 60 else 34, 152] : Fin 5 → ℕ) i := by
  fin_cases i
  · rfl
  · rfl
  · rfl
  · exact direct_stage_dense_val d
  · exact direct_stage_ordinal_val d

private theorem direct_stage_arg_source_val (d : ℕ) (i : Fin 5) :
    (directStageFactorArgSources d i).val = (![0, 2, 5, 1, 0] : Fin 5 → ℕ) i := by
  fin_cases i <;> rfl

private theorem direct_stage_arg_targets_injective (d : ℕ) : (directStageFactorArgTargets d).Injective := by
  intro i k h
  have hv := congrArg Fin.val h
  rw [direct_stage_arg_target_val, direct_stage_arg_target_val] at hv
  exact (show Function.Injective (![14, 84, 80, if d = 0 then 60 else 34, 152] : Fin 5 → ℕ) by
    cases d with
    | zero => decide
    | succ d => simp only [Nat.succ_ne_zero, ite_false]; decide) hv

private theorem direct_stage_arg_target_le (d : ℕ) (i : Fin 5) :
    14 ≤ (directStageFactorArgTargets d i).val := by
  rw [direct_stage_arg_target_val]
  split <;> fin_cases i <;> decide

private theorem direct_stage_arg_source_lt (d : ℕ) (i : Fin 5) :
    (directStageFactorArgSources d i).val < 6 := by
  rw [direct_stage_arg_source_val]
  fin_cases i <;> decide

/-- Registers initialized for a genuine factor by the stage prelude. -/
structure DirectStageFactorInputs (d j jStar geom maskBase scalarBase : ℕ)
    (x : Data (DirectStageFactorSize d)) : Prop where
  geometry : x.regs ((recursiveSelectorLevelBanks 7 d).factor.geometry 0) = geom
  count : x.regs ((recursiveSelectorLevelBanks 7 d).factor.geometry 2) = truncationBlocks j jStar
  cutoff : x.regs ((recursiveSelectorLevelBanks 7 d).factor.geometry 3) = lagrangeWidth jStar
  masks : x.regs ((directStageFactorMatchingBanks d).masks) = maskBase
  stride : x.regs ((directStageFactorMatchingBanks d).stride) = 2 ^ jStar
  scalar : x.regs (directStageFactorScalarBase d) = scalarBase

/-- State after loading the selected position row, mask rows, scalar, and packed terminal letter. -/
structure DirectStageFactorSetupAt {j jStar d : ℕ}
    {labels : TruncationLabels j jStar} (η : Fin labels.count) (ν : Fin (truncationBlocks j jStar))
    (W L geom maskBase dense out len scalar : ℕ) (x y : Data (DirectStageFactorSize d)) : Prop where
  positions : y.regs (directStageFactorPositions d) = terminalSelectorPositionBase geom j jStar ν.val
  positions_fit : Fits W (terminalSelectorPositionBase geom j jStar ν.val + lagrangeWidth jStar)
  positions_bound : terminalSelectorPositionBase geom j jStar ν.val + lagrangeWidth jStar ≤ L
  geometry : ∀ i : Fin (lagrangeWidth jStar),
    y.mem (terminalSelectorPositionBase geom j jStar ν.val + i.val) =
      ((labels.path η).terminalEmbedding ν i).val
  dense_reg : y.regs (directStageFactorDense d) = dense
  unit_ordinal : y.regs (directStageFactorOrdinal d) = ν.val
  writer_size : y.regs ((recursiveSelectorLevelBanks 7 d).factor.writer 2) = len
  writer_output : y.regs ((recursiveSelectorLevelBanks 7 d).factor.writer 6) = out
  writer_scalar : y.regs ((recursiveSelectorLevelBanks 7 d).factor.writer 12) = scalar
  writer_count : y.regs ((recursiveSelectorLevelBanks 7 d).factor.writer 26) =
    terminalMatchingTermCount jStar ((labels.path η).terminalAnswerSet ν)
  mask_base : y.regs (directStageFactorMatchingBanks d).masks = maskBase
  mask_stride : y.regs (directStageFactorMatchingBanks d).stride = 2 ^ jStar
  mask_words : Block.HoldsList maskBase (terminalTermMaskWords jStar ((labels.path η).terminalAnswerSet ν)) y.mem
  frame : FrameWords x y maskBase (terminalMatchingTermCount jStar ((labels.path η).terminalAnswerSet ν) * 2 ^ jStar)
  registers : ∀ k, (∀ i, directStageFactorArgTargets d i ≠ k) →
    k ≠ (recursiveSelectorLevelBanks 7 d).factor.geometry 4 →
    k ≠ (recursiveSelectorLevelBanks 7 d).factor.geometry 5 →
    k ≠ directStageFactorPositions d → (∀ i, (recursiveSelectorLevelBanks 7 d).factor.emitter i ≠ k) →
    k ≠ (recursiveSelectorLevelBanks 7 d).factor.writer 26 →
    k ≠ directStageFactorScratch d → k ≠ (recursiveSelectorLevelBanks 7 d).factor.writer 12 →
    y.regs k = x.regs k

private theorem direct_stage_scalar_execBounded {d W L base ν scalar : ℕ}
    {x : Data (DirectStageFactorSize d)}
    (hBase : x.regs (directStageFactorScalarBase d) = base)
    (hPosition : x.regs (recursiveSelectorLevelBanks 7 d).factor.slots.position = ν)
    (hFit : Fits W (base + ν)) (hBound : base + ν < L) (hValue : x.mem (base + ν) = scalar) :
    ∃ y, ExecBounded W L (directStageFactorScalarCode d) x y 2 ∧
      y.regs ((recursiveSelectorLevelBanks 7 d).factor.writer 12) = scalar ∧ y.mem = x.mem ∧
      ∀ k, k ≠ directStageFactorScratch d → k ≠ (recursiveSelectorLevelBanks 7 d).factor.writer 12 →
        y.regs k = x.regs k := by
  let banks := (recursiveSelectorLevelBanks 7 d).factor
  have hPosition' : x.regs banks.slots.position = ν := hPosition
  let a := x.set (directStageFactorScratch d) (base + ν)
  let y := a.set (banks.writer 12) scalar
  have ha : ExecBounded W L (.op (.bin .add (directStageFactorScratch d) (directStageFactorScalarBase d)
      banks.slots.position)) x a 1 := by
    simpa only [a, BinOp.eval, hBase, hPosition'] using
      (ExecBounded.bin (w := W) (L := L) (d := directStageFactorScratch d) (i := directStageFactorScalarBase d)
        (j := banks.slots.position) (f := .add) (x := x)
        (by simpa only [BinOp.eval, hBase, hPosition'] using hFit))
  have hAddr : a.regs (directStageFactorScratch d) = base + ν := Data.set_regs_self ..
  have hy : ExecBounded (B := Basis.standard) W L (.op (.load (banks.writer 12) (directStageFactorScratch d)))
      a y 1 := by
    simpa only [y, hAddr, show a.mem = x.mem from rfl, hValue] using
      (ExecBounded.load (B := Basis.standard) (w := W) (x := a) (d := banks.writer 12)
        (a := directStageFactorScratch d) (hAddr.symm ▸ hBound))
  exact ⟨y, ha.seq hy, Data.set_regs_self .., rfl, fun k hk hkw =>
    (Data.set_regs_of_ne hkw _).trans (Data.set_regs_of_ne hk _)⟩

set_option maxHeartbeats 1200000 in
open Classical in
/-- Decode the selected geometry and load the multiplier from the occupied ancestor's
scalar row. The only writes are the matching-term mask words. -/
theorem direct_stage_factor_setup_execBounded {d W L j jStar geom maskBase scalarBase dense out len scalar : ℕ}
    {labels : TruncationLabels j jStar} (construction : TruncationConstruction labels)
    (hValid : construction.Valid) (tower : Legacy.Statements.lem_tower)
    (η : Fin labels.count) (ν : Fin (truncationBlocks j jStar)) {x : Data (DirectStageFactorSize d)}
    (hInputs : DirectStageFactorInputs d j jStar geom maskBase scalarBase x)
    (hPosition : x.regs (recursiveSelectorLevelBanks 7 d).factor.slots.position = ν.val)
    (hDense : x.regs (recursiveSelectorLevelBanks 7 d).factor.slots.letter = dense)
    (hOut : x.regs (recursiveSelectorLevelBanks 7 d).factor.slots.row = out)
    (hLen : x.regs (recursiveSelectorLevelBanks 7 d).factor.len = len)
    (hGeometry : Block.HoldsList geom
      ((decodedPathOfTrace (j - jStar) (construction.label η).val).geometryWords jStar) x.mem)
    (hGeomFit : Fits W (geom + truncationBlocks j jStar + truncationBlocks j jStar * lagrangeWidth jStar))
    (hGeomBound : geom + truncationBlocks j jStar + truncationBlocks j jStar * lagrangeWidth jStar ≤ L)
    (hW : 0 < W) (hWord : lagrangeWidth jStar ≤ W)
    (hScalarFit : Fits W (scalarBase + ν.val)) (hScalarBound : scalarBase + ν.val < L)
    (hScalar : x.mem (scalarBase + ν.val) = scalar) :
    let count := terminalMatchingTermCount jStar ((labels.path η).terminalAnswerSet ν)
    let row := terminalSelectorPositionBase geom j jStar ν.val
    Fits W (maskBase + count * 2 ^ jStar) →
    maskBase + count * 2 ^ jStar ≤ L →
    DisjointWords maskBase (count * 2 ^ jStar) row (lagrangeWidth jStar) →
    OutsideWords maskBase (count * 2 ^ jStar) (scalarBase + ν.val) →
    ∃ y, ExecBounded W L (directStageFactorSetupCode jStar d) x y (directStageFactorSetupTime jStar) ∧
      DirectStageFactorSetupAt η ν W L geom maskBase dense out len scalar x y := by
  intro count row hMaskFit hMaskBound hSep hScalarSep
  let banks := (recursiveSelectorLevelBanks 7 d).factor
  let native := recursiveSelectorProviderSlots 7 d
  let pos := directStageFactorPositions d
  have hPlace : RecursiveSelectorFactorPlacement banks := recursive_selector_factor_placement native
  have hTargets (i k : Fin 5) : directStageFactorArgTargets d i ≠ directStageFactorArgSources d k := by
    intro he
    have hv := congrArg Fin.val he
    have hi := direct_stage_arg_target_le d i
    have hk := direct_stage_arg_source_lt d k
    omega
  obtain ⟨a, ha, haMem, haCopy, haKeep⟩ := copyBank_execBounded (B := Basis.standard)
    (directStageFactorArgSources d) (directStageFactorArgTargets d) (directStageFactorScratch d)
    (direct_stage_arg_targets_injective d) (fun i k => (hTargets k i).symm) W L x
  have haPosition : a.regs (banks.geometry 1) = ν.val := (haCopy 0).trans hPosition
  have haOut : a.regs (banks.writer 6) = out := (haCopy 1).trans hOut
  have haLen : a.regs (banks.writer 2) = len := (haCopy 2).trans hLen
  have haDense : a.regs (directStageFactorDense d) = dense := (haCopy 3).trans hDense
  have haOrdinal : a.regs (directStageFactorOrdinal d) = ν.val := (haCopy 4).trans hPosition
  have haStatic (k : Fin (DirectStageFactorSize d))
      (hk : k.val ≤ 13 ∨ k.val = 15 ∨ k.val = 16 ∨ k.val = 20 ∨ k.val = 73) :
      a.regs k = x.regs k := by
    apply haKeep
    intro i he
    have hv := congrArg Fin.val he
    rw [direct_stage_arg_target_val] at hv
    split at hv <;> fin_cases i <;> simp at hv <;> omega
  have haGeometry : a.regs (banks.geometry 0) = geom := (haStatic _ (.inl (by change 13 ≤ 13; exact le_rfl))).trans hInputs.geometry
  have haCount : a.regs (banks.geometry 2) = truncationBlocks j jStar :=
    (haStatic _ (Or.inr (Or.inl rfl))).trans hInputs.count
  have haCut : a.regs (banks.geometry 3) = lagrangeWidth jStar := (haStatic _ (Or.inr (Or.inr (Or.inl rfl)))).trans hInputs.cutoff
  have haMask : a.regs (banks.emitter 1) = maskBase := (haStatic _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hInputs.masks
  have haStride : a.regs banks.stride = 2 ^ jStar := (haStatic _ (.inl (by change 3 ≤ 13; decide))).trans hInputs.stride
  have hPosHi : 26 ≤ pos.val := by
    change 26 ≤ (directStageFactorPositions d).val
    rw [direct_stage_positions_val]
    split <;> decide
  have hPosLo : pos.val < 58 := by
    change (directStageFactorPositions d).val < 58
    rw [direct_stage_positions_val]
    split <;> decide
  have hPosEmitter (i : Fin 7) : banks.emitter i ≠ pos := by
    intro he
    have hv := congrArg Fin.val he
    change 19 + i.val = pos.val at hv
    have hi := i.isLt
    omega
  have hStrideEmitter (i : Fin 7) : banks.emitter i ≠ banks.stride := by
    intro he
    have hv : 19 + i.val = 3 := congrArg Fin.val he
    omega
  obtain ⟨b, hb, hbPos, hbPosFit, hbPosBound, hbGeometry, hbCount, hbMask, hbStride,
      hbMasks, hbFrame, hbKeep⟩ :=
    nonroot_geometry_masks_execBounded construction hValid η ν banks.geometry pos banks.emitter
      banks.writer banks.stride hPlace.geometry hPlace.emitter hPlace.writer
      (fun i k => (hPlace.emitter_writer k i).symm)
      (fun he => by have hv : pos.val = 18 := congrArg Fin.val he; omega)
      hPosEmitter (fun he => by have hv : pos.val = 104 := congrArg Fin.val he; omega)
      hStrideEmitter (Fin.ne_of_val_ne (by change 3 ≠ 104; decide)) haGeometry haPosition haCount haCut (haMem.symm ▸ hGeometry)
      hGeomFit hGeomBound haMask haStride
      ⟨(hPlace.geometry_emitter 4 1).symm, (hPlace.geometry_emitter 5 1).symm⟩
      ⟨Fin.ne_of_val_ne (by change 3 ≠ 17; decide),
        Fin.ne_of_val_ne (by change 3 ≠ 18; decide), fun he => by have hv : 3 = pos.val := congrArg Fin.val he; omega⟩
      tower (fits_one hW.ne') hWord hMaskFit hMaskBound hSep
  have hbStatic (k : Fin (DirectStageFactorSize d))
      (hk : k.val < 13 ∨ 58 ≤ k.val) (hCount : k ≠ banks.writer 26) :
      b.regs k = a.regs k := by
    apply hbKeep k
    · intro he
      have hv : k.val = 17 := congrArg Fin.val he
      omega
    · intro he
      have hv : k.val = 18 := congrArg Fin.val he
      omega
    · intro he
      have hv := congrArg Fin.val he
      omega
    · intro i he
      have hv : 19 + i.val = k.val := congrArg Fin.val he
      have hi := i.isLt
      omega
    · exact hCount
  have hbDense : b.regs (directStageFactorDense d) = dense := by
    cases d with
    | zero => exact (hbStatic _ (by decide) (by decide)).trans haDense
    | succ d =>
      have hDenseVal : (directStageFactorDense (d + 1)).val = 34 := rfl
      refine (hbKeep _ ?_ ?_ ?_ ?_ ?_).trans haDense
      · intro he
        have hv : 34 = 17 := congrArg Fin.val he
        omega
      · intro he
        have hv : 34 = 18 := congrArg Fin.val he
        omega
      · intro he
        have hv : 34 = 31 := congrArg Fin.val he
        omega
      · intro i he
        have hv : 19 + i.val = 34 := congrArg Fin.val he
        have hi := i.isLt
        omega
      · intro he
        have hv : 34 = 104 := congrArg Fin.val he
        omega
  have hOrdHi : 58 ≤ (directStageFactorOrdinal d).val := by rw [direct_stage_ordinal_val]; decide
  have hOrdCount : directStageFactorOrdinal d ≠ banks.writer 26 := by
    intro he
    have hv := congrArg Fin.val he
    change (directStageFactorOrdinal d).val = 104 at hv
    rw [direct_stage_ordinal_val] at hv
    omega
  have hbOrdinal := (hbStatic _ (.inr hOrdHi) hOrdCount).trans haOrdinal
  have hbOut := (hbStatic (banks.writer 6) (.inr (by change 58 ≤ 84; decide))
    (Fin.ne_of_val_ne (by change 84 ≠ 104; decide))).trans haOut
  have hbLen := (hbStatic (banks.writer 2) (.inr (by change 58 ≤ 80; decide))
    (Fin.ne_of_val_ne (by change 80 ≠ 104; decide))).trans haLen
  have hbScalarBase := (hbStatic (directStageFactorScalarBase d) (.inr (by change 58 ≤ 73; decide))
    (Fin.ne_of_val_ne (by change 73 ≠ 104; decide))).trans
    ((haStatic _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).trans hInputs.scalar)
  have hbPosition := (hbStatic banks.slots.position (.inl (by change 0 < 13; decide))
    (Fin.ne_of_val_ne (by change 0 ≠ 104; decide))).trans
    ((haStatic _ (.inl (by change 0 ≤ 13; decide))).trans hPosition)
  have hbScalar : b.mem (scalarBase + ν.val) = scalar :=
    (hbFrame _ hScalarSep).trans ((congrFun haMem _).trans hScalar)
  obtain ⟨y, hy, hyScalar, hyMem, hyKeep⟩ :=
    direct_stage_scalar_execBounded hbScalarBase hbPosition hScalarFit hScalarBound hbScalar
  have hKeep (k : Fin (DirectStageFactorSize d)) (h74 : k.val ≠ 74) (h90 : k.val ≠ 90) :
      y.regs k = b.regs k :=
    hyKeep k (fun he => h74 (congrArg Fin.val he)) (fun he => h90 (congrArg Fin.val he))
  have hOrd74 : (directStageFactorOrdinal d).val ≠ 74 := by rw [direct_stage_ordinal_val]; decide
  have hOrd90 : (directStageFactorOrdinal d).val ≠ 90 := by rw [direct_stage_ordinal_val]; decide
  have hDense74 : (directStageFactorDense d).val ≠ 74 := by
    rw [direct_stage_dense_val]
    split <;> decide
  have hDense90 : (directStageFactorDense d).val ≠ 90 := by
    rw [direct_stage_dense_val]
    split <;> decide
  refine ⟨y, (ha.seq (hb.seq hy)).mono (by unfold directStageFactorSetupTime; omega), ⟨?_, hbPosFit,
    hbPosBound, ?_, (hKeep _ hDense74 hDense90).trans hbDense,
    (hKeep _ hOrd74 hOrd90).trans hbOrdinal, (hKeep _ (by change 80 ≠ 74; decide) (by change 80 ≠ 90; decide)).trans hbLen,
    (hKeep _ (by change 84 ≠ 74; decide) (by change 84 ≠ 90; decide)).trans hbOut, hyScalar, (hKeep _ (by change 104 ≠ 74; decide) (by change 104 ≠ 90; decide)).trans hbCount,
    (hKeep _ (by change 20 ≠ 74; decide) (by change 20 ≠ 90; decide)).trans hbMask, (hKeep _ (by change 3 ≠ 74; decide) (by change 3 ≠ 90; decide)).trans hbStride,
    hyMem.symm ▸ hbMasks, ?_, ?_⟩⟩
  · exact (hKeep _ (by omega) (by omega)).trans hbPos
  · exact fun i => (congrFun hyMem _).trans (hbGeometry i)
  · exact fun addr ho => (congrFun hyMem addr).trans ((hbFrame addr ho).trans (congrFun haMem addr))
  · intro k hArgs h4 h5 hp he hw ht hs
    exact (hyKeep k ht hs).trans ((hbKeep k h4 h5 hp he hw).trans (haKeep k hArgs))


/-- The root and descendant retain the same terminal geometry format. -/
theorem DirectSelectorRetainedRow.geometry
    {n J jStar j H level slot W : ℕ}
    {tower : Legacy.Statements.lem_tower} {trunc : Legacy.Statements.prop_truncation}
    {hStar : 1 ≤ jStar} {i : Fin (level + 1)}
    {v : TaskAt n J jStar i.val j} {hj : jStar < j}
    {p : TabulationPair v.Alphabet ((configuration tower trunc hStar).stage j hj).labels}
    {memory : ℕ → ℕ}
    (h : DirectSelectorRetainedRow (H := H) (slot := slot) W tower trunc hStar i v hj p memory) :
    Block.HoldsList (prepComponentGeometryBase H J jStar (level + 1) i.val)
      ((decodedPathOfTrace (j - jStar) ((certifiedStage trunc hStar hj).trace.label p.1).val).geometryWords jStar)
      memory := by
  by_cases hz : i.val = 0
  · simp only [DirectSelectorRetainedRow, hz, ite_true] at h
    let path := decodedPathOfTrace (j - jStar) ((certifiedStage trunc hStar hj).trace.label p.1).val
    exact (congrArg (fun k => Block.HoldsList (prepComponentGeometryBase H J jStar (level + 1) k)
      (path.geometryWords jStar) memory) hz).mpr h.geometry
  · simp only [DirectSelectorRetainedRow, hz, ite_false] at h
    exact h.2.1

private theorem direct_stage_lift_flag_disjoint (d : ℕ) :
    (recursiveSelectorLevelBanks 7 d).factor.writer 27 ≠ directStageFactorFlag d := by
  apply Fin.ne_of_val_ne
  change 105 ≠ (directStageFactorFlag d).val
  rw [direct_stage_flag_val]
  split <;> decide

private theorem direct_stage_lift_record_disjoint (d base : ℕ) :
    ¬ (directStageFactorRecord d base).UsesRegister
      ((recursiveSelectorLevelBanks 7 d).factor.writer 27) := by
  cases d with
  | zero =>
    change ¬ ( _ = directStageFactorOracleBank 0 6 ∨ _ = directStageFactorOracleBank 0 7)
    decide
  | succ d =>
    intro h
    change (recursiveSelectorLevelBanks 7 (d + 1)).factor.writer 27 =
      directStageFactorOracleBank (d + 1) 6 at h
    have hv := congrArg Fin.val h
    rw [direct_stage_factor_oracle_bank_val] at hv
    change 105 = 246 + 6 at hv
    omega

/-- The split root and the descendant array have different retained input registers. -/
inductive DirectStageFactorLiftInput {W L j jStar base geom : ℕ}
    (φ : Fin (lagrangeWidth jStar) ↪ Fin (lagrangeWidth j))
    (shared : Finset (Fin (lagrangeWidth j))) :
    {Alphabet : Type} → {m : ℕ} → (d : ℕ) →
    (Alphabet ≃ Fin (2 ^ m)) → (shared → Alphabet) →
    (Fin (lagrangeWidth jStar) → Alphabet) → Data (DirectStageFactorSize d) → Prop where
  | root (γ : shared → F2) (σ : Bits (lagrangeWidth jStar)) (x : Data (DirectStageFactorSize 0))
      (width : lagrangeWidth j ≤ 2 * W)
      (cutoff : x.regs (directStageRootLiftBank 31) = lagrangeWidth jStar)
      (physical : x.regs (directStageRootLiftBank 32) = W)
      (words : ∀ i : Fin 4, Fits W (x.regs (directStageRootLiftBank (![35, 36, 37, 38] i))))
      (assignment : DirectRootSparseAssignment (Function.Embedding.subtype fun i => i ∈ shared) γ
        (twoWordValue W (x.regs (directStageRootLiftBank 35)) (x.regs (directStageRootLiftBank 36)))
        (twoWordValue W (x.regs (directStageRootLiftBank 37)) (x.regs (directStageRootLiftBank 38)))) :
      DirectStageFactorLiftInput φ shared (m := 1) 0 TwoBuild.binaryLetter γ σ x
  | descendant {Alphabet : Type} {m : ℕ} (d : ℕ) (letter : Alphabet ≃ Fin (2 ^ m))
      (γ : shared → Alphabet) (σ : Fin (lagrangeWidth jStar) → Alphabet)
      (x : Data (DirectStageFactorSize (d + 1)))
      (destination : x.regs (directStageNonrootLiftBank d 0) = base)
      (width : x.regs (directStageNonrootLiftBank d 1) = lagrangeWidth j)
      (bits : x.regs (directStageNonrootLiftBank d 2) = m)
      (mask : x.regs (directStageNonrootLiftBank d 3) = recordPositionMask shared)
      (assignment : x.regs (directStageNonrootLiftBank d 4) = (packedSharedCode letter shared γ).val)
      (cutoff : x.regs (directStageNonrootLiftBank d 6) = lagrangeWidth jStar)
      (mask_fit : Fits W (recordPositionMask shared))
      (assignment_fit : Fits W (packedSharedCode letter shared γ).val)
      (dense_fit : Fits W (recordCode letter σ).val)
      (power_fit : Fits W (2 ^ m))
      (record_fit : Fits W (base + lagrangeWidth j))
      (record_bound : base + lagrangeWidth j ≤ L)
      (disjoint : DisjointWords base (lagrangeWidth j) geom (lagrangeWidth jStar)) :
      DirectStageFactorLiftInput φ shared (m := m) (d + 1) letter γ σ x

/-- Registers outside the lift are unchanged at either depth. -/
def DirectStageFactorLiftOutside (d : ℕ) : Fin (DirectStageFactorSize d) → Prop :=
  match d with
  | 0 => fun k => ∀ i, directStageRootLiftBank i ≠ k
  | d + 1 => fun k => ∀ i, directStageNonrootLiftBank d i ≠ k

/-- Completion preserves its static inputs as well as every register outside the lift. -/
def DirectStageFactorLiftRetains (d : ℕ) (k : Fin (DirectStageFactorSize d)) : Prop :=
  DirectStageFactorLiftOutside d k ∨
    match d with
    | 0 => ∃ i, 25 ≤ i.val ∧ i.val < 39 ∧ i ≠ 33 ∧ directStageRootLiftBank i = k
    | d + 1 => ∃ i, i.val < 9 ∧ i ≠ 7 ∧ directStageNonrootLiftBank d i = k

theorem DirectStageFactorLiftRetains.root (i : Fin 40) (hFirst : 25 ≤ i.val)
    (hLast : i.val < 39) (hMask : i ≠ 33) :
    DirectStageFactorLiftRetains 0 (directStageRootLiftBank i) :=
  Or.inr ⟨i, hFirst, hLast, hMask, rfl⟩

theorem DirectStageFactorLiftRetains.descendant (d : ℕ) (i : Fin 20)
    (hLast : i.val < 9) (hMask : i ≠ 7) :
    DirectStageFactorLiftRetains (d + 1) (directStageNonrootLiftBank d i) :=
  Or.inr ⟨i, hLast, hMask, rfl⟩

private theorem direct_stage_full_mask_fits {W jStar : ℕ} (h : lagrangeWidth jStar ≤ W) :
    Fits W (2 ^ lagrangeWidth jStar - 1) :=
  (Nat.sub_lt (Nat.two_pow_pos _) (by decide : 0 < 1)).trans_le
    (Nat.pow_le_pow_right two_pos h)

set_option maxHeartbeats 800000 in
/-- Use the selected position row and packed terminal word to complete the native parent record. -/
theorem direct_stage_factor_lift_execBounded {Alphabet : Type}
    {d m W L j jStar base geom : ℕ} (letter : Alphabet ≃ Fin (2 ^ m))
    (φ : Fin (lagrangeWidth jStar) ↪ Fin (lagrangeWidth j))
    (shared : Finset (Fin (lagrangeWidth j))) (γ : shared → Alphabet)
    (σ : Fin (lagrangeWidth jStar) → Alphabet) {x : Data (DirectStageFactorSize d)}
    (hW : 0 < W) (hCount : lagrangeWidth jStar ≤ W)
    (hPositions : x.regs (directStageFactorPositions d) = geom)
    (hDense : x.regs (directStageFactorDense d) = (recordCode letter σ).val)
    (hFit : Fits W (geom + lagrangeWidth jStar)) (hBound : geom + lagrangeWidth jStar ≤ L)
    (hGeometry : ∀ i : Fin (lagrangeWidth jStar), x.mem (geom + i.val) = (φ i).val)
    (h : DirectStageFactorLiftInput (W := W) (L := L) (base := base) (geom := geom) φ shared (m := m) d letter γ σ x) :
    ∃ y, ExecBounded W L (directStageFactorLiftCode jStar d) x y (directStageFactorLiftTime j jStar d) ∧
      DirectParentRecordLiftResult W L letter φ γ σ (directStageFactorRecord d base) (directStageFactorFlag d) y ∧
      FrameWords x y base (lagrangeWidth j) ∧
      (∀ k, DirectStageFactorLiftRetains d k → y.regs k = x.regs k) := by
  cases h with
  | root γ σ x hWidth hCutoff hPhysical hWords hAssignment =>
    obtain ⟨y, hy, hyRec, hyMem, hyInput, hyKeep⟩ :=
      direct_root_parent_record_lift_execBounded directStageRootLiftBank directStageRootLiftBank_injective
        φ shared γ σ hW hWidth hCount hPositions hCutoff hPhysical hDense hWords hFit hBound
        hGeometry hAssignment
    refine ⟨y, hy, hyRec, fun addr _ => congrFun hyMem addr, fun k hk => ?_⟩
    rcases hk with hOutside | ⟨i, hFirst, hLast, hMask, rfl⟩
    · exact hyKeep k hOutside
    · exact hyInput i hFirst hLast hMask
  | descendant d letter γ σ x hBase hWidth hBits hMask hAssignment hCutoff hMaskFit hAssignmentFit
      hDenseFit hPowerFit hRecordFit hRecordBound hSep =>
    let bank := directStageNonrootLiftBank d
    let full := 2 ^ lagrangeWidth jStar - 1
    let a := (x.comap bank).set 7 full
    have hReg (i : Fin 20) (hi : i ≠ 7) : a.regs i = x.regs (bank i) :=
      Data.set_regs_of_ne hi _
    have hInput : DirectNonrootCompletionAt W L base (lagrangeWidth j) _ (recordPositionMask shared)
        (packedSharedCode letter shared γ).val geom (lagrangeWidth jStar) full
        (recordCode letter σ).val φ a :=
      ⟨(hReg 0 (by decide)).trans hBase, (hReg 1 (by decide)).trans hWidth,
        (hReg 2 (by decide)).trans hBits, (hReg 3 (by decide)).trans hMask,
        (hReg 4 (by decide)).trans hAssignment, (hReg 5 (by decide)).trans hPositions,
        (hReg 6 (by decide)).trans hCutoff, Data.set_regs_self ..,
        (hReg 8 (by decide)).trans hDense, hMaskFit, hAssignmentFit,
        direct_stage_full_mask_fits hCount, hDenseFit, hPowerFit, hRecordFit, hFit,
        hRecordBound, hBound, hSep, hGeometry⟩
    obtain ⟨y, hy, hyRec, hyFrame, hyInput, hyKeep⟩ :=
      direct_nonroot_parent_record_lift_execBounded bank (directStageNonrootLiftBank_injective d)
        letter φ shared γ σ hInput
    refine ⟨y, hy, hyRec, hyFrame, fun k hk => ?_⟩
    rcases hk with hOutside | ⟨i, hLast, hMask, rfl⟩
    · exact hyKeep k hOutside
    · exact hyInput i hLast hMask

/-- A set of physical arguments reached by parsing the terminal and lifting the parent. -/
def DirectStageFactorCompletedAt {j jStar d : ℕ}
    {labels : TruncationLabels j jStar} (η : Fin labels.count) (ν : Fin (truncationBlocks j jStar))
    (W L geom maskBase recordBase dense out len scalar : ℕ) (x a : Data (DirectStageFactorSize d)) : Prop :=
  ∃ b, DirectStageFactorSetupAt η ν W L geom maskBase dense out len scalar x b ∧
    FrameWords b a recordBase (lagrangeWidth j) ∧
    (∀ k, DirectStageFactorLiftRetains d k → a.regs k = b.regs k)

/-- The argument parser and the physical lift stay inside the native stage's scratch region. -/
theorem direct_stage_factor_complete_execBounded {Alphabet : Type}
    {d m W L j jStar geom maskBase recordBase out len scalar scratch words : ℕ}
    {labels : TruncationLabels j jStar}
    (η : Fin labels.count) (ν : Fin (truncationBlocks j jStar))
    (letter : Alphabet ≃ Fin (2 ^ m)) (γ : (labels.path η).sharedPositions → Alphabet)
    (σ : Fin (lagrangeWidth jStar) → Alphabet) {x : Data (DirectStageFactorSize d)}
    (hW : 0 < W) (hCount : lagrangeWidth jStar ≤ W)
    (hMaskWork : scratch ≤ maskBase ∧ scratch + words ≥
      maskBase + terminalMatchingTermCount jStar ((labels.path η).terminalAnswerSet ν) * 2 ^ jStar)
    (hRecordWork : scratch ≤ recordBase ∧ scratch + words ≥ recordBase + lagrangeWidth j)
    (hSetup : ∃ b, ExecBounded W L (directStageFactorSetupCode jStar d) x b (directStageFactorSetupTime jStar) ∧
      DirectStageFactorSetupAt η ν W L geom maskBase (recordCode letter σ).val out len scalar x b)
    (hInputs : ∀ b, DirectStageFactorSetupAt η ν W L geom maskBase (recordCode letter σ).val out len scalar x b →
      DirectStageFactorLiftInput (W := W) (L := L) (base := recordBase)
        (geom := terminalSelectorPositionBase geom j jStar ν.val)
        ((labels.path η).terminalEmbedding ν) (labels.path η).sharedPositions (m := m) d letter γ σ b) :
    ∃ a, ExecBounded W L (directStageFactorCompleteCode jStar d) x a (directStageFactorCompleteTime j jStar d) ∧
      (DirectParentRecordLiftResult W L letter ((labels.path η).terminalEmbedding ν) γ σ
        (directStageFactorRecord d recordBase) (directStageFactorFlag d) a ∧
        DirectStageFactorCompletedAt η ν W L geom maskBase recordBase (recordCode letter σ).val
          out len scalar x a) ∧ FrameWords x a scratch words := by
  obtain ⟨b, hb, hSetup⟩ := hSetup
  obtain ⟨a, ha, hRecord, haMem, haRegs⟩ :=
    direct_stage_factor_lift_execBounded (m := m) letter _ _ γ σ hW hCount
      hSetup.positions hSetup.dense_reg hSetup.positions_fit hSetup.positions_bound hSetup.geometry
      (hInputs b hSetup)
  refine ⟨a, hb.seq ha, ⟨hRecord, b, hSetup, haMem, haRegs⟩, fun addr hOutside => ?_⟩
  exact (haMem addr (hOutside.imp (fun h => h.trans_le hRecordWork.1) (fun h => hRecordWork.2.trans h))).trans
    (hSetup.frame addr (hOutside.imp (fun h => h.trans_le hMaskWork.1) (fun h => hMaskWork.2.trans h)))

set_option maxHeartbeats 800000 in
open Classical in
/-- Instantiate the term callback in the native factor bank from the exact two-word
unit calls. The unit's retained-state transport and the factor's persistent state
are explicit parameters. -/
theorem direct_stage_factor_matching_terms {Y Alphabet : Type} [Fintype Y] [DecidableEq Y]
    {d W L N jStar cost H stride out : ℕ}
    (unit : Code Basis.standard (directStageFactorUnitRegs d))
    (tower : Legacy.Statements.lem_tower) (answer : Finset (Fin (lagrangeWidth jStar)))
    (coord : Y ≃ Fin N)
    (entry : Finset (Fin (lagrangeWidth jStar)) → (Y → F2) →ₗ[F2] StageField jStar)
    (admissible : Alphabet → Prop) (unitReady : Alphabet → Data (directStageFactorUnitRegs d) → Prop)
    (keep : Data (DirectStageFactorSize d) → Prop)
    (hRoom : CanonicalSelectorTermRoom N jStar stride)
    (hMaskRoom : terminalMatchingTermCount jStar answer * 2 ^ jStar ≤ stride)
    (hFit : Fits W (canonicalSelectorSlice H stride (d + 1) 12))
    (hBound : canonicalSelectorSlice H stride (d + 1) 12 ≤ L)
    (hW : stageFieldDegree jStar < W)
    (hOut : canonicalSelectorSlice H stride (d + 1) 13 ≤ out) :
    let banks := directStageFactorMatchingBanks d
    let level := d + 1
    let outer := canonicalSelectorProviderBase H stride
    let span := canonicalSelectorTermSpan stride level
    let maskBase := canonicalSelectorSlice H stride level 11
    let R := canonicalSelectorFactorRegions H stride level
    let ws := canonicalSelectorTermWorkspace H stride level
    let C := maskLength N (2 ^ jStar)
    let src := selectorLinearTermCallBase jStar R.rows ws coord
    let prepared := fun x => ∃ z, admissible z ∧ DirectMatchingTermReady banks H stride level jStar N
      maskBase answer (unitReady z) x ∧ keep x
    (∀ z, admissible z → ∀ i : Fin (terminalMatchingTermCount jStar answer),
      let term := terminalMatchingTermEquiv jStar answer i
      let terms := terminalTermFactorEquiv tower term
      SelectorLinearFactorUnits W L cost (canonicalSelectorTermRegions H stride level jStar i.val)
        unit (directSelectorUnitSlots 3) (directSelectorUnitMask (directStageFactorOracleRegs d))
        (fun t => finsetPositionMask (terms t).val)
        (fun t q => entry (terms t).val (Pi.single (coord.symm q) 1)) (unitReady z)) →
    (∀ z a b, unitReady z a → a.regs = b.regs →
      SelectorLinearTermCallProductFrame ws N (2 ^ jStar) a b → unitReady z b) →
    (∀ z a b, unitReady z a → b.regs = a.regs → FrameWords a b out C → unitReady z b) →
    (∀ a b, keep a → FrameWords a b outer span →
      (∀ k, (∀ l, banks.term l ≠ k) → b.regs k = a.regs k) → keep b) →
    WideSelectorPreparedStable banks.writer out C keep →
    WideSelectorPreparedStable banks.writer out C prepared ∧
      ∀ origin, WideSelectorTermCallback banks.writer W L src outer span
        (selectorLinearTermCallTime jStar N cost + 2)
        (fun i => selectorTermRow coord (fun t v => entry t v) (terminalMatchingTermEquiv jStar answer i))
        prepared origin (directMatchingTermCode banks unit (directSelectorUnitSlots 3)
          (directSelectorUnitMask (directStageFactorOracleRegs d))) := by
  intro banks level outer span maskBase R ws C src prepared hUnits hProduct hUnitOut hKeep hStable
  have hMaskEnd : maskBase + terminalMatchingTermCount jStar answer * 2 ^ jStar ≤
      canonicalSelectorSlice H stride level 12 :=
    canonical_selector_slice_end_le (i := 11) (k := 12) (by decide) hMaskRoom
  have h12to13 : canonicalSelectorSlice H stride level 12 ≤ canonicalSelectorSlice H stride level 13 :=
    canonical_selector_slice_mono _ _ _ (by decide)
  have hMaskOut : DisjointWords out C maskBase (terminalMatchingTermCount jStar answer * 2 ^ jStar) :=
    .inr (hMaskEnd.trans (h12to13.trans hOut))
  have hOneOut : OutsideWords out C ws.one := by
    apply Or.inl
    exact lt_of_lt_of_le (lt_of_lt_of_le
      (Nat.lt_of_succ_le (canonical_selector_slice_end_le (i := 6) (k := 13) (by decide) hRoom.identity)) hOut)
      (Nat.le_refl _)
  have hTermEnd : outer + span ≤ maskBase := by
    change H + 16 * stride + canonicalSelectorTermSpan stride level ≤ canonicalSelectorSlice H stride level 11
    rw [canonical_selector_term_end]
    exact canonical_selector_slice_mono _ _ _ (by decide)
  have hTermBound (i : Fin (terminalMatchingTermCount jStar answer)) :=
    canonical_selector_linear_term_bounds (index := i.val) hRoom
      ((Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)).trans hMaskRoom) hFit hBound
  refine ⟨?_, ?_⟩
  · intro a b hm hr hab
    obtain ⟨z, hz, ha, hk⟩ := hab
    have h := direct_matching_term_stable (direct_stage_factor_matching_placement d) tower
      hMaskOut hOneOut (hUnitOut z) hStable a b hm hr ⟨ha, hk⟩
    exact ⟨z, hz, h.1, h.2⟩
  · intro origin a i hi ha hr
    obtain ⟨z, hz, ha, hk⟩ := ha
    obtain ⟨b, hb, hVal, hMem, hReady, hRegs, hIndex⟩ :=
      direct_matching_term_callback (direct_stage_factor_matching_placement d)
        unit (directSelectorUnitSlots 3) (directSelectorUnitMask (directStageFactorOracleRegs d))
        tower answer coord entry origin (unitReady z) keep hTermEnd (hFit.of_le hMaskEnd) hW
        (hUnits z hz) (fun k => (hTermBound k).1) (fun k => (hTermBound k).2)
        (hProduct z) hKeep a i hi ⟨ha, hk⟩ hr
    exact ⟨b, hb, hVal, hMem, ⟨z, hz, hReady.1, hReady.2⟩, hRegs, hIndex⟩

set_option maxHeartbeats 1000000 in
open Classical in
/-- The fixed dispatch and writer produce the canonical child coefficients from the
genuine terminal evaluation and the retained-state frames. -/
theorem direct_native_stage_factor_row_call
    {n J jStar d j W L H stride active cost : ℕ}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (v : TaskAt n J jStar d j) (hj : jStar < j)
    (κ : v.I) (p : TabulationPair v.Alphabet ((configuration tower trunc hStar).stage j hj).labels)
    (gen : Code Basis.standard 64) (oracle : Code Basis.standard (directStageFactorOracleRegs d))
    (oracleSlots : DirectEntryOracleRegs (directStageFactorOracleRegs d))
    (ready : Data (DirectStageFactorSize d) → Prop) (hW : 0 < W) :
    let cfg := configuration tower trunc hStar
    let child := v.child cfg hj
    let banks := (recursiveSelectorLevelBanks 7 d).factor
    let regions := (canonicalNonrootRegions H stride (d + 1)).factors
    let C := maskLength (targetLength J jStar (d + 1)) (2 ^ jStar)
    let lex := fun σ : child.Alphabet => (child.letterCoord σ).val
    let term := directMatchingTermCode (directStageFactorMatchingBanks d)
      (directSelectorUnitCode gen oracle oracleSlots) (directSelectorUnitSlots 3) (directSelectorUnitMask _)
    (∀ (x : Data banks.size) (q : Fin (lagrangeWidth (j - jStar))) (σ : child.Alphabet) row, ready x →
      let a := banks.slots.setInputs x q.val (lex σ) row
      a.regs banks.slots.position = q.val ∧ a.regs banks.slots.letter = lex σ ∧
        a.regs banks.slots.row = row ∧ a.regs banks.arity = truncationBlocks j jStar ∧
        a.regs banks.len = C ∧ a.regs banks.diamond = lex child.diamond) →
    (∀ (x : Data banks.size) (ν : Fin (truncationBlocks j jStar)) (σ : child.Alphabet) (row : ℕ), ready x →
      regions.rows ≤ row → row + C ≤ regions.rows + active * C →
      Fits W (row + C) → row + C ≤ L →
      ∃ y, ExecBounded W L (directGenuineSelectorFactorCode (directStageFactorCompleteCode jStar d)
        term banks.writer (directStageFactorFlag d)) (banks.slots.setInputs x ν.val (lex σ) row) y cost ∧ ready y ∧
        BitsAt row y.mem (fun t => cubeCoeff
          (fun q => (TreeTasks.maskedChild v.task v.arity_le v.diamond
            (cfg.stage j hj).valid.labels_valid (v.summaries cfg hj)).selectors q (κ, p) ν σ)
            (((selectorOrdinal v.queryCoord (2 ^ jStar)).symm t).val)) ∧
        (∀ addr, OutsideWords row C addr → OutsideWords regions.scratch regions.scratchWords addr →
          y.mem addr = x.mem addr)) →
    (∀ x y (q : Fin (lagrangeWidth (j - jStar))) (σ : child.Alphabet) row,
      ready x → regions.rows ≤ row → FrameWords x y row C →
      (∀ k, (∀ i, banks.padding i ≠ k) → y.regs k = (banks.slots.setInputs x q.val (lex σ) row).regs k) →
      ready y) →
    (∀ x y, ready x → y.regs = x.regs →
      FrameWords x y regions.descriptors (2 * active) → ready y) →
    SelectedFactorRowCall W L (max cost (4 * C + 8) + 2) active regions
      (directStageFactorCode jStar d gen oracle oracleSlots) banks.slots lex
      (fun i a => (uniformPaddedSelectorFactor child.task child.arity_le child.diamond (κ, p)
        child.targetCoord 0 (selectorDegree jStar (d + 1)) jStar i a).coefficients) ready := by
  intro cfg child banks regions C lex term hInput hGenuine hPad hDesc
  have hPlace : RecursiveSelectorFactorPlacement banks :=
    recursive_selector_factor_placement (recursiveSelectorProviderSlots 7 d)
  have hLex : Function.Injective lex := fun a b h => child.letterCoord.injective (Fin.ext h)
  have hCall := direct_selected_factor_row_call (count := active) (cost := cost) (field := jStar)
    v.task v.arity_le v.diamond (cfg.stage j hj).valid.labels_valid (v.summaries cfg hj) κ p
    child.arity_le child.diamond v.queryCoord lex hLex regions banks.slots banks.arity banks.len banks.diamond
    banks.padding hPlace.padding hPlace.pad_row hPlace.pad_letter hPlace.pad_diamond
    (directStageFactorCompleteCode jStar d) term banks.writer (directStageFactorFlag d) ready hW
    hInput hGenuine hPad hDesc
  have hCoeff : (fun i a => (uniformPaddedSelectorFactor child.task child.arity_le child.diamond (κ, p)
      child.targetCoord 0 (selectorDegree jStar (d + 1)) jStar i a).coefficients) =
      nonrootTableCoefficients v.task v.arity_le v.diamond (cfg.stage j hj).valid.labels_valid
        (v.summaries cfg hj) κ p child.arity_le child.diamond v.queryCoord jStar := by
    funext i a k
    simp only [uniformPaddedSelectorFactor, nonrootTableCoefficients, nonrootTableFactorBits,
      selectorDictionary, child, TaskAt.child, TaskAt.childTask, selectorDegree]
    have hDec : (fun a b : Fin (lagrangeWidth jStar) → v.Alphabet => Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (Fin (lagrangeWidth jStar) → v.Alphabet)) := Subsingleton.elim _ _
    erw [hDec]
    rfl
  rw [hCoeff]
  exact hCall

open Classical in
/-- Exact writer operands and the frame rules for the matching-term unit and selected factor. -/
noncomputable def DirectNativeGenuineStageFactorInputs
    {DB Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
    {D e j jStar m d W L H stride N geom recordBase out unitTime : ℕ}
    {labels : TruncationLabels j jStar}
    (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet)
    (S : BlockSummaryFamily Alphabet labels) (layout : BlockSummaryLayout Alphabet jStar)
    (κ : I) (p : TabulationPair Alphabet labels)
    (ν : Fin (truncationBlocks j jStar)) (σ : Fin (lagrangeWidth jStar) → Alphabet)
    (position : SelectorTarget X e j ≃ Fin N) (letter : Alphabet ≃ Fin (2 ^ m))
    (gen : Code Basis.standard 64) (oracle : Code Basis.standard (directStageFactorOracleRegs d))
    (oracleSlots : DirectEntryOracleRegs (directStageFactorOracleRegs d))
    (tower : Legacy.Statements.lem_tower)
    (ζ : StageField jStar)
    (ready keep : Data (DirectStageFactorSize d) → Prop)
    (unitReady : (Fin (lagrangeWidth j) → Alphabet) → Data (directStageFactorUnitRegs d) → Prop)
    {x : Data (DirectStageFactorSize d)}
    : Prop :=
    let level := d + 1
    let banks := (recursiveSelectorLevelBanks 7 d).factor
    let mounted := directStageFactorMatchingBanks d
    let maskBase := canonicalSelectorSlice H stride level 11
    let answer := (labels.path p.1).terminalAnswerSet ν
    let φ := (labels.path p.1).terminalEmbedding ν
    let record := directStageFactorRecord d recordBase
    let outer := canonicalSelectorProviderBase H stride
    let span := canonicalSelectorTermSpan stride level
    let unit := directSelectorUnitCode gen oracle oracleSlots
    let ws := canonicalSelectorTermWorkspace H stride level
    let src := selectorLinearTermCallBase jStar (canonicalSelectorFactorRegions H stride level).rows ws position
    let C := maskLength N (2 ^ jStar)
    let T := terminalMatchingTermCount jStar answer
    let entry := maskedSelectorEntryLinear (e := e) task hD diamond S layout κ p ν σ
    let reached := DirectStageFactorCompletedAt p.1 ν W L geom maskBase recordBase
      (recordCode letter σ).val out C (stageWord jStar ζ) x
    let admissible (z : Fin (lagrangeWidth j) → Alphabet) :=
      (fun i : (labels.path p.1).sharedPositions => z i) = p.2 ∧ z ∘ φ = σ
    let normalized (a : Data (DirectStageFactorSize d)) :=
      decide (a.regs (directStageFactorFlag d) ≠ 0)
    let install (a : Data (DirectStageFactorSize d)) := a.set (banks.writer 27) (normalized a).toNat
    let prepared (a : Data (DirectStageFactorSize d)) := ∃ z, admissible z ∧
      DirectMatchingTermReady mounted H stride level jStar N maskBase answer (unitReady z) a ∧ keep a
    (∀ a, reached a → SelectorWriterInput W L jStar C T out src outer span
      (normalized a) ζ ((install a).comap banks.writer)) ∧
    (∀ a z, reached a → DirectParentRecordAt W L letter z record (install a) → admissible z →
      DirectMatchingTermReady mounted H stride level jStar N maskBase answer (unitReady z) (install a) ∧
        keep (install a)) ∧
    (∀ z, admissible z → ∀ i : Fin T,
      let terms := terminalTermFactorEquiv tower (terminalMatchingTermEquiv jStar answer i)
      SelectorLinearFactorUnits W L unitTime (canonicalSelectorTermRegions H stride level jStar i.val)
        unit (directSelectorUnitSlots 3) (directSelectorUnitMask _)
        (fun t => finsetPositionMask (terms t).val)
        (fun t q => entry (terms t).val (Pi.single (position.symm q) 1)) (unitReady z)) ∧
    (∀ z a b, unitReady z a → a.regs = b.regs →
      SelectorLinearTermCallProductFrame ws N (2 ^ jStar) a b → unitReady z b) ∧
    (∀ z a b, unitReady z a → b.regs = a.regs → FrameWords a b out C → unitReady z b) ∧
    (∀ a b, keep a → FrameWords a b outer span →
      (∀ k, (∀ l, mounted.term l ≠ k) → b.regs k = a.regs k) → keep b) ∧
    WideSelectorPreparedStable banks.writer out C keep ∧
    (∀ a y, reached a → prepared y →
      (∀ k, SelectorWriterRegister k → y.regs (banks.writer k) = (install a).regs (banks.writer k)) →
      ready y) ∧
    (∀ a y, reached a → a.regs (directStageFactorFlag d) = 0 → FrameWords (install a) y out C →
      (∀ k, (∀ i, banks.writer i ≠ k) → y.regs k = (install a).regs k) →
      (∀ k, SelectorWriterRegister k → y.regs (banks.writer k) = (install a).regs (banks.writer k)) →
      ready y)

set_option maxHeartbeats 1200000 in
open Classical in
/-- Execute the native genuine factor given the exact matching-term readiness
and transport for the completed record. The returned time is uniform in the
selected terminal's number of matching terms. -/
theorem direct_native_genuine_stage_factor_execBounded
    {DB Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
    {D e j jStar m d W L H stride N geom recordBase out unitTime : ℕ}
    {labels : TruncationLabels j jStar}
    (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (hLabels : labels.Valid)
    (S : BlockSummaryFamily Alphabet labels) (layout : BlockSummaryLayout Alphabet jStar)
    (data : TruncationData labels) (κ : I) (p : TabulationPair Alphabet labels)
    (ν : Fin (truncationBlocks j jStar)) (σ : Fin (lagrangeWidth jStar) → Alphabet)
    (position : SelectorTarget X e j ≃ Fin N) (letter : Alphabet ≃ Fin (2 ^ m))
    (gen : Code Basis.standard 64) (oracle : Code Basis.standard (directStageFactorOracleRegs d))
    (oracleSlots : DirectEntryOracleRegs (directStageFactorOracleRegs d))
    (tower : Legacy.Statements.lem_tower)
    (ζ : StageField jStar) (hζ : data.functional p.1 ν = (stageProjection jStar).comp (LinearMap.mulLeft F2 ζ))
    (hEval : ∀ h, (S p ν).evaluate h σ =
      if wordConsistent ((labels.path p.1).terminalEmbedding ν) p.2 σ then
        data.functional p.1 ν ((lagrangeTower jStar).evalAnswerCoefficient
          ((labels.path p.1).terminalAnswerSet ν) (layout.entries h σ))
      else 0)
    (ready keep : Data (DirectStageFactorSize d) → Prop)
    (unitReady : (Fin (lagrangeWidth j) → Alphabet) → Data (directStageFactorUnitRegs d) → Prop)
    {x : Data (DirectStageFactorSize d)}
    (hW : 0 < W) (hField : stageFieldDegree jStar < W)
    (hRoom : CanonicalSelectorTermRoom N jStar stride)
    (hMaskRoom : (lagrangeTower jStar).terms.card * 2 ^ jStar ≤ stride)
    (hFit : Fits W (canonicalSelectorSlice H stride (d + 1) 12))
    (hBound : canonicalSelectorSlice H stride (d + 1) 12 ≤ L)
    (hOut : canonicalSelectorSlice H stride (d + 1) 13 ≤ out) :
    let level := d + 1
    let banks := (recursiveSelectorLevelBanks 7 d).factor
    let mounted := directStageFactorMatchingBanks d
    let regions := (canonicalNonrootRegions H stride level).factors
    let maskBase := canonicalSelectorSlice H stride level 11
    let φ := (labels.path p.1).terminalEmbedding ν
    let record := directStageFactorRecord d recordBase
    let unit := directSelectorUnitCode gen oracle oracleSlots
    let term := directMatchingTermCode mounted unit (directSelectorUnitSlots 3) (directSelectorUnitMask _)
    let C := maskLength N (2 ^ jStar)
    let count := (lagrangeTower jStar).terms.card
    let termTime := selectorLinearTermCallTime jStar N unitTime + 2
    let reached := DirectStageFactorCompletedAt p.1 ν W L geom maskBase recordBase
      (recordCode letter σ).val out C (stageWord jStar ζ) x
    let completed (a : Data (DirectStageFactorSize d)) :=
      DirectParentRecordLiftResult W L letter φ p.2 σ record (directStageFactorFlag d) a ∧ reached a
    (∃ a, ExecBounded W L (directStageFactorCompleteCode jStar d) x a (directStageFactorCompleteTime j jStar d) ∧
      completed a ∧ FrameWords x a regions.scratch regions.scratchWords) →
    DirectNativeGenuineStageFactorInputs (W := W) (L := L) (H := H) (stride := stride)
      (geom := geom) (recordBase := recordBase) (out := out) (unitTime := unitTime)
      task hD diamond S layout κ p ν σ position letter gen oracle oracleSlots tower ζ ready keep unitReady (x := x) →
    ∃ y, ExecBounded W L (directGenuineSelectorFactorCode (directStageFactorCompleteCode jStar d)
      term banks.writer (directStageFactorFlag d)) x y
      (directStageFactorCompleteTime j jStar d + 4 + selectorRowWriterTime jStar C count termTime) ∧
      ready y ∧ BitsAt out y.mem (fun t => cubeCoeff
        (fun q => (TreeTasks.maskedChild task hD diamond hLabels S).selectors q (κ, p) ν σ)
          (((selectorOrdinal position (2 ^ jStar)).symm t).val)) ∧
      ∀ addr, OutsideWords out C addr → OutsideWords regions.scratch regions.scratchWords addr →
        y.mem addr = x.mem addr := by
  intro level banks mounted regions maskBase φ record unit term C count termTime reached completed hLift hInputs
  let outer := canonicalSelectorProviderBase H stride
  let span := canonicalSelectorTermSpan stride level
  let answer := (labels.path p.1).terminalAnswerSet ν
  let T := terminalMatchingTermCount jStar answer
  let entry := maskedSelectorEntryLinear (e := e) task hD diamond S layout κ p ν σ
  let admissible (z : Fin (lagrangeWidth j) → Alphabet) :=
    (fun i : (labels.path p.1).sharedPositions => z i) = p.2 ∧ z ∘ φ = σ
  let normalized (a : Data (DirectStageFactorSize d)) :=
    decide (a.regs (directStageFactorFlag d) ≠ 0)
  let install (a : Data (DirectStageFactorSize d)) := a.set (banks.writer 27) (normalized a).toNat
  let prepared (a : Data (DirectStageFactorSize d)) := ∃ z, admissible z ∧
    DirectMatchingTermReady mounted H stride level jStar N maskBase answer (unitReady z) a ∧ keep a
  obtain ⟨hInput, hReady, hUnits, hProduct, hUnitOut, hKeep, hStable, hFinish, hSkip⟩ := hInputs
  have hTermsLe : T ≤ count := terminal_matching_term_count_le jStar answer
  obtain ⟨hPrepared, hCallback⟩ :=
    direct_stage_factor_matching_terms unit tower answer position entry admissible unitReady keep hRoom
      ((Nat.mul_le_mul_right _ hTermsLe).trans hMaskRoom) hFit hBound hField hOut
      hUnits hProduct hUnitOut hKeep hStable
  have hPlace : RecursiveSelectorFactorPlacement banks :=
    recursive_selector_factor_placement (recursiveSelectorProviderSlots 7 d)
  have hWorkspace : regions.scratch ≤ outer ∧ outer + span ≤ regions.scratch + regions.scratchWords := by
    change H + 16 * stride ≤ H + 16 * stride ∧
      H + 16 * stride + (20 * level + 10) * stride ≤ H + 16 * stride + (20 * level + 12) * stride
    exact ⟨le_rfl, Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _⟩
  obtain ⟨y, hy, hyReady, hyBits, hyFrame⟩ :=
    direct_genuine_selector_factor_execBounded task hD diamond hLabels S layout data κ p ν σ position
      (terminalMatchingTermEquiv jStar answer) letter record banks.writer (directStageFactorFlag d)
      (directStageFactorCompleteCode jStar d) term reached ready prepared hPlace.writer
      (direct_stage_lift_flag_disjoint d) hW (direct_stage_lift_record_disjoint d recordBase)
      hWorkspace hζ hEval hLift (fun a ha => hInput a ha.2) hPrepared
      (fun a z ha hz hShared hTerminal =>
        ⟨⟨z, ⟨hShared, hTerminal⟩, hReady a z ha.2 hz ⟨hShared, hTerminal⟩⟩, hCallback (install a)⟩)
      (fun a y ha => hFinish a y ha.2) (fun a y ha => hSkip a y ha.2)
  have hTime : selectorRowWriterTime jStar C T termTime ≤ selectorRowWriterTime jStar C count termTime := by
    unfold selectorRowWriterTime
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ hTermsLe) _) _) _
  exact ⟨y, hy.mono (Nat.add_le_add_left hTime _), hyReady, hyBits, hyFrame⟩

set_option maxHeartbeats 900000 in
open Classical in
/-- Use the occupied predecessor's retained geometry and scalar row to prepare one
canonical child factor. The terminal letter is the child's native encoded word. -/
theorem direct_stage_factor_setup_of_retained
    {n J jStar d j W L H stride level slot out : ℕ}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (v : TaskAt n J jStar d j) (hj : jStar < j)
    (p : TabulationPair v.Alphabet ((configuration tower trunc hStar).stage j hj).labels)
    (hd : d < level) (ν : Fin (truncationBlocks j jStar))
    (σ : Fin (lagrangeWidth jStar) → v.Alphabet) {x : Data (DirectStageFactorSize d)}
    (hW : 0 < W) (hWidth : lagrangeWidth jStar ≤ W)
    (hMaskRoom : (lagrangeTower jStar).terms.card * 2 ^ jStar ≤ stride)
    (hFit : Fits W (canonicalSelectorSlice H stride (d + 1) 12))
    (hBound : canonicalSelectorSlice H stride (d + 1) 12 ≤ L) :
    let cfg := configuration tower trunc hStar
    let child := v.child cfg hj
    let banks := (recursiveSelectorLevelBanks 7 d).factor
    let ancestor : Fin level := ⟨d, hd⟩
    let geometry := prepComponentGeometryBase H J jStar (level + 1) d
    let outer := canonicalSelectorProviderBase H stride
    let masks := canonicalSelectorSlice H stride (d + 1) 11
    let scalarBase := selectorScalarAddress H stride J jStar d 0
    let count := maskLength (targetLength J jStar (d + 1)) (2 ^ jStar)
    let scalar := stageWord jStar (certifiedStageTerminalScalar (certifiedStage trunc hStar hj) p.1 ν)
    DirectSelectorRetainedRow (H := H) (slot := slot) W tower trunc hStar ancestor.castSucc v hj p x.mem →
    CanonicalAncestorScalarRowsAt (n := n) (J := J) (level := level) tower trunc hStar H stride slot x.mem →
    (cfg.pairCoord hj v.letterCoord p).val = componentPairDigit J jStar (level + 1) slot ancestor.castSucc →
    geometry + truncationBlocks j jStar + truncationBlocks j jStar * lagrangeWidth jStar ≤ outer →
    scalarBase + ν.val < outer →
    DirectStageFactorInputs d j jStar geometry masks scalarBase x →
    x.regs banks.slots.position = ν.val →
    x.regs banks.slots.letter = (child.letterCoord σ).val →
    x.regs banks.slots.row = out →
    x.regs banks.len = count →
    ∃ b, ExecBounded W L (directStageFactorSetupCode jStar d) x b (directStageFactorSetupTime jStar) ∧
      DirectStageFactorSetupAt p.1 ν W L geometry masks (recordCode v.letterCoord σ).val out count scalar x b := by
  intro cfg child banks ancestor geometry outer masks scalarBase count scalar
    hRetained hScalars hDigit hGeomEnd hScalarEnd hInputs hPosition hTerminal hOut hLen
  let answer := (cfg.stage j hj).labels.path p.1 |>.terminalAnswerSet ν
  let T := terminalMatchingTermCount jStar answer
  have hMaskEnd : masks + T * 2 ^ jStar ≤ canonicalSelectorSlice H stride (d + 1) 12 :=
    canonical_selector_slice_end_le (i := 11) (k := 12) (by decide)
      ((Nat.mul_le_mul_right _ (terminal_matching_term_count_le jStar answer)).trans hMaskRoom)
  have hOuterEnd : outer ≤ canonicalSelectorSlice H stride (d + 1) 12 :=
    canonical_selector_slice_ge_outer H stride (d + 1) 12
  have hGeom := hRetained.geometry
  have hScalar : x.mem (scalarBase + ν.val) = scalar := by
    simpa only [scalarBase, selectorScalarAddress, Nat.add_zero] using hScalars ancestor v hj p hDigit ν
  have hDense : (child.letterCoord σ).val = (recordCode v.letterCoord σ).val := by
    change (childLetterCoord v.letterCoord σ).val = _
    rw [childLetterCoord_val, record_code_val]
    simp only [← pow_mul]
  have hGeomSep := (canonical_genuine_factor_geometry_disjoint (T := T)
    (base := H) (stride := stride) (level := d + 1) ν hGeomEnd).1
  have hScalarSep : OutsideWords masks (T * 2 ^ jStar) (scalarBase + ν.val) :=
    .inl (hScalarEnd.trans_le (canonical_selector_slice_ge_outer H stride (d + 1) 11))
  exact direct_stage_factor_setup_execBounded (certifiedStage trunc hStar hj).trace
    (certifiedStage trunc hStar hj).trace_valid tower p.1 ν hInputs hPosition (hTerminal.trans hDense)
    hOut hLen hGeom (hFit.of_le (hGeomEnd.trans hOuterEnd)) (hGeomEnd.trans (hOuterEnd.trans hBound)) hW hWidth
    (hFit.of_le (hScalarEnd.le.trans hOuterEnd)) (hScalarEnd.trans_le (hOuterEnd.trans hBound)) hScalar
    (hFit.of_le hMaskEnd) (hMaskEnd.trans hBound) hGeomSep hScalarSep

private theorem direct_stage_writer_outside_lift (d : ℕ) (i : Fin 56) :
    DirectStageFactorLiftOutside d ((recursiveSelectorLevelBanks 7 d).factor.writer i) := by
  cases d with
  | zero =>
    intro k he
    have hv := congrArg Fin.val he
    change (directStageRootLiftBank k).val = 78 + i.val at hv
    unfold directStageRootLiftBank at hv
    split at hv
    · rw [direct_stage_factor_oracle_bank_val] at hv
      have := i.isLt
      omega
    · split at hv
      · rw [direct_stage_factor_oracle_bank_val] at hv
        have := i.isLt
        omega
      · split at hv <;> simp only [stageFactorReg] at hv <;> have := k.isLt <;> omega
  | succ d =>
    intro k he
    have hv := congrArg Fin.val he
    change (directStageNonrootLiftBank d k).val = 78 + i.val at hv
    unfold directStageNonrootLiftBank at hv
    split at hv
    · rw [direct_stage_factor_oracle_bank_val] at hv
      have := i.isLt
      omega
    · change 26 + k.val = 78 + i.val at hv
      have := k.isLt
      omega

open Classical in
/-- Writer length, destination, scalar and term count are carried from the actual
setup execution. The static term source and field words come from stage preparation. -/
theorem DirectStageFactorCompletedAt.writer
    {j jStar d W L geom maskBase recordBase dense out len src outer span : ℕ}
    {labels : TruncationLabels j jStar} {η : Fin labels.count} {ν : Fin (truncationBlocks j jStar)}
    {ζ : StageField jStar} {x a : Data (DirectStageFactorSize d)}
    (ha : DirectStageFactorCompletedAt η ν W L geom maskBase recordBase dense
      out len (stageWord jStar ζ) x a)
    (hW : stageFieldDegree jStar < W) (hOutFit : Fits W (out + len)) (hOutBound : out + len ≤ L)
    (hSrcFit : Fits W (src + len)) (hSrcBound : src + len ≤ L)
    (hCount : Fits W (terminalMatchingTermCount jStar ((labels.path η).terminalAnswerSet ν)))
    (hDisjoint : DisjointWords out len outer span) (hSrc : outer ≤ src) (hSrcEnd : src + len ≤ outer + span) :
    let banks := (recursiveSelectorLevelBanks 7 d).factor
    let flag := decide (a.regs (directStageFactorFlag d) ≠ 0)
    a.regs (banks.writer 3) = src →
    a.regs (banks.writer 18) = stageModulus jStar →
    a.regs (banks.writer 19) = stageFieldDegree jStar →
    SelectorWriterInput W L jStar len (terminalMatchingTermCount jStar ((labels.path η).terminalAnswerSet ν))
      out src outer span flag ζ ((a.set (banks.writer 27) flag.toNat).comap banks.writer) := by
  intro banks flag hSource hModulus hDegree
  obtain ⟨b, hb, _, hRegs⟩ := ha
  have hBank : banks.writer.Injective :=
    (recursive_selector_factor_placement (recursiveSelectorProviderSlots 7 d)).writer
  have hArg (i : Fin 56) (hi : i ≠ 27) :
      ((a.set (banks.writer 27) flag.toNat).comap banks.writer).regs i = a.regs (banks.writer i) :=
    Data.set_regs_of_ne (hBank.ne hi) _
  have hWritten (i : Fin 56) (hi : i ≠ 27) :
      ((a.set (banks.writer 27) flag.toNat).comap banks.writer).regs i = b.regs (banks.writer i) :=
    (hArg i hi).trans (hRegs _ (.inl (direct_stage_writer_outside_lift d i)))
  exact ⟨hW, hOutFit, hOutBound, hSrcFit, hSrcBound, hCount, hDisjoint, hSrc, hSrcEnd,
    (hWritten 2 (by decide)).trans hb.writer_size, (hArg 3 (by decide)).trans hSource,
    (hWritten 6 (by decide)).trans hb.writer_output, (hWritten 12 (by decide)).trans hb.writer_scalar,
    (hArg 18 (by decide)).trans hModulus, (hArg 19 (by decide)).trans hDegree,
    (hWritten 26 (by decide)).trans hb.writer_count, Data.set_regs_self a (banks.writer 27) flag.toNat⟩

private theorem direct_stage_lift_outside_low {d : ℕ} {k : Fin (DirectStageFactorSize d)}
    (hk : k.val < 26) : DirectStageFactorLiftOutside d k := by
  cases d with
  | zero =>
    intro i he
    have hv := congrArg Fin.val he
    unfold directStageRootLiftBank at hv
    split at hv
    · rw [direct_stage_factor_oracle_bank_val] at hv
      omega
    · split at hv
      · rw [direct_stage_factor_oracle_bank_val] at hv
        omega
      · split at hv <;> simp only [stageFactorReg] at hv <;> omega
  | succ d =>
    intro i he
    have hv := congrArg Fin.val he
    unfold directStageNonrootLiftBank at hv
    split at hv
    · rw [direct_stage_factor_oracle_bank_val] at hv
      omega
    · change 26 + i.val = k.val at hv
      omega

open Classical in
/-- Carry the emitted mask table past physical completion and flag normalization.
The persistent term operands and the underlying unit's readiness remain typed inputs. -/
theorem DirectStageFactorCompletedAt.matching
    {j jStar d W L geom recordBase dense out N scalar H stride : ℕ}
    {labels : TruncationLabels j jStar} {η : Fin labels.count} {ν : Fin (truncationBlocks j jStar)}
    {x a : Data (DirectStageFactorSize d)}
    (unitReady : Data (directStageFactorUnitRegs d) → Prop)
    (ha : DirectStageFactorCompletedAt η ν W L geom (canonicalSelectorSlice H stride (d + 1) 11)
      recordBase dense out (maskLength N (2 ^ jStar)) scalar x a)
    (hMask : recordBase + lagrangeWidth j ≤ canonicalSelectorSlice H stride (d + 1) 11) :
    let banks := directStageFactorMatchingBanks d
    let install := a.set (banks.writer 27) (decide (a.regs (directStageFactorFlag d) ≠ 0)).toNat
    (∀ i, install.regs (banks.term (selectorTermSetupInputBank (directStageFactorUnitRegs d) i)) =
      canonicalSelectorTermInputValues H stride (d + 1) jStar N i) →
    install.mem (canonicalSelectorTermWorkspace H stride (d + 1)).one = stageWord jStar 1 →
    unitReady (install.comap (directStageFactorUnitBank d)) →
    DirectMatchingTermReady banks H stride (d + 1) jStar N
      (canonicalSelectorSlice H stride (d + 1) 11) ((labels.path η).terminalAnswerSet ν) unitReady install := by
  intro banks install hInputs hOne hUnit
  obtain ⟨b, hb, hFrame, hRegs⟩ := ha
  have hMaskReg : install.regs banks.masks = a.regs banks.masks :=
    Data.set_regs_of_ne (Fin.ne_of_val_ne (by change 20 ≠ 105; decide)) _
  have hStrideReg : install.regs banks.stride = a.regs banks.stride :=
    Data.set_regs_of_ne (Fin.ne_of_val_ne (by change 3 ≠ 105; decide)) _
  have hMaskReg' : a.regs banks.masks = b.regs banks.masks :=
    hRegs _ (.inl (direct_stage_lift_outside_low (by change 20 < 26; decide)))
  have hStrideReg' : a.regs banks.stride = b.regs banks.stride :=
    hRegs _ (.inl (direct_stage_lift_outside_low (by change 3 < 26; decide)))
  refine ⟨hInputs, hMaskReg.trans (hMaskReg'.trans hb.mask_base),
    hStrideReg.trans (hStrideReg'.trans hb.mask_stride), hb.mask_words.frame ?_, hOne, hUnit⟩
  intro addr hLow _
  exact hFrame addr (.inr (hMask.trans hLow))

/-- At each unit ordinal the mounted runtime code calls the preceding exact
provider on the record completed by the factor. -/
theorem direct_stage_factor_oracle_specBounded
    {n J jStar d j W L H stride arrayBase cap stack stackWords : ℕ} {memory : ℕ → ℕ}
    (stages : DirectSelectorStages) (prepTime rowTime : ℕ → ℕ)
    (v : TaskAt n J jStar d j) [DecidableEq v.Alphabet] (κ : v.I)
    (i : Fin (targetLength J jStar (d + 1))) (z : Fin (lagrangeWidth j) → v.Alphabet)
    (hWide : lagrangeWidth j ≤ 2 * W) (hNarrow : 0 < d → lagrangeWidth j ≤ W)
    (hPairSep : 0 < d → DisjointWords (canonicalNonrootRegions H stride d).factors.source
      (2 * lagrangeWidth j) arrayBase (lagrangeWidth j))
    (hRecordSep : ∀ addr, (directSelectorParentRecordLayout d arrayBase).UsesWord (lagrangeWidth j) addr →
      OutsideWords (canonicalSelectorProviderBase H stride) (canonicalSelectorProviderSpan stride d) addr)
    (hStack : canonicalSelectorProviderBase H stride ≤ stack)
    (hStackSep : ∀ addr, (directSelectorParentRecordLayout d arrayBase).UsesWord (lagrangeWidth j) addr →
      OutsideWords stack stackWords addr)
    (hPrepare : ∀ k, d = k + 1 → ∀ l,
      (stages.prepare k).Preserves ((recursiveSelectorProviderSlots 7 (k + 1)).global l))
    (hProvider : DirectCanonicalSelectorProvider stages prepTime rowTime v κ W L H stride memory) :
    let regs := directSelectorParentRegs (decodingWeightProviderRegs d).row
    let providerCost := directSelectorParentCallTime d (directSelectorStageTime n J jStar prepTime rowTime d)
    let Y := v.task.maskedTable v.arity_le v.diamond (lagrangeQueryDictionary j) κ (Pi.single (v.queryCoord.symm i) 1)
    DirectEntryOracleSpecBounded W L cap (directParentUnitOracleTime j providerCost)
      (canonicalSelectorProviderBase H stride) (canonicalSelectorProviderSpan stride d) stack stackWords
      (directStageFactorOracleCode d (stages.code d)) regs.slots (EntryVector.ofBinary (tableRead Y z))
      (fun x => x.regs regs.ordinal = i.val ∧ DirectSelectorParentReady W L H stride v z arrayBase memory x) :=
  direct_selector_parent_oracle_specBounded stages prepTime rowTime v κ i z hWide hNarrow
    hPairSep hRecordSep hStack hStackSep hPrepare hProvider

/-- Restrict a completed native factor record to the underlying parent oracle. -/
theorem direct_stage_factor_record_comap {Alphabet : Type} {d width m W L arrayBase : ℕ}
    {letter : Alphabet ≃ Fin (2 ^ m)} {z : Fin width → Alphabet} {x : Data (DirectStageFactorSize d)}
    (h : DirectParentRecordAt W L letter z (directStageFactorRecord d arrayBase) x) :
    DirectParentRecordAt W L letter z (directSelectorParentRecordLayout d arrayBase)
      (x.comap (directStageFactorOracleBank d)) := by
  cases d <;> exact h

set_option maxHeartbeats 1800000 in
open Classical in
/-- Select one factor for the exact occupied ancestor and evaluate the native
child row. Only the retained-state data and its transport across the arithmetic
routines are required from stage preparation. -/
theorem direct_canonical_stage_factor_row_call
    {n J jStar d j W L H stride level slot active genTime parentCost : ℕ}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (v : TaskAt n J jStar d j) (hj : jStar < j)
    (κ : v.I) (p : TabulationPair v.Alphabet ((configuration tower trunc hStar).stage j hj).labels)
    (hd : d < level) (gen : Code Basis.standard 64)
    (provider : Code Basis.standard (recursiveSelectorRegisters 7 d))
    (ready : Data (DirectStageFactorSize d) → Prop)
    (hW : 0 < W) (hWidth : lagrangeWidth jStar ≤ W) (hField : stageFieldDegree jStar < W)
    (hTermRoom : CanonicalSelectorTermRoom (targetLength J jStar (d + 1)) jStar stride)
    (hMaskRoom : (lagrangeTower jStar).terms.card * 2 ^ jStar ≤ stride)
    (hRecordRoom : lagrangeWidth j ≤ stride)
    (hFit : Fits W (canonicalSelectorSlice H stride (d + 1) 12))
    (hBound : canonicalSelectorSlice H stride (d + 1) 12 ≤ L) :
    let cfg := configuration tower trunc hStar
    let child := v.child cfg hj
    let banks := (recursiveSelectorLevelBanks 7 d).factor
    let regions := (canonicalNonrootRegions H stride (d + 1)).factors
    let N := targetLength J jStar (d + 1)
    let C := maskLength N (2 ^ jStar)
    let A := canonicalSelectorSlice H stride (d + 1)
    let geometry := prepComponentGeometryBase H J jStar (level + 1) d
    let ancestor : Fin level := ⟨d, hd⟩
    let outer := canonicalSelectorProviderBase H stride
    let oracle := directStageFactorOracleCode d provider
    let slots := (directSelectorParentRegs (decodingWeightProviderRegs d).row).slots
    let unitTime := directSelectorUnitTime j jStar genTime
      (directParentUnitOracleTime j (directSelectorParentCallTime d parentCost))
    let letterWord := fun σ : child.Alphabet => (child.letterCoord σ).val
    (cfg.pairCoord hj v.letterCoord p).val = componentPairDigit J jStar (level + 1) slot ancestor.castSucc →
    geometry + truncationBlocks j jStar + truncationBlocks j jStar * lagrangeWidth jStar ≤ outer →
    (∀ ν : Fin (truncationBlocks j jStar), selectorScalarAddress H stride J jStar d 0 + ν.val < outer) →
    (∀ (x : Data banks.size) (q : Fin (lagrangeWidth (j - jStar))) (σ : child.Alphabet) row, ready x →
      let a := banks.slots.setInputs x q.val (letterWord σ) row
      a.regs banks.slots.position = q.val ∧ a.regs banks.slots.letter = letterWord σ ∧
        a.regs banks.slots.row = row ∧ a.regs banks.arity = truncationBlocks j jStar ∧
        a.regs banks.len = C ∧ a.regs banks.diamond = letterWord child.diamond) →
    (∀ (x : Data banks.size) (ν : Fin (truncationBlocks j jStar))
      (σ : Fin (lagrangeWidth jStar) → v.Alphabet) row,
      ready x → regions.rows ≤ row → row + C ≤ regions.rows + active * C →
      Fits W (row + C) → row + C ≤ L →
      let a := banks.slots.setInputs x ν.val (letterWord σ) row
      let ζ := certifiedStageTerminalScalar (certifiedStage trunc hStar hj) p.1 ν
      DirectStageFactorInputs d j jStar geometry (A 11) (selectorScalarAddress H stride J jStar d 0) a ∧
      DirectSelectorRetainedRow (H := H) (slot := slot) W tower trunc hStar ancestor.castSucc v hj p a.mem ∧
      CanonicalAncestorScalarRowsAt (n := n) (J := J) (level := level) tower trunc hStar H stride slot a.mem ∧
      (∀ b, DirectStageFactorSetupAt p.1 ν W L geometry (A 11) (recordCode v.letterCoord σ).val
        row C (stageWord jStar ζ) a b →
        DirectStageFactorLiftInput (W := W) (L := L) (base := A 10)
          (geom := terminalSelectorPositionBase geometry j jStar ν.val)
          ((cfg.stage j hj).labels.path p.1 |>.terminalEmbedding ν)
          ((cfg.stage j hj).labels.path p.1).sharedPositions
          (m := (depirLevelBounds J jStar d).alphabetLog) d v.letterCoord p.2 σ b) ∧
      ∃ keep unitReady, DirectNativeGenuineStageFactorInputs (W := W) (L := L) (H := H) (stride := stride)
        (geom := geometry) (recordBase := A 10) (out := row) (unitTime := unitTime)
        v.task v.arity_le v.diamond (v.summaries cfg hj) (cfg.summaryLayout v.letterCoord)
        κ p ν σ v.queryCoord v.letterCoord gen oracle slots tower ζ ready keep unitReady (x := a)) →
    (∀ x y (q : Fin (lagrangeWidth (j - jStar))) (σ : child.Alphabet) row,
      ready x → regions.rows ≤ row → FrameWords x y row C →
      (∀ k, (∀ i, banks.padding i ≠ k) → y.regs k = (banks.slots.setInputs x q.val (letterWord σ) row).regs k) →
      ready y) →
    (∀ x y, ready x → y.regs = x.regs →
      FrameWords x y regions.descriptors (2 * active) → ready y) →
    SelectedFactorRowCall W L (directStageFactorRowTime j jStar d N genTime parentCost) active regions
      (directNativeStageFactorCode jStar d gen provider) banks.slots letterWord
      (fun i a => (uniformPaddedSelectorFactor child.task child.arity_le child.diamond (κ, p)
        child.targetCoord 0 (selectorDegree jStar (d + 1)) jStar i a).coefficients) ready := by
  intro cfg child banks regions N C A geometry ancestor outer oracle slots unitTime letterWord
    hDigit hGeomEnd hScalarEnd hArgs hAssets hPad hDesc
  let cost := directStageFactorCompleteTime j jStar d + 4 +
    selectorRowWriterTime jStar C (lagrangeTower jStar).terms.card (selectorLinearTermCallTime jStar N unitTime + 2)
  refine direct_native_stage_factor_row_call (cost := cost) tower trunc hStar v hj κ p
    gen oracle slots ready hW hArgs ?_ hPad hDesc
  intro x ν σ row hx hRow hEnd hrFit hrBound
  let a := banks.slots.setInputs x ν.val (letterWord σ) row
  let ζ := certifiedStageTerminalScalar (certifiedStage trunc hStar hj) p.1 ν
  let q := Fin.castLE child.arity_le ν
  obtain ⟨hi, hRetained, hScalars, hLiftInputs, keep, unitReady, hWriter⟩ :=
    hAssets x ν σ row hx hRow hEnd hrFit hrBound
  obtain ⟨hPos, hDense, hOut, _, hLen, _⟩ := hArgs x q σ row hx
  have hSetup := direct_stage_factor_setup_of_retained tower trunc hStar v hj p hd ν σ hW hWidth hMaskRoom hFit hBound
    hRetained hScalars hDigit hGeomEnd (hScalarEnd ν) hi hPos hDense hOut hLen
  have hScratch : regions.scratch = outer := rfl
  have hScratchEnd : regions.scratch + regions.scratchWords = A 12 := by
    simp [regions, A, canonicalNonrootRegions, nonrootSliceBase, canonicalSelectorSlice,
      answerProviderSlice, Nat.add_mul, Nat.add_assoc]
  have hMasks : terminalMatchingTermCount jStar ((cfg.stage j hj).labels.path p.1 |>.terminalAnswerSet ν) *
      2 ^ jStar ≤ stride :=
    (Nat.mul_le_mul_right _ (terminal_matching_term_count_le jStar _)).trans hMaskRoom
  have hRecordEnd : A 10 + lagrangeWidth j ≤ A 12 :=
    canonical_selector_slice_end_le (i := 10) (k := 12) (by decide) hRecordRoom
  have hMaskEnd : A 11 + terminalMatchingTermCount jStar ((cfg.stage j hj).labels.path p.1 |>.terminalAnswerSet ν) *
      2 ^ jStar ≤ A 12 :=
    canonical_selector_slice_end_le (i := 11) (k := 12) (by decide) hMasks
  have hMaskWork : regions.scratch ≤ A 11 ∧ regions.scratch + regions.scratchWords ≥
      A 11 + terminalMatchingTermCount jStar ((cfg.stage j hj).labels.path p.1 |>.terminalAnswerSet ν) * 2 ^ jStar :=
    ⟨hScratch ▸ canonical_selector_slice_ge_outer H stride (d + 1) 11, hScratchEnd.symm ▸ hMaskEnd⟩
  have hRecordWork : regions.scratch ≤ A 10 ∧ regions.scratch + regions.scratchWords ≥ A 10 + lagrangeWidth j :=
    ⟨hScratch ▸ canonical_selector_slice_ge_outer H stride (d + 1) 10, hScratchEnd.symm ▸ hRecordEnd⟩
  have hComplete := direct_stage_factor_complete_execBounded p.1 ν v.letterCoord p.2 σ
    hW hWidth hMaskWork hRecordWork hSetup hLiftInputs
  have hζ : (cfg.stage j hj).data.functional p.1 ν =
      (stageProjection jStar).comp (LinearMap.mulLeft F2 ζ) := by
    ext t
    exact certified_stage_terminal_scalar_eq (certifiedStage trunc hStar hj) p.1 ν t
  exact direct_native_genuine_stage_factor_execBounded v.task v.arity_le v.diamond
    (cfg.stage j hj).valid.labels_valid (v.summaries cfg hj) (cfg.summaryLayout v.letterCoord)
    (cfg.stage j hj).data κ p ν σ v.queryCoord v.letterCoord gen oracle slots tower ζ hζ (fun _ => rfl)
    ready keep unitReady hW hField hTermRoom hMaskRoom hFit hBound hRow hComplete hWriter

end DesignPIR.Lib.RTreeTime
