import DesignPIR.Lib.RTreeTime.DirectFinalSummaryInit
import DesignPIR.Lib.RTreeTime.DirectOccupiedWeight

/-! Fixed register mounts for the occupied direct leaf. -/

namespace DesignPIR.Lib.RTreeTime

set_option autoImplicit false

open TreeServers

private theorem direct_occupied_summary_size {maxDepth level : ℕ} (hLevel : level ≤ maxDepth) :
    directFinalSummaryOracleRegisters level + 194 ≤ leafPackedOracleRegisters maxDepth + 180 + 10 := by
  have h := recursive_selector_registers_monotone 7 hLevel
  change recursiveSelectorRegisters 7 level + 29 + 194 ≤
    (recursiveSelectorRegisters 7 maxDepth + 7 + 25 + 1) + 180 + 10
  omega

/-- Keep the native scanner in the first 73 registers of the direct probe bank. -/
def directOccupiedScanBank (maxDepth : ℕ) : Fin 73 → Fin (canonicalLeafCallbackRegisters maxDepth) :=
  canonicalLeafDirectBank maxDepth ∘ Fin.castAdd 3

/-- The direct summary uses the legacy summary bank and ten free registers in
the earlier summary-initialization bank for the extra direct arguments. -/
def directOccupiedSummaryBank (maxDepth level : ℕ) (hLevel : level ≤ maxDepth) :
    Fin (directFinalSummaryOracleRegisters level + 194) → Fin (canonicalLeafCallbackRegisters maxDepth) :=
  fun i =>
    if h : i.val < leafPackedOracleRegisters maxDepth + 180 then
      canonicalLeafSummaryBank maxDepth maxDepth le_rfl ⟨i.val, h⟩
    else
      canonicalLeafSummaryInitBank maxDepth ⟨1 + (i.val - (leafPackedOracleRegisters maxDepth + 180)), by
        have hi := i.isLt.trans_le (direct_occupied_summary_size hLevel)
        omega⟩

/-- Scalar and mask pointers and their count sit immediately after the scanner.
The weight has its own register, and the summary base is native summary slot zero. -/
def directOccupiedOutputRegs (maxDepth : ℕ) : DirectOccupiedOutputRegs (canonicalLeafCallbackRegisters maxDepth) where
  masks := canonicalLeafDirectBank maxDepth 73
  scalars := canonicalLeafDirectBank maxDepth 74
  summary := canonicalLeafSummaryBank maxDepth maxDepth le_rfl 0
  count := canonicalLeafDirectBank maxDepth 75
  weight := canonicalLeafSummaryInitBank maxDepth 0

theorem direct_occupied_scan_bank_val (maxDepth : ℕ) (i : Fin 73) :
    (directOccupiedScanBank maxDepth i).val = 320 + i.val := rfl

theorem direct_occupied_summary_bank_val {maxDepth level : ℕ} (hLevel : level ≤ maxDepth)
    (i : Fin (directFinalSummaryOracleRegisters level + 194)) :
    (directOccupiedSummaryBank maxDepth level hLevel i).val =
      if i.val < leafPackedOracleRegisters maxDepth + 180 then 552 + i.val
      else 397 + (i.val - (leafPackedOracleRegisters maxDepth + 180)) := by
  unfold directOccupiedSummaryBank
  split
  · rfl
  · change 396 + (1 + (i.val - (leafPackedOracleRegisters maxDepth + 180))) =
      397 + (i.val - (leafPackedOracleRegisters maxDepth + 180))
    omega

theorem direct_occupied_summary_bank_range {maxDepth level : ℕ} (hLevel : level ≤ maxDepth)
    (i : Fin (directFinalSummaryOracleRegisters level + 194)) :
    let v := (directOccupiedSummaryBank maxDepth level hLevel i).val
    (397 ≤ v ∧ v < 407) ∨ (552 ≤ v ∧ v < 552 + (leafPackedOracleRegisters maxDepth + 180)) := by
  dsimp only
  rw [direct_occupied_summary_bank_val hLevel i]
  split
  · exact Or.inr ⟨Nat.le_add_right .., by omega⟩
  · have hi := i.isLt.trans_le (direct_occupied_summary_size hLevel)
    exact Or.inl ⟨Nat.le_add_right .., by omega⟩

theorem direct_occupied_summary_bank_injective {maxDepth level : ℕ} (hLevel : level ≤ maxDepth) :
    (directOccupiedSummaryBank maxDepth level hLevel).Injective := by
  intro i k he
  have h := congrArg Fin.val he
  rw [direct_occupied_summary_bank_val hLevel i, direct_occupied_summary_bank_val hLevel k] at h
  have hi := i.isLt.trans_le (direct_occupied_summary_size hLevel)
  have hk := k.isLt.trans_le (direct_occupied_summary_size hLevel)
  apply Fin.ext
  split_ifs at h <;> omega

theorem direct_occupied_summary_bank_zero {maxDepth level : ℕ} (hLevel : level ≤ maxDepth) :
    directFinalSummaryOutputBank (directOccupiedSummaryBank maxDepth level hLevel) 0 =
      (directOccupiedOutputRegs maxDepth).summary := by
  apply Fin.ext
  change (directOccupiedSummaryBank maxDepth level hLevel ⟨0, by omega⟩).val = 552
  rw [direct_occupied_summary_bank_val]
  have h : 0 < leafPackedOracleRegisters maxDepth + 180 := by omega
  simp only [ite_eq_left h, Nat.add_zero]

@[simp] theorem direct_occupied_masks_reg_val (maxDepth : ℕ) :
    (directOccupiedOutputRegs maxDepth).masks.val = 393 := rfl

@[simp] theorem direct_occupied_scalars_reg_val (maxDepth : ℕ) :
    (directOccupiedOutputRegs maxDepth).scalars.val = 394 := rfl

@[simp] theorem direct_occupied_summary_reg_val (maxDepth : ℕ) :
    (directOccupiedOutputRegs maxDepth).summary.val = 552 := rfl

@[simp] theorem direct_occupied_count_reg_val (maxDepth : ℕ) :
    (directOccupiedOutputRegs maxDepth).count.val = 395 := rfl

@[simp] theorem direct_occupied_weight_reg_val (maxDepth : ℕ) :
    (directOccupiedOutputRegs maxDepth).weight.val = 396 := rfl

private theorem direct_occupied_multiplier_outputs_val (maxDepth : ℕ) (i : Fin 3) :
    (directOccupiedMultiplierOutputs (directOccupiedOutputRegs maxDepth) i).val = 393 + i.val := by
  fin_cases i <;> rfl

private theorem direct_occupied_scan_sources_val (maxDepth : ℕ) (i : Fin 8) :
    (directOccupiedScanSources (canonicalLeafPreparationBanks maxDepth) (directOccupiedOutputRegs maxDepth) i).val =
      (![189, 187, 188, 393, 394, 552, 395, 396] : Fin 8 → ℕ) i := by
  fin_cases i <;> rfl

/-- The fixed output slots satisfy the stock decoding-weight placement. -/
theorem direct_occupied_weight_placement (maxDepth : ℕ) :
    DirectOccupiedWeightPlacement maxDepth (directOccupiedOutputRegs maxDepth) := by
  refine ⟨?_, ?_, by simp, by simp⟩
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inr ⟨le_rfl, by change 552 < 552 + (leafPackedOracleRegisters maxDepth + 180); omega⟩
    · exact Or.inl (by simp)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro he <;>
      have hv := congrArg Fin.val he <;> simp at hv

/-- The canonical occupied schedule uses the frozen prefix, multiplier, and
scanner banks with separate slots for all five terminal outputs. -/
def directOccupiedProgramBanks (maxDepth : ℕ) : DirectOccupiedProgramBanks (canonicalLeafCallbackRegisters maxDepth) where
  prep := canonicalLeafPreparationBanks maxDepth
  kernel := canonicalLeafScalarBank maxDepth
  native := directOccupiedScanBank maxDepth
  outputs := directOccupiedOutputRegs maxDepth
  foldInjective := canonical_leaf_fold_bank_injective maxDepth
  nativeInjective := (canonical_leaf_direct_bank_injective maxDepth).comp (Fin.castAdd_injective 73 3)
  nativeFold := by
    intro k i he
    have hv : 320 + k.val = 0 + i.val := congrArg Fin.val he
    omega
  nativeSource := by
    intro k i he
    have hv := congrArg Fin.val he
    rw [direct_occupied_scan_bank_val, direct_occupied_scan_sources_val] at hv
    have hOutside : ∀ j : Fin 8, (![189, 187, 188, 393, 394, 552, 395, 396] : Fin 8 → ℕ) j < 320 ∨
        393 ≤ (![189, 187, 188, 393, 394, 552, 395, 396] : Fin 8 → ℕ) j := by decide
    rcases hOutside i with hLow | hHigh <;> omega
  nativeValid := by
    intro k he
    have hv : 320 + k.val = 159 := congrArg Fin.val he
    omega
  foldComponent := by
    intro k he
    have hv : 0 + k.val = 64 := congrArg Fin.val he
    omega
  kernelInjective := canonical_leaf_scalar_bank_injective maxDepth
  kernelOut := by
    intro k i he
    have hv : 231 + k.val = (directOccupiedMultiplierOutputs (directOccupiedOutputRegs maxDepth) i).val :=
      congrArg Fin.val he
    rw [direct_occupied_multiplier_outputs_val] at hv
    omega
  outInjective := by
    intro i j he
    have hv := congrArg Fin.val he
    rw [direct_occupied_multiplier_outputs_val, direct_occupied_multiplier_outputs_val] at hv
    exact Fin.ext (Nat.add_left_cancel hv)
  kernelDecoder := by
    intro k i he
    have hv : 231 + k.val = 65 + i.val := congrArg Fin.val he
    omega
  outDecoder := by
    intro k i he
    have hv : (directOccupiedMultiplierOutputs (directOccupiedOutputRegs maxDepth) k).val = 65 + i.val :=
      congrArg Fin.val he
    rw [direct_occupied_multiplier_outputs_val] at hv
    omega
  kernelFold := by
    intro k i he
    have hv : 231 + k.val = 0 + i.val := congrArg Fin.val he
    omega
  outFold := by
    intro k i he
    have hv : (directOccupiedMultiplierOutputs (directOccupiedOutputRegs maxDepth) k).val = 0 + i.val :=
      congrArg Fin.val he
    rw [direct_occupied_multiplier_outputs_val] at hv
    omega
  kernelHeader := by
    intro k i he
    have hv : 231 + k.val = 65 + (144 + i.val) := congrArg Fin.val he
    omega
  outHeader := by
    intro k i he
    have hv : (directOccupiedMultiplierOutputs (directOccupiedOutputRegs maxDepth) k).val = 65 + (144 + i.val) :=
      congrArg Fin.val he
    rw [direct_occupied_multiplier_outputs_val] at hv
    omega
  kernelComponent := by
    intro k he
    have hv : 231 + k.val = 64 := congrArg Fin.val he
    omega
  outComponent := by
    intro k he
    have hv : (directOccupiedMultiplierOutputs (directOccupiedOutputRegs maxDepth) k).val = 64 :=
      congrArg Fin.val he
    rw [direct_occupied_multiplier_outputs_val] at hv
    omega
  summaryOutside := by
    intro k he
    have hv : 65 + k.val = 552 := congrArg Fin.val he
    omega
  weightOutside := by
    intro k he
    have hv : 65 + k.val = 396 := congrArg Fin.val he
    omega

end DesignPIR.Lib.RTreeTime
