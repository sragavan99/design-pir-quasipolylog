import DesignPIR.Lib.TreeServers.LeafPreparationComposition
import DesignPIR.Lib.TreeServers.LeafTerminalProvider

/-! Register banks shared by the online and direct leaf preparation programs. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM

set_option autoImplicit false

private def callbackBank {count total : ℕ} (offset : ℕ) (h : offset + count ≤ total)
    (i : Fin count) : Fin total :=
  ⟨offset + i.val, (Nat.add_lt_add_left i.isLt offset).trans_le h⟩

private theorem callback_bank_injective {count total : ℕ} (offset : ℕ) (h : offset + count ≤ total) :
    (callbackBank offset h).Injective := by
  intro i j he
  apply Fin.ext
  exact Nat.add_left_cancel (congrArg Fin.val he)

theorem recursive_selector_registers_monotone (header : ℕ) :
    Monotone (recursiveSelectorRegisters header) := by
  apply monotone_nat_of_le_succ
  intro d
  simp only [recursiveSelectorRegisters, recursiveSelectorChildRegisters]
  omega

/-- The two modes share the prefix and occupied work registers. The summary and
weight providers are sized for the deepest leaf. -/
def canonicalLeafCallbackRegisters (maxDepth : ℕ) : ℕ :=
  552 + (leafPackedOracleRegisters maxDepth + 180) + recursiveSelectorRegisters 7 maxDepth

def canonicalLeafFoldBank (maxDepth : ℕ) : Fin 64 → Fin (canonicalLeafCallbackRegisters maxDepth) :=
  callbackBank 0 (by unfold canonicalLeafCallbackRegisters; omega)

def canonicalLeafComponentReg (maxDepth : ℕ) : Fin (canonicalLeafCallbackRegisters maxDepth) :=
  ⟨64, by unfold canonicalLeafCallbackRegisters; omega⟩

def canonicalLeafPrefixBank (maxDepth : ℕ) : Fin 166 → Fin (canonicalLeafCallbackRegisters maxDepth) :=
  callbackBank 65 (by unfold canonicalLeafCallbackRegisters; omega)

def canonicalLeafScalarBank (maxDepth : ℕ) : Fin 89 → Fin (canonicalLeafCallbackRegisters maxDepth) :=
  callbackBank 231 (by unfold canonicalLeafCallbackRegisters; omega)

def canonicalLeafOnlineBank (maxDepth : ℕ) : Fin 18 → Fin (canonicalLeafCallbackRegisters maxDepth) :=
  callbackBank 320 (by unfold canonicalLeafCallbackRegisters; omega)

def canonicalLeafDirectBank (maxDepth : ℕ) : Fin 76 → Fin (canonicalLeafCallbackRegisters maxDepth) :=
  callbackBank 320 (by unfold canonicalLeafCallbackRegisters; omega)

def canonicalLeafSummaryInitBank (maxDepth : ℕ) : Fin 64 → Fin (canonicalLeafCallbackRegisters maxDepth) :=
  callbackBank 396 (by unfold canonicalLeafCallbackRegisters; omega)

def canonicalLeafWeightDigitBank (maxDepth : ℕ) : Fin 23 → Fin (canonicalLeafCallbackRegisters maxDepth) :=
  callbackBank 460 (by unfold canonicalLeafCallbackRegisters; omega)

def canonicalLeafWeightSweepBank (maxDepth : ℕ) : Fin 11 → Fin (canonicalLeafCallbackRegisters maxDepth) :=
  callbackBank 483 (by unfold canonicalLeafCallbackRegisters; omega)

def canonicalLeafWeightGatherBank (maxDepth : ℕ) : Fin 7 → Fin (canonicalLeafCallbackRegisters maxDepth) :=
  callbackBank 494 (by unfold canonicalLeafCallbackRegisters; omega)

def canonicalLeafWeightSetupBank (maxDepth : ℕ) : Fin 44 → Fin (canonicalLeafCallbackRegisters maxDepth) :=
  callbackBank 501 (by unfold canonicalLeafCallbackRegisters; omega)

def canonicalLeafWeightCopyBank (maxDepth : ℕ) : Fin 7 → Fin (canonicalLeafCallbackRegisters maxDepth) :=
  callbackBank 545 (by unfold canonicalLeafCallbackRegisters; omega)

def canonicalLeafSummaryBank (maxDepth level : ℕ) (hLevel : level ≤ maxDepth) :
    Fin (leafPackedOracleRegisters level + 180) → Fin (canonicalLeafCallbackRegisters maxDepth) :=
  callbackBank 552 (by
    have h := recursive_selector_registers_monotone 7 hLevel
    simp only [canonicalLeafCallbackRegisters, leafPackedOracleRegisters, recursiveSelectorOracleRegisters]
    omega)

def canonicalLeafWeightProviderBank (maxDepth depth : ℕ) (hDepth : depth ≤ maxDepth) :
    Fin (recursiveSelectorRegisters 7 depth) → Fin (canonicalLeafCallbackRegisters maxDepth) :=
  callbackBank (552 + (leafPackedOracleRegisters maxDepth + 180)) (by
    have h := recursive_selector_registers_monotone 7 hDepth
    unfold canonicalLeafCallbackRegisters
    omega)

def canonicalLeafPreparationBanks (maxDepth : ℕ) : LeafPreparationBanks (canonicalLeafCallbackRegisters maxDepth) where
  fold := canonicalLeafFoldBank maxDepth
  component := canonicalLeafComponentReg maxDepth
  work := canonicalLeafPrefixBank maxDepth
  workInjective := callback_bank_injective _ _
  foldSeparate := by
    intro i k he
    have hv : 0 + i.val = 65 + k.val := congrArg Fin.val he
    omega
  componentSeparate := by
    intro k he
    have hv : 64 = 65 + k.val := congrArg Fin.val he
    omega

theorem canonical_leaf_fold_bank_injective (maxDepth : ℕ) :
    (canonicalLeafFoldBank maxDepth).Injective := callback_bank_injective _ _

theorem canonical_leaf_scalar_bank_injective (maxDepth : ℕ) :
    (canonicalLeafScalarBank maxDepth).Injective := callback_bank_injective _ _

theorem canonical_leaf_online_bank_injective (maxDepth : ℕ) :
    (canonicalLeafOnlineBank maxDepth).Injective := callback_bank_injective _ _

theorem canonical_leaf_direct_bank_injective (maxDepth : ℕ) :
    (canonicalLeafDirectBank maxDepth).Injective := callback_bank_injective _ _

theorem canonical_leaf_summary_bank_injective (maxDepth level : ℕ) (hLevel : level ≤ maxDepth) :
    (canonicalLeafSummaryBank maxDepth level hLevel).Injective := callback_bank_injective _ _

theorem canonical_leaf_summary_init_bank_injective (maxDepth : ℕ) :
    (canonicalLeafSummaryInitBank maxDepth).Injective := callback_bank_injective _ _

theorem canonical_leaf_weight_setup_bank_injective (maxDepth : ℕ) :
    (canonicalLeafWeightSetupBank maxDepth).Injective := callback_bank_injective _ _

theorem canonical_leaf_weight_copy_bank_injective (maxDepth : ℕ) :
    (canonicalLeafWeightCopyBank maxDepth).Injective := callback_bank_injective _ _

theorem canonical_leaf_weight_provider_bank_injective (maxDepth depth : ℕ) (hDepth : depth ≤ maxDepth) :
    (canonicalLeafWeightProviderBank maxDepth depth hDepth).Injective := callback_bank_injective _ _

end DesignPIR.Lib.TreeServers
