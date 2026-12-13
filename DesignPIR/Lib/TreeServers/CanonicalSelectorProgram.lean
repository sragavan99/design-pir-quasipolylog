import DesignPIR.Lib.TreeServers.CanonicalNonrootRowSetup
import DesignPIR.Lib.TreeServers.CanonicalRootSelector
import DesignPIR.Lib.TreeServers.CanonicalSelectorTermSetup
import DesignPIR.Lib.TreeServers.RecursiveSelectorScalar
import DesignPIR.Lib.TreeServers.CanonicalRecursiveSelector

/-! The recursive provider uses the same fixed program at each ancestor depth. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM RamKit Summaries SummariesAlt Tables TreeBuild TreeClient

set_option autoImplicit false

/-- The seven header words carry the stage, field, scratch layout, and decoded input pointers. -/
noncomputable def canonicalSelectorHeaderWords (J jStar base stride component moduli : ℕ) : Fin 7 → ℕ :=
  ![J, stageModulus jStar, stageFieldDegree jStar, base, stride, component, moduli]

def canonicalSelectorHeader : CanonicalRootSelectorHeader 7 :=
  ⟨0, 1, 2, 3, 4⟩

/-- The selected row callback bank viewed from the full provider. -/
abbrev canonicalSelectorFactorMount (d : ℕ) :
    Fin (recursiveSelectorLevelBanks 7 d).factor.size → Fin (CanonicalNonrootRegisters d) :=
  let banks := recursiveSelectorLevelBanks 7 d
  banks.rows ∘ banks.call

/-- Compute the stage arguments from the selected ancestor and prepare the term interpreter. -/
noncomputable def canonicalSelectorChildPrepare (jStar count d : ℕ) :
    Code Basis.standard (CanonicalNonrootRegisters d) :=
  .seq (canonicalNonrootRowSetupCode jStar count d)
    (canonicalSelectorTermSetupCode (d + 1) jStar (recursiveSelectorLevelBanks 7 d).factor
      (canonicalSelectorFactorMount d) (canonicalNonrootTermSetupSources d))

/-- Each selected genuine factor sees its own scalar and terminal ordinal. -/
def canonicalSelectorFactorBanks (jStar d : ℕ) : RecursiveSelectorFactorBanks (recursiveSelectorRegisters 7 d) :=
  let native := recursiveSelectorProviderSlots 7 d
  let banks := recursiveSelectorFactorBanks native
  { banks with prepare := .seq banks.prepare (recursiveSelectorScalarCode native jStar d) }

/-- The recursive child setup prepares all persistent values once for the current row. -/
noncomputable def canonicalSelectorChildBanks (jStar count d : ℕ) :
    RecursiveSelectorRowBanks (recursiveSelectorRegisters 7 d) (recursiveSelectorRegisters 7 (d + 1)) :=
  { recursiveSelectorLevelBanks 7 d with
    factor := canonicalSelectorFactorBanks jStar d
    prepare := canonicalSelectorChildPrepare jStar count d }

/-- At the fixed selected depth, provide a complete binary colex row. -/
noncomputable def canonicalSelectorTableCode (jStar count d : ℕ) :
    Code Basis.standard (recursiveSelectorRegisters 7 d) :=
  recursiveSelectorTableCode jStar (recursiveSelectorRegisters 7)
    (canonicalRootSelectorCode canonicalSelectorHeader) (canonicalSelectorChildBanks jStar count) d

/-- The parent provider's frame starts with the root slices and ends before the next level. -/
def canonicalSelectorProviderBase (base stride : ℕ) : ℕ := base + 16 * stride

def canonicalSelectorProviderSpan (stride d : ℕ) : ℕ := 20 * (d + 1) * stride

theorem canonical_selector_table_succ (jStar count d : ℕ) :
    canonicalSelectorTableCode jStar count (d + 1) =
      recursiveSelectorStepCode jStar (canonicalSelectorChildBanks jStar count d)
        (canonicalSelectorTableCode jStar count d) := rfl

set_option maxRecDepth 2048 in
/-- Install the term arguments without changing the provider's shared header. -/
theorem canonical_selector_child_term_source {J jStar d H base stride moduli mask word count : ℕ}
    {x y : Data (CanonicalNonrootRegisters d)}
    (h : CanonicalNonrootRowSetupResult J jStar d H base stride moduli mask word count x y)
    (hHeader : ∀ i, x.regs ((recursiveSelectorProviderSlots 7 (d + 1)).global i) =
      canonicalSelectorHeaderWords J jStar base stride H moduli i) :
    ∀ i, y.regs (canonicalNonrootTermSetupSources d i) =
      (![base, stride, targetLength J jStar (d + 1), J - d * jStar - jStar,
        prepComponentCandidateBase H J jStar count d + 1, moduli] : Fin 6 → ℕ) i := by
  intro i
  fin_cases i
  · exact (h.header 3).trans (hHeader 3)
  · exact (h.header 4).trans (hHeader 4)
  · exact h.installed 10
  · exact h.depth_eq
  · exact h.preorder_eq
  · exact h.modulus_eq

end DesignPIR.Lib.TreeServers
