import DesignPIR.Statements.TPrivate
import DesignPIR.Lib.TPrivate.Fork

namespace DesignPIR

open Lib.TPrivate

theorem prop_fork : Statements.prop_fork := by
  intro DB Tgt Val _ _ _ f s₁ s₂ hs₁ _ P P₁ P₂ hP hP₁ hP₂
  exact ⟨forkScheme P P₁ P₂, fork_private hs₁ hP hP₁ hP₂, fork_inherits_left, fork_inherits_right,
    ⟨Equiv.refl _⟩, fun hcorrect hleft hright => fork_correct hcorrect hleft hright⟩

end DesignPIR
