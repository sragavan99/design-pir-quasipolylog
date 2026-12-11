import DesignPIR.Lib.Tasks.Scheme
import DesignPIR.Proofs.lem_shift_identity
import DesignPIR.Statements.Tasks

namespace DesignPIR

theorem thm_design_to_pir_1 : Statements.thm_design_to_pir_1 := by
  intro w F hF U A hU hA Alphabet _ hAlphabet DB I _ _ D hD h ξ
  let _ : DecidableEq Alphabet := Classical.decEq Alphabet
  obtain ⟨P, hCorrect, hUniform, hPrivate, hLengths, _⟩ :=
    Lib.Tasks.exists_productScheme lem_shift_identity
      w F hF U A hU hA Alphabet (Classical.choice hAlphabet) DB I D hD h ξ
  exact ⟨P, hCorrect, hUniform, hPrivate, hLengths⟩

end DesignPIR
