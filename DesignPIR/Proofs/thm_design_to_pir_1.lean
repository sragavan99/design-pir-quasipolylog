import DesignPIR.Lib.RDesign.Product
import DesignPIR.Proofs.lem_shift_identity

namespace DesignPIR

theorem thm_design_to_pir_1 : Statements.thm_design_to_pir_1 := by
  intro w F hF U A hU hA Alphabet _ diamond DB I _ _ D hD h ξ
  let _ : DecidableEq Alphabet := Classical.decEq Alphabet
  obtain ⟨hCorrect, hUniform, hPrivate, hLengths, _, _, _, hMaps⟩ :=
    Lib.RDesign.product_scheme_spec F U A hD h diamond ξ lem_shift_identity hF hU hA
  exact ⟨Lib.Tasks.productScheme F U A hD h diamond ξ, hCorrect, hUniform, hPrivate,
    hLengths, hMaps⟩

end DesignPIR
