import DesignPIR.Lib.RDesign.Product
import DesignPIR.Proofs.lem_shift_identity

namespace DesignPIR

theorem thm_design_to_pir_2 : Statements.thm_design_to_pir_2 := by
  intro w F hF U A hU hA Alphabet _ _ diamond DB I _ _ D hD h ξ
  exact ⟨Lib.Tasks.productScheme F U A hD h diamond ξ,
    Lib.RDesign.product_scheme_spec F U A hD h diamond ξ lem_shift_identity hF hU hA⟩

end DesignPIR
