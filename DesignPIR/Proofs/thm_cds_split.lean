import DesignPIR.Statements.Cds
import DesignPIR.Lib.RCds.Split
import DesignPIR.Proofs.lem_private_product

namespace DesignPIR

theorem thm_cds_split : Statements.thm_cds_split := by
  intro p hp
  obtain ⟨G, hG, hP, hGc⟩ := lem_private_product p hp
  refine ⟨G, hG, hP, hGc, ?_⟩
  intro w hw F U A hF hU hA Alphabet _ _ part
  classical
  exact Lib.RCds.exists_split_protocol_with_maps G hG hP hGc hw hp part F hF hU hA

end DesignPIR
