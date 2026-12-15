import DesignPIR.Statements.Cds
import DesignPIR.Lib.Legacy.Statements.Cds
import DesignPIR.Proofs.lem_private_product
import DesignPIR.Lib.PrivateProduct.Split

namespace DesignPIR.Legacy

theorem thm_cds_split : Legacy.Statements.thm_cds_split := by
  intro p hp
  obtain ⟨G, hG, hP, hGc⟩ := lem_private_product p hp
  refine ⟨G, hG, hP, hGc, ?_⟩
  intro w hw F Us As hF hU hA Alphabet _ _ part
  classical
  exact Lib.PrivateProduct.exists_split_protocol G hG hP hGc hw hp part F hF hU hA

end DesignPIR.Legacy
