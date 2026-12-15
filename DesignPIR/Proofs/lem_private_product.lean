import DesignPIR.Statements.Cds
import DesignPIR.Lib.Legacy.Statements.Cds
import DesignPIR.Lib.PrivateProduct.Branching

namespace DesignPIR

theorem lem_private_product : Statements.lem_private_product :=
  Lib.PrivateProduct.exists_branching_protocol

end DesignPIR
