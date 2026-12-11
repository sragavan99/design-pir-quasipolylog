import DesignPIR.Lib.FinerSplit.Chain
import DesignPIR.Proofs.lem_finer_split

namespace DesignPIR

theorem lem_finer_chain : Statements.lem_finer_chain :=
  Lib.FinerSplit.finer_chain_of_split lem_finer_split

end DesignPIR
