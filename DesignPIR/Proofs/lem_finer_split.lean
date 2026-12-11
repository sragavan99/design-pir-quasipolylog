import DesignPIR.Lib.FinerSplit.Split
import DesignPIR.Proofs.lem_finer_direction
import DesignPIR.Proofs.lem_shell

namespace DesignPIR

theorem lem_finer_split : Statements.lem_finer_split := by
  intro V I _ _ _ _ flag p d δ h
  exact Lib.FinerSplit.exists_finer_split lem_shell lem_finer_direction flag p d δ h

end DesignPIR
