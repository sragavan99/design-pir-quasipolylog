import DesignPIR.Statements.Finer
import DesignPIR.Lib.FinerSplit.Shell

namespace DesignPIR

theorem lem_shell : Statements.lem_shell := by
  rintro r d ⟨a, rfl⟩ hr
  exact Lib.FinerSplit.exists_shell r a hr

end DesignPIR
