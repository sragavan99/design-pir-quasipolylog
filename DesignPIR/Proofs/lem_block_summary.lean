import DesignPIR.Lib.RTree.Summary
import DesignPIR.Proofs.lem_tower
import DesignPIR.Proofs.cor_lagrange_tower

namespace DesignPIR

theorem lem_block_summary : Statements.lem_block_summary := by
  exact Lib.RTree.block_summary lem_tower cor_lagrange_tower

end DesignPIR
