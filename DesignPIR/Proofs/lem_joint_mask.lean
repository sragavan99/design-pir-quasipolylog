import DesignPIR.Statements.DepirTree
import DesignPIR.Lib.Legacy.Statements.DepirTree
import DesignPIR.Lib.TreeParts.JointMask
import DesignPIR.Lib.Legacy.Proofs.cor_lagrange_tower

namespace DesignPIR

theorem lem_joint_mask : Statements.lem_joint_mask :=
  Lib.TreeParts.joint_mask Legacy.cor_lagrange_tower.1

end DesignPIR
