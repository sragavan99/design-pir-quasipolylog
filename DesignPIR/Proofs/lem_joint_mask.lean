import DesignPIR.Statements.DepirTree
import DesignPIR.Lib.TreeParts.JointMask
import DesignPIR.Proofs.cor_lagrange_tower

namespace DesignPIR

theorem lem_joint_mask : Statements.lem_joint_mask :=
  Lib.TreeParts.joint_mask cor_lagrange_tower.1

end DesignPIR
