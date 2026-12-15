import DesignPIR.Lib.RTreeTime.Assembly
import DesignPIR.Lib.RTreeTime.OnlineRun
import DesignPIR.Proofs.lem_client_time_2
import DesignPIR.Proofs.lem_depir_counts
import DesignPIR.Proofs.lem_joint_mask

namespace DesignPIR

open Lib.RTreeTime

/-- The weighted fold of `lem:depir-t-time` reads each leaf's high-first region
of the common stored string within the depth-dependent time and address allowances. -/
theorem tree_online_programs :
    ∀ {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε), TreeOnlinePrograms ht hε :=
  fun {t} ht {ε} hε => tree_online_programs_of_active ht hε
    (active_tree_online_for lem_depir_counts ht (Lib.TreeBuild.leastStage_pos t ε hε))

theorem lem_depir_t_time : Statements.lem_depir_t_time :=
  online_time_of_programs lem_joint_mask tree_time_canonical tree_prep_programs
    tree_lengths_programs tree_online_programs

end DesignPIR
