import DesignPIR.Lib.RTreeTime.FamilyAssembly
import DesignPIR.Proofs.lem_depir_no_prep_t_time
import DesignPIR.Proofs.lem_depir_two_time

namespace DesignPIR

open Lib.RTreeTime

theorem lem_preprocess_time : Statements.lem_preprocess_time :=
  preprocess_time_of_programs lem_depir_two_time lem_joint_mask lem_depir_counts tree_time_canonical
    denseTreeConstructor timed_tree_prep_and_lengths

end DesignPIR
