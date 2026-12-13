import DesignPIR.Lib.TreeMain.Preprocess
import DesignPIR.Lib.TreeServers.Lengths
import DesignPIR.Proofs.lem_client_time_2
import DesignPIR.Proofs.lem_depir_two_time

namespace DesignPIR

theorem lem_preprocess_time : Statements.lem_preprocess_time :=
  Lib.TreeMain.lem_preprocess_time_of_programs prop_truncation lem_block_summary lem_tabulated_answer
    lem_depir_tree lem_depir_counts (Lib.TreeBuild.configuration lem_tower prop_truncation)
    two_server_conclusion_on_scheme two_server_preprocess_gap tree_client_preprocess_time
    ⟨200, fun ht cfg => Lib.TreeServers.lengths_for lem_depir_tree lem_depir_counts cfg ht⟩

end DesignPIR
