import DesignPIR.Lib.RMain.Tree
import DesignPIR.Lib.RTreeTime.ClientPrograms
import DesignPIR.Proofs.lem_client_time_2
import DesignPIR.Proofs.lem_depir_counts
import DesignPIR.Proofs.lem_depir_t_time
import DesignPIR.Proofs.thm_depir_two

namespace DesignPIR

open Lib.RMain

/-- The timed many-server scheme is the ordered tree at the least stage. -/
theorem timedCanonicalTree {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε) : TreeTimed ht hε := by
  obtain ⟨_, _, _, hClient⟩ := Lib.RTreeTime.tree_client_for
  obtain ⟨_, hLengths⟩ := tree_lengths_programs
  exact treeTimed_of_party_bounds lem_depir_counts ht hε tree_time_canonical
    (hClient ht _) (tree_prep_programs ht _) (tree_online_programs ht hε) (hLengths ht _)

theorem thm_depir_t : Statements.thm_depir_t :=
  thm_depir_t_of_treeTimed thm_depir_two timedCanonicalTree

end DesignPIR
