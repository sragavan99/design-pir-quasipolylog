import DesignPIR.Proofs.lem_depir_t_time
import DesignPIR.Proofs.lem_depir_counts
import DesignPIR.Proofs.lem_tree_arrays

namespace DesignPIR

open Lib.TreeBuild Lib.TreeServers

/-- Compute each direct probe and its decoding weight from the packed query and
database, with a linear bound on the touched addresses. -/
theorem tree_direct_callbacks (harrays : Statements.lem_tree_arrays)
    {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    DirectCallbacksFor ε (configuration lem_tower prop_truncation (leastStage_pos t ε hε)) ht := by
  let hj := leastStage_pos t ε hε
  exact direct_callbacks_of_leaf_preparation ht hε lem_tower prop_truncation hj lem_depir_tree lem_depir_counts harrays
    (direct_leaf_preparation_for_of_occupied lem_tower prop_truncation hj ht lem_depir_tree lem_depir_counts
      (canonicalLeafOccupiedCode ht (leastStage t ε hε))
      (canonical_leaf_occupied_for lem_tower prop_truncation hj ht lem_depir_counts))

/-- The verified packed fold and leaf dispatcher give the direct server program. -/
theorem tree_direct_for (harrays : Statements.lem_tree_arrays)
    {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    DirectFor ε (configuration lem_tower prop_truncation (leastStage_pos t ε hε)) ht :=
  direct_for_of_callbacks _ ht (tree_direct_callbacks harrays ht hε)

theorem lem_depir_no_prep_t_time : Statements.lem_depir_no_prep_t_time := by
  obtain ⟨Klengths, hlengths⟩ := tree_lengths_for
  exact lem_depir_no_prep_t_time_of_programs lem_depir_tree lem_depir_counts Klengths
    (configuration lem_tower prop_truncation) tree_prep_for
    (fun ht hj => hlengths ht (configuration lem_tower prop_truncation hj))
    (tree_direct_for lem_tree_arrays)

end DesignPIR
