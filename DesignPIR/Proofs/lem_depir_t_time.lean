import DesignPIR.Lib.TreeServers.AnswerAssembly
import DesignPIR.Lib.TreeServers.CanonicalLeafOccupiedFor
import DesignPIR.Lib.TreeServers.Lengths
import DesignPIR.Lib.TreeBuild.Configuration
import DesignPIR.Proofs.lem_client_time_2
import DesignPIR.Proofs.lem_depir_counts
import DesignPIR.Proofs.lem_depir_tree
import DesignPIR.Proofs.lem_joint_mask
import DesignPIR.Proofs.lem_tower
import DesignPIR.Proofs.prop_truncation

namespace DesignPIR

open Lib.TreeBuild Lib.TreeServers

/-- The per-leaf preprocessing obligation is shared with `lem:client-time` (2). -/
theorem tree_prep_for {t jStar : ℕ} (ht : 2 ≤ t) (hj : 1 ≤ jStar) :
    PrepFor (configuration lem_tower prop_truncation hj) ht :=
  tree_client_preprocess_time ht hj

/-- The exact full lengths program has an absolute bound at every positive cutoff, as
in `lem:client-time` (2) and the layouts of “Running times”. -/
theorem tree_lengths_for :
    ∃ Klengths : ℝ, ∀ {t jStar : ℕ} (ht : 2 ≤ t) (cfg : Configuration jStar),
      LengthsFor Klengths cfg ht :=
  ⟨200, fun ht cfg => lengths_for lem_depir_tree lem_depir_counts cfg ht⟩

/-- Decode the selected component, compute its summary index and emit the weighted
stored-bit contribution. -/
theorem tree_online_callbacks {t jStar : ℕ} (ht : 2 ≤ t) (hj : 1 ≤ jStar) :
    OnlineCallbacksFor (configuration lem_tower prop_truncation hj) ht :=
  online_callbacks_of_leaf_preparation lem_tower prop_truncation hj ht lem_depir_tree lem_depir_counts
    (online_leaf_preparation_for_of_occupied lem_tower prop_truncation hj ht lem_depir_tree lem_depir_counts
      (canonicalLeafOccupiedCode ht jStar)
      (canonical_leaf_occupied_for lem_tower prop_truncation hj ht lem_depir_counts))

/-- The verified packed fold executes the online contributions in padded component order. -/
theorem tree_online_for {t jStar : ℕ} (ht : 2 ≤ t) (hj : 1 ≤ jStar) :
    OnlineFor (configuration lem_tower prop_truncation hj) ht :=
  online_for_of_callbacks _ ht (tree_online_callbacks ht hj)

theorem lem_depir_t_time : Statements.lem_depir_t_time := by
  obtain ⟨Klengths, hlengths⟩ := tree_lengths_for
  exact lem_depir_t_time_of_programs lem_joint_mask lem_depir_tree Klengths
    (configuration lem_tower prop_truncation) tree_prep_for
    (fun ht hj => hlengths ht (configuration lem_tower prop_truncation hj)) tree_online_for

end DesignPIR
