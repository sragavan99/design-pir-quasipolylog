import DesignPIR.Lib.TreeBuild.Configuration
import DesignPIR.Lib.TreeClient.ReconstructScheme
import DesignPIR.Lib.TreeServers.Lengths
import DesignPIR.Lib.TreeServers.PrepRegionSource
import DesignPIR.Proofs.lem_depir_counts
import DesignPIR.Proofs.lem_depir_tree
import DesignPIR.Proofs.lem_joint_mask
import DesignPIR.Proofs.lem_tower
import DesignPIR.Proofs.prop_truncation

namespace DesignPIR

open Lib.TreeBuild Lib.TreeClient Lib.TreeServers

/-- The top-down client query program for the canonical padded tree, as in
`lem:client-time` (2). The same program works at every sufficiently large database size. -/
theorem tree_query_time :
    ∃ K : ℝ, ∀ {t jStar : ℕ} (ht : 2 ≤ t) (hj : 1 ≤ jStar),
      QueryFor K (configuration lem_tower prop_truncation hj) ht := by
  exact ⟨600, fun ht hj =>
    query_for lem_depir_tree lem_depir_counts (configuration lem_tower prop_truncation hj) ht⟩

/-- The client's bottom-up weighted XOR reconstruction, as in `lem:client-time` (2),
on all answers and seeds of the canonical padded tree. -/
theorem tree_reconstruct_time :
    ∃ K : ℝ, ∀ {t jStar : ℕ} (ht : 2 ≤ t) (hj : 1 ≤ jStar),
      ReconstructFor K (configuration lem_tower prop_truncation hj) ht := by
  exact ⟨800, fun ht hj =>
    reconstruct_for lem_depir_tree lem_depir_counts (configuration lem_tower prop_truncation hj) ht⟩

/-- Validate each component path and supply the decoded geometry and terminal
scalar rows for the regional preprocessing routine in `lem:preprocess-time`. -/
theorem tree_client_preprocess_geometry {t jStar : ℕ} (ht : 2 ≤ t) (hj : 1 ≤ jStar) :
    PrepRegionGeometryFor (configuration lem_tower prop_truncation hj) ht :=
  canonical_prep_region_geometry_for lem_tower prop_truncation hj ht

/-- Compute the exact initial array from the validated geometry and retain the factor memo. -/
theorem tree_client_preprocess_sources {t jStar : ℕ} (ht : 2 ≤ t) (hj : 1 ≤ jStar) :
    PrepRegionSourcesFor (configuration lem_tower prop_truncation hj) ht :=
  prep_region_sources_of_geometry (configuration lem_tower prop_truncation hj) ht
    (tree_client_preprocess_geometry ht hj)

/-- Install each padded component region with the checked partial summation routine. -/
theorem tree_client_preprocess_regions {t jStar : ℕ} (ht : 2 ≤ t) (hj : 1 ≤ jStar) :
    PrepRegionsFor (configuration lem_tower prop_truncation hj) ht :=
  prep_regions_for_of_sources (configuration lem_tower prop_truncation hj) ht
    (tree_client_preprocess_sources ht hj)

/-- The exact per-leaf preprocessing of `lem:preprocess-time`, at every positive fixed cutoff
as used by `lem:client-time` (2). -/
theorem tree_client_preprocess_time {t jStar : ℕ} (ht : 2 ≤ t) (hj : 1 ≤ jStar) :
    PrepFor (configuration lem_tower prop_truncation hj) ht :=
  prep_for_of_regions lem_depir_tree lem_depir_counts
    (configuration lem_tower prop_truncation hj) ht (tree_client_preprocess_regions ht hj)

theorem lem_client_time_2 : Statements.lem_client_time_2 := by
  obtain ⟨KQ, hQ⟩ := tree_query_time
  obtain ⟨KR, hR⟩ := tree_reconstruct_time
  exact lem_client_time_2_of_programs lem_joint_mask lem_depir_tree KQ KR 200
    (configuration lem_tower prop_truncation) hQ hR tree_client_preprocess_time
    (fun ht hj => lengths_for lem_depir_tree lem_depir_counts (configuration lem_tower prop_truncation hj) ht)

end DesignPIR
