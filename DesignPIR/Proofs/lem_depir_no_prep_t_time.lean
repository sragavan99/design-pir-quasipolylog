import DesignPIR.Lib.RTreeTime.DirectOccupiedNative
import DesignPIR.Lib.RTreeTime.DenseFallback
import DesignPIR.Lib.RTreeTime.DirectWidePreparation
import DesignPIR.Lib.RTreeTime.FamilyAssembly
import DesignPIR.Lib.RTreeTime.FiniteLengths
import DesignPIR.Lib.RTreeTime.FiniteTreePrograms
import DesignPIR.Proofs.lem_client_time_2
import DesignPIR.Proofs.lem_depir_no_prep_time
import DesignPIR.Proofs.lem_tree_arrays

namespace DesignPIR

open Lib.RTreeTime Lib.TreeBuild

theorem tree_direct_scalar_programs {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    DirectScalarsFor ht (leastStage_pos t ε hε) :=
  direct_scalars_of_wide_programs lem_depir_counts lem_tree_arrays ht hε
    (direct_wide_programs_of_occupied lem_depir_counts ht hε (direct_occupied_programs_native lem_depir_counts ht hε))

theorem tree_direct_programs_gap {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    TreeDirectPrograms ht hε :=
  tree_direct_programs_of_scalars lem_depir_counts ht hε (tree_direct_scalar_programs ht hε)

theorem timed_tree_prep_and_lengths :
    ∃ Klengths : ℝ, ∀ {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε),
      TimedTreePrepPrograms denseTreeConstructor Klengths ht hε := by
  obtain ⟨Klengths, hLengths⟩ := timed_tree_lengths_for lem_depir_counts denseTreeConstructor
  exact ⟨Klengths, fun {t} ht {ε} hε =>
    timed_prep_programs_of_parts (timed_tree_prep_from_active denseTreeConstructor tree_prep_programs ht hε)
      (hLengths ht hε)⟩

theorem lem_depir_no_prep_t_time : Statements.lem_depir_no_prep_t_time :=
  direct_time_of_programs lem_depir_no_prep_time lem_joint_mask lem_depir_counts tree_time_canonical
    denseTreeConstructor timed_tree_prep_and_lengths
    (fun {_t} ht {_ε} hε => timed_tree_direct_from_active denseTreeConstructor ht hε (tree_direct_programs_gap ht hε))

end DesignPIR
