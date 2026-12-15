import DesignPIR.Lib.RTreeTime.Assembly
import DesignPIR.Lib.RTreeTime.ClientPrograms
import DesignPIR.Lib.RTreeTime.CommonPrepPrograms
import DesignPIR.Lib.RTreeTime.FiniteTreePrograms
import DesignPIR.Lib.RTreeTime.LocalPrepPrograms
import DesignPIR.Lib.RTreeTime.Lengths
import DesignPIR.Lib.RTimingFacts.TreeFollows
import DesignPIR.Proofs.lem_depir_counts
import DesignPIR.Proofs.lem_joint_mask

namespace DesignPIR

open Lib.RTreeTime

/-- The common tree has the canonical ordered maps and leaf tables fixed in “Running times”. -/
theorem tree_time_canonical : TreeCanonical :=
  fun {n t jStar} => Lib.RTimingFacts.TREE_followsCanonicalTreeAt n t jStar

/-- The regional construction and concatenation of `lem:preprocess-time`
compute TREE's common stored string at every valid cutoff. -/
theorem tree_prep_programs {t jStar : ℕ} (ht : 2 ≤ t) (hStar : 1 ≤ jStar) :
    TreePrepPrograms ht hStar :=
  tree_prep_programs_of_eventually ht hStar
    (tree_prep_programs_from_local ht hStar (local_tree_prep_for lem_depir_counts ht hStar))

/-- The arithmetic dimensions in `lem:client-time` (2), with the sum of the
layout's leaf lengths, give the fixed uniform lengths routine for TREE. -/
theorem tree_lengths_programs :
    ∃ Klengths : ℝ, ∀ {t jStar : ℕ} (ht : 2 ≤ t) (hStar : 1 ≤ jStar),
      TreeLengthsPrograms Klengths ht hStar :=
  tree_lengths_for lem_depir_counts

theorem lem_client_time_2 : Statements.lem_client_time_2 :=
  client_time_of_programs lem_joint_mask tree_time_canonical tree_client_for
    tree_prep_programs tree_lengths_programs

end DesignPIR
