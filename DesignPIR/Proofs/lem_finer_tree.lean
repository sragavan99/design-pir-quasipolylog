import DesignPIR.Proofs.lem_finer_chain
import DesignPIR.Proofs.lem_finer_leaf
import DesignPIR.Lib.FinerSplit.Tree

namespace DesignPIR

open Lib.FinerSplit

theorem lem_finer_tree : Statements.lem_finer_tree := by
  intro V I _ _ _ _ flag ν ρ hν hρ x
  obtain ⟨_, tree, ⟨hroot, hsplit, hrule⟩, hlevels, hcount⟩ :=
    lem_finer_chain V I flag ν ρ hν hρ x
  obtain ⟨L, hpaths, heval⟩ := exists_leaf_sum flag tree hsplit
  refine ⟨L, ?_, ?_⟩
  · intro δ hδ
    obtain ⟨path, hpath⟩ := hpaths δ hδ
    refine ⟨hcount path δ hpath, ?_⟩
    intro j hj
    have hbase : weightedCount flag j tree.root.forms ≤ admissibleBound (ν - j) := by
      rw [hroot]
      exact hρ j hj
    have hleaf := lem_finer_leaf V I flag tree hsplit path (.leaf δ) j hpath hj
    rcases hfind : (tree.pathSplits path).find? (fun s => decide (j ≤ s.2.1)) with
      _ | ⟨ε, p, d⟩
    · have hlow : ∀ s ∈ tree.pathSplits path, s.2.1 < j := by
        intro s hs
        simpa only [decide_eq_true_eq, not_le] using List.find?_eq_none.mp hfind s hs
      have hweight := (hleaf.1 hlow).2
      exact hweight.trans (hbase.trans (by
        convert admissibleBound_le_add_five (ν - j) using 2
        ring))
    · have hjp : j ≤ p := by simpa using List.find?_some hfind
      obtain ⟨initial, ts, hbranch⟩ := branch_of_mem_pathSplits path tree
        (List.mem_of_find?_eq_some hfind)
      have hweight := hleaf.2 hlevels rfl ε p d hfind
      have hbound := admissibleBound_add_rule_le_add_five (hrule initial ε p d ts hbranch) hjp
      have hle : weightedCount flag j tree.root.forms + (ε.count : ℝ) / 2 +
          (if p = j then (d : ℝ) / 2 else 0) ≤ admissibleBound (ν + 5 - j) := by
        linarith only [hbound, hbase]
      exact hweight.trans hle
  · intro k Y _ _ g hg
    simpa only [hroot] using heval k Y g hg

end DesignPIR
