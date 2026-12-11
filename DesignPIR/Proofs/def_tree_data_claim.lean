import DesignPIR.Statements.TPrivate

namespace DesignPIR

theorem def_tree_data_claim : Statements.def_tree_data_claim := by
  have build : ∀ d s : ℕ, 1 ≤ s → s ≤ 2 ^ d →
      ∃ T : ServerTree, T.numLeaves = s ∧ T.height ≤ d := by
    intro d
    induction d with
    | zero =>
        intro s hs hcap
        have hs' : s = 1 := by simpa using (le_antisymm hcap hs)
        exact ⟨.nil, hs'.symm, Nat.zero_le _⟩
    | succ d ih =>
        intro s hs hcap
        by_cases h : s = 1
        · exact ⟨.nil, h.symm, Nat.zero_le _⟩
        · rw [pow_succ] at hcap
          obtain ⟨left, hl, hld⟩ := ih (s / 2) (by omega) (by omega)
          obtain ⟨right, hr, hrd⟩ := ih ((s + 1) / 2) (by omega) (by omega)
          refine ⟨.node () left right, ?_, ?_⟩
          · change left.numLeaves + right.numLeaves = s
            omega
          · change max left.height right.height + 1 ≤ d + 1
            exact Nat.succ_le_succ (max_le hld hrd)
  intro s hs
  obtain ⟨T, hleaves, hheight⟩ := build (Nat.clog 2 s) s (by omega)
    (Nat.le_pow_clog (by decide) s)
  refine ⟨T, ?_, hleaves, hheight⟩
  rintro rfl
  change 1 = s at hleaves
  omega

end DesignPIR
