import DesignPIR.Statements.RowPolyMore
import DesignPIR.Lib.RowPoly.Evaluation
import DesignPIR.Lib.RowPolySplit.Chain
import DesignPIR.Proofs.lem_chain_inv
import DesignPIR.Proofs.lem_leaf_bound
import DesignPIR.Proofs.lem_one_split

namespace DesignPIR

open Lib.RowPolySplit

theorem lem_split_tree : Statements.lem_split_tree := by
  classical
  intro V I _ _ _ _ flag ρ x L hL hb
  have hb₁ : (256 : ℝ) ^ (1 : ℕ) * L ≤ (Real.sqrt 2) ^ Module.finrank F2 V := by
    simpa only [pow_one] using hb
  let isLeafExpansion (δ : Difference V I) (leaves : List (Difference V I)) : Prop :=
    (∀ d ∈ leaves, d.count ≤ 1 ∧ ∀ j ≤ Module.finrank F2 V,
      (outsideCount flag j d.forms : ℝ) < 166 * L / (Real.sqrt 2) ^ j) ∧
    ∀ k (X : Type) [AddCommGroup X] [Module F2 X] (g : PointFunction V I X),
      point_degree_at_most k g → δ.apply g = Difference.listSum leaves g
  have htree (n : ℕ) : ∀ (r : ℕ) (chain : Fin (r + 1) → Difference V I),
      is_split_chain flag x ρ hL chain → (chain (Fin.last r)).count = n →
      ∃ leaves, isLeafExpansion (chain (Fin.last r)) leaves := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro r chain hchain hn
      let δ := chain (Fin.last r)
      by_cases hleaf : δ.count ≤ 1
      · refine ⟨[δ], fun d hd => ?_, fun k X _ _ g hg => ?_⟩
        · rw [List.mem_singleton] at hd
          subst d
          exact ⟨hleaf, lem_leaf_bound V I 1 le_rfl flag ρ x hL hb₁ r chain hchain hleaf⟩
        · simp only [Difference.listSum, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero, δ]
      · have hcount : 2 ≤ δ.count := by omega
        obtain ⟨hp, hpm, _, _, hout⟩ :=
          lem_chain_inv V I 1 le_rfl flag ρ x hL hb₁ r chain hchain (Fin.last r) hcount
        change 1 ≤ splitLevel L δ.count hL hcount at hp
        change splitLevel L δ.count hL hcount ≤ (Module.finrank F2 V : ℤ) - 7 at hpm
        let p := (splitLevel L δ.count hL hcount).toNat
        have hp₀ : 0 ≤ splitLevel L δ.count hL hcount := by omega
        have hpdim : p < Module.finrank F2 V := by dsimp only [p]; omega
        obtain ⟨μ, hμ, children, hsplit⟩ := lem_one_split V I (by omega) flag δ p hcount hpdim hout
        have hbelow_exists (d : Difference V I) (hd : d ∈ children) : ∃ leaves, isLeafExpansion d leaves := by
          have hdlt : d.count < n := by
            rw [← hn]
            exact split_child_count_lt hcount (hsplit.2 d hd).1
          have hchain' := is_split_chain_snoc hchain hp₀ hpdim hout hμ hsplit hd
          simpa only [Fin.snoc_last] using
            ih d.count hdlt (r + 1) (Fin.snoc chain d) hchain' (by rw [Fin.snoc_last])
        let below (d : Difference V I) : List (Difference V I) :=
          if hd : d ∈ children then Classical.choose (hbelow_exists d hd) else []
        have hbelow (d : Difference V I) (hd : d ∈ children) : isLeafExpansion d (below d) := by
          simpa only [below, dite_eq_left hd] using Classical.choose_spec (hbelow_exists d hd)
        refine ⟨children.flatMap below, ?_, ?_⟩
        · intro d hd
          obtain ⟨d', hd', hmem⟩ := List.mem_flatMap.mp hd
          exact (hbelow d' hd').1 d hmem
        · intro k X _ _ g hg
          change δ.apply g = _
          rw [hsplit.1 k X g hg, Difference.listSum, Difference.listSum, Lib.RowPoly.sum_list_flatMap]
          congr 1
          exact List.map_congr_left fun d hd => (hbelow d hd).2 k X g hg
  let root : Difference V I := ⟨x, 0, ρ⟩
  exact htree root.count 0 (fun _ => root) ⟨rfl, Fin.elim0⟩ rfl

end DesignPIR
