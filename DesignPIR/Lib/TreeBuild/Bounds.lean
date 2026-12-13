import DesignPIR.Lib.TreeServers.LengthBounds

/-! Compare actual masked-coordinate and seed lengths with the communication budget. -/

namespace DesignPIR.Lib.TreeBuild

open Finset

/-- Count capped subsets by increasing lists padded with a distinguished position. -/
theorem maskLength_le (N cap : ℕ) : TreeClient.maskLength N cap ≤ (1 + N) ^ cap := by
  classical
  let rename : MaskCoordinate (Fin N) 1 cap ≃ (cappedDictionary (X := Fin N) cap) :=
    Equiv.subtypeEquiv (Equiv.refl _) (by simp [cappedDictionary])
  have hCount := (Fintype.card_congr rename).trans (Fintype.card_coe _)
  have hMask : TreeClient.maskLength N cap = (cappedDictionary (X := Fin N) cap).card := by
    simpa only [Nat.one_mul] using (TreeClient.maskLength_eq_card N 1 cap).trans hCount
  rw [hMask, Nat.add_comm]
  exact Lagrange.card_capped_dictionary_le N cap

/-- Actual target and output lengths fit the uniform bounds at every depth. -/
theorem level_lengths_le (J jStar : ℕ) : ∀ level,
    targetLength J jStar level ≤ (depirLevelBounds J jStar level).targetLength ∧
    outputCount J jStar level ≤ (depirLevelBounds J jStar level).outputCount
  | 0 => ⟨le_rfl, le_rfl⟩
  | level + 1 => by
    obtain ⟨hTarget, hOutput⟩ := level_lengths_le J jStar level
    have hmask (cap K : ℕ) (hk : cap ≤ K) :
        TreeClient.maskLength (targetLength J jStar level) (selectorDegree jStar level * cap) ≤
          (1 + (depirLevelBounds J jStar level).targetLength) ^ (2 ^ jStar * K) :=
      (maskLength_le _ _).trans
        ((Nat.pow_le_pow_left (Nat.add_le_add_left hTarget 1) _).trans
          (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul (selectorDegree_le _ _) hk)))
    have hJ : J - level * jStar ≤ J := Nat.sub_le _ _
    have hCap : lagrangeQueryCap (J - level * jStar) ≤ lagrangeQueryCap J :=
      Nat.add_le_add_left (Nat.choose_le_choose 2 hJ) 1
    exact ⟨hmask _ _ hCap, Nat.mul_le_mul hOutput (hmask _ _ hJ)⟩

/-- The seed holds one mask per internal node, each of size at most communication. -/
theorem scheme_seedLength_le_mul_comm {n t jStar : ℕ} (cfg : Configuration jStar)
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) :
    let P := scheme cfg n t hn ht hJ
    P.slen ≤ t * P.toPIRScheme.comm := by
  dsimp only
  let P := scheme cfg n t hn ht hJ
  let J := firstTreeStage n
  let depths := TreeServers.internalDepths (tree t) 0
  have hnNodes := (tree t).numLeaves_eq_numNodes_succ
  rw [tree_numLeaves] at hnNodes
  have hNodes : (tree t).numNodes = t := by omega
  have hMask (q : ℕ) (hq : q ∈ depths.map (fun d => targetLength J jStar (d + 1))) :
      q ≤ P.toPIRScheme.comm := by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hq
    have h := TreeServers.internal_depth_lt (tree t) 0 d hd
    rw [Nat.zero_add] at h
    exact (TreeServers.level_lengths_le_comm cfg hn ht hJ h).1
  rw [scheme_seedLength cfg hn ht hJ, TreeServers.seed_length_eq_sum_depths]
  calc
    _ ≤ (depths.map (fun d => targetLength J jStar (d + 1))).length • P.toPIRScheme.comm :=
      List.sum_le_length_nsmul _ _ hMask
    _ = _ := by
      rw [List.length_map, TreeServers.internal_depths_length, nsmul_eq_mul, hNodes]
      rfl

/-- The communication estimate of the paper applies directly to the computed lengths. -/
theorem scheme_comm_le (hcounts : Statements.lem_depir_counts) {n t jStar : ℕ}
    (cfg : Configuration jStar) (hn : 4 ≤ n) (ht : 2 ≤ t)
    (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) :
    let r := Nat.clog 2 (t + 1)
    let P := scheme cfg n t (by omega) ht hJ
    (P.toPIRScheme.comm : ℝ) ≤
      (2 : ℝ) ^ (DepirT.commCoefficient r jStar * loglog n ^ (2 * r + 1)) := by
  have hn₂ : 2 ≤ n := by omega
  refine DepirT.comm_le_of_leaf_bounds hcounts hn cfg.cutoff_pos (scheme cfg n t hn₂ ht hJ) hJ fun b => ?_
  let depth := (tree t).leafDepth (leaves t b)
  have hDepth : depth ≤ Nat.clog 2 (t + 1) :=
    (TreeServers.leaf_depth_le_height _ _).trans (tree_height_le t)
  exact ⟨depth, hDepth,
    (scheme_queryLength cfg hn₂ ht hJ b).le.trans (level_lengths_le _ _ _).1,
    (scheme_answerLength cfg hn₂ ht hJ b).le.trans (level_lengths_le _ _ _).2⟩

end DesignPIR.Lib.TreeBuild
