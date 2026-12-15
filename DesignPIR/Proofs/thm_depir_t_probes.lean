import DesignPIR.Proofs.thm_depir_two_probes
import DesignPIR.Proofs.lem_depir_counts
import DesignPIR.Lib.RProbes.Two
import DesignPIR.Lib.RProbes.Tree

namespace DesignPIR

open Lib

theorem thm_depir_t_probes : Statements.thm_depir_t_probes := by
  intro t ht ε hε
  by_cases h : t = 1
  · subst t
    obtain ⟨_, C, hTwo⟩ := thm_depir_two_probes
    obtain ⟨α, Ks, Ka, n₀, _, _, hTwo⟩ :=
      hTwo (min 1 ε) (lt_min one_pos hε) (min_le_left _ _)
    refine ⟨α, C + 1, Ks, max Ka 0, max 4 n₀, by omega, fun n hn => ?_⟩
    obtain ⟨P, hP⟩ := hTwo n (le_of_max_le_right hn)
    exact ⟨P, RProbes.depirTConclusion_of_two (le_of_max_le_left hn) (min_le_right _ _) hP,
      fun ht' => by omega⟩
  · have ht₂ : 2 ≤ t := by omega
    let r := Nat.clog 2 (t + 1)
    let jStar := TreeBuild.leastStage t ε hε
    let α := DepirT.storageExponent r jStar
    obtain ⟨n₀, hn₀, hP⟩ := RProbes.tree_probe_bounds lem_depir_counts ht₂ hε
    refine ⟨α, DepirT.commCoefficient r jStar, ((t + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ α), 2,
      n₀, by omega, fun n hn => ?_⟩
    obtain ⟨hn₂, hJ, hConclusion, hLeaf⟩ := hP n hn
    let hStar := TreeBuild.leastStage_pos t ε hε
    exact ⟨RTimingFacts.TREE n t jStar hn₂ ht₂ hStar hJ, hConclusion,
      fun _ => ⟨RTimingFacts.treeLayout n t jStar hn₂ ht₂ hStar hJ, hLeaf⟩⟩

end DesignPIR
