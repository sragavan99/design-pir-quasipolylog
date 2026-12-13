import DesignPIR.Statements.Depir
import DesignPIR.Lib.DepirT.Assembly
import DesignPIR.Lib.DepirTwo.Nodes
import DesignPIR.Lib.MaskedTreeAlt.Construction
import DesignPIR.Proofs.cor_lagrange_tower
import DesignPIR.Proofs.def_tree_data_claim
import DesignPIR.Proofs.lem_block_summary
import DesignPIR.Proofs.lem_child_task
import DesignPIR.Proofs.lem_depir_counts
import DesignPIR.Proofs.lem_depir_tree
import DesignPIR.Proofs.lem_leaf_table
import DesignPIR.Proofs.prop_truncation
import DesignPIR.Proofs.thm_depir_two_probes

namespace DesignPIR

open Filter Lib.DepirT

theorem thm_depir_t_probes : Statements.thm_depir_t_probes := by
  intro t ht ε hε
  by_cases h : t = 1
  · subst t
    obtain ⟨_, C, hTwo⟩ := thm_depir_two_probes
    obtain ⟨α, Ks, Ka, n₀, _, _, hTwo⟩ :=
      hTwo (min 1 ε) (lt_min one_pos hε) (min_le_left _ _)
    refine ⟨α, C + 1, Ks, max Ka 0, max 4 n₀, by omega, ?_⟩
    intro n hn
    obtain ⟨P, hP⟩ := hTwo n ((le_max_right _ _).trans hn)
    exact ⟨P, depirTConclusion_of_two ((le_max_left _ _).trans hn) P (min_le_right _ _) hP⟩
  have ht' : 2 ≤ t := by omega
  let r := Nat.clog 2 (t + 1)
  let η := min 1 ε / 8
  have hη : 0 < η := by unfold η; exact div_pos (lt_min one_pos hε) (by norm_num)
  have hη₁ : η ≤ 1 := by unfold η; linarith only [min_le_left (1 : ℝ) ε]
  have hηε : η + η ≤ ε := by unfold η; linarith only [min_le_right (1 : ℝ) ε, hε]
  obtain ⟨jStar, hj, hcomponent⟩ := exists_truncation_stage r hη
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (eventually_tree_stage_bounds r jStar hη)
  obtain ⟨T, hNotLeaf, hT, hheight⟩ := def_tree_data_claim (t + 1) (by omega)
  obtain ⟨nodes, hNodes⟩ := Lib.DepirTwo.nodeChoice_valid_exists
  let α := storageExponent r jStar
  refine ⟨α, commCoefficient r jStar, (2 : ℝ) ^ α, 2, max 4 n₀, by omega, ?_⟩
  intro n hn
  obtain ⟨h4, hStage, houtput⟩ := hn₀ n ((le_max_right _ _).trans hn)
  have hExists (s : ℕ) (hLeaves : T.numLeaves = s) :
      ∃ (leaves : Fin s ≃ Fin T.numLeaves) (P : PreprocessedPIRScheme n s),
        P.followsMaskedTree T leaves (firstTreeStage n) jStar ∧
        ∀ b : Fin s, ∃ ℓ : Fin r, T.leafDepth (leaves b) = ℓ.val + 1 ∧
          P.dlen b ≤ Lib.MaskedTreeAlt.storageBound (firstTreeStage n) jStar ℓ.val := by
    subst s
    obtain ⟨P, hfollows, hstorage⟩ := Lib.MaskedTreeAlt.root_execution_exists
      cor_lagrange_tower prop_truncation lem_block_summary lem_child_task lem_leaf_table
      nodes hNodes (by omega) hj hStage T hNotLeaf hheight
    exact ⟨Equiv.refl _, P, hfollows, hstorage⟩
  obtain ⟨leaves, P, hfollows, hstorage⟩ := hExists _ hT
  refine ⟨P, depirTConclusion_of_followsMaskedTree lem_depir_tree lem_depir_counts ht' h4 hj
    hη.le hη₁ hηε T hT leaves P hheight hStage hcomponent houtput hfollows ?_⟩
  intro b ℓ hdepth
  obtain ⟨ℓ', hdepth', hb⟩ := hstorage b
  have hEq : ℓ' = ℓ := Fin.ext (Nat.add_right_cancel (hdepth'.symm.trans hdepth))
  subst ℓ'
  exact hb

end DesignPIR
