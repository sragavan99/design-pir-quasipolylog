import DesignPIR.Lib.DepirTwo.Nodes
import DesignPIR.Lib.MaskedTreeAlt.Construction
import DesignPIR.Lib.MaskedTreeAlt.Correct
import DesignPIR.Lib.MaskedTreeAlt.Private
import DesignPIR.Lib.Legacy.Proofs.cor_lagrange_tower
import DesignPIR.Lib.Legacy.Proofs.lem_block_summary
import DesignPIR.Lib.Legacy.Proofs.lem_child_task
import DesignPIR.Proofs.lem_joint_mask
import DesignPIR.Lib.Legacy.Proofs.lem_leaf_table
import DesignPIR.Lib.Legacy.Proofs.lem_tower
import DesignPIR.Lib.Legacy.Proofs.prop_truncation

namespace DesignPIR.Legacy

open DesignPIR.Lib.MaskedTreeAlt

theorem lem_depir_tree : Legacy.Statements.lem_depir_tree := by
  intro t n jStar ht hn hStar r J hJ T hLeaves hHeight
  have hNotLeaf : T ≠ .nil := by
    intro h
    subst T
    simp only [BinaryTree.numLeaves] at hLeaves
    omega
  have hPrivacy {s : ℕ} (leaves : Fin s ≃ Fin T.numLeaves)
      (P : PreprocessedPIRScheme n s) (hP : P.followsMaskedTree T leaves J jStar) :
      P.toPIRScheme.TPrivate t := by
    have h := follows_private hP
    rw [hLeaves, Nat.add_sub_cancel] at h
    exact h
  obtain ⟨nodes, hNodes⟩ := Lib.DepirTwo.nodeChoice_valid_exists
  have hExist (s : ℕ) (h : T.numLeaves = s) :
      ∃ (leaves : Fin s ≃ Fin T.numLeaves) (P : PreprocessedPIRScheme n s),
        P.followsMaskedTree T leaves J jStar ∧
        ∀ b : Fin s, ∃ k : Fin r, T.leafDepth (leaves b) = k.val + 1 ∧
          P.dlen b ≤ storageBound J jStar k.val := by
    subst s
    obtain ⟨P, hP, hStorage⟩ := root_execution_exists Legacy.cor_lagrange_tower Legacy.prop_truncation
      Legacy.lem_block_summary Legacy.lem_child_task Legacy.lem_leaf_table nodes hNodes hn hStar hJ T hNotLeaf hHeight
    exact ⟨Equiv.refl _, P, hP, hStorage⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨leaves, P, hP, hStorage⟩ := hExist _ hLeaves
    refine ⟨leaves, P, follows_correct lem_joint_mask Legacy.lem_tower hP, hPrivacy leaves P hP, hP,
      fun b => ?_⟩
    obtain ⟨k, hk, budget⟩ := follows_leaf_budget Legacy.cor_lagrange_tower Legacy.lem_child_task hP hHeight b
    obtain ⟨k', hk', hStorage⟩ := hStorage b
    have hEq : k' = k := Fin.ext (Nat.add_right_cancel (hk'.symm.trans hk))
    subst k'
    exact ⟨k, hk, budget.query, budget.answer, hStorage, budget.reads⟩
  · intro leaves P hP
    refine ⟨follows_correct lem_joint_mask Legacy.lem_tower hP, hPrivacy leaves P hP, fun b => ?_⟩
    obtain ⟨k, hk, budget⟩ := follows_leaf_budget Legacy.cor_lagrange_tower Legacy.lem_child_task hP hHeight b
    exact ⟨k, hk, budget.query, budget.answer, budget.storage, budget.reads⟩

end DesignPIR.Legacy
