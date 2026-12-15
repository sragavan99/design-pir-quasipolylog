import DesignPIR.Lib.RTree.Bounds
import DesignPIR.Lib.RTree.Construction
import DesignPIR.Lib.RTree.Correct
import DesignPIR.Lib.RTree.Private
import DesignPIR.Proofs.cor_lagrange_tower
import DesignPIR.Proofs.lem_block_summary
import DesignPIR.Proofs.lem_child_task
import DesignPIR.Proofs.lem_joint_mask
import DesignPIR.Proofs.lem_leaf_table
import DesignPIR.Proofs.lem_tower
import DesignPIR.Proofs.prop_truncation

namespace DesignPIR

open Lib.RTree

theorem lem_depir_tree : Statements.lem_depir_tree := by
  intro choices nodes t n jStar order basis ht hn hStar r J hJ T hLeaves hHeight padding
  have hNotLeaf : T ≠ .nil := by
    intro h
    subst T
    simp only [BinaryTree.numLeaves] at hLeaves
    omega
  have hPrivacy {leaves : Fin (t + 1) ≃ Fin T.numLeaves}
      {P : CommonPreprocessedPIRScheme n (t + 1)}
      {L : LeafTableLayout n (t + 1)} {hLen : P.dlen = L.storageLength}
      (hP : P.FollowsMaskedTreeWithLetters choices nodes T leaves J jStar order basis padding L hLen) :
      P.toPIRScheme.TPrivate t := by
    have h := follows_private hP
    rw [hLeaves, Nat.add_sub_cancel] at h
    exact h
  refine ⟨?_, ?_⟩
  · intro hNodes leaves
    obtain ⟨P, L, hLen, hP, hStorage⟩ := root_execution_exists cor_lagrange_tower prop_truncation
      lem_block_summary lem_child_task lem_leaf_table choices nodes hNodes order basis hn hStar hJ
      T hNotLeaf hHeight leaves padding
    refine ⟨P, L, hLen, follows_correct lem_joint_mask lem_tower hP, hPrivacy hP, hP,
      fun b => ?_⟩
    obtain ⟨k, hk, hQuery, hAnswer, -, hReads⟩ :=
      follows_leaf_budget cor_lagrange_tower lem_child_task hP hHeight b
    obtain ⟨k', hk', hSize⟩ := hStorage b
    have hIndex : k' = k := Fin.ext (Nat.add_right_cancel (hk'.symm.trans hk))
    subst k'
    exact ⟨k, hk, hQuery, hAnswer, hSize, hReads⟩
  · intro leaves P L hLen hP
    exact ⟨follows_correct lem_joint_mask lem_tower hP, hPrivacy hP,
      follows_leaf_budget cor_lagrange_tower lem_child_task hP hHeight⟩

end DesignPIR
