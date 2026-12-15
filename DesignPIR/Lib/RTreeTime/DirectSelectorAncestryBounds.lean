import DesignPIR.Lib.RTreeTime.DirectSelectorAncestry
import DesignPIR.Lib.RTreeTime.DirectWideAdmission

/-! The canonical admission bounds for the direct selector ancestry. -/

namespace DesignPIR.Lib.RTreeTime

set_option autoImplicit false

open Cslib.WordRAM RTimingFacts TreeBuild TreeServers

/-- Direct leaf admission provides the word and scratch bounds at each selector depth. -/
theorem DirectWideAdmission.selector_ancestry_bounds {n t jStar W L T : ℕ}
    {b : Fin (t + 1)} (h : DirectWideAdmission n t jStar W L T b) (ht : 2 ≤ t) :
    DirectSelectorAncestryBounds n jStar W L
      (answerLeafScratchBase .direct W n jStar (serverLeafLevel t b))
      (Nat.clog 2 (t + 1)) (serverLeafLevel t b) := by
  have hCutoff : jStar ≤ firstTreeStage n :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos (serverLeafLevel t b))).trans h.setup.stage
  have hField : stageFieldDegree jStar < W :=
    (Nat.mul_le_mul_left 4 (Nat.succ_le_succ hCutoff)).trans_lt h.field
  have hCaps : Fits W ((firstTreeStage n + 1) ^ 2) :=
    (h.setup.levels 0 (Nat.zero_le _)).caps.of_le (Nat.le_mul_of_pos_left _ (by omega))
  refine ⟨(server_leaf_level_lt_clog ht b).le, hField, h.room.root, hCaps, h.scratch, h.frontier, ?_⟩
  have hHeight : serverLeafLevel t b < (tree t).height := by
    have hLeaf := leaf_depth_le_height (tree t) (leaves t b)
    rw [tree_leafDepth ht b] at hLeaf
    exact hLeaf
  intro d hd
  have hDepth : d + 1 < (tree t).height := (Nat.succ_le_of_lt hd).trans_lt hHeight
  simpa only [selectorDegree, Nat.succ_ne_zero, ite_false] using
    (h.room.child (d + 1) (Nat.succ_pos _) hDepth).2

end DesignPIR.Lib.RTreeTime
