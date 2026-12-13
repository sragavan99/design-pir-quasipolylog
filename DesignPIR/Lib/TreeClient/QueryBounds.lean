import DesignPIR.Lib.TreeClient.QueryExecution
import DesignPIR.Lib.TreeClient.TraversalBounds
import DesignPIR.Lib.TreeBuild.ClientInit
import DesignPIR.Lib.TreeClient.Assembly

namespace DesignPIR.Lib.TreeClient

open Cslib.WordRAM DesignPIR.WordRAM RamKit TreeBuild TreeServers

/-- The output length and packing cost are linear in the sum of the maximal leaf sizes. -/
theorem packedQuery_bounds {W J jStar C : ℕ} (T : ServerTree) (level : ℕ)
    (target : Bits (targetLength J jStar level)) (seed : Bits (seedLength J jStar T level))
    (hW : 0 < W) (hC : 1 ≤ C)
    (hLevels : ∀ d, level ≤ d → d ≤ level + T.height → targetLength J jStar d ≤ C) :
    (packedTreeQuery W J jStar T level target seed).length ≤ C * T.numLeaves ∧
      packTreeQueryTime J jStar T level ≤ 53 * C * T.numLeaves := by
  induction T generalizing level with
  | nil =>
    have hN := hLevels level le_rfl (by simp)
    exact ⟨(length_pack_le hW target).trans (by simpa only [BinaryTree.numLeaves, Nat.mul_one] using hN),
      by simp only [packTreeQueryTime, BinaryTree.numLeaves, Nat.mul_one]; omega⟩
  | node label left right ihL ihR =>
    cases label
    let split := splitTargetSeed left right seed
    have hl := le_max_left left.height right.height
    have hr := le_max_right left.height right.height
    simp only [BinaryTree.height] at hLevels
    obtain ⟨hlL, hlT⟩ := ihL (level + 1) split.1 split.2.1
      (fun d ha hb => hLevels d (by omega) (by omega))
    obtain ⟨hrL, hrT⟩ := ihR (level + 1) (rightTarget target split.1) split.2.2
      (fun d ha hb => hLevels d (by omega) (by omega))
    constructor
    · change ((packedTreeQuery W J jStar left (level + 1) split.1 split.2.1) ++
          (packedTreeQuery W J jStar right (level + 1) (rightTarget target split.1) split.2.2)).length ≤
          C * (left.numLeaves + right.numLeaves)
      simp only [List.length_append, Nat.mul_add]
      omega
    · simp only [packTreeQueryTime, BinaryTree.numLeaves, Nat.mul_add]
      omega

/-- Initialization plus a query uses the absolute allowance in terms of the same scheme's
communication and stage. -/
theorem query_time_le {n t jStar : ℕ} (cfg : Configuration jStar) (hn : 2 ≤ n) (ht : 2 ≤ t)
    (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) :
    clientInitTime n (tree t) jStar + queryInitializedTime (firstTreeStage n) jStar (tree t) + 1 ≤
      clientTime 600 jStar (scheme cfg n t hn ht hJ) := by
  let J := firstTreeStage n
  let C := (scheme cfg n t hn ht hJ).toPIRScheme.comm
  let B := 2 ^ jStar * J ^ 2
  have hJ₁ : 1 ≤ J := by omega
  have hC : 1 ≤ C := (output_count_pos J jStar 0).trans
    (level_lengths_le_comm cfg hn ht hJ (level := 0) (Nat.zero_le _)).2
  have hB : 1 ≤ B := Nat.mul_pos Nat.one_le_two_pow (Nat.one_le_pow 2 J hJ₁)
  have hCt : C ≤ t * B * C := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) hB)
  have hBt : t * B ≤ t * B * C := Nat.le_mul_of_pos_right _ hC
  have hTC : t * C ≤ t * B * C :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hB)
  have hBCT : B * C ≤ t * B * C := calc
    B * C ≤ t * (B * C) := Nat.le_mul_of_pos_left _ (by omega)
    _ = t * B * C := (Nat.mul_assoc ..).symm
  have hOne : 1 ≤ t * B * C := hC.trans hCt
  have hN : lagrangeWidth J ≤ C :=
    (level_lengths_le_comm cfg hn ht hJ (level := 0) (Nat.zero_le _)).1
  have hS : seedLength J jStar (tree t) 0 ≤ t * C := by
    rw [← scheme_seedLength cfg hn ht hJ]
    exact scheme_seedLength_le_mul_comm cfg hn ht hJ
  have hStage := stage_steps_le_comm cfg hn ht hJ
  change TwoClient.stageSteps n ≤ 25 * C at hStage
  have hInit := (clientSetupTime_le (jStar := jStar) (tree t) hJ₁).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left (74 * B) (tree_height_le_numNodes t)) 1)
  have hTrav := (traverseTargets_bounds (jStar := jStar) (C := C) (tree t) 0 hJ₁ hC
    (fun d _ hd => (level_lengths_le_comm cfg hn ht hJ (by simpa only [Nat.zero_add] using hd)).1)).2
  have hP : packTreeQueryTime J jStar (tree t) 0 ≤ 53 * C * (tree t).numLeaves :=
    (packedQuery_bounds (W := 1) (tree t) 0 (record n ⟨0, by omega⟩) (fun _ => 0)
      (by decide) hC (fun d _ hd =>
        (level_lengths_le_comm cfg hn ht hJ (by simpa only [Nat.zero_add] using hd)).1)).2
  rw [descriptorCount_eq, tree_numNodes] at hTrav
  rw [tree_numLeaves] at hP
  change traverseTargetsTime J jStar (tree t) 0 ≤ 95 * (B * C) * (2 * t + 1) at hTrav
  rw [Nat.mul_add, Nat.mul_one, show 95 * (B * C) * (2 * t) = 190 * (t * B * C) by ring] at hTrav
  rw [Nat.mul_add, Nat.mul_one, show 53 * C * t = 53 * (t * C) by ring] at hP
  rw [show 74 * B * t = 74 * (t * B) by ring] at hInit
  have hBound : clientInitTime n (tree t) jStar + queryInitializedTime J jStar (tree t) + 1 ≤
      600 * (t * B * C) := by
    unfold clientInitTime queryInitializedTime
    change TwoClient.stageSteps n + clientSetupTime J jStar (tree t) + 13 * seedLength J jStar (tree t) 0 +
      7 * lagrangeWidth J + 43 + (traverseTargetsTime J jStar (tree t) 0 +
        packTreeQueryTime J jStar (tree t) 0 + 6) + 1 ≤ 600 * (t * B * C)
    omega
  refine hBound.trans (Nat.le_floor ?_)
  change ((600 * (t * B * C) : ℕ) : ℝ) ≤ _
  push_cast
  simp only [B, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring_nf
  exact le_rfl

end DesignPIR.Lib.TreeClient
