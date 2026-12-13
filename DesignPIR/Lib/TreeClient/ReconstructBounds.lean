import DesignPIR.Lib.TreeClient.ReconstructExecution
import DesignPIR.Lib.TreeClient.QueryBounds

namespace DesignPIR.Lib.TreeClient

open Cslib.WordRAM DesignPIR.WordRAM RamKit TreeBuild TreeServers

theorem packedAnswerLists_length_le {W J jStar C : ℕ} (T : ServerTree) (level : ℕ)
    (answers : Fin T.numLeaves → List F2) (hW : 0 < W)
    (hSized : AnswerListsSized J jStar T level answers)
    (hLevels : ∀ d, level ≤ d → d ≤ level + T.height → outputCount J jStar d ≤ C) :
    (packedAnswerLists W answers).length ≤ C * T.numLeaves := by
  induction T generalizing level with
  | nil =>
    have hLength : (answers (0 : Fin 1)).length = outputCount J jStar level := by
      simpa only [ServerTree.leafDepth, Nat.add_zero] using hSized (0 : Fin 1)
    erw [packedAnswerLists_leaf answers hLength, BinaryTree.numLeaves, Nat.mul_one]
    exact (length_pack_le hW _).trans (hLevels level le_rfl (by simp))
  | node label left right ihL ihR =>
    cases label
    have hL := le_max_left left.height right.height
    have hR := le_max_right left.height right.height
    simp only [BinaryTree.height] at hLevels
    have hl := ihL (level + 1) _ hSized.left (fun d ha hb => hLevels d (by omega) (by omega))
    have hr := ihR (level + 1) _ hSized.right (fun d ha hb => hLevels d (by omega) (by omega))
    erw [packedAnswerLists_node, List.length_append, BinaryTree.numLeaves, Nat.mul_add]
    exact Nat.add_le_add hl hr

theorem traverseAnswers_bounds {J jStar C : ℕ} (T : ServerTree) (level : ℕ)
    (hJ : 1 ≤ J) (hC : 1 ≤ C)
    (hLevels : ∀ d, level ≤ d → d ≤ level + T.height → outputCount J jStar d ≤ C) :
    traverseAnswersSpace J jStar T level ≤ 5 * C * descriptorCount T ∧
      traverseAnswersTime J jStar T level ≤ 112 * (2 ^ jStar * J ^ 2 * C) * descriptorCount T := by
  let B := 2 ^ jStar * J ^ 2
  let M := 112 * (B * C)
  have hB : 1 ≤ B := Nat.mul_pos Nat.one_le_two_pow (Nat.one_le_pow 2 J hJ)
  have hBC : 1 ≤ B * C := Nat.mul_pos hB hC
  have hBC' : C ≤ B * C := Nat.le_mul_of_pos_left _ hB
  have hBJ : 2 ^ jStar * J ≤ B := by
    exact Nat.mul_le_mul_left _ (by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hJ)
  induction T generalizing level with
  | nil =>
    have hOut := hLevels level le_rfl (by simp)
    simp only [traverseAnswersSpace, traverseAnswersTime, descriptorCount, Nat.mul_one]
    change outputCount J jStar level ≤ 5 * C ∧ 13 * outputCount J jStar level + 22 ≤ M
    dsimp only [M]
    omega
  | node label left right ihL ihR =>
    have hl := le_max_left left.height right.height
    have hr := le_max_right left.height right.height
    simp only [BinaryTree.height] at hLevels
    obtain ⟨hlS, hlT⟩ := ihL (level + 1) (fun d ha hb => hLevels d (by omega) (by omega))
    obtain ⟨hrS, hrT⟩ := ihR (level + 1) (fun d ha hb => hLevels d (by omega) (by omega))
    have hOut : outputCount J jStar (level + 1) ≤ C := hLevels _ (by omega) (by omega)
    have hNs : contractNodeSpace J jStar level ≤ 5 * C :=
      (contractNodeSpace_le hOut).trans (by omega)
    have hAmt : 24 * (2 ^ jStar * J) + 52 ≤ 76 * B := by omega
    have hNt : contractNodeTime J jStar level ≤ M := by
      refine (contractNodeTime_le hOut).trans
        ((Nat.add_le_add_right (Nat.mul_le_mul_right C hAmt) _).trans ?_)
      rw [Nat.mul_assoc]
      change 76 * (B * C) + 36 ≤ 112 * (B * C)
      omega
    constructor
    · simp only [traverseAnswersSpace, descriptorCount, Nat.mul_add, Nat.mul_one]
      omega
    · change _ ≤ M * _
      simp only [traverseAnswersTime, descriptorCount, Nat.mul_add, Nat.mul_one]
      change _ ≤ M * _ at hlT hrT
      omega

/-- The same absolute charge covers all arguments of the reconstruction program. -/
theorem reconstruct_time_le {n t jStar : ℕ} (cfg : Configuration jStar) (hn : 2 ≤ n) (ht : 2 ≤ t)
    (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) :
    clientInitTime n (tree t) jStar + reconstructInitializedTime (firstTreeStage n) jStar (tree t) + 1 ≤
      clientTime 800 jStar (scheme cfg n t hn ht hJ) := by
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
  have hAns := (traverseAnswers_bounds (jStar := jStar) (C := C) (tree t) 0 hJ₁ hC
    (fun d _ hd => (level_lengths_le_comm cfg hn ht hJ (by simpa only [Nat.zero_add] using hd)).2)).2
  rw [descriptorCount_eq, tree_numNodes] at hTrav hAns
  change traverseTargetsTime J jStar (tree t) 0 ≤ 95 * (B * C) * (2 * t + 1) at hTrav
  change traverseAnswersTime J jStar (tree t) 0 ≤ 112 * (B * C) * (2 * t + 1) at hAns
  rw [Nat.mul_add, Nat.mul_one, show 95 * (B * C) * (2 * t) = 190 * (t * B * C) by ring] at hTrav
  rw [Nat.mul_add, Nat.mul_one, show 112 * (B * C) * (2 * t) = 224 * (t * B * C) by ring] at hAns
  rw [show 74 * B * t = 74 * (t * B) by ring] at hInit
  have hBound : clientInitTime n (tree t) jStar + reconstructInitializedTime J jStar (tree t) + 1 ≤
      800 * (t * B * C) := by
    unfold clientInitTime reconstructInitializedTime
    change TwoClient.stageSteps n + clientSetupTime J jStar (tree t) + 13 * seedLength J jStar (tree t) 0 +
      7 * lagrangeWidth J + 43 + (traverseTargetsTime J jStar (tree t) 0 +
        traverseAnswersTime J jStar (tree t) 0 + 6) + 1 ≤ 800 * (t * B * C)
    omega
  refine hBound.trans (Nat.le_floor ?_)
  change ((800 * (t * B * C) : ℕ) : ℝ) ≤ _
  push_cast
  simp only [B, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring_nf
  exact le_rfl

end DesignPIR.Lib.TreeClient
