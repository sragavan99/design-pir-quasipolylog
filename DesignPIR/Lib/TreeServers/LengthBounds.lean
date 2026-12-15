import DesignPIR.Lib.TreeBuild.Scheme
import DesignPIR.Lib.TreeServers.LengthTable
import DesignPIR.Lib.TwoClient.Stage

/-! Exact seed weights and numerical bounds for the full lengths program. -/

namespace DesignPIR.Lib.TreeServers

open TreeBuild Finset Filter

/-- Internal node depths in preorder. -/
def internalDepths : ServerTree → ℕ → List ℕ
  | .nil, _ => []
  | .node _ left right, level =>
    level :: (internalDepths left (level + 1) ++ internalDepths right (level + 1))

theorem internal_depths_length (T : ServerTree) (level : ℕ) :
    (internalDepths T level).length = T.numNodes := by
  induction T generalizing level with
  | nil => rfl
  | node a left right ihL ihR => simp [internalDepths, BinaryTree.numNodes, ihL, ihR]

theorem internal_depth_lt (T : ServerTree) (level depth : ℕ) (hd : depth ∈ internalDepths T level) :
    depth < level + T.height := by
  induction T generalizing level with
  | nil => simp [internalDepths] at hd
  | node a left right ihL ihR =>
    simp only [internalDepths, List.mem_cons, List.mem_append] at hd
    rw [BinaryTree.height]
    obtain rfl | hd | hd := hd
    · omega
    · have := ihL _ hd
      have := le_max_left left.height right.height
      omega
    · have := ihR _ hd
      have := le_max_right left.height right.height
      omega

/-- Number of internal nodes at each depth. These constants are stored in the program. -/
def depthWeights (T : ServerTree) : List ℕ :=
  List.ofFn fun i : Fin T.height => (internalDepths T 0).count i.val

@[simp] theorem depth_weights_length (T : ServerTree) : (depthWeights T).length = T.height := by
  simp [depthWeights]

theorem seed_length_eq_sum_depths (J jStar : ℕ) (T : ServerTree) (level : ℕ) :
    seedLength J jStar T level =
      ((internalDepths T level).map fun depth => targetLength J jStar (depth + 1)).sum := by
  induction T generalizing level with
  | nil => rfl
  | node a left right ihL ihR =>
    simp only [seedLength, internalDepths, List.map_cons, List.map_append, List.sum_cons,
      List.sum_append, ihL, ihR]

private theorem weighted_seed_ofFn (J jStar level : ℕ) {h : ℕ} (weights : Fin h → ℕ) :
    weightedSeed J jStar (List.ofFn weights) level =
      ∑ i, weights i * targetLength J jStar (level + i.val + 1) := by
  induction h generalizing level with
  | zero => simp [weightedSeed, List.ofFn_zero]
  | succ h ih =>
    rw [List.ofFn_succ, weightedSeed, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ, Nat.add_right_comm level 1, Nat.add_assoc]

private theorem sum_depth_counts {h : ℕ} (depths : List ℕ)
    (hdepths : ∀ k ∈ depths, k < h) (f : ℕ → ℕ) :
    (∑ i : Fin h, depths.count i.val * f i.val) = (depths.map f).sum := by
  induction depths with
  | nil => simp
  | cons depth depths ih =>
    have hd : depth < h := hdepths depth (by simp)
    simp only [List.count_cons, Nat.add_mul, sum_add_distrib, List.map_cons, List.sum_cons,
      ih (fun k hk => hdepths k (List.mem_cons_of_mem _ hk))]
    rw [Nat.add_comm]
    congr 1
    rw [sum_eq_single_of_mem (⟨depth, hd⟩ : Fin h) (mem_univ _)]
    · simp
    · intro b _ hb
      have hne : depth ≠ b.val := fun hh => hb (Fin.ext hh.symm)
      simp [hne]

/-- The internal-node weights give exactly the stored scheme's seed length. -/
theorem weighted_seed_eq_seed_length (J jStar : ℕ) (T : ServerTree) :
    weightedSeed J jStar (depthWeights T) 0 = seedLength J jStar T 0 := by
  rw [depthWeights, weighted_seed_ofFn, seed_length_eq_sum_depths]
  simp only [Nat.zero_add]
  exact sum_depth_counts (h := T.height) _
    (fun k hk => by simpa only [Nat.zero_add] using internal_depth_lt T 0 k hk)
    (fun depth => targetLength J jStar (depth + 1))

theorem leaf_depth_le_height (T : ServerTree) (b : Fin T.numLeaves) : T.leafDepth b ≤ T.height := by
  induction T with
  | nil => simp [ServerTree.leafDepth, BinaryTree.height]
  | node a left right ihL ihR =>
    induction b using Fin.addCases with
    | left b =>
      have hb : ServerTree.leafDepth (.node a left right) (Fin.castAdd right.numLeaves b) =
          ServerTree.leafDepth left b + 1 := Fin.addCases_left b
      rw [hb, BinaryTree.height]
      exact Nat.succ_le_succ ((ihL b).trans (le_max_left _ _))
    | right b =>
      have hb : ServerTree.leafDepth (.node a left right) (Fin.natAdd left.numLeaves b) =
          ServerTree.leafDepth right b + 1 := Fin.addCases_right b
      rw [hb, BinaryTree.height]
      exact Nat.succ_le_succ ((ihR b).trans (le_max_right _ _))

private theorem exists_leaf_depth_eq_height (T : ServerTree) :
    ∃ b : Fin T.numLeaves, T.leafDepth b = T.height := by
  induction T with
  | nil => exact ⟨⟨0, by decide⟩, rfl⟩
  | node a left right ihL ihR =>
    by_cases h : left.height ≤ right.height
    · obtain ⟨b, hb⟩ := ihR
      refine ⟨Fin.natAdd _ b, ?_⟩
      have hd : ServerTree.leafDepth (.node a left right) (Fin.natAdd left.numLeaves b) =
          ServerTree.leafDepth right b + 1 := Fin.addCases_right b
      rw [hd, BinaryTree.height, max_eq_right h, hb]
    · obtain ⟨b, hb⟩ := ihL
      refine ⟨Fin.castAdd _ b, ?_⟩
      have hd : ServerTree.leafDepth (.node a left right) (Fin.castAdd right.numLeaves b) =
          ServerTree.leafDepth left b + 1 := Fin.addCases_left b
      rw [hd, BinaryTree.height, max_eq_left (Nat.le_of_not_ge h), hb]

private theorem mask_length_pos (N cap : ℕ) : 1 ≤ TreeClient.maskLength N cap := by
  simpa only [TreeClient.maskLength, Nat.choose_zero_right] using
    (Finset.single_le_sum (f := N.choose) (s := range (min N cap + 1))
      (fun _ _ => Nat.zero_le _) (a := 0) (mem_range.2 (Nat.succ_pos _)))

private theorem ground_size_le_mask_length (N cap : ℕ) (hcap : 1 ≤ cap) :
    N ≤ TreeClient.maskLength N cap := by
  obtain rfl | hN := Nat.eq_zero_or_pos N
  · exact Nat.zero_le _
  · simpa only [TreeClient.maskLength, Nat.choose_one_right] using
      (Finset.single_le_sum (f := N.choose) (s := range (min N cap + 1))
        (fun _ _ => Nat.zero_le _) (a := 1) (mem_range.2 (Nat.succ_le_succ (le_min hN hcap))))

theorem target_length_mono (J jStar : ℕ) : Monotone (targetLength J jStar) :=
  monotone_nat_of_le_succ fun level => ground_size_le_mask_length _ _
    (Nat.mul_pos (selectorDegree_pos ..) (by unfold lagrangeQueryCap; omega))

theorem output_count_pos (J jStar level : ℕ) : 1 ≤ outputCount J jStar level := by
  induction level with
  | zero => rfl
  | succ level ih =>
    exact Nat.mul_pos ih (mask_length_pos ..)

theorem output_count_mono (J jStar : ℕ) : Monotone (outputCount J jStar) :=
  monotone_nat_of_le_succ fun _ => Nat.le_mul_of_pos_right _ (mask_length_pos ..)

private theorem le_comm_of_leaf {n s : ℕ} (P : PreprocessedPIRScheme n s) (b : Fin s) :
    P.qlen b + P.alen b ≤ P.toPIRScheme.comm := by
  change P.qlen b + P.alen b ≤ ∑ b, (P.qlen b + P.alen b)
  exact Finset.single_le_sum (f := fun b => P.qlen b + P.alen b)
    (fun _ _ => Nat.zero_le _) (mem_univ b)

/-- At every depth at most the tree height, both transmitted dimensions are at most
communication, using a leaf at maximum depth. -/
theorem level_lengths_le_comm {n t jStar level : ℕ} (cfg : Configuration jStar)
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (hlevel : level ≤ (tree t).height) :
    let J := firstTreeStage n
    let P := scheme cfg n t hn ht hJ
    targetLength J jStar level ≤ P.toPIRScheme.comm ∧ outputCount J jStar level ≤ P.toPIRScheme.comm := by
  obtain ⟨l, hl⟩ := exists_leaf_depth_eq_height (tree t)
  let b := (leaves t).symm l
  let P := scheme cfg n t hn ht hJ
  have hb : (tree t).leafDepth (leaves t b) = (tree t).height := by
    simpa only [b, Equiv.apply_symm_apply] using hl
  have hq := scheme_queryLength cfg hn ht hJ b
  have ha := scheme_answerLength cfg hn ht hJ b
  rw [hb] at hq ha
  refine ⟨(target_length_mono _ _ hlevel).trans ?_, (output_count_mono _ _ hlevel).trans ?_⟩
  · rw [← hq]
    exact (Nat.le_add_right _ _).trans (le_comm_of_leaf P b)
  · rw [← ha]
    exact (Nat.le_add_left _ _).trans (le_comm_of_leaf P b)

/-- The tree's communication eventually fits below the original database length. -/
theorem eventually_comm_le_database (htree : Legacy.Statements.lem_depir_tree)
    (hcounts : Statements.lem_depir_counts) {t jStar : ℕ} (cfg : Configuration jStar) (ht : 2 ≤ t) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (hn : 2 ≤ n) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n),
        (scheme cfg n t hn ht hJ).toPIRScheme.comm ≤ n := by
  let r := Nat.clog 2 (t + 1)
  filter_upwards [eventually_ge_atTop (4 : ℕ),
    DepirT.eventually_two_rpow_loglog_pow_le (2 * r + 1) (DepirT.commCoefficient r jStar)
      (show (0 : ℝ) < 1 by norm_num)] with n hn hsmall hn₂ hJ
  let P := scheme cfg n t hn₂ ht hJ
  have hc := DepirT.comm_le_of_leaf_bounds hcounts hn cfg.cutoff_pos P hJ (fun b => by
    obtain ⟨ℓ, -, hq, ha, -⟩ := scheme_leaf_bounds cfg hn₂ ht hJ htree b
    exact ⟨ℓ.val + 1, ℓ.isLt, hq, ha⟩)
  have hc' : (P.toPIRScheme.comm : ℝ) ≤ (n : ℝ) :=
    hc.trans (by simpa only [Real.rpow_one] using hsmall)
  exact Nat.cast_le.mp hc'

/-- The input logarithm is bounded by the root target length. -/
theorem clog_le_lagrange_width (n : ℕ) : Nat.clog 2 n ≤ lagrangeWidth (firstTreeStage n) := by
  let m := Nat.clog 2 n
  obtain hm | hm := Nat.eq_zero_or_pos m
  · change m ≤ _
    omega
  let e := Nat.clog 2 (m + 1)
  have he : 1 ≤ e := Nat.clog_pos (by decide) (by omega)
  change m ≤ 2 ^ (e - 1 + 1) - 1
  rw [Nat.sub_add_cancel he]
  have hp := Nat.le_pow_clog (by decide : 1 < 2) (m + 1)
  change m + 1 ≤ 2 ^ e at hp
  omega

/-- Processing the input once needs at most a fixed multiple of communication steps. -/
theorem stage_steps_le_comm {n t jStar : ℕ} (cfg : Configuration jStar)
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) :
    TwoClient.stageSteps n ≤ 25 * (scheme cfg n t hn ht hJ).toPIRScheme.comm := by
  let P := scheme cfg n t hn ht hJ
  have hL : lagrangeWidth (firstTreeStage n) ≤ P.toPIRScheme.comm :=
    (level_lengths_le_comm cfg hn ht hJ (level := 0) (Nat.zero_le _)).1
  have hm := (clog_le_lagrange_width n).trans hL
  have hJm : firstTreeStage n ≤ Nat.clog 2 n := by
    rw [TwoClient.first_tree_stage_eq_log_clog hn]
    exact (Nat.log_lt_self 2 (Nat.clog_pos (by decide) (by omega)).ne').le
  have hComm : 1 ≤ P.toPIRScheme.comm :=
    (show 0 < Nat.clog 2 n from Nat.clog_pos (by decide) (by omega)).trans_le hm
  change TwoClient.stageSteps n ≤ 25 * P.toPIRScheme.comm
  unfold TwoClient.stageSteps
  omega

private theorem query_cap_at_most_square {j J : ℕ} (hJ : 1 ≤ J) (hj : j ≤ J) :
    lagrangeQueryCap j ≤ J ^ 2 := by
  obtain rfl | hj₁ := Nat.eq_zero_or_pos j
  · have hJ_sq : 1 ≤ J ^ 2 := Nat.one_le_pow 2 J hJ
    simpa [lagrangeQueryCap] using hJ_sq
  have hmul : j * (j - 1) + j = j ^ 2 := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hj₁, pow_two]
  calc
    lagrangeQueryCap j ≤ j ^ 2 := by
      unfold lagrangeQueryCap
      rw [Nat.choose_two_right]
      exact (Nat.add_le_add hj₁ (Nat.div_le_self _ _)).trans (by omega)
    _ ≤ J ^ 2 := Nat.pow_le_pow_left hj _

/-- The exact-length arithmetic is quadratic in the tower stage, with an absolute
constant and one factor of `2 ^ jStar` from the masked selector degree. -/
theorem length_table_time_le {J jStar : ℕ} (hJ : 1 ≤ J) (counts : List ℕ) (level : ℕ) :
    lengthTableTime J jStar counts level ≤ 70 * (2 ^ jStar * J ^ 2) * counts.length + 1 := by
  let B := 2 ^ jStar * J ^ 2
  have hB : 1 ≤ B := Nat.mul_pos Nat.one_le_two_pow (Nat.one_le_pow 2 J hJ)
  induction counts generalizing level with
  | nil => simp [lengthTableTime]
  | cons _ counts ih =>
    have hq : queryCap J jStar level ≤ B :=
      Nat.mul_le_mul (selectorDegree_le ..) (query_cap_at_most_square hJ (Nat.sub_le ..))
    have hJ_sq : J ≤ J ^ 2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_right _ hJ
    have ha : answerCap J jStar level ≤ B :=
      Nat.mul_le_mul (selectorDegree_le ..) ((Nat.sub_le ..).trans hJ_sq)
    have hq' := (min_le_right (targetLength J jStar level) _).trans hq
    have ha' := (min_le_right (targetLength J jStar level) _).trans ha
    have htail := ih (level + 1)
    change lengthTableTime J jStar counts (level + 1) ≤ 70 * B * counts.length + 1 at htail
    simp only [lengthTableTime, List.length_cons, Nat.mul_succ]
    change lengthStepTime J jStar level + 9 + lengthTableTime J jStar counts (level + 1) ≤
      70 * B * counts.length + 70 * B + 1
    unfold lengthStepTime
    omega

end DesignPIR.Lib.TreeServers
