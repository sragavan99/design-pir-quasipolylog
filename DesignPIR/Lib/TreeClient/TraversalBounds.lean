import DesignPIR.Lib.TreeClient.Traversal
import DesignPIR.Lib.TreeBuild.Bounds

namespace DesignPIR.Lib.TreeClient

open Cslib.WordRAM DesignPIR.WordRAM RamKit TreeBuild TreeServers

/-- Number of descriptors on a full binary tree. -/
theorem descriptorCount_eq (T : ServerTree) : descriptorCount T = 2 * T.numNodes + 1 := by
  induction T with
  | nil => rfl
  | node label left right ihL ihR =>
    simp only [descriptorCount, BinaryTree.numNodes, ihL, ihR]
    omega

theorem tree_numNodes (t : ℕ) : (tree t).numNodes = t := by
  have h := (tree t).numLeaves_eq_numNodes_succ
  rw [tree_numLeaves] at h
  omega

theorem tree_height_le_numNodes (t : ℕ) : (tree t).height ≤ t :=
  (tree t).height_le_numNodes.trans (tree_numNodes t).le

theorem query_cap_le {J jStar level : ℕ} (hJ : 1 ≤ J) :
    selectorDegree jStar level * lagrangeQueryCap (J - level * jStar) ≤ 2 ^ jStar * J ^ 2 := by
  apply Nat.mul_le_mul (selectorDegree_le ..)
  have hStage : J - level * jStar ≤ J := Nat.sub_le ..
  refine (Nat.add_le_add_left (Nat.choose_le_choose 2 hStage) 1).trans ?_
  rw [Nat.choose_two_right]
  have hmul : J * (J - 1) + J = J ^ 2 := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hJ, pow_two]
  have hDiv := Nat.div_le_self (J * (J - 1)) 2
  omega

theorem answer_cap_le {J jStar level : ℕ} (hJ : 1 ≤ J) :
    selectorDegree jStar level * (J - level * jStar) ≤ 2 ^ jStar * J ^ 2 := by
  apply Nat.mul_le_mul (selectorDegree_le ..)
  rw [pow_two]
  exact (Nat.sub_le ..).trans (Nat.le_mul_of_pos_right _ hJ)

private theorem splitTargetTime_le {J jStar level C : ℕ} (hJ : 1 ≤ J) (hC : 1 ≤ C)
    (hQ : targetLength J jStar (level + 1) ≤ C) :
    splitTargetTime J jStar level ≤ 95 * (2 ^ jStar * J ^ 2 * C) := by
  let B := 2 ^ jStar * J ^ 2
  have hB : 1 ≤ B := Nat.mul_pos Nat.one_le_two_pow (Nat.one_le_pow 2 J hJ)
  have hBC : 1 ≤ B * C := Nat.mul_pos hB hC
  have hCap := (min_le_right (targetLength J jStar level) _).trans
    (query_cap_le (jStar := jStar) (level := level) hJ)
  have hFactor : 24 * min (targetLength J jStar level)
      (selectorDegree jStar level * lagrangeQueryCap (J - level * jStar)) + 37 ≤ 61 * B := by
    change _ ≤ B at hCap
    omega
  unfold splitTargetTime
  refine (Nat.add_le_add_right (Nat.mul_le_mul hFactor hQ) _).trans ?_
  rw [Nat.mul_assoc]
  change 61 * (B * C) + 34 ≤ 95 * (B * C)
  omega

/-- Each internal node uses at most five words per maximal target length and a single
dictionary traversal at the masked cap. -/
theorem traverseTargets_bounds {J jStar C : ℕ} (T : ServerTree) (level : ℕ)
    (hJ : 1 ≤ J) (hC : 1 ≤ C)
    (hLevels : ∀ d, level ≤ d → d ≤ level + T.height → targetLength J jStar d ≤ C) :
    traverseTargetsSpace J jStar T level ≤ 5 * C * T.numNodes ∧
      traverseTargetsTime J jStar T level ≤ 95 * (2 ^ jStar * J ^ 2 * C) * descriptorCount T := by
  let B := 95 * (2 ^ jStar * J ^ 2 * C)
  have hB : 1 ≤ B := Nat.mul_pos (by decide) (Nat.mul_pos
    (Nat.mul_pos Nat.one_le_two_pow (Nat.one_le_pow 2 J hJ)) hC)
  induction T generalizing level with
  | nil => simpa only [traverseTargetsSpace, traverseTargetsTime, descriptorCount,
      BinaryTree.numNodes, Nat.mul_zero, Nat.mul_one] using And.intro (Nat.le_refl 0) hB
  | node label left right ihL ihR =>
    have hl := le_max_left left.height right.height
    have hr := le_max_right left.height right.height
    simp only [BinaryTree.height] at hLevels
    obtain ⟨hlS, hlT⟩ := ihL (level + 1) (fun d ha hb => hLevels d (by omega) (by omega))
    obtain ⟨hrS, hrT⟩ := ihR (level + 1) (fun d ha hb => hLevels d (by omega) (by omega))
    have hQ : targetLength J jStar (level + 1) ≤ C := hLevels _ (by omega) (by omega)
    have hS : splitTargetSpace J jStar level ≤ 5 * C := by unfold splitTargetSpace; omega
    have hT : splitTargetTime J jStar level ≤ B := splitTargetTime_le hJ hC hQ
    constructor
    · simp only [traverseTargetsSpace, BinaryTree.numNodes, Nat.mul_add, Nat.mul_one]
      omega
    · change _ ≤ B * _
      simp only [traverseTargetsTime, descriptorCount, Nat.mul_add, Nat.mul_one]
      change _ ≤ B * _ at hlT hrT
      omega

/-- Reindexing an entire bit vector along a length equality preserves the coordinate list. -/
theorem ofFn_cast_bits {N M : ℕ} (h : N = M) (x : Bits N) :
    List.ofFn (fun i : Fin M => x (Fin.cast h.symm i)) = List.ofFn x := by
  subst M
  rfl

/-- Reindexing an entire bit vector along a length equality preserves its packed words. -/
theorem pack_cast_bits (W : ℕ) {N M : ℕ} (h : N = M) (x : Bits N) :
    pack W (fun i : Fin M => x (Fin.cast h.symm i)) = pack W x := by
  subst M
  rfl

/-- A linear address allowance with fixed coefficients fits at the absolute client width. -/
theorem linear_address_fits {W n C factor addr : ℕ} (hW : logWidth 3 n ≤ W)
    (hFactor : factor ≤ n) (hC : C ≤ n) (hAddr : addr ≤ factor * (C + 1)) :
    Fits W addr := by
  apply fits_of_lt_succ_pow hW
  calc
    addr ≤ factor * (C + 1) := hAddr
    _ ≤ n * (n + 1) := Nat.mul_le_mul hFactor (by omega)
    _ < (n + 1) * (n + 1) :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.succ_pos _)
    _ ≤ (n + 1) ^ 3 := by
      rw [← pow_two]
      exact Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)

end DesignPIR.Lib.TreeClient
