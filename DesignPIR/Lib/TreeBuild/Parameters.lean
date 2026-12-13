import DesignPIR.Lib.DepirT.Bounds
import DesignPIR.Lib.Lagrange.Communication

/-! The balanced server tree, binary records and truncation cutoff of the tree construction. -/

namespace DesignPIR.Lib.TreeBuild

/-- Split a set of at least two leaves into a left ceiling half and a right floor half. -/
def balancedTree (s : ℕ) : ServerTree :=
  if h : 1 < s then .node () (balancedTree ((s + 1) / 2)) (balancedTree (s / 2))
  else .nil
termination_by s
decreasing_by all_goals omega

theorem balancedTree_numLeaves {s : ℕ} (hs : 0 < s) :
    (balancedTree s).numLeaves = s := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    rw [balancedTree]
    split
    · rename_i h
      rw [BinaryTree.numLeaves, ih _ (by omega) (by omega), ih _ (by omega) (by omega)]
      omega
    · rename_i h
      have : s = 1 := by omega
      simpa only [BinaryTree.numLeaves] using this.symm

theorem balancedTree_height_le_of_le_pow {s k : ℕ} (hs : s ≤ 2 ^ k) :
    (balancedTree s).height ≤ k := by
  induction k generalizing s with
  | zero =>
    rw [balancedTree, dite_eq_right (by simpa only [pow_zero] using not_lt.mpr hs)]
    rfl
  | succ k ih =>
    rw [balancedTree]
    split
    · rw [BinaryTree.height, Nat.add_le_add_iff_right, max_le_iff]
      rw [pow_succ] at hs
      exact ⟨ih (by omega), ih (by omega)⟩
    · exact Nat.zero_le _

/-- The tree for `t + 1` servers. -/
def tree (t : ℕ) : ServerTree :=
  balancedTree (t + 1)

theorem tree_numLeaves (t : ℕ) : (tree t).numLeaves = t + 1 :=
  balancedTree_numLeaves (Nat.succ_pos _)

theorem tree_height_le (t : ℕ) : (tree t).height ≤ Nat.clog 2 (t + 1) :=
  balancedTree_height_le_of_le_pow (Nat.le_pow_clog (by decide) _)

/-- Server numbers are the left-to-right leaf numbers. -/
def leaves (t : ℕ) : Fin (t + 1) ≃ Fin (tree t).numLeaves :=
  finCongr (tree_numLeaves t).symm

@[simp] theorem leaves_val (t : ℕ) (b : Fin (t + 1)) : (leaves t b).val = b.val := rfl

theorem tree_ne_nil {t : ℕ} (ht : 1 ≤ t) : tree t ≠ .nil := by
  intro h
  have hcount := tree_numLeaves t
  rw [h, BinaryTree.numLeaves] at hcount
  omega

/-- A record places binary digit `p` of the zero-based database index at position `p`. -/
def record (n : ℕ) : Fin n ↪ Bits (lagrangeWidth (firstTreeStage n)) where
  toFun i p := if i.val.testBit p.val then 1 else 0
  inj' := by
    intro i i' hii
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro p
    by_cases hp : p < lagrangeWidth (firstTreeStage n)
    · have h := congrFun hii ⟨p, hp⟩
      change (if i.val.testBit p then (1 : F2) else 0) =
        (if i'.val.testBit p then (1 : F2) else 0) at h
      cases hleft : i.val.testBit p <;> cases hright : i'.val.testBit p <;>
        simp_all only [Bool.false_eq_true, ↓reduceIte, one_ne_zero, zero_ne_one]
    · have hn : n ≤ 2 ^ lagrangeWidth (firstTreeStage n) := by
        by_cases hn : 2 ≤ n
        · exact Lib.Lagrange.records_le_width hn
        · have hpos := Nat.two_pow_pos (lagrangeWidth (firstTreeStage n))
          omega
      have hpow := (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.le_of_not_gt hp))
      rw [Nat.testBit_eq_false_of_lt (i.isLt.trans_le (hn.trans hpow)),
        Nat.testBit_eq_false_of_lt (i'.isLt.trans_le (hn.trans hpow))]

@[simp] theorem record_apply {n : ℕ} (i : Fin n) (p : Fin (lagrangeWidth (firstTreeStage n))) :
    record n i p = if i.val.testBit p.val then 1 else 0 := rfl

/-- The condition on the terminal stage in the tree theorem. -/
def stageCondition (t : ℕ) (ε : ℝ) (j : ℕ) : Prop :=
  let r := Nat.clog 2 (t + 1)
  1 ≤ j ∧
    (r : ℝ) * ((truncationConstant j : ℝ) + 2 ^ r * (2 * j + 3)) ≤ min 1 ε / 8 * 2 ^ j

private theorem exists_stageCondition (t : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j, stageCondition t ε j :=
  DepirT.exists_truncation_stage _ (div_pos (lt_min one_pos hε) (by norm_num))

/-- The least positive stage meeting the component budget. -/
noncomputable def leastStage (t : ℕ) (ε : ℝ) (hε : 0 < ε) : ℕ := by
  classical
  exact Nat.find (exists_stageCondition t hε)

theorem leastStage_spec (t : ℕ) (ε : ℝ) (hε : 0 < ε) :
    IsLeast {j : ℕ | stageCondition t ε j} (leastStage t ε hε) := by
  classical
  exact ⟨Nat.find_spec (exists_stageCondition t hε),
    fun _ hj => Nat.find_min' (exists_stageCondition t hε) hj⟩

theorem leastStage_pos (t : ℕ) (ε : ℝ) (hε : 0 < ε) :
    1 ≤ leastStage t ε hε :=
  (leastStage_spec t ε hε).1.1

/-- The coefficient `c₀` in the bound used for the tree server running times. -/
def uniformCoefficient (t jStar : ℕ) : ℕ :=
  let r := Nat.clog 2 (t + 1)
  r + 1 + (r + 2) * 2 ^ ((jStar + 1) * r)

open Filter in
/-- The initial stage eventually exceeds the cumulative cutoff at every leaf. -/
theorem eventually_large_stage (t jStar : ℕ) :
    ∀ᶠ n : ℕ in atTop, Nat.clog 2 (t + 1) * jStar < firstTreeStage n :=
  DepirT.tendsto_firstTreeStage.eventually
    (eventually_ge_atTop (Nat.clog 2 (t + 1) * jStar + 1))

open Filter in
/-- All three standing conditions hold past one threshold. -/
theorem eventually_standing {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    let r := Nat.clog 2 (t + 1)
    let jStar := leastStage t ε hε
    ∀ᶠ n : ℕ in atTop,
      let J := firstTreeStage n
      4 ≤ n ∧ r * jStar < J ∧
      (r : ℝ) * 2 ^ ((jStar + 1) * r) * (J : ℝ) ^ (2 * r) ≤
        min 1 ε / 4 * (2 ^ J - 1) ∧
      uniformCoefficient t jStar * J ^ (2 * r + 1) ≤ J ^ (3 * r) := by
  dsimp only
  let r := Nat.clog 2 (t + 1)
  let jStar := leastStage t ε hε
  let c := uniformCoefficient t jStar
  let η := min 1 ε
  let A := (r : ℝ) * 2 ^ ((jStar + 1) * r)
  have hr : 2 ≤ r := by
    by_contra! h
    have := Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (t+1)
    have := this.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show r ≤ 1 by omega))
    simp only [pow_one] at this
    omega
  have hA : 0 < A := mul_pos (Nat.cast_pos.mpr (by omega)) (by positivity)
  have hη : 0 < η := lt_min one_pos hε
  have hsmall := (tendsto_natCast_atTop_atTop.comp DepirT.tendsto_firstTreeStage).eventually
    (DepirT.eventually_pow_le_mul_two_rpow (2 * r) (div_pos (div_pos hη (by norm_num)) hA) :
      ∀ᶠ J : ℝ in atTop, J ^ (2 * r) ≤ (η / 8) / A * (2 : ℝ) ^ J)
  filter_upwards [eventually_ge_atTop (4 : ℕ), eventually_large_stage t jStar,
    DepirT.tendsto_firstTreeStage.eventually (eventually_ge_atTop (max 1 c)), hsmall]
    with n hn hstage hlarge hpoly
  let J := firstTreeStage n
  have hlarge₁ : 1 ≤ J := le_trans (le_max_left _ _) hlarge
  have hlargec : c ≤ J := le_trans (le_max_right _ _) hlarge
  refine ⟨hn, hstage, ?_, ?_⟩
  · change (J : ℝ) ^ (2 * r) ≤ η / 8 / A * (2 : ℝ) ^ (J : ℝ) at hpoly
    rw [Real.rpow_natCast, div_mul_eq_mul_div] at hpoly
    have hhalf : (2 : ℝ) ^ J ≤ 2 * ((2 : ℝ) ^ J - 1) := by
      have hpow := pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) hlarge₁
      rw [pow_one] at hpow
      linarith
    calc
      A * (J : ℝ) ^ (2 * r) ≤ η / 8 * (2 : ℝ) ^ J := by
        simpa only [mul_comm A] using (le_div_iff₀ hA).mp hpoly
      _ ≤ η / 8 * (2 * ((2 : ℝ) ^ J - 1)) :=
        mul_le_mul_of_nonneg_left hhalf (by positivity)
      _ = η / 4 * ((2 : ℝ) ^ J - 1) := by ring
  · calc
      c * J ^ (2 * r + 1) ≤ J * J ^ (2 * r + 1) := Nat.mul_le_mul_right _ hlargec
      _ = J ^ (2 * r + 1 + 1) := (pow_succ' J _).symm
      _ ≤ J ^ (3 * r) := Nat.pow_le_pow_right hlarge₁ (by omega)

end DesignPIR.Lib.TreeBuild
