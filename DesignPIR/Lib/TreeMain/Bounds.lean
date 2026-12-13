import DesignPIR.Lib.TreeBuild.Parameters
import DesignPIR.Lib.TreeServers.Budget
import DesignPIR.Lib.DepirTwo.Intro

/-! Absorb the polynomial overhead of the tree client and lengths program into the
communication exponent. -/

namespace DesignPIR.Lib.TreeMain

/-- A factor `K J²` in the communication bound only changes its exponent constant. The
same estimate applies to the client and to the program computing the scheme lengths. -/
theorem client_budget_le {n m : ℕ} (hn : 4 ≤ n) (hm : 1 ≤ m) {C K comm : ℝ}
    (hcomm₀ : 0 ≤ comm) (hcomm : comm ≤ (2 : ℝ) ^ (C * loglog n ^ m)) :
    K * (firstTreeStage n : ℝ) ^ 2 * comm ≤
      (2 : ℝ) ^ ((C + (⌈K⌉₊ : ℝ) + 4) * loglog n ^ m) := by
  let L := loglog n
  let J := firstTreeStage n
  let N := ⌈K⌉₊
  have hL : 1 ≤ L := DepirTwo.one_le_loglog hn
  have hLm : L ≤ L ^ m := by
    simpa only [pow_one] using pow_le_pow_right₀ hL hm
  have hN : K ≤ (2 : ℝ) ^ (N : ℝ) := by
    rw [Real.rpow_natCast]
    exact Nat.le_ceil K |>.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le)
  have hJ : (J : ℝ) ≤ (2 : ℝ) ^ (J : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast (Nat.lt_two_pow_self (n := J)).le
  have hJ₂ : (J : ℝ) ^ 2 ≤ (2 : ℝ) ^ (4 * L ^ m) := by
    calc
      (J : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (J : ℝ)) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (Nat.cast_nonneg J) hJ _
      _ = (2 : ℝ) ^ (2 * (J : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
        norm_num
      _ ≤ (2 : ℝ) ^ (4 * L ^ m) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two
          (by linarith only [DepirT.firstTreeStage_le_two_loglog hn, hLm])
  change K * (J : ℝ) ^ 2 * comm ≤ (2 : ℝ) ^ ((C + (N : ℝ) + 4) * L ^ m)
  calc
    K * (J : ℝ) ^ 2 * comm ≤ (2 : ℝ) ^ (N : ℝ) * (J : ℝ) ^ 2 * comm :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN (by positivity)) hcomm₀
    _ ≤ (2 : ℝ) ^ (N : ℝ) * (2 : ℝ) ^ (4 * L ^ m) * (2 : ℝ) ^ (C * L ^ m) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hJ₂ (by positivity)) hcomm hcomm₀ (by positivity)
    _ = (2 : ℝ) ^ ((N : ℝ) + 4 * L ^ m + C * L ^ m) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]
    _ ≤ (2 : ℝ) ^ ((C + (N : ℝ) + 4) * L ^ m) := by
      apply Real.rpow_le_rpow_of_exponent_le one_le_two
      have hNN : (N : ℝ) ≤ (N : ℝ) * L ^ m := le_mul_of_one_le_right
        (Nat.cast_nonneg N) (hL.trans hLm)
      linarith only [hNN]

/-- The tree client and lengths budgets share an exponent once their leading constants
are bounded by the same `K'`. -/
theorem tree_client_time_le {n t jStar m : ℕ} (hn : 4 ≤ n) (hm : 1 ≤ m)
    {C K K' : ℝ} {comm : ℕ} (hK : K ≤ K')
    (hcomm : (comm : ℝ) ≤ (2 : ℝ) ^ (C * loglog n ^ m)) :
    ⌊K * (t : ℝ) * 2 ^ jStar * (firstTreeStage n : ℝ) ^ 2 * comm⌋₊ ≤
      ⌊(2 : ℝ) ^ ((C + (⌈K' * (t : ℝ) * 2 ^ jStar⌉₊ : ℝ) + 4) * loglog n ^ m)⌋₊ := by
  apply Nat.floor_le_floor
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hK (by positivity)) (by positivity)) (by positivity))
      (by positivity)).trans ?_
  exact client_budget_le hn hm (Nat.cast_nonneg comm) hcomm

open Filter in
/-- The stage selected for the tree makes all leaf work budgets at most `2 n^ε`. -/
theorem eventually_chosen_leaf_work_le (hcounts : Statements.lem_depir_counts) (t : ℕ)
    {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ ℓ : Fin (Nat.clog 2 (t + 1)),
      let J := firstTreeStage n
      let jStar := TreeBuild.leastStage t ε hε
      let I := (depirLevelBounds J jStar (ℓ.val + 1)).componentCount
      (I : ℝ) * (2 : ℝ) ^ (C * (J : ℝ) ^ (2 * ℓ.val + 3)) ≤ 2 * (n : ℝ) ^ ε := by
  have hη : 0 < min 1 ε / 8 := div_pos (lt_min one_pos hε) (by norm_num)
  have hη₁ : min 1 ε / 8 ≤ 1 := by linarith only [min_le_left (1 : ℝ) ε]
  have hηε : min 1 ε / 8 + min 1 ε / 8 < ε := by
    linarith only [min_le_right (1 : ℝ) ε, hε]
  have hstage := (TreeBuild.leastStage_spec t ε hε).1
  exact TreeServers.eventually_leaf_work_le hcounts hstage.1 hη hη₁ hηε hstage.2 C

end DesignPIR.Lib.TreeMain
