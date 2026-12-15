import DesignPIR.Lib.TreeBuild.Bounds
import DesignPIR.Lib.TreeServers.AnswerAssembly
import DesignPIR.Lib.TreeServers.Budget

/-! Uniform time and address allowances for the packed leaf answer callbacks. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM TreeBuild RamKit TwoServers Filter

theorem server_leaf_level_lt_clog {t : ℕ} (ht : 2 ≤ t) (b : Fin (t + 1)) :
    serverLeafLevel t b < Nat.clog 2 (t + 1) := by
  have hdepth := (leaf_depth_le_height (tree t) (leaves t b)).trans (tree_height_le t)
  have hpos : 0 < Nat.clog 2 (t + 1) := Nat.clog_pos (by decide) (by omega)
  unfold serverLeafLevel
  omega

private theorem answer_tree_time_eq (n t jStar T : ℕ) (b : Fin (t + 1)) :
    answerTreeTime n jStar t b T =
      answerLeafComponents n jStar (serverLeafLevel t b) * answerLeafLength n jStar (serverLeafLevel t b) *
        (T + 11) + (3 * b.val + serverSetupTime n jStar (serverLeafLevel t b) + 22) := by
  unfold answerTreeTime answerLeafTime
  omega

private theorem answer_setup_time_le {n t jStar : ℕ} (ht : 2 ≤ t) (hJ : 1 ≤ firstTreeStage n)
    (b : Fin (t + 1)) :
    3 * b.val + serverSetupTime n jStar (serverLeafLevel t b) + 22 ≤
      (75 + 3 * t + 70 * 2 ^ jStar * Nat.clog 2 (t + 1)) * 2 ^ (2 * firstTreeStage n) := by
  let J := firstTreeStage n
  let r := Nat.clog 2 (t + 1)
  let level := serverLeafLevel t b
  have hlevel : level + 1 ≤ r := server_leaf_level_lt_clog ht b
  have hj : J + 1 ≤ 2 ^ J := Nat.lt_two_pow_self
  have hc : Nat.clog 2 n ≤ 2 * 2 ^ J := by
    have hw : lagrangeWidth J ≤ 2 * 2 ^ J := by
      unfold lagrangeWidth
      rw [pow_succ']
      exact Nat.sub_le _ _
    exact (clog_le_lagrange_width n).trans hw
  have hs : TwoClient.stageSteps n ≤ 25 * 2 ^ J := by
    change 4 * (Nat.clog 2 n + J + 1) + 13 ≤ _
    have hp := Nat.one_le_two_pow (n := J)
    omega
  have hbase : 2 ^ J ≤ 2 ^ (2 * J) := Nat.pow_le_pow_right two_pos (by omega)
  have hsq : J ^ 2 ≤ 2 ^ (2 * J) := by
    rw [mul_comm 2 J, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _
  have h28 : 28 ≤ 28 * 2 ^ (2 * J) := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have h22 : 22 ≤ 22 * 2 ^ (2 * J) := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hb : 3 * b.val ≤ (3 * t) * 2 ^ (2 * J) := by
    exact (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ b.isLt)).trans
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have hmid : 70 * (2 ^ jStar * J ^ 2) * (level + 1) ≤
      (70 * 2 ^ jStar * r) * 2 ^ (2 * J) := by
    calc
      _ = (70 * 2 ^ jStar * (level + 1)) * J ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hlevel) hsq
  have hsetup := (server_setup_time_le (jStar := jStar) (level := level) hJ).trans
    (Nat.add_le_add (Nat.add_le_add (hs.trans (Nat.mul_le_mul_left _ hbase)) hmid) h28)
  calc
    _ ≤ (3 * t) * 2 ^ (2 * J) +
        (25 * 2 ^ (2 * J) + (70 * 2 ^ jStar * r) * 2 ^ (2 * J) + 28 * 2 ^ (2 * J)) +
        22 * 2 ^ (2 * J) := Nat.add_le_add (Nat.add_le_add hb hsetup) h22
    _ = _ := by ring

/-- At the cutoff chosen by the tree theorem, the whole direct answer fits the
allowed time whenever one scalar callback costs (n) times its subpolynomial bound. -/
theorem eventually_direct_answer_tree_time (hcounts : Statements.lem_depir_counts)
    {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop,
      ∀ (b : Fin (t + 1)) (T : ℕ),
        (T : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^
            (C * (firstTreeStage n : ℝ) ^ (2 * serverLeafLevel t b + 3)) →
        answerTreeTime n (leastStage t ε hε) t b T ≤ ⌊K * (n : ℝ) ^ (1 + ε)⌋₊ := by
  let jStar := leastStage t ε hε
  let r := Nat.clog 2 (t + 1)
  let η : ℝ := min 1 ε / 8
  let M : ℕ := 75 + 3 * t + 70 * 2 ^ jStar * r
  have hη : 0 < η := div_pos (lt_min zero_lt_one hε) (by norm_num)
  have hη₁ : η ≤ 1 := by dsimp [η]; linarith [min_le_left (1 : ℝ) ε]
  have hηε : η + η + ε / 2 ≤ ε := by dsimp [η]; linarith [min_le_right (1 : ℝ) ε]
  have hcomponent : (r : ℝ) *
      ((truncationConstant jStar : ℝ) + (2 : ℝ) ^ r * (2 * (jStar : ℝ) + 3)) ≤
        η * (2 : ℝ) ^ jStar := (leastStage_spec t ε hε).1.2
  refine ⟨24 + M, ?_⟩
  filter_upwards [DepirT.eventually_tree_stage_bounds r jStar hη,
    eventually_level_factor_le r C (half_pos hε),
    eventually_level_factor_le r 2 (half_pos hε)] with n hStage hF hSmall
  obtain ⟨hn, hStage, hOutput⟩ := hStage
  let J := firstTreeStage n
  intro b T hT
  let level := serverLeafLevel t b
  let i : Fin r := ⟨level, server_leaf_level_lt_clog ht b⟩
  have hJ : 1 ≤ J := by dsimp [J]; omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hCA := (DepirT.leaf_cost_bounds hcounts (by omega : 2 ≤ n) rfl (leastStage_pos t ε hε)
    hStage i.isLt hη.le hη₁ le_rfl hcomponent hOutput).2.1
  have hCA' : ((answerLeafComponents n jStar level * answerLeafLength n jStar level : ℕ) : ℝ) ≤
      2 * (n : ℝ) ^ (η + η) := by
    change ((2 ^ componentBits J jStar (level + 1) * answerLeafLength n jStar level : ℕ) : ℝ) ≤ _
    rw [← component_count_eq_two_pow]
    rw [Nat.mul_comm]
    exact (Nat.cast_le.mpr (Nat.mul_le_mul_right ((depirLevelBounds J jStar (level + 1)).componentCount)
      (level_lengths_le J jStar (level + 1)).2)).trans hCA
  have hT' : (T : ℝ) ≤ (n : ℝ) ^ (1 + ε / 2) := by
    calc
      _ ≤ (n : ℝ) * (2 : ℝ) ^ (C * (J : ℝ) ^ (2 * level + 3)) := hT
      _ ≤ (n : ℝ) * (n : ℝ) ^ (ε / 2) := mul_le_mul_of_nonneg_left (hF i) hnR.le
      _ = _ := by rw [Real.rpow_add hnR, Real.rpow_one]
  have hTplus : ((T + 11 : ℕ) : ℝ) ≤ 12 * (n : ℝ) ^ (1 + ε / 2) := by
    have hone := Real.one_le_rpow hn₁ (show 0 ≤ 1 + ε / 2 by positivity)
    push_cast
    linarith only [hT', hone]
  have hCAcall :
      ((answerLeafComponents n jStar level * answerLeafLength n jStar level * (T + 11) : ℕ) : ℝ) ≤
        24 * (n : ℝ) ^ (1 + ε) := by
    calc
      _ ≤ (2 * (n : ℝ) ^ (η + η)) * (12 * (n : ℝ) ^ (1 + ε / 2)) := by
        rw [Nat.cast_mul]
        exact mul_le_mul hCA' hTplus (by positivity) (by positivity)
      _ = 24 * (n : ℝ) ^ ((η + η) + (1 + ε / 2)) := by
        rw [Real.rpow_add hnR (η + η) (1 + ε / 2)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith only [hηε]))
        (by norm_num)
  have hJR : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hlow : (J : ℝ) ≤ (J : ℝ) ^ (2 * level + 3) := by
    simpa only [pow_one] using pow_le_pow_right₀ hJR (show 1 ≤ 2 * level + 3 by omega)
  have hsmall : ((2 ^ (2 * J) : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 + ε) := by
    calc
      _ = (2 : ℝ) ^ ((2 : ℝ) * (J : ℝ)) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
        push_cast
        rfl
      _ ≤ (2 : ℝ) ^ (2 * (J : ℝ) ^ (2 * level + 3)) := by
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left hlow (by norm_num))
      _ ≤ (n : ℝ) ^ (ε / 2) := hSmall i
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith only [hε])
  have hbase : ((3 * b.val + serverSetupTime n jStar level + 22 : ℕ) : ℝ) ≤ (M : ℝ) * (n : ℝ) ^ (1 + ε) := by
    have hnat : 3 * b.val + serverSetupTime n jStar level + 22 ≤ M * 2 ^ (2 * J) :=
      answer_setup_time_le ht hJ b
    calc
      _ ≤ ((M * 2 ^ (2 * J) : ℕ) : ℝ) := by exact_mod_cast hnat
      _ ≤ _ := by rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hsmall (by positivity)
  rw [Nat.le_floor_iff (by positivity), answer_tree_time_eq, Nat.cast_add]
  exact (add_le_add hCAcall hbase).trans_eq (by ring)

/-- The direct input, packed output and all subpolynomial scratch fit below a
fixed linear address at every positive machine word width. -/
theorem eventually_direct_answer_frontier (htree : Legacy.Statements.lem_depir_tree)
    (hcounts : Statements.lem_depir_counts) {t jStar : ℕ} (cfg : Configuration jStar)
    (ht : 2 ≤ t) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (_ : 2 ≤ n) (_ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
        (b : Fin (t + 1)) (W S : ℕ), 0 < W →
        (S : ℝ) ≤ (2 : ℝ) ^ (C * (firstTreeStage n : ℝ) ^ (2 * serverLeafLevel t b + 3)) →
        answerLeafHeader .direct W n jStar (serverLeafLevel t b) + 1 +
          packedWordCount W (answerLeafLength n jStar (serverLeafLevel t b)) + S ≤ 6 * n := by
  let r := Nat.clog 2 (t + 1)
  filter_upwards [eventually_comm_le_database htree hcounts cfg ht,
    eventually_level_factor_le r C (show (0 : ℝ) < 1 by norm_num)] with n hComm hScratch
  intro hn hJ b W S hW hS
  let ℓ := serverLeafLevel t b
  let i : Fin r := ⟨ℓ, server_leaf_level_lt_clog ht b⟩
  have hℓ : ℓ < (tree t).height := by
    have hd := server_leaf_depth cfg hn ht hJ b
    have hh := leaf_depth_le_height (tree t) (leaves t b)
    omega
  obtain ⟨hQ, hA⟩ := level_lengths_le_comm cfg hn ht hJ hℓ
  have hQuery : targetLength (firstTreeStage n) jStar (ℓ + 1) ≤ n := hQ.trans (hComm hn hJ)
  have hAnswer : answerLeafLength n jStar ℓ ≤ n := hA.trans (hComm hn hJ)
  have hScr : S ≤ n := by
    have he := hS.trans (hScratch i)
    rw [Real.rpow_one] at he
    exact_mod_cast he
  have hInput := server_payload_end_le .direct hW n
    (targetLength (firstTreeStage n) jStar (ℓ + 1)) (2 ^ storageBits (firstTreeStage n) jStar ℓ)
  have hOutput := packed_word_count_le hW (answerLeafLength n jStar ℓ)
  change answerLeafHeader .direct W n jStar ℓ + 1 + packedWordCount W (answerLeafLength n jStar ℓ) + S ≤ _
  change answerLeafHeader .direct W n jStar ℓ ≤ 3 + targetLength (firstTreeStage n) jStar (ℓ + 1) + n at hInput
  omega

theorem direct_answer_frontier_fits {W n : ℕ} (hn : 2 ≤ n) (hW : logWidth 3 n ≤ W) :
    Fits W (6 * n) := by
  apply fits_of_lt_succ_pow hW
  have h9 : (3 : ℕ) ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (show 3 ≤ n + 1 by omega) _
  norm_num at h9
  calc
    _ < 9 * (n + 1) := by omega
    _ ≤ (n + 1) ^ 2 * (n + 1) := Nat.mul_le_mul_right _ h9
    _ = _ := (pow_succ (n + 1) 2).symm


/-- A scalar online callback with a level-dependent exponential bound fits the
frozen allowance after increasing its coefficient by a constant. -/
theorem online_answer_tree_time_le (hcounts : Statements.lem_depir_counts) {t jStar : ℕ}
    (ht : 2 ≤ t) (hj : 1 ≤ jStar) (C : ℝ) :
    ∃ C' : ℝ, ∀ n, Nat.clog 2 (t + 1) * jStar < firstTreeStage n →
      ∀ (b : Fin (t + 1)) (T : ℕ),
        (T : ℝ) ≤ (2 : ℝ) ^ (C * (firstTreeStage n : ℝ) ^ (2 * serverLeafLevel t b + 3)) →
        answerTreeTime n jStar t b T ≤ onlineTreeAllowance C' n jStar (serverLeafLevel t b) := by
  let r := Nat.clog 2 (t + 1)
  let B := DepirT.outputCoefficient r jStar
  let D := max C 0 + B + 2
  let M : ℕ := 75 + 3 * t + 70 * 2 ^ jStar * r
  let K := M + 12
  refine ⟨D + K, ?_⟩
  intro n hStage b T hT
  let J := firstTreeStage n
  let level := serverLeafLevel t b
  let k := level + 1
  let P : ℝ := (J : ℝ) ^ (2 * level + 3)
  let CC := answerLeafComponents n jStar level
  let A := answerLeafLength n jStar level
  have hk : k ≤ r := server_leaf_level_lt_clog ht b
  have hJ : 1 ≤ J := by dsimp [r, J] at hStage ⊢; omega
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hP : 1 ≤ P := one_le_pow₀ hJ'
  have hJL : (J : ℝ) ≤ P := by
    simpa only [pow_one] using pow_le_pow_right₀ hJ' (show 1 ≤ 2 * level + 3 by omega)
  have hB : 0 ≤ B := by unfold B DepirT.outputCoefficient; positivity
  have hA : (A : ℝ) ≤ (2 : ℝ) ^ (B * P) := by
    have hApos : 0 < (A : ℝ) := by exact_mod_cast output_count_pos J jStar (level + 1)
    have hAupper : (A : ℝ) ≤ ((depirLevelBounds J jStar k).outputCount : ℝ) :=
      Nat.cast_le.mpr (level_lengths_le J jStar k).2
    apply hAupper.trans
    apply (Real.logb_le_iff_le_rpow one_lt_two (hApos.trans_le hAupper)).1
    have hOut := ((hcounts J jStar r hj hStage).1 k hk).2
    have hkR : (k : ℝ) ≤ r := by exact_mod_cast hk
    have hp : (2 : ℝ) ^ ((jStar + 1) * k) ≤ (2 : ℝ) ^ ((jStar + 1) * r) :=
      pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ hk)
    have hpow : (J : ℝ) ^ (2 * k) ≤ P := by
      exact pow_le_pow_right₀ hJ' (by dsimp [k]; omega)
    exact hOut.trans (mul_le_mul (mul_le_mul hkR hp (by positivity) (Nat.cast_nonneg _)) hpow
      (pow_nonneg (Nat.cast_nonneg _) _) hB)
  have hC : 0 ≤ max C 0 := le_max_right _ _
  have hTplus : ((T + 11 : ℕ) : ℝ) ≤ 12 * (2 : ℝ) ^ (max C 0 * P) := by
    have ht' := hT.trans (Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (by linarith only [hP])))
    have hone : 1 ≤ (2 : ℝ) ^ (max C 0 * P) := Real.one_le_rpow one_le_two
      (mul_nonneg hC (by linarith only [hP]))
    push_cast
    linarith only [ht', hone]
  have hwork : ((CC * A * (T + 11) : ℕ) : ℝ) ≤ (CC : ℝ) * (12 * (2 : ℝ) ^ (D * P)) := by
    rw [Nat.cast_mul, Nat.cast_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ (2 : ℝ) ^ (B * P) * (12 * 2 ^ (max C 0 * P)) :=
        mul_le_mul hA hTplus (by positivity) (by positivity)
      _ = 12 * (2 : ℝ) ^ ((B + max C 0) * P) := by
        rw [add_mul, Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.rpow_le_rpow_of_exponent_le one_le_two
        apply mul_le_mul_of_nonneg_right _ (by linarith only [hP])
        dsimp [D]
        linarith
  have hsetupFactor : ((2 ^ (2 * J) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (D * P) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le one_le_two
    push_cast
    have hD : (2 : ℝ) ≤ D := by dsimp [D]; linarith only [hB, hC]
    exact mul_le_mul hD hJL (by positivity) (by positivity)
  have hsetup : ((3 * b.val + serverSetupTime n jStar level + 22 : ℕ) : ℝ) ≤
      (M : ℝ) * (2 : ℝ) ^ (D * P) := by
    have hnat : 3 * b.val + serverSetupTime n jStar level + 22 ≤ M * 2 ^ (2 * J) :=
      answer_setup_time_le ht hJ b
    calc
      _ ≤ ((M * 2 ^ (2 * J) : ℕ) : ℝ) := by exact_mod_cast hnat
      _ ≤ _ := by rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hsetupFactor (by positivity)
  have hcount : (1 : ℝ) ≤ CC := by
    exact_mod_cast (Nat.one_le_two_pow (n := componentBits J jStar (level + 1)))
  have hK : (K : ℝ) ≤ (2 : ℝ) ^ ((K : ℝ) * P) := by
    calc
      _ ≤ ((2 ^ K : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := K))
      _ ≤ _ := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (le_mul_of_one_le_right (by positivity) hP)
  have hsize : (depirLevelBounds J jStar k).componentCount = CC :=
    component_count_eq_two_pow J jStar k
  have hMfactor : 0 ≤ (M : ℝ) * (2 : ℝ) ^ (D * P) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by norm_num) _)
  rw [onlineTreeAllowance, Nat.le_floor_iff (by positivity), answer_tree_time_eq, Nat.cast_add]
  change ((CC * A * (T + 11) : ℕ) : ℝ) + ((3 * b.val + serverSetupTime n jStar level + 22 : ℕ) : ℝ) ≤
    ((depirLevelBounds J jStar k).componentCount : ℝ) * (2 : ℝ) ^ ((D + K) * P)
  rw [hsize]
  calc
    _ ≤ (CC : ℝ) * (12 * (2 : ℝ) ^ (D * P)) + (M : ℝ) * (2 : ℝ) ^ (D * P) := add_le_add hwork hsetup
    _ ≤ (CC : ℝ) * (12 * (2 : ℝ) ^ (D * P)) + (CC : ℝ) * ((M : ℝ) * (2 : ℝ) ^ (D * P)) :=
      add_le_add le_rfl (le_mul_of_one_le_left hMfactor hcount)
    _ = (CC : ℝ) * ((K : ℝ) * (2 : ℝ) ^ (D * P)) := by dsimp [K]; push_cast; ring
    _ ≤ (CC : ℝ) * ((2 : ℝ) ^ ((K : ℝ) * P) * (2 : ℝ) ^ (D * P)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK (by positivity)) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ)) ((K : ℝ) * P) (D * P)]
      congr 2
      ring


/-- A common word-width multiplier admits both the fitted leaf setup and the
product of the component and answer lengths. -/
def allLeafAnswerWidth (t jStar : ℕ) : ℕ := 2 * allLeafSetupWidth t jStar

private theorem twice_setup_width_le_answer {n t jStar : ℕ} (b : Fin (t + 1)) :
    logWidth (serverSetupWidth jStar (serverLeafLevel t b)) n +
      logWidth (serverSetupWidth jStar (serverLeafLevel t b)) n ≤
        logWidth (allLeafAnswerWidth t jStar) n := by
  unfold logWidth allLeafAnswerWidth
  rw [← Nat.add_mul, two_mul]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add (server_setup_width_le_all _ _ _) (server_setup_width_le_all _ _ _))

private theorem answer_leaf_header_antitone {V W n jStar level : ℕ}
    (mode : ServerSetupMode) (hV : 0 < V) (hVW : V ≤ W) :
    answerLeafHeader mode W n jStar level ≤ answerLeafHeader mode V n jStar level := by
  have hPacked (length : ℕ) : packedWordCount W length ≤ packedWordCount V length := by
    rw [packed_word_count_eq (hV.trans_le hVW), packed_word_count_eq hV]
    apply Nat.lt_succ_iff.mp
    rw [Nat.div_lt_iff_lt_mul (hV.trans_le hVW), Nat.succ_eq_add_one, Nat.add_mul, one_mul]
    have hdiv := Nat.div_add_mod' (length + V - 1) V
    have hmod := Nat.mod_lt (length + V - 1) hV
    have hlen : length ≤ ((length + V - 1) / V) * V := by omega
    have hmul := Nat.mul_le_mul_left ((length + V - 1) / V) hVW
    omega
  cases mode
  · exact Nat.add_le_add_left (hPacked n) 3
  · exact Nat.add_le_add (Nat.add_le_add_left (hPacked _) 3) (hPacked _)
  · exact Nat.add_le_add (Nat.add_le_add_left (hPacked _) 3) (hPacked n)

private theorem fits_add_answer_width {W a b : ℕ} (ha : Fits W a) (hb : Fits W b) :
    Fits (W + 1) (a + b) := by
  unfold Fits at ha hb ⊢
  rw [pow_succ, Nat.mul_two]
  exact Nat.add_lt_add ha hb

/-- The packed input and answer leave room for a database-length scratch block
at the same word width used by the scalar callback assembly. -/
theorem answer_leaf_scratch_end_fits {n t jStar W scratch : ℕ} (mode : ServerSetupMode)
    (cfg : Configuration jStar) (ht : 2 ≤ t) (hn : 4 ≤ n) (hcut : 2 ^ jStar + 2 ≤ n)
    (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (hComm : (scheme cfg n t (by omega) ht hJ).toPIRScheme.comm ≤ n)
    (hW : logWidth (allLeafAnswerWidth t jStar) n ≤ W) (b : Fin (t + 1)) (hScratch : scratch ≤ n) :
    Fits W (answerLeafHeader mode W n jStar (serverLeafLevel t b) + 1 +
      packedWordCount W (answerLeafLength n jStar (serverLeafLevel t b)) + scratch) := by
  let ℓ := serverLeafLevel t b
  let V := logWidth (serverSetupWidth jStar ℓ) n
  let A := answerLeafLength n jStar ℓ
  have hV : V + V ≤ W := (twice_setup_width_le_answer b).trans hW
  have hV₂ : 2 ≤ V := by
    have hk : 2 ≤ serverSetupWidth jStar ℓ := by unfold serverSetupWidth; omega
    exact hk.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hVW : V ≤ W := by omega
  have hWpos : 0 < W := by omega
  have hℓ : ℓ < (tree t).height := by
    have hdepth := server_leaf_depth cfg (by omega : 2 ≤ n) ht hJ b
    have hb := leaf_depth_le_height (tree t) (leaves t b)
    omega
  obtain ⟨hnV, -, hHeaderV⟩ := server_setup_fits_of_comm_le mode cfg hn ht hJ hComm hℓ hcut
    (show logWidth (serverSetupWidth jStar ℓ) n ≤ V from le_rfl)
  have hA : A ≤ n :=
    (level_lengths_le_comm (level := ℓ + 1) cfg (by omega : 2 ≤ n) ht hJ (by omega)).2.trans hComm
  have hPacked := packed_word_count_le hWpos A
  have hAnswerV : Fits V (1 + packedWordCount W A) := hnV.of_le (by omega)
  have hScratchV : Fits V scratch := hnV.of_le (by omega)
  have hHeader : Fits V (answerLeafHeader mode W n jStar ℓ) :=
    hHeaderV.of_le (answer_leaf_header_antitone mode (by omega) hVW)
  rw [Nat.add_assoc (answerLeafHeader mode W n jStar (serverLeafLevel t b)), Nat.add_assoc]
  exact (fits_add_answer_width (hHeader.mono (Nat.le_succ V))
    (fits_add_answer_width hAnswerV hScratchV)).mono (by omega)

/-- Complete the numeric and input parts of the packed answer specification.
Only the prepared scalar callback, its sum, and the caller's address limit are supplied. -/
theorem answer_tree_call_of_prepared_callback {t jStar n W L T r : ℕ}
    (cfg : Configuration jStar) (ht : 2 ≤ t) (hn : 4 ≤ n) (htn : t ≤ n)
    (hcut : 2 ^ jStar + 2 ≤ n) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (hComm : (scheme cfg n t (by omega) ht hJ).toPIRScheme.comm ≤ n)
    (hW : logWidth (allLeafAnswerWidth t jStar) n ≤ W) (b : Fin (t + 1))
    (mode : ServerSetupMode) (hmode : mode ≠ .prep) (bank : Fin 64 → Fin r) (emit : Code Basis.standard r)
    (a : Bits n × Bits ((scheme cfg n t (by omega) ht hJ).qlen b)) (output : List ℕ)
    (value : ℕ → Contribution (answerLeafLength n jStar (serverLeafLevel t b)))
    (hBelow : answerLeafHeader mode W n jStar (serverLeafLevel t b) + 1 +
      packedWordCount W (answerLeafLength n jStar (serverLeafLevel t b)) ≤ L)
    (hCallback : AnswerLeafCallbackInBank bank mode W L n jStar (serverLeafLevel t b) T
      (n :: b.val :: answerTreeInputTail mode (scheme cfg n t (by omega) ht hJ) b W a) value emit)
    (hAnswerEq : pack W (contributionPrefix value
        (answerLeafComponents n jStar (serverLeafLevel t b) * answerLeafLength n jStar (serverLeafLevel t b))) =
      output) :
    AnswerTreeCall bank mode W L n jStar (serverLeafLevel t b) T b.val
      (answerTreeInputTail mode (scheme cfg n t (by omega) ht hJ) b W a) output value emit := by
  let P := scheme cfg n t (by omega) ht hJ
  let J := firstTreeStage n
  let ℓ := serverLeafLevel t b
  let C := answerLeafComponents n jStar ℓ
  let A := answerLeafLength n jStar ℓ
  let Q := targetLength J jStar (ℓ + 1)
  let D := 2 ^ storageBits J jStar ℓ
  let V := logWidth (serverSetupWidth jStar ℓ) n
  let tail := answerTreeInputTail mode P b W a
  have hdepth := server_leaf_depth cfg (by omega : 2 ≤ n) ht hJ b
  have hℓ : ℓ < (tree t).height := by
    have h := leaf_depth_le_height (tree t) (leaves t b)
    omega
  have hStage : (ℓ + 1) * jStar ≤ J :=
    (Nat.mul_le_mul_right _ (server_leaf_level_lt_clog ht b)).trans hJ.le
  have hV : V + V ≤ W := (twice_setup_width_le_answer b).trans hW
  have hVpos : 0 < V := Nat.mul_pos (by unfold serverSetupWidth; omega) (Nat.succ_pos _)
  have hWpos : 0 < W := by omega
  have hVW : V ≤ W := by omega
  obtain ⟨hnV, hlevelV, hHeaderV⟩ := server_setup_fits_of_comm_le mode cfg hn ht hJ hComm hℓ hcut
    (show logWidth (serverSetupWidth jStar ℓ) n ≤ V from le_rfl)
  have hAV : A ≤ n :=
    (level_lengths_le_comm (level := ℓ + 1) cfg (by omega : 2 ≤ n) ht hJ (by omega)).2.trans hComm
  have hcv : Fits V C := by
    apply (hlevelV ℓ le_rfl).stored.of_le
    change 2 ^ componentBits J jStar (ℓ + 1) ≤ D
    unfold D storageBits
    exact Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
  have hAv : Fits V A := hnV.of_le (by omega)
  have hCount : Fits W (C * A) := by
    suffices Fits (V + V) (C * A) from this.mono hV
    unfold Fits at hcv hAv ⊢
    rw [pow_add]
    exact (Nat.mul_le_mul_left C hAv.le).trans_lt (Nat.mul_lt_mul_of_pos_right hcv (Nat.two_pow_pos V))
  have hAnswerV : Fits V (1 + packedWordCount W A) := by
    apply hnV.of_le
    have hPack := packed_word_count_le hWpos A
    omega
  have hHeader : Fits V (answerLeafHeader mode W n jStar ℓ) :=
    hHeaderV.of_le (answer_leaf_header_antitone mode hVpos hVW)
  have hAnswerFit : Fits W (answerLeafHeader mode W n jStar ℓ + 1 + packedWordCount W A) := by
    rw [Nat.add_assoc]
    exact (fits_add_answer_width hHeader hAnswerV).mono (by omega)
  have hb : b.val ≤ n := (Nat.le_of_lt_succ b.isLt).trans htn
  have hServer : Fits W (max 2 b.val) := (hnV.of_le (by omega)).mono hVW
  have hQ : P.qlen b = Q := by
    unfold P Q
    rw [scheme_queryLength cfg _ ht hJ, hdepth]
  have hD : P.dlen b = D := by
    unfold P D
    rw [scheme_storageLength cfg _ ht hJ b _ hdepth, stored_length_eq_two_pow]
  have hInputEnd : (n :: b.val :: tail).length + 1 = answerLeafHeader mode W n jStar ℓ := by
    cases mode with
    | prep => contradiction
    | online | direct =>
      simp only [tail, answerTreeInputTail, List.length_cons, List.length_append, length_pack hWpos,
        hQ, hD, answerLeafHeader, serverPayloadEnd, serverPayloadBase, serverPayloadLength]
      dsimp only [Q, D, J, ℓ]
      omega
  have hI : InputFits W (n :: b.val :: tail) := by
    refine ⟨(hAnswerFit.of_le (by omega)), ?_⟩
    intro v hv
    simp only [List.mem_cons] at hv
    rcases hv with rfl | rfl | h
    · exact (hnV.of_le (by omega)).mono hVW
    · exact (hnV.of_le (by omega)).mono hVW
    · unfold tail answerTreeInputTail at h
      cases mode <;> simp only [List.mem_append] at h
      all_goals
        rcases h with hp | hp
        · exact pack_fits _ hp
        · exact pack_fits _ hp
  have hlevel : ∀ i ≤ ℓ, LevelFits W J jStar i := by
    intro i hi
    obtain ⟨h1, h2, h3, h4, h5⟩ := hlevelV i hi
    exact ⟨h1.mono hVW, h2.mono hVW, h3.mono hVW, h4.mono hVW, h5.mono hVW⟩
  exact ⟨hWpos, hStage, hlevel, hnV.mono hVW, hServer, hI, hInputEnd, hCount, hAnswerFit,
    hBelow, hCallback, hAnswerEq⟩

/-- A scalar emitter with its own address and time bounds, before charging the shared
setup, accumulator, dispatch and output routines. -/
def AnswerScalarsFor {t jStar : ℕ} (cfg : Configuration jStar) (ht : 2 ≤ t)
    (mode : ServerSetupMode) (costScale : ℕ → ℝ) (frontierAllowed : ℕ → ℕ → Prop) : Prop :=
  ∃ (C : ℝ) (k n₀ r : ℕ) (bank : Fin 64 → Fin r) (emit : Fin (t + 1) → Code Basis.standard r),
    bank.Injective ∧
    ∀ n ≥ n₀, ∀ (hn : 2 ≤ n) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
      (b : Fin (t + 1)) (W : ℕ), logWidth k n ≤ W →
      let P := scheme cfg n t hn ht hJ
      let ℓ := serverLeafLevel t b
      let A := answerLeafLength n jStar ℓ
      let B := answerLeafComponents n jStar ℓ
      ∀ a : Bits n × Bits (P.qlen b), ∃ (L T : ℕ) (value : ℕ → Contribution A),
        frontierAllowed n L ∧
        (T : ℝ) ≤ costScale n * (2 : ℝ) ^ (C * (firstTreeStage n : ℝ) ^ (2 * ℓ + 3)) ∧
        answerLeafHeader mode W n jStar ℓ + 1 + packedWordCount W A ≤ L ∧
        AnswerLeafCallbackInBank bank mode W L n jStar ℓ T
          (n :: b.val :: answerTreeInputTail mode P b W a) value (emit b) ∧
        pack W (contributionPrefix value (B * A)) = pack W (P.answer b (P.prep b a.1) a.2)

private theorem eventually_answer_setup_bounds (htree : Legacy.Statements.lem_depir_tree)
    (hcounts : Statements.lem_depir_counts) {t jStar : ℕ} (cfg : Configuration jStar)
    (ht : 2 ≤ t) :
    ∀ᶠ n : ℕ in atTop, 4 ≤ n ∧ t ≤ n ∧ 2 ^ jStar + 2 ≤ n ∧
      ∀ (hn : 2 ≤ n) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n),
        (scheme cfg n t hn ht hJ).toPIRScheme.comm ≤ n := by
  filter_upwards [eventually_ge_atTop (max (max 4 t) (2 ^ jStar + 2)),
    eventually_comm_le_database htree hcounts cfg ht] with n hn hcomm
  exact ⟨by omega, by omega, by omega, hcomm⟩

/-- The online answer allowance pays for the scalar emitter and all shared routines. -/
theorem online_callbacks_of_scalars (htree : Legacy.Statements.lem_depir_tree)
    (hcounts : Statements.lem_depir_counts) {t jStar : ℕ} (cfg : Configuration jStar) (ht : 2 ≤ t)
    (source : AnswerScalarsFor cfg ht .online (fun _ => 1) (fun _ _ => True)) :
    OnlineCallbacksFor cfg ht := by
  obtain ⟨C, k, n₀, r, bank, emit, hbank, hsource⟩ := source
  obtain ⟨C', htime⟩ := online_answer_tree_time_le hcounts ht cfg.cutoff_pos C
  obtain ⟨nSetup, hsetup⟩ := eventually_atTop.1 (eventually_answer_setup_bounds htree hcounts cfg ht)
  let k' := max k (allLeafAnswerWidth t jStar)
  refine ⟨C', k', max n₀ nSetup, r, bank, emit, hbank, ?_⟩
  intro n hn hn₂ hJ b W hW
  dsimp only
  intro a
  obtain ⟨hn₄, htn, hcut, hcomm⟩ := hsetup n (le_of_max_le_right hn)
  have hWidth := (logWidth_mono (le_max_right k (allLeafAnswerWidth t jStar)) le_rfl).trans hW
  have hSourceWidth := (logWidth_mono (le_max_left k (allLeafAnswerWidth t jStar)) le_rfl).trans hW
  obtain ⟨L, T, value, -, hT, hBelow, hCall, hEq⟩ :=
    hsource n (le_of_max_le_left hn) hn₂ hJ b W hSourceWidth a
  refine ⟨L, T, value, htime n hJ b T (by simpa only [one_mul] using hT), ?_⟩
  exact answer_tree_call_of_prepared_callback cfg ht hn₄ htn hcut hJ (hcomm hn₂ hJ)
    hWidth b .online (by simp) bank (emit b) a _ value hBelow hCall hEq

/-- At the cutoff of the final theorem, the direct emitter shares the linear
frontier of the whole answer and the remaining work has subpolynomial overhead. -/
theorem direct_callbacks_of_scalars (htree : Legacy.Statements.lem_depir_tree)
    (hcounts : Statements.lem_depir_counts) {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε)
    (cfg : Configuration (leastStage t ε hε))
    (source : AnswerScalarsFor cfg ht .direct (fun n => n) (fun n L => L ≤ 6 * n)) :
    DirectCallbacksFor ε cfg ht := by
  let jStar := leastStage t ε hε
  obtain ⟨C, k, n₀, r, bank, emit, hbank, hsource⟩ := source
  obtain ⟨K, htime⟩ := eventually_direct_answer_tree_time hcounts ht hε C
  obtain ⟨nTime, htime⟩ := eventually_atTop.1 htime
  obtain ⟨nSetup, hsetup⟩ := eventually_atTop.1 (eventually_answer_setup_bounds htree hcounts cfg ht)
  let k' := max k (allLeafAnswerWidth t jStar)
  refine ⟨K, 6, k', max nTime (max n₀ nSetup), r, bank, emit, hbank, ?_⟩
  intro n hn hn₂ hJ b W hW
  dsimp only
  intro a
  obtain ⟨hn₄, htn, hcut, hcomm⟩ := hsetup n (by omega)
  have hWidth := (logWidth_mono (le_max_right k (allLeafAnswerWidth t jStar)) le_rfl).trans hW
  have hSourceWidth := (logWidth_mono (le_max_left k (allLeafAnswerWidth t jStar)) le_rfl).trans hW
  obtain ⟨L, T, value, hL, hT, hBelow, hCall, hEq⟩ := hsource n (by omega) hn₂ hJ b W hSourceWidth a
  refine ⟨T, value, htime n (le_of_max_le_left hn) b T hT, ?_⟩
  refine answer_tree_call_of_prepared_callback cfg ht hn₄ htn hcut hJ (hcomm hn₂ hJ)
    hWidth b .direct (by simp) bank (emit b) a _ value (hBelow.trans hL) ?_ hEq
  intro i s hi hregs hinvariant houtput
  obtain ⟨y, hexec, hyRegs, hyInvariant, hyOutput, hyIndex, hyBit⟩ :=
    hCall i s hi hregs hinvariant houtput
  exact ⟨y, hexec.mono_bound hL, hyRegs, hyInvariant, hyOutput, hyIndex, hyBit⟩

end DesignPIR.Lib.TreeServers
