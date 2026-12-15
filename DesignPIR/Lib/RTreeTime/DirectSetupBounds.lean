import DesignPIR.Lib.RTreeTime.Lengths
import DesignPIR.Lib.RTreeTime.DirectSetup
import DesignPIR.Lib.TreeServers.AnswerBounds

/-! Linear admission for the dimensions and packed input of a direct TREE leaf. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RTimingFacts TreeBuild TreeServers

/-- The cutoff and the active branch bounds fit both the padded component count
and its product with the output count within twice the database length. -/
theorem direct_setup_counts_le (hcounts : Statements.lem_depir_counts)
    {n t jStar level : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hε : 0 < ε)
    (hStar : jStar ∈ treeTimingStages t ε)
    (hRange : depirTreeRange t ε (firstTreeStage n) jStar)
    (hLevel : level < Nat.clog 2 (t + 1)) :
    2 ^ componentBits (firstTreeStage n) jStar (level + 1) ≤ 2 * n ∧
      outputCount (firstTreeStage n) jStar (level + 1) *
        2 ^ componentBits (firstTreeStage n) jStar (level + 1) ≤ 2 * n := by
  let r := Nat.clog 2 (t + 1)
  let J := firstTreeStage n
  let η := min 1 ε / 4
  have hj : 1 ≤ jStar := hStar.1
  have hη : 0 ≤ η := div_nonneg (le_min zero_le_one hε.le) (by norm_num)
  have hη₄ : η ≤ 1 / 4 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hStage : r * jStar < J := hRange.1
  have hCoeff : (r : ℝ) *
      ((truncationConstant jStar : ℝ) + (2 : ℝ) ^ r * (2 * (jStar : ℝ) + 3)) ≤
      η * (2 : ℝ) ^ jStar := by
    refine hStar.2.trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    dsimp [η]
    have he := le_min zero_le_one hε.le
    linarith
  have hOutput : DepirT.outputCoefficient r jStar * (J : ℝ) ^ (2 * r) ≤
      η * Real.logb 2 (n : ℝ) := by
    have hPow := DepirT.two_pow_firstTreeStage_le hn
    have hBit : (2 : ℝ) ^ J - 1 ≤ Real.logb 2 (n : ℝ) := by dsimp [J]; linarith
    exact hRange.2.1.trans (mul_le_mul_of_nonneg_left hBit hη)
  obtain ⟨hCount, hFlatten, _⟩ := DepirT.leaf_cost_bounds hcounts hn (J := J) (jStar := jStar)
    (r := r) (ℓ := level) (η := η) (ε := 1) rfl hj hStage hLevel
    hη (by linarith) (by linarith) hCoeff hOutput
  have hCount' : ((2 ^ componentBits J jStar (level + 1) : ℕ) : ℝ) ≤ (2 : ℝ) * n := by
    simpa only [component_count_eq_two_pow, Real.rpow_one] using hCount
  have hFlatten' : ((outputCount J jStar (level + 1) *
      2 ^ componentBits J jStar (level + 1) : ℕ) : ℝ) ≤ (2 : ℝ) * n := by
    have hDom := Nat.mul_le_mul_right (2 ^ componentBits J jStar (level + 1))
      (level_lengths_le J jStar (level + 1)).2
    exact (Nat.cast_le.mpr hDom).trans (by
      simpa only [component_count_eq_two_pow, Real.rpow_one] using hFlatten)
  exact ⟨by exact_mod_cast hCount', by exact_mod_cast hFlatten'⟩

private theorem direct_stage_le_comm {n t jStar : ℕ}
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hStar : 1 ≤ jStar)
    (hStage : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) :
    firstTreeStage n ≤ (treeLegacy n t jStar hn ht hStar hStage).toPIRScheme.comm := by
  have hRoot := (level_lengths_le_comm (treeConfiguration hStar) hn ht hStage (Nat.zero_le _)).1
  have hLog : firstTreeStage n ≤ Nat.clog 2 n := by
    rw [TwoClient.first_tree_stage_eq_log_clog hn]
    exact Nat.log_le_self ..
  exact (hLog.trans (clog_le_lagrange_width n)).trans hRoot

private theorem direct_setup_level_values_fit {W n t jStar level : ℕ}
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hStar : 1 ≤ jStar)
    (hStage : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (hLevel : level < (tree t).height)
    (hArgs : Fits W ((2 ^ jStar + 2) *
      ((treeLegacy n t jStar hn ht hStar hStage).toPIRScheme.comm + 1) ^ 2)) :
    Fits W ((selectorDegree jStar level + 2) * (firstTreeStage n + 1) ^ 2) ∧
    Fits W (targetLength (firstTreeStage n) jStar (level + 1) *
      (targetLength (firstTreeStage n) jStar level + 1)) ∧
    Fits W (TreeClient.maskLength (targetLength (firstTreeStage n) jStar level)
      (answerCap (firstTreeStage n) jStar level) *
        (targetLength (firstTreeStage n) jStar level + 1)) ∧
    Fits W (outputCount (firstTreeStage n) jStar (level + 1)) := by
  let J := firstTreeStage n
  let C := (treeLegacy n t jStar hn ht hStar hStage).toPIRScheme.comm
  let N := targetLength J jStar level
  let Q := targetLength J jStar (level + 1)
  let R := outputCount J jStar (level + 1)
  let A := TreeClient.maskLength N (answerCap J jStar level)
  have hN : N ≤ C := (level_lengths_le_comm (treeConfiguration hStar) hn ht hStage hLevel.le).1
  have hQ : Q ≤ C := (level_lengths_le_comm (treeConfiguration hStar) hn ht hStage hLevel).1
  have hR : R ≤ C := (level_lengths_le_comm (treeConfiguration hStar) hn ht hStage hLevel).2
  have hA : A ≤ C := (show A ≤ R from Nat.le_mul_of_pos_left A (output_count_pos J jStar level)).trans hR
  have hJ_C : J ≤ C := direct_stage_le_comm hn ht hStar hStage
  have hSq : Fits W ((C + 1) ^ 2) := hArgs.of_le (Nat.le_mul_of_pos_left _ (by positivity))
  have hProd (k : ℕ) (hk : k ≤ C) : Fits W (k * (N + 1)) := by
    apply hSq.of_le
    rw [pow_two]
    exact Nat.mul_le_mul (hk.trans (Nat.le_succ _)) (Nat.succ_le_succ hN)
  refine ⟨?_, hProd Q hQ, hProd A hA, hSq.of_le (hR.trans ?_)⟩
  · exact hArgs.of_le (Nat.mul_le_mul (Nat.add_le_add_right (selectorDegree_le ..) _)
      (Nat.pow_le_pow_left (Nat.succ_le_succ hJ_C) _))
  · exact (Nat.le_succ C).trans (by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

/-- Per-leaf word, address, and time bounds for the setup of the direct server. -/
structure DirectSetupBounds (n t jStar W B T : ℕ) (b : Fin (t + 1)) : Prop where
  width_pos : 0 < W
  database : Fits W (2 * n)
  server : Fits W (max 2 b.val)
  stage : (serverLeafLevel t b + 1) * jStar ≤ firstTreeStage n
  levels : ∀ i ≤ serverLeafLevel t b, DirectLevelFits W (firstTreeStage n) jStar i
  components : Fits W (answerLeafComponents n jStar (serverLeafLevel t b))
  count : Fits W (answerLeafComponents n jStar (serverLeafLevel t b) *
    answerLeafLength n jStar (serverLeafLevel t b))
  endpoint_fit : Fits W (serverPayloadEnd .direct W n
    (targetLength (firstTreeStage n) jStar (serverLeafLevel t b + 1)) 0)
  endpoint : serverPayloadEnd .direct W n
    (targetLength (firstTreeStage n) jStar (serverLeafLevel t b + 1)) 0 ≤ B
  packed_le : serverPayloadEnd .direct W n
    (targetLength (firstTreeStage n) jStar (serverLeafLevel t b + 1)) 0 ≤ 4 * n
  query_le : targetLength (firstTreeStage n) jStar (serverLeafLevel t b + 1) ≤ n
  answer_le : answerLeafLength n jStar (serverLeafLevel t b) ≤ n
  time : serverSetupTime n jStar (serverLeafLevel t b) ≤ T

/-- Every live leaf setup is admitted with one linear address coefficient and
one linear time coefficient for the given tree and cutoff. -/
theorem eventually_direct_setup_bounds (hcounts : Statements.lem_depir_counts)
    {t jStar : ℕ} {ε : ℝ} (ht : 2 ≤ t) (hε : 0 < ε) (hStar : jStar ∈ treeTimingStages t ε) :
    ∃ Kaddr Ktime n₀ : ℕ, ∀ n ≥ n₀, 2 ≤ n →
      depirTreeRange t ε (firstTreeStage n) jStar → ∀ (b : Fin (t + 1)) (W B : ℕ),
      Kaddr * n ≤ B → n + B ≤ 2 ^ W → DirectSetupBounds n t jStar W B (Ktime * n) b := by
  let r := Nat.clog 2 (t + 1)
  have hj : 1 ≤ jStar := hStar.1
  let cfg := treeConfiguration hj
  obtain ⟨K, hK⟩ := comm_plus_one_sq_linear hcounts ht hj
  let Kaddr := 4 + (2 ^ jStar + 2) * K
  let Ktime := 25 + 70 * (2 ^ jStar * K) * r + 28
  refine ⟨Kaddr, Ktime, max (max 4 t) K, ?_⟩
  intro n hN hn hRange b W B hB hAdmit
  let J := firstTreeStage n
  let level := serverLeafLevel t b
  have hStage : r * jStar < J := hRange.1
  let C := (treeLegacy n t jStar hn ht hj hStage).toPIRScheme.comm
  have hSquare : (C + 1) ^ 2 ≤ K * n := hK n hn hStage
  have hKt : K ≤ n := (le_max_right _ _).trans hN
  have hComm : C ≤ n := by
    by_contra! h
    have hLower : (n + 1) ^ 2 ≤ (C + 1) ^ 2 := Nat.pow_le_pow_left (by omega) _
    have hUpper : K * n ≤ n * n := Nat.mul_le_mul_right _ hKt
    nlinarith only [hLower.trans (hSquare.trans hUpper)]
  have hK4 : 4 ≤ Kaddr := Nat.le_add_right _ _
  have h4B : 4 * n ≤ B := (Nat.mul_le_mul_right n hK4).trans hB
  have fit (a : ℕ) (ha : a ≤ B) : Fits W a := RAddr.fits_of_address_admission hAdmit (by omega)
  have hDB : Fits W (2 * n) := fit _ (by omega)
  have hServer : Fits W (max 2 b.val) := fit _ (by
    have htN : t ≤ n := (le_max_right 4 t).trans ((le_max_left _ K).trans hN)
    have := b.isLt
    omega)
  have hW : 0 < W := by
    by_contra! h
    obtain rfl : W = 0 := by omega
    simp [Fits] at hDB
    omega
  have hLevel : level < r := server_leaf_level_lt_clog ht b
  have hDepth : (tree t).leafDepth (leaves t b) = level + 1 := server_leaf_depth cfg hn ht hStage b
  have hHeight : level + 1 ≤ (tree t).height := hDepth ▸ leaf_depth_le_height (tree t) (leaves t b)
  have hDims := level_lengths_le_comm cfg hn ht hStage hHeight
  have hQ : targetLength J jStar (level + 1) ≤ n := hDims.1.trans hComm
  have hA : answerLeafLength n jStar level ≤ n := hDims.2.trans hComm
  have hPacked : serverPayloadEnd .direct W n (targetLength J jStar (level + 1)) 0 ≤ 4 * n :=
    (server_payload_end_le .direct hW n (targetLength J jStar (level + 1)) 0).trans
      (by change 3 + targetLength J jStar (level + 1) + n ≤ 4 * n; omega)
  have hCapArgs := fit ((2 ^ jStar + 2) * (C + 1) ^ 2) (by
    calc
      _ ≤ (2 ^ jStar + 2) * (K * n) := Nat.mul_le_mul_left _ hSquare
      _ ≤ B := by
        rw [← Nat.mul_assoc]
        exact (Nat.mul_le_mul_right n (Nat.le_add_left _ _)).trans hB)
  have hLevels (i : ℕ) (hi : i ≤ level) : DirectLevelFits W J jStar i := by
    have hCounts := direct_setup_counts_le hcounts hn hε hStar hRange (hi.trans_lt hLevel)
    have hWidthFit : Fits W (componentBits J jStar (i + 1)) :=
      hDB.of_le (Nat.lt_two_pow_self.le.trans hCounts.1)
    obtain ⟨hCaps, hQuery, hAnswer, hOut⟩ := direct_setup_level_values_fit hn ht hj hStage
      (show i < (tree t).height by omega) hCapArgs
    exact ⟨hWidthFit, hCaps, hQuery, hAnswer, hOut⟩
  have hCounts := direct_setup_counts_le hcounts hn hε hStar hRange hLevel
  have hTotalCount : Fits W (answerLeafComponents n jStar level * answerLeafLength n jStar level) :=
    hDB.of_le (by rw [Nat.mul_comm]; exact hCounts.2)
  have hCost : serverSetupTime n jStar level ≤ Ktime * n := by
    have hStageSteps := (stage_steps_le_comm cfg hn ht hStage).trans (Nat.mul_le_mul_left 25 hComm)
    have hStageSq : J ^ 2 ≤ K * n := (Nat.pow_le_pow_left
      ((direct_stage_le_comm hn ht hj hStage).trans (Nat.le_succ C)) 2).trans hSquare
    have hDimension : 70 * (2 ^ jStar * J ^ 2) * (level + 1) ≤ 70 * (2 ^ jStar * (K * n)) * r :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hStageSq)) (by omega)
    calc
      _ ≤ TwoClient.stageSteps n + 70 * (2 ^ jStar * J ^ 2) * (level + 1) + 28 :=
        server_setup_time_le (by omega)
      _ ≤ 25 * n + 70 * (2 ^ jStar * (K * n)) * r + 28 * n :=
        Nat.add_le_add (Nat.add_le_add hStageSteps hDimension) (by omega)
      _ = _ := by dsimp [Ktime]; ring
  exact ⟨hW, hDB, hServer, (Nat.mul_le_mul_right _ (by omega : level + 1 ≤ r)).trans hStage.le,
    hLevels, hDB.of_le hCounts.1, hTotalCount, fit _ (hPacked.trans h4B),
    hPacked.trans h4B, hPacked, hQ, hA, hCost⟩

/-- Instantiate the direct setup certificate using the admitted per-leaf bounds. -/
theorem DirectSetupBounds.execBounded {n t jStar W B T : ℕ} {b : Fin (t + 1)}
    (bounds : DirectSetupBounds n t jStar W B T b) (hn : 2 ≤ n) {x : Data 24}
    (hheader : x.mem 1 = n) :
    ∃ y, ExecBounded W B (directServerSetupCode jStar (serverLeafLevel t b)) x y T ∧
      DirectServerSetupResult W n jStar (serverLeafLevel t b) x y := by
  have hend := bounds.endpoint
  have hB : 1 < B := by
    simp only [serverPayloadEnd, serverPayloadBase, serverPayloadLength] at hend
    omega
  obtain ⟨y, hy, result⟩ := direct_server_setup_execBounded hheader hB hn bounds.database
    bounds.stage bounds.levels bounds.components bounds.endpoint_fit
  exact ⟨y, hy.mono bounds.time, result⟩

/-- The direct setup's query and answer registers agree with TREE at the selected leaf. -/
theorem DirectServerSetupResult.tree_lengths {W n t jStar : ℕ} {b : Fin (t + 1)}
    {x y : Data 24} (result : DirectServerSetupResult W n jStar (serverLeafLevel t b) x y)
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hStar : 1 ≤ jStar)
    (hStage : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) :
    y.regs 1 = (TREE n t jStar hn ht hStar hStage).toPIRScheme.qlen b ∧
      y.regs 2 = (TREE n t jStar hn ht hStar hStage).toPIRScheme.alen b := by
  let cfg := treeConfiguration hStar
  have hq := scheme_queryLength cfg hn ht hStage b
  have ha := scheme_answerLength cfg hn ht hStage b
  rw [server_leaf_depth cfg hn ht hStage b] at hq ha
  rw [TREE_toPIRScheme]
  exact ⟨result.queryLength.trans hq.symm, result.answerLength.trans ha.symm⟩

end DesignPIR.Lib.RTreeTime
