import DesignPIR.Lib.TreeServers.Contracts
import DesignPIR.Lib.TreeBuild.Bounds
import DesignPIR.Lib.TreeServers.LengthBounds
import DesignPIR.Lib.TreeServers.LengthEmit
import DesignPIR.Lib.RamKit.Word

/-! One uniform word-RAM program returns the full lengths of the concrete tree. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM TreeBuild Finset Filter

private def firstStageBank : Fin 8 → Fin 20 := Fin.castAdd 12

private def initLevelRegisters : Code Basis.standard 20 :=
  .seq (.op (.copy 0 1)) <|
  .seq (.op (.copy 1 2)) <|
  .seq (.op (.const 2 1)) <|
  .seq (.op (.const 3 0)) <|
       (.op (.const 16 0))

private def lengthsSetupCode : Code Basis.standard 20 :=
  .seq (.op (.const 17 1)) <|
  .seq (.op (.load 0 17)) <|
  .seq (TwoClient.stageCode.rename firstStageBank) initLevelRegisters

private theorem init_level_registers_exec {W J width : ℕ} {x : Data 20}
    (hJ : x.regs 1 = J) (hW : x.regs 2 = width) (hfit : Fits W 1) :
    ∃ y, Exec W initLevelRegisters x y 5 ∧ y.regs 0 = J ∧ y.regs 1 = width ∧ y.regs 2 = 1 ∧
      y.regs 3 = 0 ∧ y.regs 16 = 0 := by
  have hzero := hfit.of_le (by decide : 0 ≤ 1)
  unfold initLevelRegisters
  wram_exec (disch := assumption) [hJ, hW]
  wram_simp

private theorem lengths_setup_code_exec {W n : ℕ} (hn : 2 ≤ n) (hfit : Fits W (2 * n)) :
    ∃ y, ExecWithin W lengthsSetupCode (.init [n]) y (TwoClient.stageSteps n + 7) ∧
      y.regs 0 = firstTreeStage n ∧ y.regs 1 = lagrangeWidth (firstTreeStage n) ∧
      y.regs 2 = 1 ∧ y.regs 3 = 0 ∧ y.regs 16 = 0 := by
  let x : Data 20 := .init [n]
  let x₁ := x.set 17 1
  let x₂ := x₁.set 0 n
  have hfit₁ : Fits W 1 := hfit.of_le (by omega)
  have h₁ : ExecWithin W (.op (.const 17 1) : Code Basis.standard 20) x x₁ 1 :=
    ExecWithin.const hfit₁
  have h₂ : ExecWithin W (.op (.load 0 17) : Code Basis.standard 20) x₁ x₂ 1 := by
    exact ExecWithin.load
  have hstage : (x₂.comap firstStageBank).regs 0 = n := by change x₂.regs 0 = n; simp [x₂, Data.set]
  obtain ⟨u, hu, _, _, hu1, hu2⟩ := TwoClient.stage_code_exec (x₂.comap firstStageBank) hn hstage hfit
  have hb : firstStageBank.Injective := Fin.castAdd_injective 8 12
  let x₃ := u.extend firstStageBank x₂
  have reg (i : Fin 8) : x₃.regs (firstStageBank i) = u.regs i := hb.extend_apply ..
  obtain ⟨y, hy, hdata⟩ := init_level_registers_exec ((reg 1).trans hu1) ((reg 2).trans hu2) hfit₁
  refine ⟨y, ?_, hdata⟩
  exact (h₁.seq (h₂.seq ((hu.rename hb).seq hy.within))).mono (by omega)

/-- The level index of each leaf's parent, listed in server-number order. -/
def leafParentDepths (t : ℕ) : List ℕ :=
  List.ofFn fun b : Fin (t + 1) => (tree t).leafDepth (leaves t b) - 1

@[simp] theorem leaf_parent_depths_length (t : ℕ) : (leafParentDepths t).length = t + 1 := by
  simp [leafParentDepths]

private def lengthsLevelBase : ℕ := 2
private def lengthsOutputBase (t : ℕ) : ℕ := lengthsLevelBase + 3 * (tree t).height
private def emitBank : Fin 4 → Fin 20 := ![16, 0, 17, 18]

/-- Compute the initial stage once, write a row for each depth, and return the length list
in server-number order. The tree and cutoff determine the program. -/
def treeLengthsCode (t jStar : ℕ) : Code Basis.standard 20 :=
  .seq lengthsSetupCode <|
  .seq (lengthTableCode lengthsLevelBase jStar (depthWeights (tree t)) 0) <|
  emitTreeLengthsCode (leafParentDepths t) lengthsLevelBase (lengthsOutputBase t) emitBank

private def lengthsWordBound (t : ℕ) : ℕ := lengthsOutputBase t + (1 + 3 * (t + 1))

private def lengthsWidth (t jStar : ℕ) : ℕ :=
  4 + ∑ level ∈ range (tree t).height, storageWidth jStar level

private theorem tree_height_le_t (t : ℕ) : (tree t).height ≤ t :=
  (tree_height_le t).trans (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := t)))

private theorem parent_depth_lt_height (htree : Legacy.Statements.lem_depir_tree) {n t jStar : ℕ}
    (cfg : Configuration jStar) (hn : 2 ≤ n) (ht : 2 ≤ t)
    (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) :
    ∀ level ∈ leafParentDepths t, level < (tree t).height := by
  intro level hlevel
  obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hlevel
  have hb := leaf_depth_le_height (tree t) (leaves t b)
  obtain ⟨_, hd, -⟩ := scheme_leaf_bounds cfg hn ht hJ htree b
  omega

private theorem length_payload_eq (htree : Legacy.Statements.lem_depir_tree) {n t jStar : ℕ}
    (cfg : Configuration jStar) (hn : 2 ≤ n) (ht : 2 ≤ t)
    (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) :
    let J := firstTreeStage n
    treeLengthPayload (leafParentDepths t)
      (fun level => targetLength J jStar (level + 1))
      (fun level => outputCount J jStar (level + 1))
      (fun level => 2 ^ storageBits J jStar level)
      (weightedSeed J jStar (depthWeights (tree t)) 0) = schemeLengths (scheme cfg n t hn ht hJ) := by
  dsimp only
  let P := scheme cfg n t hn ht hJ
  let J := firstTreeStage n
  have hq : (leafParentDepths t).map (fun level => targetLength J jStar (level + 1)) =
      List.ofFn P.qlen := by
    rw [leafParentDepths, List.map_ofFn]
    congr 1
    funext b
    obtain ⟨ℓ, hd, -⟩ := scheme_leaf_bounds cfg hn ht hJ htree b
    simp only [Function.comp_apply, hd, Nat.add_sub_cancel]
    rw [scheme_queryLength cfg hn ht hJ b, hd]
  have ha : (leafParentDepths t).map (fun level => outputCount J jStar (level + 1)) =
      List.ofFn P.alen := by
    rw [leafParentDepths, List.map_ofFn]
    congr 1
    funext b
    obtain ⟨ℓ, hd, -⟩ := scheme_leaf_bounds cfg hn ht hJ htree b
    simp only [Function.comp_apply, hd, Nat.add_sub_cancel]
    rw [scheme_answerLength cfg hn ht hJ b, hd]
  have hdlen : (leafParentDepths t).map (fun level => 2 ^ storageBits J jStar level) =
      List.ofFn P.dlen := by
    rw [leafParentDepths, List.map_ofFn]
    congr 1
    funext b
    obtain ⟨ℓ, hd, _, _, hstorage, -⟩ := scheme_leaf_bounds cfg hn ht hJ htree b
    simp only [Function.comp_apply, hd, Nat.add_sub_cancel]
    change _ = (scheme cfg n t hn ht hJ).dlen b
    rw [hstorage, stored_length_eq_two_pow]
  change _ = schemeLengths P
  rw [weighted_seed_eq_seed_length]
  have hs : P.slen = seedLength J jStar (tree t) 0 := scheme_seedLength cfg hn ht hJ
  change seedLength J jStar (tree t) 0 ::
    ((leafParentDepths t).map (fun level => targetLength J jStar (level + 1)) ++
      (leafParentDepths t).map (fun level => outputCount J jStar (level + 1)) ++
      (leafParentDepths t).map (fun level => 2 ^ storageBits J jStar level)) = schemeLengths P
  rw [← hs, hq, ha, hdlen]
  rfl

private theorem count_weight_le {t count : ℕ} (hc : count ∈ depthWeights (tree t)) : count ≤ t := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
  have hlen : (internalDepths (tree t) 0).length = t := by
    rw [internal_depths_length]
    have hm := BinaryTree.numLeaves_eq_numNodes_succ (tree t)
    have hcount := tree_numLeaves t
    omega
  exact (List.count_le_length ..).trans hlen.le

private theorem level_fits_of_comm_le {W n t jStar level : ℕ} (cfg : Configuration jStar)
    (hn : 4 ≤ n) (ht : 2 ≤ t) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (hComm : (scheme cfg n t (by omega) ht hJ).toPIRScheme.comm ≤ n)
    (hLevel : level < (tree t).height) (hcut : 2 ^ jStar + 2 ≤ n)
    (hW : logWidth (lengthsWidth t jStar) n ≤ W) :
    LevelFits W (firstTreeStage n) jStar level := by
  let J := firstTreeStage n
  let N := targetLength J jStar level
  let Q := targetLength J jStar (level + 1)
  let R := outputCount J jStar (level + 1)
  let A := TreeClient.maskLength N (answerCap J jStar level)
  have hN : N ≤ n := (level_lengths_le_comm cfg (by omega) ht hJ hLevel.le).1.trans hComm
  have hQ : Q ≤ n := (level_lengths_le_comm cfg (by omega) ht hJ hLevel).1.trans hComm
  have hR : R ≤ n := (level_lengths_le_comm cfg (by omega) ht hJ hLevel).2.trans hComm
  have hA : A ≤ n := (Nat.le_mul_of_pos_left A (output_count_pos J jStar level)).trans hR
  have hJ_N : J ≤ N := by
    have hJm : J ≤ Nat.clog 2 n := by
      rw [show J = firstTreeStage n from rfl, TwoClient.first_tree_stage_eq_log_clog (by omega)]
      exact (Nat.log_lt_self 2 (Nat.clog_pos (by decide) (by omega)).ne').le
    exact (hJm.trans (clog_le_lagrange_width n)).trans (target_length_mono J jStar (Nat.zero_le level))
  have hk4 : 4 ≤ lengthsWidth t jStar := Nat.le_add_right _ _
  have hfit (x : ℕ) (hx : x ≤ (n + 1) ^ 3) : Fits W x := by
    apply RamKit.fits_of_lt_succ_pow ((logWidth_mono hk4 le_rfl).trans hW)
    exact hx.trans_lt (Nat.pow_lt_pow_right (by omega) (by decide : (3 : ℕ) < 4))
  have hpow2 : (n + 1) * (n + 1) ≤ (n + 1) ^ 3 := by
    rw [← pow_two]
    exact Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
  have hmult (k : ℕ) (hk : k ≤ n) : Fits W (k * (N + 1)) :=
    hfit _ ((Nat.mul_le_mul (hk.trans (Nat.le_succ n)) (Nat.succ_le_succ hN)).trans hpow2)
  refine ⟨?_, ?_, hmult Q hQ, hmult A hA, RamKit.fits_of_le_of_log_width (by omega) hW hR⟩
  · have hk : storageWidth jStar level ≤ lengthsWidth t jStar :=
      (Finset.single_le_sum (f := storageWidth jStar) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr hLevel)).trans (Nat.le_add_left _ _)
    exact stored_length_fits (by omega) ((logWidth_mono hk le_rfl).trans hW)
  · apply hfit
    have he : selectorDegree jStar level + 2 ≤ n := (Nat.add_le_add_right (selectorDegree_le ..) _).trans hcut
    change (selectorDegree jStar level + 2) * (J + 1) ^ 2 ≤ (n + 1) ^ 3
    calc
      _ ≤ (n + 1) * (n + 1) ^ 2 := Nat.mul_le_mul (he.trans (Nat.le_succ n))
        (Nat.pow_le_pow_left (Nat.succ_le_succ (hJ_N.trans hN)) _)
      _ = _ := (pow_succ' (n + 1) 2).symm

/-- The instruction budget of the complete length routine, excluding the final halt. -/
def treeLengthsTime (n t jStar : ℕ) : ℕ :=
  TwoClient.stageSteps n + 7 + lengthTableTime (firstTreeStage n) jStar (depthWeights (tree t)) 0 +
    (12 * (t + 1) + 5)

set_option maxHeartbeats 1200000 in
/-- Execution of the full lengths code, including its addressed list, on the exact TREE. -/
theorem tree_lengths_code_exec (htree : Legacy.Statements.lem_depir_tree) {W n t jStar : ℕ}
    (cfg : Configuration jStar) (hn : 4 ≤ n) (ht : 2 ≤ t)
    (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (hComm : (scheme cfg n t (by omega) ht hJ).toPIRScheme.comm ≤ n)
    (hcut : 2 ^ jStar + 2 ≤ n) (hend : lengthsWordBound t ≤ n)
    (hW : logWidth (lengthsWidth t jStar) n ≤ W) :
    let P := scheme cfg n t (by omega) ht hJ
    ∃ y, ExecWithin W (treeLengthsCode t jStar) (.init [n]) y (treeLengthsTime n t jStar) ∧
      y.mem (y.regs 0) = (schemeLengths P).length ∧
      Block.HoldsList (y.regs 0 + 1) (schemeLengths P) y.mem ∧
      Fits W (y.regs 0 + (schemeLengths P).length) := by
  dsimp only
  let J := firstTreeStage n
  let counts := depthWeights (tree t)
  let P := scheme cfg n t (show 2 ≤ n by omega) ht hJ
  have hk4 : 4 ≤ lengthsWidth t jStar := Nat.le_add_right _ _
  have hk1 : 1 ≤ lengthsWidth t jStar := by omega
  have htN : t ≤ n := by unfold lengthsWordBound at hend; omega
  have hfitPoly (m : ℕ) (hm : m ≤ (n + 1) ^ 2) : Fits W m := by
    apply RamKit.fits_of_lt_succ_pow ((logWidth_mono hk4 le_rfl).trans hW)
    exact hm.trans_lt (Nat.pow_lt_pow_right (by omega) (by decide : (2 : ℕ) < 4))
  have hfit (m : ℕ) (hm : m ≤ n) : Fits W m := RamKit.fits_of_le_of_log_width hk1 hW hm
  have htwo : Fits W (2 * n) := hfitPoly _ (by rw [pow_two]; nlinarith only [Nat.zero_le n])
  obtain ⟨x, hx, h0, h1, h2, h3, h16⟩ := lengths_setup_code_exec (by omega) htwo
  have hstage : (0 + counts.length) * jStar ≤ J := by
    simp only [counts, depth_weights_length, Nat.zero_add]
    exact ((Nat.mul_le_mul_right _ (tree_height_le t)).trans hJ.le)
  have hvalues (i : ℕ) (hi : i < counts.length) : LevelFits W J jStar (0 + i) := by
    simp only [Nat.zero_add]
    exact level_fits_of_comm_le cfg hn ht hJ hComm (by simpa only [counts, depth_weights_length] using hi)
      hcut hW
  have hcount (k : ℕ) (hk : k ∈ counts) : Fits W k := hfit _ ((count_weight_le hk).trans htN)
  have hfitJ : Fits W J := hfit _ ((level_lengths_le_comm cfg (by omega) ht hJ (level := 0)
    (Nat.zero_le _)).1.trans hComm |> fun hh => by
      have hJm : J ≤ Nat.clog 2 n := by
        rw [show J = firstTreeStage n from rfl, TwoClient.first_tree_stage_eq_log_clog (by omega)]
        exact (Nat.log_lt_self 2 (Nat.clog_pos (by decide) (by omega)).ne').le
      exact (hJm.trans (clog_le_lagrange_width n)).trans hh)
  have hfitAddr : Fits W (lengthsLevelBase + 3 * (0 + counts.length)) := by
    simp only [counts, depth_weights_length, Nat.zero_add]
    exact hfit _ ((Nat.le_add_right _ _).trans hend)
  have hfitSeed : Fits W (x.regs 16 + weightedSeed J jStar counts 0) := by
    rw [h16, Nat.zero_add]
    dsimp only [counts]
    rw [weighted_seed_eq_seed_length, ← scheme_seedLength cfg (show 2 ≤ n by omega) ht hJ]
    refine hfitPoly _ ((scheme_seedLength_le_mul_comm cfg (by omega) ht hJ).trans ?_)
    rw [pow_two]
    exact Nat.mul_le_mul (htN.trans (Nat.le_succ _)) (hComm.trans (Nat.le_succ _))
  obtain ⟨z, hz, htable, _, hseed⟩ := length_table_code_exec counts hstage h0 h1 h2 h3 hfitJ
    hfitAddr hvalues hcount hfitSeed
  have htable' : ∀ i < (tree t).height, ∀ tag : Fin 3,
      z.mem (lengthsLevelBase + 3 * i + tag.val) = levelValues J jStar i tag := by
    intro i hi tag
    have hi' : i < counts.length := by simpa only [counts, depth_weights_length] using hi
    simpa only [Nat.zero_add] using htable i hi' tag
  have hword := hfit (lengthsWordBound t) hend
  obtain ⟨y, hy, _, hptr, hheader, hwords, _, _⟩ := emitTreeLengthsCode_exec
    (x := z) (leafParentDepths t) lengthsLevelBase (lengthsOutputBase t) emitBank
    (fun i => targetLength J jStar (i + 1)) (fun i => outputCount J jStar (i + 1))
    (fun i => 2 ^ storageBits J jStar i) (by decide)
    (parent_depth_lt_height htree cfg (by omega) ht hJ) htable' le_rfl
    (by simpa only [leaf_parent_depths_length, lengthsWordBound] using hword)
  have hout : treeLengthPayload (leafParentDepths t)
      (fun i => targetLength J jStar (i + 1)) (fun i => outputCount J jStar (i + 1))
      (fun i => 2 ^ storageBits J jStar i) (z.regs (emitBank 0)) = schemeLengths P := by
    change treeLengthPayload (leafParentDepths t)
      (fun i => targetLength J jStar (i + 1)) (fun i => outputCount J jStar (i + 1))
      (fun i => 2 ^ storageBits J jStar i) (z.regs 16) = _
    rw [hseed, h16, Nat.zero_add]
    exact length_payload_eq htree cfg (by omega) ht hJ
  change y.regs 0 = lengthsOutputBase t at hptr
  have hfitOut : Fits W (lengthsOutputBase t + (schemeLengths P).length) := by
    rw [← hout, treeLengthPayload_length, leaf_parent_depths_length]
    exact hword
  rw [hout] at hheader hwords
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · exact (hx.seq (hz.seq hy.within)).mono (by
      simp only [treeLengthsTime, counts, J, leaf_parent_depths_length]; omega)
  · rwa [hptr]
  · rwa [hptr]
  · rwa [hptr]

/-- The exact dimensions, seed and stored lengths are computable in the absolute client
allowance of `lem:client-time` (2) at every fixed positive cutoff. -/
theorem lengths_for (htree : Legacy.Statements.lem_depir_tree) (hcounts : Statements.lem_depir_counts)
    {t jStar : ℕ} (cfg : Configuration jStar) (ht : 2 ≤ t) : LengthsFor 200 cfg ht := by
  let k := lengthsWidth t jStar
  obtain ⟨nC, hcomm⟩ := eventually_atTop.1 (eventually_comm_le_database htree hcounts cfg ht)
  let n₀ := max 4 (max nC (max (2 ^ jStar + 2) (lengthsWordBound t)))
  refine ⟨20, (treeLengthsCode t jStar).program 0, k, n₀, fun n hn hn₂ hJ => ?_⟩
  let P := scheme cfg n t hn₂ ht hJ
  let C := P.toPIRScheme.comm
  let J := firstTreeStage n
  let B := 2 ^ jStar * J ^ 2
  have hn' := le_of_max_le_right hn
  have hn₄ : 4 ≤ n := (le_max_left _ _).trans hn
  have hnC := hcomm n (le_of_max_le_left hn') hn₂ hJ
  have hcut : 2 ^ jStar + 2 ≤ n := le_of_max_le_left (le_of_max_le_right hn')
  have hend : lengthsWordBound t ≤ n := le_of_max_le_right (le_of_max_le_right hn')
  have h1J : 1 ≤ J := by omega
  have hB : 1 ≤ B := Nat.mul_pos Nat.one_le_two_pow (Nat.one_le_pow 2 J h1J)
  have hC : 1 ≤ C := (output_count_pos J jStar 0).trans (level_lengths_le_comm cfg hn₂ ht hJ
    (level := 0) (Nat.zero_le _)).2
  have hT := stage_steps_le_comm cfg hn₂ ht hJ
  have hTable := (length_table_time_le (jStar := jStar) h1J (depthWeights (tree t)) 0).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left (70 * B)
      (by simpa only [depth_weights_length] using tree_height_le_t t)) 1)
  have hbound : treeLengthsTime n t jStar + 1 ≤ 200 * (t * B * C) := by
    have hCt : C ≤ t * B * C := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) hB)
    have hBt : t * B ≤ t * B * C := Nat.le_mul_of_pos_right _ hC
    have ht' : t ≤ t * B * C := (Nat.le_mul_of_pos_right _ hB).trans hBt
    have hone : 1 ≤ t * B * C := (show 1 ≤ t by omega).trans ht'
    change TwoClient.stageSteps n ≤ 25 * C at hT
    unfold treeLengthsTime
    change TwoClient.stageSteps n + 7 + lengthTableTime J jStar (depthWeights (tree t)) 0 +
      (12 * (t + 1) + 5) + 1 ≤ 200 * (t * B * C)
    rw [show 70 * B * t = 70 * (t * B) by ac_rfl] at hTable
    omega
  have hp : LengthsWithin ((treeLengthsCode t jStar).program 0) k P
      (treeLengthsTime n t jStar + 1) := by
    apply RamKit.runs_within_of_exec
    · intro W hW a
      have hf := RamKit.fits_of_le_of_log_width (k := k) (by
        dsimp only [k, lengthsWidth]; omega) hW (le_refl n)
      exact ⟨hf.of_le (by simpa using (show 1 ≤ n by omega)), by simpa using hf⟩
    · intro W hW a
      exact tree_lengths_code_exec htree cfg hn₄ ht hJ hnC hcut hend hW
  dsimp only
  intro W hW
  obtain ⟨hfit, hprog⟩ := hp W hW
  refine ⟨hfit, hprog.mono (fun _ _ => ?_) (fun _ _ hw => hw)⟩
  apply hbound.trans
  apply Nat.le_floor
  change ((200 * (t * B * C) : ℕ) : ℝ) ≤ _
  apply le_of_eq
  push_cast
  simp only [B, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

end DesignPIR.Lib.TreeServers
