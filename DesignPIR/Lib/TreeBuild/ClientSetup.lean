import DesignPIR.Lib.TreeClient.Dimensions
import DesignPIR.Lib.TreeBuild.Bounds
import DesignPIR.Lib.RamKit.Word

/-! The client's depth table and seed length, with no stored-length arithmetic. -/

namespace DesignPIR.Lib.TreeBuild

open Cslib.WordRAM TreeClient TreeServers

/-- At a node depth the client records the current target and output lengths, the next
target length, the answer weight count, the next output length, and the two subset caps. -/
def clientLevelValues (J jStar level : ℕ) : Fin 7 → ℕ :=
  ![targetLength J jStar level, outputCount J jStar level,
    targetLength J jStar (level + 1), answerWeightCount J jStar level,
    outputCount J jStar (level + 1), queryCap J jStar level, answerCap J jStar level]

private def dimensionsBank : Fin 16 → Fin 21 := Fin.castAdd 5

private def storeClientField (offset : ℕ) (source : Fin 21) : Code Basis.standard 21 :=
  .seq (.op (.const 18 offset)) <|
  .seq (.op (.bin .add 18 17 18)) <|
       (.op (.store 18 source))

private def recordClientLevel (level count : ℕ) : Code Basis.standard 21 :=
  .seq (storeClientField (7 * level) 1) <|
  .seq (storeClientField (7 * level + 1) 2) <|
  .seq (storeClientField (7 * level + 2) 4) <|
  .seq (storeClientField (7 * level + 3) 5) <|
  .seq (storeClientField (7 * level + 4) 6) <|
  .seq (storeClientField (7 * level + 5) 10) <|
  .seq (storeClientField (7 * level + 6) 8) <|
  .seq (.op (.const 19 count)) <|
  .seq (.op (.bin .mul 20 19 4)) <|
  .seq (.op (.bin .add 16 16 20)) <|
  .seq (.op (.copy 1 4)) <|
       (.op (.copy 2 6))

private theorem recordClientLevel_exec {W J jStar base level count : ℕ} {x : Data 21}
    (hbase : x.regs 17 = base) (hN : x.regs 1 = targetLength J jStar level)
    (hR : x.regs 2 = outputCount J jStar level)
    (hQ : x.regs 4 = targetLength J jStar (level + 1))
    (hA : x.regs 5 = answerWeightCount J jStar level)
    (hR' : x.regs 6 = outputCount J jStar (level + 1))
    (hcapQ : x.regs 10 = queryCap J jStar level)
    (hcapA : x.regs 8 = answerCap J jStar level)
    (hcount : Fits W count) (haddr : Fits W (base + 7 * level + 6))
    (hseed : Fits W (x.regs 16 + count * targetLength J jStar (level + 1))) :
    ∃ y, Exec W (recordClientLevel level count) x y 26 ∧
      (∀ tag : Fin 7, y.mem (base + 7 * level + tag.val) = clientLevelValues J jStar level tag) ∧
      (∀ p, p < base + 7 * level ∨ base + 7 * level + 7 ≤ p → y.mem p = x.mem p) ∧
      y.regs 16 = x.regs 16 + count * targetLength J jStar (level + 1) ∧
      y.regs 17 = base ∧ y.regs 0 = x.regs 0 ∧
      y.regs 1 = targetLength J jStar (level + 1) ∧
      y.regs 2 = outputCount J jStar (level + 1) := by
  have hprod : Fits W (count * targetLength J jStar (level + 1)) :=
    hseed.of_le (Nat.le_add_left _ _)
  unfold recordClientLevel storeClientField
  wram_exec (disch := first | assumption | exact haddr.of_le (by omega)) [hQ, hbase]
  refine ⟨fun tag => ?_, fun p hp => ?_, ?_⟩
  · fin_cases tag <;>
      simp [clientLevelValues, Data.set, Data.write, Function.update,
        hN, hR, hA, hR', hcapQ, hcapA, Nat.add_assoc]
  · simp [Data.set, Data.write, Function.update,
      show p ≠ base + 7 * level by omega,
      show p ≠ base + (7 * level + 1) by omega,
      show p ≠ base + (7 * level + 2) by omega,
      show p ≠ base + (7 * level + 3) by omega,
      show p ≠ base + (7 * level + 4) by omega,
      show p ≠ base + (7 * level + 5) by omega,
      show p ≠ base + (7 * level + 6) by omega]
  · wram_simp [hbase, hQ, hR']

/-- Build seven metadata words per depth. Registers 0–2 start with `J` and the current
dimensions. Register 16 accumulates the seed count and register 17 holds the table base. -/
def clientSetupLevelsCode (jStar : ℕ) : List ℕ → ℕ → Code Basis.standard 21
  | [], _ => .op (.copy 0 0)
  | count :: counts, level =>
    .seq ((messageDimensionsCode jStar level).rename dimensionsBank)
      (.seq (recordClientLevel level count) (clientSetupLevelsCode jStar counts (level + 1)))

/-- The setup charges both capped binomial sums and the stores and seed update at each depth. -/
def clientSetupLevelsTime (J jStar : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 1
  | _ :: counts, level =>
    messageDimensionsTime J jStar level + 26 + clientSetupLevelsTime J jStar counts (level + 1)

set_option maxHeartbeats 1200000 in
/-- The dimensions advance after each stored row, and memory outside the written rows is preserved. -/
theorem clientSetupLevelsCode_execWithin {W J jStar base level : ℕ} (counts : List ℕ) {x : Data 21}
    (hstage : (level + counts.length) * jStar ≤ J)
    (hJ : x.regs 0 = J) (hN : x.regs 1 = targetLength J jStar level)
    (hR : x.regs 2 = outputCount J jStar level) (hbase : x.regs 17 = base)
    (haddr : Fits W (base + 7 * (level + counts.length)))
    (hfits : ∀ i < counts.length, MessageDimensionsFit W J jStar (level + i))
    (hcounts : ∀ count ∈ counts, Fits W count)
    (hseed : Fits W (x.regs 16 + weightedSeed J jStar counts level)) :
    ∃ y, ExecWithin W (clientSetupLevelsCode jStar counts level) x y
        (clientSetupLevelsTime J jStar counts level) ∧
      (∀ i < counts.length, ∀ tag : Fin 7,
        y.mem (base + 7 * (level + i) + tag.val) = clientLevelValues J jStar (level + i) tag) ∧
      (∀ p, p < base + 7 * level ∨ base + 7 * (level + counts.length) ≤ p → y.mem p = x.mem p) ∧
      y.regs 16 = x.regs 16 + weightedSeed J jStar counts level ∧
      y.regs 17 = base ∧ y.regs 0 = J := by
  induction counts generalizing level x with
  | nil =>
    refine ⟨x.set 0 (x.regs 0), ExecWithin.copy, ?_, ?_, ?_⟩
    · simp
    · intros
      rfl
    · wram_simp [weightedSeed, hbase, hJ]
  | cons count counts ih =>
    have hstage₀ : level * jStar ≤ J :=
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans hstage
    have hf₀ : MessageDimensionsFit W J jStar level := by
      simpa only [Nat.add_zero] using hfits 0 (by simp)
    obtain ⟨u, hu, huJ, huN, huR, huQ, huA, huR', huCapA, huCapQ, huMem⟩ :=
      messageDimensionsCode_execWithin (x := x.comap dimensionsBank) hstage₀ hJ hN hR hf₀
    have hb : dimensionsBank.Injective := Fin.castAdd_injective 16 5
    let z := u.extend dimensionsBank x
    have hz := hu.rename hb
    have hzRegs (i : Fin 16) : z.regs (dimensionsBank i) = u.regs i := hb.extend_apply ..
    have hzSeed : z.regs 16 = x.regs 16 := Function.extend_apply' _ _ _ (by decide)
    have hzBase : z.regs 17 = base := (Function.extend_apply' _ _ _ (by decide)).trans hbase
    have haddr₀ : Fits W (base + 7 * level + 6) := haddr.of_le (by simp; omega)
    have hseed₀ : Fits W (z.regs 16 + count * targetLength J jStar (level + 1)) := by
      rw [hzSeed]
      exact hseed.of_le (by simp only [weightedSeed]; omega)
    obtain ⟨v, hv, hvTable, hvMem, hvSeed, hvBase, hvJ, hvN, hvR⟩ :=
      recordClientLevel_exec hzBase ((hzRegs 1).trans huN) ((hzRegs 2).trans huR)
        ((hzRegs 4).trans huQ) ((hzRegs 5).trans huA) ((hzRegs 6).trans huR')
        ((hzRegs 10).trans huCapQ) ((hzRegs 8).trans huCapA)
        (hcounts count (by simp)) haddr₀ hseed₀
    have htail : level + 1 + counts.length = level + (count :: counts).length := by simp; omega
    have hvFits (i : ℕ) (hi : i < counts.length) : MessageDimensionsFit W J jStar (level + 1 + i) := by
      rw [show level + 1 + i = level + (i + 1) by omega]
      exact hfits (i + 1) (by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hi)
    have hseedTail : v.regs 16 + weightedSeed J jStar counts (level + 1) =
        x.regs 16 + weightedSeed J jStar (count :: counts) level := by
      rw [hvSeed, hzSeed, weightedSeed, Nat.add_assoc]
    obtain ⟨y, hy, hyTable, hyMem, hySeed, hyBase, hyJ⟩ := ih (level := level + 1) (x := v)
      (by simpa only [htail] using hstage) (hvJ.trans ((hzRegs 0).trans huJ)) hvN hvR hvBase
      (by simpa only [htail] using haddr) hvFits
      (fun a ha => hcounts a (List.mem_cons_of_mem _ ha)) (by rwa [hseedTail])
    refine ⟨y, (hz.seq (hv.within.seq hy)).mono (by simp only [clientSetupLevelsTime]; omega),
      ?_, ?_, hySeed.trans hseedTail, hyBase, hyJ⟩
    · intro i hi tag
      cases i with
      | zero =>
        simp only [Nat.add_zero]
        rw [hyMem _ (Or.inl (by have := tag.isLt; omega)), hvTable]
      | succ i =>
        rw [show level + (i + 1) = level + 1 + i by omega]
        exact hyTable i (Nat.lt_of_succ_lt_succ hi) tag
    · intro p hp
      exact (hyMem p (hp.imp (by omega) (fun h => by simpa only [htail] using h))).trans
        ((hvMem p (hp.imp id (by simp; omega))).trans (congrFun huMem p))

/-- Compute the client metadata for a fixed tree, starting at its root. -/
def clientSetupCode (T : ServerTree) (jStar : ℕ) : Code Basis.standard 21 :=
  clientSetupLevelsCode jStar (depthWeights T) 0

def clientSetupTime (J jStar : ℕ) (T : ServerTree) : ℕ :=
  clientSetupLevelsTime J jStar (depthWeights T) 0

/-- The client-only setup computes the exact depth table and seed length of the tree. -/
theorem clientSetupCode_execWithin {W J jStar base : ℕ} (T : ServerTree) {x : Data 21}
    (hstage : T.height * jStar ≤ J)
    (hJ : x.regs 0 = J) (hN : x.regs 1 = targetLength J jStar 0)
    (hR : x.regs 2 = 1) (hseed₀ : x.regs 16 = 0) (hbase : x.regs 17 = base)
    (haddr : Fits W (base + 7 * T.height))
    (hfits : ∀ i < T.height, MessageDimensionsFit W J jStar i)
    (hcounts : ∀ count ∈ depthWeights T, Fits W count)
    (hseed : Fits W (seedLength J jStar T 0)) :
    ∃ y, ExecWithin W (clientSetupCode T jStar) x y (clientSetupTime J jStar T) ∧
      (∀ i < T.height, ∀ tag : Fin 7,
        y.mem (base + 7 * i + tag.val) = clientLevelValues J jStar i tag) ∧
      (∀ p, p < base ∨ base + 7 * T.height ≤ p → y.mem p = x.mem p) ∧
      y.regs 16 = seedLength J jStar T 0 ∧ y.regs 17 = base ∧ y.regs 0 = J := by
  simpa only [depth_weights_length, Nat.zero_add, Nat.mul_zero, Nat.add_zero, hseed₀,
    weighted_seed_eq_seed_length, clientSetupCode, clientSetupTime] using
    clientSetupLevelsCode_execWithin (base := base) (level := 0) (depthWeights T)
      (by simpa only [depth_weights_length, Nat.zero_add] using hstage) hJ hN hR hbase
      (by simpa only [depth_weights_length, Nat.zero_add] using haddr)
      (fun i hi => by simpa only [Nat.zero_add] using hfits i (by simpa only [depth_weights_length] using hi))
      hcounts (by simpa only [hseed₀, Nat.zero_add, weighted_seed_eq_seed_length] using hseed)

private theorem clientSetupLevelsTime_le_lengthTableTime (J jStar : ℕ) (counts : List ℕ) (level : ℕ) :
    clientSetupLevelsTime J jStar counts level ≤
      lengthTableTime J jStar counts level + 4 * counts.length := by
  induction counts generalizing level with
  | nil => simp [clientSetupLevelsTime, lengthTableTime]
  | cons count counts ih =>
    have h := ih (level + 1)
    simp only [clientSetupLevelsTime, lengthTableTime, messageDimensionsTime, lengthStepTime,
      List.length_cons] at ⊢
    omega

/-- The setup costs linearly many depth steps, each with quadratic masked cap. -/
theorem clientSetupTime_le {J jStar : ℕ} (T : ServerTree) (hJ : 1 ≤ J) :
    clientSetupTime J jStar T ≤ 74 * (2 ^ jStar * J ^ 2) * T.height + 1 := by
  let B := 2 ^ jStar * J ^ 2
  have hB : 1 ≤ B := Nat.mul_pos Nat.one_le_two_pow (Nat.one_le_pow 2 J hJ)
  have htime :=
    (clientSetupLevelsTime_le_lengthTableTime J jStar (depthWeights T) 0).trans
      (Nat.add_le_add_right (length_table_time_le hJ (depthWeights T) 0) _)
  rw [depth_weights_length] at htime
  change clientSetupTime J jStar T ≤ 70 * B * T.height + 1 + 4 * T.height at htime
  refine htime.trans ?_
  have hExtra : 4 * T.height ≤ (4 * B) * T.height :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hB)
  change 70 * B * T.height + 1 + 4 * T.height ≤ 74 * B * T.height + 1
  rw [show 74 = 70 + 4 by decide, Nat.add_mul, Nat.add_mul]
  omega

open DesignPIR.WordRAM in
/-- At three times the basic logarithmic width, the client metadata arithmetic fits
whenever the communication and the fixed tree and cutoff constants are bounded by `n`. -/
theorem clientSetupFits_of_comm_le {W n t jStar : ℕ} (cfg : Configuration jStar)
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (hComm : (scheme cfg n t hn ht hJ).toPIRScheme.comm ≤ n)
    (htn : t ≤ n) (hcut : 2 ^ jStar + 2 ≤ n) (hW : logWidth 3 n ≤ W) :
    (∀ level < (tree t).height, MessageDimensionsFit W (firstTreeStage n) jStar level) ∧
      (∀ count ∈ depthWeights (tree t), Fits W count) ∧
      Fits W (seedLength (firstTreeStage n) jStar (tree t) 0) := by
  let J := firstTreeStage n
  have hfit (u : ℕ) (hu : u ≤ n) : Fits W u :=
    RamKit.fits_of_le_of_log_width (by decide) hW hu
  have hfitProd (u : ℕ) (hu : u ≤ n * (n + 1) ^ 2) : Fits W u := by
    apply RamKit.fits_of_lt_succ_pow hW
    refine hu.trans_lt ?_
    calc
      n * (n + 1) ^ 2 < (n + 1) * (n + 1) ^ 2 :=
        Nat.mul_lt_mul_of_lt_of_le (Nat.lt_succ_self n) le_rfl (by positivity)
      _ = (n + 1) ^ 3 := (pow_succ' (n + 1) 2).symm
  have hp : n + 1 ≤ (n + 1) ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hJle : J ≤ n := by
    have hj : J ≤ lagrangeWidth J := by
      have h : J + 1 < 2 ^ (J + 1) := Nat.lt_two_pow_self
      unfold lagrangeWidth
      omega
    exact hj.trans ((level_lengths_le_comm cfg hn ht hJ (level := 0) (Nat.zero_le _)).1.trans hComm)
  refine ⟨?_, ?_, ?_⟩
  · intro level hLevel
    have hN := (level_lengths_le_comm cfg hn ht hJ hLevel.le).1.trans hComm
    have hQ := (level_lengths_le_comm cfg hn ht hJ hLevel).1.trans hComm
    have hR := (level_lengths_le_comm cfg hn ht hJ hLevel).2.trans hComm
    have hA : answerWeightCount J jStar level ≤ n :=
      (Nat.le_mul_of_pos_left _ (output_count_pos J jStar level)).trans hR
    have he := (Nat.add_le_add_right (selectorDegree_le jStar level) 2).trans hcut
    have hmult (q : ℕ) (hq : q ≤ n) :
        Fits W (q * (targetLength J jStar level + 1)) :=
      hfitProd _ (Nat.mul_le_mul hq ((Nat.succ_le_succ hN).trans hp))
    exact ⟨hfitProd _ (Nat.mul_le_mul he (Nat.pow_le_pow_left (Nat.succ_le_succ hJle) _)),
      hmult _ hQ, hmult _ hA, hfit _ hR⟩
  · intro count hCount
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hCount
    have hLen : (internalDepths (tree t) 0).length = t := by
      rw [internal_depths_length]
      have hm := BinaryTree.numLeaves_eq_numNodes_succ (tree t)
      rw [tree_numLeaves] at hm
      omega
    exact hfit _ (List.count_le_length.trans (hLen.le.trans htn))
  · rw [← scheme_seedLength cfg hn ht hJ]
    exact hfitProd _ ((scheme_seedLength_le_mul_comm cfg hn ht hJ).trans
      (Nat.mul_le_mul htn (hComm.trans ((Nat.le_succ n).trans hp))))

open DesignPIR.WordRAM Filter in
/-- For every fixed tree and positive cutoff, all client metadata fit at the absolute
word width throughout a sufficiently large range. -/
theorem eventually_clientSetupFits (htree : Legacy.Statements.lem_depir_tree) (hcounts : Statements.lem_depir_counts)
    {t jStar : ℕ} (cfg : Configuration jStar) (ht : 2 ≤ t) :
    ∀ᶠ n : ℕ in atTop, ∀ (_hn : 2 ≤ n) (_hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
      (W : ℕ), logWidth 3 n ≤ W →
      (∀ level < (tree t).height, MessageDimensionsFit W (firstTreeStage n) jStar level) ∧
        (∀ count ∈ depthWeights (tree t), Fits W count) ∧
        Fits W (seedLength (firstTreeStage n) jStar (tree t) 0) := by
  filter_upwards [eventually_comm_le_database htree hcounts cfg ht,
    eventually_ge_atTop t, eventually_ge_atTop (2 ^ jStar + 2)] with n hComm htn hcut hn hJ W hW
  exact clientSetupFits_of_comm_le cfg hn ht hJ (hComm hn hJ) htn hcut hW

end DesignPIR.Lib.TreeBuild
