import DesignPIR.Lib.RTreeTime.DirectComponentGeometryTime
import DesignPIR.Lib.RTreeTime.DirectWideBudget
import DesignPIR.Lib.RTreeTime.DirectScalarAssembly

/-! Compose the guarded wide geometry prefix with the occupied direct callback. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM Filter RamKit RTimingFacts TreeBuild TreeMain TreeServers TwoServers

/-- Only accepted component slots execute the occupied continuation. -/
def directWidePreparationCode {r : ℕ} (banks : LeafPreparationBanks r)
    (jStar level maxDepth : ℕ) (occupied : Code Basis.standard r) : Code Basis.standard r :=
  let valid := leafPreparationValidityReg banks
  .seq (directLeafPreparationPrefixCode banks jStar (level + 1) maxDepth)
    (.branch (.eq valid (leafPreparationDecoderBank banks 131)) occupied (.op (.copy valid valid)))

/-- The occupied continuation receives its typed pair and retained component tables. -/
def DirectOccupiedPreparation {r q W L n jStar level j b maxDepth T : ℕ}
    (banks : LeafPreparationBanks r) (native : Fin (9 + q) → Fin r) (summaryReg weightReg : Fin q)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation)
    (hStar : 1 ≤ jStar) (u : TaskAt n (firstTreeStage n) jStar level j) (h : jStar < j)
    (db : Bits n) (query : Bits (targetLength (firstTreeStage n) jStar (level + 1)))
    (ready : (κ : u.I) → TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j h).labels →
      Data (9 + q) → Prop) (occupied : Code Basis.standard r) : Prop :=
  let cfg := configuration tower trunc hStar
  let J := firstTreeStage n
  let H := answerLeafScratchBase .direct W n jStar level
  let span := n / answerScratchSliceCount maxDepth
  let value := directLeafFlattenedContribution u cfg h db query
  let input := n :: b :: (pack W query ++ pack W db)
  ∀ i origin x, DirectScalarFrame (W := W) banks.fold input value i x →
    x.regs banks.component = i.divNat.val →
    DirectLeafPreparedComponent (leafPreparationDecoderBank banks) (leafPreparationHeaderBank banks)
      W H J jStar level i.divNat.val span trunc hStar origin x →
    x.regs (leafPreparationValidityReg banks) = 1 →
    ∀ (κ : u.I) (p : TabulationPair u.Alphabet (cfg.stage j h).labels),
      directLeafSlot i.divNat = (u.leafLayout cfg h).componentCoord (κ, p) →
      ∃ y, ExecBounded W L occupied x y T ∧ DirectScalarFrame (W := W) banks.fold input value i y ∧
        y.regs (leafPreparationValidityReg banks) = 1 ∧
        DirectScanReady u cfg h W L summaryReg weightReg query κ p
          ((u.leafLayout cfg h).answerCoord.symm i.modNat).1
          ((u.leafLayout cfg h).answerCoord.symm i.modNat).2 (y.comap native) ∧
        ready κ p (y.comap native)

/-- Connect a checked occupied continuation to the direct scalar preparation contract. -/
theorem direct_wide_preparation_of_occupied {r q W L n jStar level j b maxDepth T : ℕ}
    (banks : LeafPreparationBanks r) (native : Fin (9 + q) → Fin r) (summaryReg weightReg : Fin q)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation)
    (hStar : 1 ≤ jStar) (u : TaskAt n (firstTreeStage n) jStar level j) (h : jStar < j)
    (hu : CanonicalTaskAncestry (configuration tower trunc hStar) u)
    (db : Bits n) (query : Bits (targetLength (firstTreeStage n) jStar (level + 1)))
    (ready : (κ : u.I) → TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j h).labels →
      Data (9 + q) → Prop) (occupied : Code Basis.standard r) (hW : 0 < W) :
    let cfg := configuration tower trunc hStar
    let J := firstTreeStage n
    let H := answerLeafScratchBase .direct W n jStar level
    let count := level + 1
    let span := n / answerScratchSliceCount maxDepth
    let prefixTime := leafPreparationPrefixTime J count (leafPreparationAncestorTime J)
    count * jStar < J → 3 ≤ J → Fits W J → Fits W (answerLeafComponents n jStar level) →
    lagrangeWidth J ≤ 2 * W → lagrangeWidth (J - 1) < W → stageFieldDegree J < W →
    (∀ k : Fin count, 0 < k.val → Fits W (alphabetBits jStar k.val * lagrangeWidth (J - k.val * jStar))) →
    answerScratchSliceCount maxDepth ≤ n → Fits W L → H + n ≤ L →
    prepComponentWorkspaceEnd H J jStar count ≤ H + span → J + 1 ≤ span →
    DirectOccupiedPreparation (W := W) (L := L) (b := b) (maxDepth := maxDepth) (T := T)
      banks native summaryReg weightReg tower trunc hStar u h db query ready occupied →
    DirectWidePreparation (b := b) (W := W) (L := L) (Tprep := prefixTime + T + 3)
      u cfg h banks.fold native banks.component (leafPreparationValidityReg banks)
      summaryReg weightReg db query ready (directWidePreparationCode banks jStar level maxDepth occupied) := by
  dsimp only
  intro hStage hJ hJFit hComp hWidth hChild hField hShift hSize hFit hEnd hWork hStageRoom hRun i x hx hSlot
  have hCut : jStar ≤ (level + 1) * jStar := by
    simpa only [one_mul] using (Nat.mul_le_mul_right jStar (show 1 ≤ level + 1 by omega))
  obtain ⟨z, hz, hzFold, hzComponent, hzPrepared⟩ :=
    direct_leaf_preparation_prefix_execBounded (maxDepth := maxDepth) banks trunc hStar
      hx.inputFrame.registers.stage hSlot hx.fold.increment_eq hx.inputFrame.registers.databaseLength
      hx.inputFrame.registers.header hx.inputFrame.registers.answerWords
      hStage hJ hJFit hComp hWidth hChild hField hShift
      (direct_root_component_time_le (hCut.trans_lt hStage))
      (fun k _ => leaf_preparation_ancestor_time_le hStage.le k) hSize hFit hEnd hWork hStageRoom
  have hzFrame := hx.frame_scratch hW (fun k _ => hzFold k) hzPrepared.ancestors.preservedPrefix
  let valid := leafPreparationValidityReg banks
  let one := leafPreparationDecoderBank banks 131
  have hOne : z.regs one = 1 := hzPrepared.ancestors.layout.one
  have hTest : (Cond.eq valid one).Holds z ↔ z.regs valid = 1 := by rw [Cond.holds_eq, hOne]
  have hzOccupied : z.regs valid = 1 ↔
      directLeafSlot i.divNat ∈ Set.range (u.leafLayout (configuration tower trunc hStar) h).componentCoord :=
    hzPrepared.occupied_iff tower trunc hStar h hu i.divNat
  by_cases hv : z.regs valid = 1
  · obtain ⟨⟨κ, p⟩, hp⟩ := hzOccupied.mp hv
    obtain ⟨y, hy, hyFrame, hyValid, hyScan, hyReady⟩ :=
      hRun i x z hzFrame hzComponent hzPrepared hv κ p hp.symm
    have hyRun := hz.seq (hy.branch_pos (neg := .op (.copy valid valid)) (hTest.mpr hv))
    refine ⟨y, hyRun.mono (by omega), hyFrame, fun _ => ?_, fun hn => (hn hyValid).elim⟩
    cases he : (u.leafLayout (configuration tower trunc hStar) h).answerCoord.symm i.modNat with
    | mk o s =>
      simp only [he] at hyScan
      simp only [DirectWideOccupied, he]
      exact ⟨κ, p, hp.symm, hyScan, hyReady⟩
  · have hIdle : ExecBounded (B := Basis.standard) W L (.op (.copy valid valid)) z z 1 := by
      simpa only [Data.set, Function.update_eq_self] using
        (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := z) (d := valid) (s := valid))
    have hzRun := hz.seq (hIdle.branch_neg (pos := occupied) (hv ∘ hTest.mp))
    exact ⟨z, hzRun.mono (by omega), hzFrame, fun he => (hv he).elim, fun _ => hv ∘ hzOccupied.mpr⟩

/-- The address and numerical admissions supply the wide geometry prefix. -/
theorem direct_wide_prefix_admission {n t jStar W B T : ℕ} {b : Fin (t + 1)}
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hStar : 1 ≤ jStar)
    (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (hBudget : n + B ≤ 2 ^ W) (h : DirectWideAdmission n t jStar W B T b) :
    let J := firstTreeStage n
    let level := serverLeafLevel t b
    let H := answerLeafScratchBase .direct W n jStar level
    let depth := Nat.clog 2 (t + 1)
    let span := n / answerScratchSliceCount depth
    (level + 1) * jStar < J ∧ 3 ≤ J ∧ Fits W J ∧ lagrangeWidth (J - 1) < W ∧
    (∀ k : Fin (level + 1), 0 < k.val →
      Fits W (alphabetBits jStar k.val * lagrangeWidth (J - k.val * jStar))) ∧
    Fits W B ∧ prepComponentWorkspaceEnd H J jStar (level + 1) ≤ H + span := by
  dsimp only
  let J := firstTreeStage n
  let depth := Nat.clog 2 (t + 1)
  let level := serverLeafLevel t b
  have hLevel : level < depth := server_leaf_level_lt_clog ht b
  have hStage : (level + 1) * jStar < J := (Nat.mul_le_mul_right _ hLevel).trans_lt hJ
  have hDepth : 2 ≤ depth := by
    have ht' : 2 ^ 1 < t + 1 := by omega
    exact (Nat.lt_clog_iff_pow_lt (by decide)).mpr ht'
  have hJ₃ : 3 ≤ J := by
    have hProd : 2 ≤ depth * jStar := Nat.mul_le_mul hDepth hStar
    exact hProd.trans_lt hJ
  have hnPow : n < 2 ^ W := (show n < 2 * n by omega).trans_le h.setup.database.le
  have hLog : Nat.log 2 n + 1 ≤ W := Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (by omega) hnPow)
  have hp : 2 ^ J ≤ W := (stage_power_le_log_succ hn).trans hLog
  have hJFit : Fits W J := (Nat.lt_two_pow_self.trans_le hp).trans Nat.lt_two_pow_self
  have hChild : lagrangeWidth (J - 1) < W := by
    unfold lagrangeWidth
    rw [show J - 1 + 1 = J by omega]
    have := Nat.two_pow_pos J
    omega
  refine ⟨hStage, hJ₃, hJFit, hChild, ?_, (show B < n + B by omega).trans_le hBudget,
    h.room.component level hLevel.le _⟩
  intro k _
  have hIndex : k.val * jStar ≤ (level + 1) * jStar :=
    Nat.mul_le_mul_right jStar k.isLt.le
  have hIndexJ : k.val * jStar ≤ J := hIndex.trans hStage.le
  have hKJ : k.val < J := by
    have hk' := Nat.le_mul_of_pos_right k.val (by omega : 0 < jStar)
    exact (hk'.trans hIndex).trans_lt hStage
  have hAlphabet : alphabetBits jStar k.val ≤ 2 ^ ((jStar + 1) * k.val) := by
    unfold alphabetBits lagrangeWidth
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.sub_le ..) _
  have hWidth : lagrangeWidth (J - k.val * jStar) ≤ 2 ^ (J - k.val * jStar + 1) :=
    Nat.sub_le ..
  have hExpEq : (jStar + 1) * k.val + (J - k.val * jStar + 1) = J + k.val + 1 := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm jStar k.val]
    omega
  have hStagePow (j : ℕ) (hj : 3 ≤ j) : 2 * j < 2 ^ j := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    induction d with
    | zero => decide
    | succ d ih =>
      rw [Nat.add_succ, pow_succ]
      have hpos := Nat.pow_le_pow_right two_pos (show 3 ≤ 3 + d by omega)
      change 8 ≤ 2 ^ (3 + d) at hpos
      omega
  have hExp : J + k.val + 1 < W :=
    (show J + k.val + 1 ≤ 2 * J by omega).trans_lt ((hStagePow J hJ₃).trans_le hp)
  calc
    _ ≤ 2 ^ ((jStar + 1) * k.val) * 2 ^ (J - k.val * jStar + 1) :=
      Nat.mul_le_mul hAlphabet hWidth
    _ = 2 ^ (J + k.val + 1) := by rw [← pow_add, hExpEq]
    _ < 2 ^ W := Nat.pow_lt_pow_right Nat.one_lt_two hExp

/-- The two remaining machine calls operate only on an occupied, prepared component
or on a single database row. Both have a uniform stage-power time bound. -/
def DirectOccupiedProgramsFor {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε) : Prop :=
  let jStar := leastStage t ε hε
  let hStar := leastStage_pos t ε hε
  let cfg := treeConfiguration hStar
  let depth := Nat.clog 2 (t + 1)
  ∃ (Cocc Crow : ℝ) (nCode r q : ℕ) (banks : LeafPreparationBanks r)
    (native : Fin (9 + q) → Fin r) (indexReg resultReg summaryReg weightReg : Fin q)
    (occupied : Fin (t + 1) → Code Basis.standard r) (oracle : Fin (t + 1) → Code Basis.standard q)
    (occupiedTime rowTime : ℕ → Fin (t + 1) → ℕ),
    banks.fold.Injective ∧ native.Injective ∧ (∀ i k, native k ≠ banks.fold i) ∧
      (∀ k, banks.fold k ≠ banks.component) ∧
    (∀ᶠ n : ℕ in atTop, ∀ b : Fin (t + 1),
      (occupiedTime n b : ℝ) ≤ (2 : ℝ) ^ (Cocc * (firstTreeStage n : ℝ) ^ (2 * serverLeafLevel t b + 3)) ∧
      (rowTime n b : ℝ) ≤ (2 : ℝ) ^ (Crow * (firstTreeStage n : ℝ) ^ (2 * serverLeafLevel t b + 3))) ∧
    ∀ n ≥ nCode, ∀ (hn : 2 ≤ n) (hJ : depth * jStar < firstTreeStage n)
      (b : Fin (t + 1)) (W B T : ℕ), n + B ≤ 2 ^ W → DirectWideAdmission n t jStar W B T b →
      let P := TREE n t jStar hn ht hStar hJ
      let level := serverLeafLevel t b
      ∀ (a : Bits n × Bits (P.qlen b)) {j : ℕ}
        (u : TaskAt n (firstTreeStage n) jStar level j) (h : jStar < j),
        CanonicalTaskAncestry cfg u → serverAt (treeLegacy n t jStar hn ht hStar hJ) b = u.leaf cfg h →
        let query := directLeafSchemeQuery cfg hn ht hJ b a.2
        ∃ ready : (κ : u.I) → TabulationPair u.Alphabet (cfg.stage j h).labels → Data (9 + q) → Prop,
          DirectOccupiedPreparation (W := W) (L := B) (b := b.val) (maxDepth := depth) (T := occupiedTime n b)
            banks native summaryReg weightReg Legacy.lem_tower Legacy.prop_truncation hStar u h
            a.1 query ready (occupied b) ∧
          DirectLeafRecordOracle (W := W) (L := B) (Trow := rowTime n b)
            u cfg h a.1 query ready (oracle b) indexReg resultReg summaryReg weightReg

private theorem direct_prefix_occupied_time_le {n J level T : ℕ} {Cocc Cprefix : ℝ}
    (hn : 1 ≤ n) (hJ : 1 ≤ J)
    (hp : (leafPreparationPrefixTime J (level + 1) (leafPreparationAncestorTime J) : ℝ) ≤
      (2 : ℝ) ^ (Cprefix * (J : ℝ) ^ (2 * level + 3)))
    (ht : (T : ℝ) ≤ (2 : ℝ) ^ (Cocc * (J : ℝ) ^ (2 * level + 3))) :
    ((leafPreparationPrefixTime J (level + 1) (leafPreparationAncestorTime J) + T + 3 : ℕ) : ℝ) ≤
      (n : ℝ) * (2 : ℝ) ^ ((max (max Cprefix Cocc) 0 + 3) * (J : ℝ) ^ (2 * level + 3)) := by
  let C := max (max Cprefix Cocc) 0
  have hMono {c : ℝ} (hc : c ≤ C) : (2 : ℝ) ^ (c * (J : ℝ) ^ (2 * level + 3)) ≤
      (2 : ℝ) ^ (C * (J : ℝ) ^ (2 * level + 3)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_right hc (by positivity))
  have hp' := hp.trans (hMono ((le_max_left ..).trans (le_max_left ..)))
  have ht' := ht.trans (hMono ((le_max_right ..).trans (le_max_left ..)))
  have hz : ((0 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (C * (J : ℝ) ^ (2 * level + 3)) := by positivity
  have hTime := canonical_leaf_preparation_time_le hJ (le_max_right (max Cprefix Cocc) 0) hp' ht' hz
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact (by simpa only [add_zero] using hTime : _ ≤ _).trans
    (le_mul_of_one_le_left (by positivity) hN)

/-- Linear word admission, the guarded prefix, and the scanner budget close the
uniform wide program contract from the occupied and per-database-row calls. -/
theorem direct_wide_programs_of_occupied (hcounts : Statements.lem_depir_counts)
    {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε)
    (source : DirectOccupiedProgramsFor ht hε) :
    DirectWideProgramsFor ht (leastStage_pos t ε hε) := by
  let jStar := leastStage t ε hε
  let hStar := leastStage_pos t ε hε
  let depth := Nat.clog 2 (t + 1)
  let cfg := treeConfiguration hStar
  obtain ⟨Cocc, Crow, nCode, r, q, banks, native, indexReg, resultReg, summaryReg, weightReg, occupied,
    oracle, occupiedTime, rowTime, hBank, hNative, hSep, hComponent, hTime, hCode⟩ := source
  let Tprep (n : ℕ) (b : Fin (t + 1)) :=
    leafPreparationPrefixTime (firstTreeStage n) (serverLeafLevel t b + 1)
      (leafPreparationAncestorTime (firstTreeStage n)) + occupiedTime n b + 3
  have hPrep : ∀ᶠ n : ℕ in atTop, ∀ b : Fin (t + 1),
      (Tprep n b : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^
      ((max (max (canonicalLeafPrefixTimeCoefficient t : ℝ) Cocc) 0 + 3) *
        (firstTreeStage n : ℝ) ^ (2 * serverLeafLevel t b + 3)) := by
    filter_upwards [hTime, eventually_ge_atTop (1 : ℕ),
      DepirT.tendsto_firstTreeStage.eventually_ge_atTop 1] with n hBound hn hJ b
    exact direct_prefix_occupied_time_le hn hJ (canonical_leaf_prefix_time_le hJ b) (hBound b).1
  obtain ⟨C, Kaddr, Ktime, nAdmit, hAdmit⟩ := eventually_direct_wide_admission_and_budget hcounts ht hε
    hPrep (hTime.mono (fun _ h b => (h b).2))
  refine ⟨C, Kaddr, max nCode nAdmit, r, q, banks.fold, native, banks.component,
    leafPreparationValidityReg banks, indexReg, resultReg, summaryReg, weightReg,
    fun b => directWidePreparationCode banks jStar (serverLeafLevel t b) depth (occupied b), oracle,
    hBank, hNative, hSep, hComponent, ?_⟩
  intro n hn₀ hn hJ b W B hFront hBudget
  dsimp only
  intro a j u h hu hServer
  obtain ⟨hAdmission, hCallbackTime⟩ :=
    hAdmit n ((le_max_right ..).trans hn₀) hn b W B hFront hBudget
  obtain ⟨ready, hOcc, hOracle⟩ :=
    hCode n ((le_max_left ..).trans hn₀) hn hJ b W B (Ktime * n) hBudget hAdmission a u h hu hServer
  obtain ⟨hStage, hJ₃, hJFit, hChild, hShift, hFit, hWork⟩ :=
    direct_wide_prefix_admission hn ht hStar hJ hBudget hAdmission
  refine ⟨Tprep n b, rowTime n b, ready, hCallbackTime, ?_, hOracle⟩
  exact direct_wide_preparation_of_occupied banks native summaryReg weightReg Legacy.lem_tower
    Legacy.prop_truncation hStar u h hu a.1 (directLeafSchemeQuery cfg hn ht hJ b a.2) ready (occupied b)
    hAdmission.setup.width_pos hStage hJ₃ hJFit hAdmission.setup.components (by
      simpa only [two_mul] using hAdmission.rootWidth) hChild hAdmission.field hShift
    hAdmission.room.count hFit hAdmission.frontier hWork hAdmission.room.moduli hOcc

end DesignPIR.Lib.RTreeTime
