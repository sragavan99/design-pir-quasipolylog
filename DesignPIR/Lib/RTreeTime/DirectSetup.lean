import DesignPIR.Lib.TreeServers.ServerSetup

/-! Compute the direct server's dimensions without forming a stored table length. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit TreeBuild TreeServers

open private queryBank answerBank from DesignPIR.Lib.TreeServers.LengthStep
open private setupStageBank setupLengthBank setupReadHeaderCode setupRootDimensionsCode
  setupComponentCountCode setupPayloadInitCode packedEndCore payloadEndBank setupPayloadBaseCode
  stage_regOnly setup_read_header_execBounded setup_root_dimensions_execBounded
  setup_component_count_execBounded setup_payload_init_execBounded
  setup_payload_base_execBounded setup_payload_end_execBounded
  from DesignPIR.Lib.TreeServers.ServerSetup

/-- The fitted direct dimensions at a single parent level. -/
structure DirectLevelFits (W J jStar level : ℕ) : Prop where
  componentWidth : Fits W (componentBits J jStar (level + 1))
  caps : Fits W ((selectorDegree jStar level + 2) * (J + 1) ^ 2)
  query : Fits W (targetLength J jStar (level + 1) * (targetLength J jStar level + 1))
  answer : Fits W (TreeClient.maskLength (targetLength J jStar level)
    (answerCap J jStar level) * (targetLength J jStar level + 1))
  output : Fits W (outputCount J jStar (level + 1))

private def directComponentWidthCode (jStar level : ℕ) : Code Basis.standard 16 :=
  .seq (.op (.const 7 ((level + 1) * jStar))) <|
  .seq (.op (.bin .sub 7 0 7)) <|
  .seq (.op (.const 8 1)) <|
  .seq (.op (.bin .shiftLeft 9 8 7)) <|
  .seq (.op (.const 10 (pairBits jStar level))) <|
  .seq (.op (.bin .mul 11 10 9)) (.op (.bin .add 3 3 11))

private theorem direct_component_width_exec {W J jStar level : ℕ} {x : Data 16}
    (hJ : x.regs 0 = J) (hPrefix : x.regs 3 = componentBits J jStar level)
    (hStage : (level + 1) * jStar ≤ J) (hFitJ : Fits W J)
    (hFit : Fits W (componentBits J jStar (level + 1))) :
    ∃ y, Exec W (directComponentWidthCode jStar level) x y 7 ∧
      y.regs 0 = J ∧ y.regs 1 = x.regs 1 ∧ y.regs 2 = x.regs 2 ∧
      y.regs 3 = componentBits J jStar (level + 1) ∧ y.mem = x.mem := by
  let d := truncationBlocks (J - level * jStar) jStar
  let p := pairBits jStar level
  let priorWidth := componentBits J jStar level
  have hd : 1 ≤ d := Nat.one_le_two_pow
  have hp : 1 ≤ p := by unfold p pairBits truncationConstant; omega
  have hD : 2 ^ (J - (level + 1) * jStar) = d := by
    simp only [d, truncationBlocks, Nat.sub_sub, Nat.add_mul, Nat.one_mul]
  have hNext : Fits W (priorWidth + p * d) := hFit
  have hdProd : d ≤ p * d := Nat.le_mul_of_pos_left _ hp
  have hpProd : p ≤ p * d := Nat.le_mul_of_pos_right _ hd
  have hFitStep : Fits W ((level + 1) * jStar) := hFitJ.of_le hStage
  have hFitSub : Fits W (J - (level + 1) * jStar) := hFitJ.of_le (Nat.sub_le ..)
  have hFitOne : Fits W 1 := hNext.of_le (by omega)
  have hFitD : Fits W d := hNext.of_le (by omega)
  have hFitP : Fits W p := hNext.of_le (by omega)
  have hFitProd : Fits W (p * d) := hNext.of_le (by omega)
  unfold directComponentWidthCode
  wram_exec (disch := assumption) [hJ, hPrefix, Nat.shiftLeft_eq, Nat.one_mul, hD]
  wram_simp [hJ, hPrefix, componentBits, d]

private def directLengthStepCode (jStar level : ℕ) : Code Basis.standard 16 :=
  .seq (directComponentWidthCode jStar level) <|
  .seq (capsCode jStar level) <|
  .seq (chooseSumCode.rename queryBank) <|
  .seq (chooseSumCode.rename answerBank) <|
  .seq (.op (.bin .mul 5 2 5)) <|
  .seq (.op (.copy 1 4)) (.op (.copy 2 5))

private theorem direct_length_step_exec {W J jStar level : ℕ} {x : Data 16}
    (hstage : (level + 1) * jStar ≤ J)
    (hJ : x.regs 0 = J) (hN : x.regs 1 = targetLength J jStar level)
    (hR : x.regs 2 = outputCount J jStar level) (hC : x.regs 3 = componentBits J jStar level)
    (hfitJ : Fits W J) (hfits : DirectLevelFits W J jStar level) :
    ∃ y, ExecWithin W (directLengthStepCode jStar level) x y (lengthStepTime J jStar level) ∧
      y.regs 0 = J ∧ y.regs 1 = targetLength J jStar (level + 1) ∧
      y.regs 2 = outputCount J jStar (level + 1) ∧
      y.regs 3 = componentBits J jStar (level + 1) ∧ y.mem = x.mem := by
  let N := targetLength J jStar level
  let R := outputCount J jStar level
  let Q := targetLength J jStar (level + 1)
  let A := TreeClient.maskLength N (answerCap J jStar level)
  have bQ : queryBank.Injective := by decide
  have bA : answerBank.Injective := by decide
  obtain ⟨x₁, hs, hx₁J, hx₁N, hx₁R, hx₁C, hm₁⟩ :=
    direct_component_width_exec hJ hC hstage hfitJ hfits.componentWidth
  have hlev : level * jStar ≤ J := (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hstage
  obtain ⟨x₂, hc, hAc, hQc, hJ₂, hN₂, hR₂, hC₂, _, hm₂⟩ :=
    caps_code_exec hx₁J hlev hfits.caps
  have hQfit : Fits W (TreeClient.maskLength N (queryCap J jStar level) * (N + 1)) := hfits.query
  obtain ⟨v, hv, hv2, _, _, hvm⟩ := choose_sum_code_exec (x := x₂.comap queryBank)
    (hN₂.trans (hx₁N.trans hN)) hQc hQfit
  let x₃ := v.extend queryBank x₂
  have hq := hv.rename bQ
  have hx₃N : x₃.regs 1 = N := by
    change Function.extend queryBank v.regs x₂.regs (queryBank 0) = N
    rwa [bQ.extend_apply]
  have hx₃Q : x₃.regs 4 = Q := by
    change Function.extend queryBank v.regs x₂.regs (queryBank 2) = Q
    rwa [bQ.extend_apply]
  have hx₃Ac : x₃.regs 8 = answerCap J jStar level := by
    change Function.extend queryBank v.regs x₂.regs 8 = _
    rwa [Function.extend_apply' _ _ _ (by decide)]
  obtain ⟨z, hz, hz2, _, _, hzm⟩ :=
    choose_sum_code_exec (x := x₃.comap answerBank) hx₃N hx₃Ac hfits.answer
  let x₄ := z.extend answerBank x₃
  have ha := hz.rename bA
  have hx₄A : x₄.regs 5 = A := by
    change Function.extend answerBank z.regs x₃.regs (answerBank 2) = A
    rwa [bA.extend_apply]
  have hx₄Q : x₄.regs 4 = Q := by
    change Function.extend answerBank z.regs x₃.regs 4 = Q
    rwa [Function.extend_apply' _ _ _ (by decide)]
  have hframe (i : Fin 16) (hq : ¬∃ j, queryBank j = i) (ha : ¬∃ j, answerBank j = i) :
      x₄.regs i = x₂.regs i := by
    change Function.extend answerBank z.regs (Function.extend queryBank v.regs x₂.regs) i = _
    rw [Function.extend_apply' _ _ _ ha, Function.extend_apply' _ _ _ hq]
  have hJ₄ : x₄.regs 0 = J := (hframe 0 (by decide) (by decide)).trans hJ₂
  have hR₄ : x₄.regs 2 = R :=
    (hframe 2 (by decide) (by decide)).trans (hR₂.trans (hx₁R.trans hR))
  have hC₄ : x₄.regs 3 = componentBits J jStar (level + 1) :=
    (hframe 3 (by decide) (by decide)).trans (hC₂.trans hx₁C)
  have hm₄ : x₄.mem = x.mem := hzm.trans (hvm.trans (hm₂.trans hm₁))
  have hfitRA : Fits W (R * A) := hfits.output
  obtain ⟨y, hfinish, hy⟩ : ∃ y,
      Exec W ((Code.op (.bin .mul 5 2 5) : Code Basis.standard 16).seq
        (.seq (.op (.copy 1 4)) (.op (.copy 2 5)))) x₄ y 3 ∧
      y.regs 0 = J ∧ y.regs 1 = Q ∧ y.regs 2 = R * A ∧
      y.regs 3 = componentBits J jStar (level + 1) ∧ y.mem = x.mem := by
    wram_exec (disch := assumption) [hR₄, hx₄A, hx₄Q]
    wram_simp [hJ₄, hx₄Q, hC₄, hm₄]
  exact ⟨y, (hs.within.seq (hc.within.seq (hq.seq (ha.seq hfinish.within)))).mono (by
    unfold lengthStepTime
    dsimp only [N]
    omega), hy⟩

private def directDimensionsCode (jStar : ℕ) : ℕ → Code Basis.standard 16
  | 0 => directLengthStepCode jStar 0
  | level + 1 => .seq (directDimensionsCode jStar level) (directLengthStepCode jStar (level + 1))

private theorem direct_length_step_regOnly (jStar level : ℕ) :
    IsRegOnlyCode (directLengthStepCode jStar level) := by
  repeat' constructor

private theorem direct_dimensions_execBounded {W L J jStar level : ℕ} {x : Data 16}
    (hstage : (level + 1) * jStar ≤ J) (hfitJ : Fits W J)
    (hfits : ∀ i ≤ level, DirectLevelFits W J jStar i)
    (hJ : x.regs 0 = J) (hN : x.regs 1 = lagrangeWidth J) (hA : x.regs 2 = 1)
    (hC : x.regs 3 = 0) :
    ∃ y, ExecBounded W L (directDimensionsCode jStar level) x y (serverDimensionTime J jStar level) ∧
      y.regs 0 = J ∧ y.regs 1 = targetLength J jStar (level + 1) ∧
      y.regs 2 = outputCount J jStar (level + 1) ∧ y.regs 3 = componentBits J jStar (level + 1) ∧
      y.mem = x.mem := by
  induction level with
  | zero =>
    obtain ⟨y, hy, hpost⟩ := direct_length_step_exec hstage hJ hN hA hC hfitJ (hfits 0 le_rfl)
    exact ⟨y, ExecBounded.of_execWithin_regOnly (direct_length_step_regOnly jStar 0) hy, hpost⟩
  | succ level ih =>
    have hprev : (level + 1) * jStar ≤ J :=
      (Nat.mul_le_mul_right jStar (Nat.le_succ _)).trans hstage
    obtain ⟨z, hz, hzJ, hzN, hzA, hzC, hzm⟩ := ih hprev
      (fun i hi => hfits i (hi.trans (Nat.le_succ _)))
    obtain ⟨y, hy, h₀, h₁, h₂, h₃, hm⟩ :=
      direct_length_step_exec hstage hzJ hzN hzA hzC hfitJ (hfits (level + 1) le_rfl)
    exact ⟨y, hz.seq (ExecBounded.of_execWithin_regOnly (direct_length_step_regOnly jStar _) hy),
      h₀, h₁, h₂, h₃, hm.trans hzm⟩

/-- Direct leaf dimensions use the common setup register layout. -/
def directServerSetupCode (jStar level : ℕ) : Code Basis.standard 24 :=
  .seq setupReadHeaderCode <|
  .seq (TwoClient.stageCode.rename setupStageBank) <|
  .seq setupRootDimensionsCode <|
  .seq ((directDimensionsCode jStar level).rename setupLengthBank) <|
  .seq setupComponentCountCode <|
  .seq (setupPayloadInitCode .direct) <|
  .seq (setupPayloadBaseCode .direct) (packedEndCore.rename payloadEndBank)

/-- Exact dimensions and input addresses for the direct server. -/
structure DirectServerSetupResult (W n jStar level : ℕ) (x y : Data 24) : Prop where
  stage : y.regs 0 = firstTreeStage n
  queryLength : y.regs 1 = targetLength (firstTreeStage n) jStar (level + 1)
  answerLength : y.regs 2 = outputCount (firstTreeStage n) jStar (level + 1)
  componentWidth : y.regs 3 = componentBits (firstTreeStage n) jStar (level + 1)
  components : y.regs 4 = 2 ^ componentBits (firstTreeStage n) jStar (level + 1)
  databaseLength : y.regs 16 = n
  firstPayload : y.regs 17 = 3
  payloadBase : y.regs 18 = serverPayloadBase .direct W (targetLength (firstTreeStage n) jStar (level + 1))
  payloadLength : y.regs 19 = n
  payloadEnd : y.regs 20 = serverPayloadEnd .direct W n (targetLength (firstTreeStage n) jStar (level + 1)) 0
  mem : y.mem = x.mem

/-- The direct setup reads the database length at address one and computes the leaf's
dimensions and input endpoint within the common setup allowance. -/
theorem direct_server_setup_execBounded {W L n jStar level : ℕ} {x : Data 24}
    (hheader : x.mem 1 = n) (hL : 1 < L) (hn : 2 ≤ n)
    (hfit : Fits W (2 * n)) (hstage : (level + 1) * jStar ≤ firstTreeStage n)
    (hfits : ∀ i ≤ level, DirectLevelFits W (firstTreeStage n) jStar i)
    (hComponents : Fits W (2 ^ componentBits (firstTreeStage n) jStar (level + 1)))
    (hend : Fits W (serverPayloadEnd .direct W n (targetLength (firstTreeStage n) jStar (level + 1)) 0)) :
    ∃ y, ExecBounded W L (directServerSetupCode jStar level) x y (serverSetupTime n jStar level) ∧
      DirectServerSetupResult W n jStar level x y := by
  let J := firstTreeStage n
  let Q := targetLength J jStar (level + 1)
  let C := componentBits J jStar (level + 1)
  have hW : 0 < W := by
    by_contra! h
    have hzero : W = 0 := by omega
    simp [Fits, hzero] at hfit
    omega
  have hone := hfit.of_le (show 1 ≤ 2 * n by omega)
  have hthree := hfit.of_le (show 3 ≤ 2 * n by omega)
  have hnfit := hfit.of_le (show n ≤ 2 * n by omega)
  have hJfit : Fits W J := (hfits 0 (Nat.zero_le _)).caps.of_le (by
    calc
      J ≤ (J + 1) ^ 2 := by
        rw [pow_two]
        exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      _ ≤ (selectorDegree jStar 0 + 2) * (J + 1) ^ 2 :=
        Nat.le_mul_of_pos_left _ (by omega))
  have hQfit : Fits W Q := (hfits level le_rfl).query.of_le
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  obtain ⟨a, ha, han, ham⟩ := setup_read_header_execBounded hheader hL hone
  have hstageIn : (a.comap setupStageBank).regs 0 = n := han
  obtain ⟨b, hb, ⟨hbm, hbn, hbJ, hbW⟩, _⟩ := TreeMain.execBounded_rename_post
    (show setupStageBank.Injective by decide) (x := a) (L := L)
    (by
      obtain ⟨u, hu, hdata⟩ := TwoClient.stage_code_exec _ hn hstageIn hfit
      exact ⟨u, ExecBounded.of_execWithin_regOnly stage_regOnly hu, hdata⟩)
  change b.regs 16 = n at hbn
  change b.regs 0 = J at hbJ
  change b.regs 1 = lagrangeWidth J at hbW
  obtain ⟨c, hc, hcA, hcC, hcm, hcf⟩ := setup_root_dimensions_execBounded (x := b) (L := L) hone
  have h₀ : (c.comap setupLengthBank).regs 0 = J := (hcf 0 (by decide) (by decide)).trans hbJ
  have h₁ : (c.comap setupLengthBank).regs 1 = lagrangeWidth J := (hcf 1 (by decide) (by decide)).trans hbW
  have h₂ : (c.comap setupLengthBank).regs 2 = 1 := hcA
  have h₃ : (c.comap setupLengthBank).regs 3 = 0 := hcC
  obtain ⟨d, hd, ⟨hdJ, hdQ, hdA, hdC, hdm⟩, hdf⟩ := TreeMain.execBounded_rename_post
    (Fin.castAdd_injective 16 8) (x := c)
    (direct_dimensions_execBounded (L := L) hstage hJfit hfits h₀ h₁ h₂ h₃)
  change d.regs 0 = J at hdJ
  change d.regs 1 = Q at hdQ
  change d.regs 2 = outputCount J jStar (level + 1) at hdA
  change d.regs 3 = C at hdC
  have hdn : d.regs 16 = n := (hdf 16 (by decide)).trans
    ((hcf 16 (by decide) (by decide)).trans hbn)
  obtain ⟨e, he, heC, hem, hef⟩ := setup_component_count_execBounded (L := L) hdC hComponents
  have hen := (hef 16 (by decide)).trans hdn
  have heQ := (hef 1 (by decide)).trans hdQ
  obtain ⟨f, hf, hfB, hfP, hfm, hff⟩ := setup_payload_init_execBounded .direct (L := L)
    hen (rfl : e.regs 6 = e.regs 6) hthree
  obtain ⟨g, hg, hgB, hgFirst, hgP, hgm, hgf⟩ := setup_payload_base_execBounded .direct (L := L) hW
    ((hff 1 (by decide)).trans heQ) hfB hQfit hend
  obtain ⟨y, hy, hyEnd, hyB, hyP, hyFirst, hym, hyf⟩ := setup_payload_end_execBounded (L := L) hW
    hgB (hgP.trans hfP) hnfit hend
  have hyFrame (i : Fin 24) (hi : i.val ≤ 16) : y.regs i = e.regs i :=
    (hyf i hi).trans ((hgf i hi).trans (hff i hi))
  refine ⟨y, (ha.seq (hb.seq (hc.seq (hd.seq (he.seq (hf.seq (hg.seq hy))))))).mono ?_, ?_⟩
  · unfold serverSetupTime
    omega
  · exact ⟨(hyFrame 0 (by decide)).trans ((hef 0 (by decide)).trans hdJ),
      (hyFrame 1 (by decide)).trans heQ,
      (hyFrame 2 (by decide)).trans ((hef 2 (by decide)).trans hdA),
      (hyFrame 3 (by decide)).trans ((hef 3 (by decide)).trans hdC),
      (hyFrame 4 (by decide)).trans heC,
      (hyFrame 16 (by decide)).trans hen, hyFirst.trans hgFirst, hyB, hyP, hyEnd,
      hym.trans (hgm.trans (hfm.trans (hem.trans (hdm.trans (hcm.trans (hbm.trans ham))))))⟩

end DesignPIR.Lib.RTreeTime
