import DesignPIR.Lib.RTwoTime.PaddedWidths
import DesignPIR.Lib.RTwoTime.ServerFold
import DesignPIR.Lib.RTimingFacts.Two
import DesignPIR.Lib.RAddr.TwoClientWidths
import DesignPIR.Lib.TwoServers.OnlineEmitter

/-! The padded online server at all word widths admitted by the actual storage bound. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM DesignPIR.WordRAM Filter RamKit Summaries SummariesAlt Tables TwoServers
open RTimingFacts

/-- The padded online program of `Lib/TwoServers`, with the same padded query and reply and the same contribution order. -/
noncomputable def paddedOnlineCode (jStar : ℕ) : Code Basis.standard 160 :=
  wideServerFoldCode twoServerBank false jStar (wideOnlineContributionCode jStar)

private theorem onlineHeader_le {W n jStar : ℕ} (hW : 0 < W) :
    serverOutputHeader false W n jStar + 1 + packedWordCount W (TwoClient.answerLength (firstTreeStage n)) ≤
      4 + TwoClient.queryLength (firstTreeStage n) + payloadLength false n jStar +
        TwoClient.answerLength (firstTreeStage n) := by
  have hq := packed_word_count_le hW (TwoClient.queryLength (firstTreeStage n))
  have hd := packed_word_count_le hW (payloadLength false n jStar)
  have ha := packed_word_count_le hW (TwoClient.answerLength (firstTreeStage n))
  unfold serverOutputHeader serverPayloadBase
  omega

private theorem onlineTail_threshold (ε : ℝ) (hε : 0 < ε) (jStar : ℕ) (hjStar : 1 ≤ jStar)
    (hcut : (truncationConstant jStar : ℝ) + 2 * jStar + 3 ≤ ε * 2 ^ jStar) :
    ∃ N ≥ 2, ∀ n ≥ N,
      2 ≤ n ∧ jStar < firstTreeStage n ∧
      (16 + 9 * 2 ^ jStar) * truncationBlocks (firstTreeStage n) jStar ^ 2 ≤ prepRegionBits n jStar ∧
      (∀ base, twoSummaryWorkspaceEnd (firstTreeStage n) jStar base ≤ base + n) ∧
      serverFoldSteps n jStar (canonicalOnlineContributionTime n jStar) ≤
        ⌊(1 + (2 : ℝ) ^ ε) * (n : ℝ) ^ ε⌋₊ := by
  have hTime := eventually_serverFold_steps_le (m := 3) 91
    (fun n => canonicalOnlineContributionTime n jStar) hjStar hε hcut
    (eventually_canonicalOnlineContributionTime_le hjStar)
  have h := eventually_ge_atTop (2 : ℕ) |>.and ((TwoBuild.eventually_lt_firstTreeStage jStar).and
    ((eventually_prepDecoder_polynomial_le_region jStar (16 + 9 * 2 ^ jStar) 2).and
      ((eventually_twoSummary_workspace_end_le jStar).and hTime)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  exact ⟨max 2 N, le_max_left _ _, fun n hn => hN n ((le_max_right _ _).trans hn)⟩


private structure PaddedOnlineWidths (n jStar W L : ℕ) : Prop where
  word_pos : 0 < W
  database : Fits W n
  sizes : Fits W (TwoClient.clientSizesWordBound n)
  scan : Fits W (max (8 * firstTreeStage n ^ 2 + 8) (scannedPairs (firstTreeStage n) jStar))
  address : Fits W (4 + TwoClient.queryLength (firstTreeStage n) + payloadLength false n jStar +
    TwoClient.answerLength (firstTreeStage n))
  payload : Fits W (payloadLength false n jStar)
  space : 4 + TwoClient.queryLength (firstTreeStage n) + payloadLength false n jStar +
    TwoClient.answerLength (firstTreeStage n) + payloadLength false n jStar + n ≤ L

private theorem paddedOnline_widths {n jStar W L Kd : ℕ} (hn : 2 ≤ n)
    (hKd : TwoClient.clientSizesWordBound n ≤ Kd * n)
    (hL : 8 * (Kd + 1) * (n + payloadLength false n jStar) ≤ L)
    (hW : n + L ≤ 2 ^ W) : PaddedOnlineWidths n jStar W L := by
  let J := firstTreeStage n
  let D := payloadLength false n jStar
  let Q := TwoClient.queryLength J
  let R := TwoClient.answerLength J
  let K := 8 * (Kd + 1)
  change K * (n + D) ≤ L at hL
  have hWpos : 0 < W := by
    by_contra! h
    have hw0 : W = 0 := by omega
    simp [hw0] at hW
    omega
  have hfit (u : ℕ) (hu : u ≤ L) : Fits W u :=
    RAddr.fits_of_address_admission hW (by omega)
  have hK₁ : 1 ≤ K := by dsimp only [K]; omega
  have hDle : D ≤ L := (show D ≤ K * (n + D) from by
    simpa only [Nat.one_mul] using Nat.mul_le_mul hK₁ (show D ≤ n + D by omega)).trans hL
  have hQR : Q + R ≤ TwoClient.clientSizesWordBound n := by
    apply le_trans _ ((le_max_right _ _).trans (le_max_right _ _))
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (Q + R)
      (show 1 ≤ 2 * (lagrangeWidth J + 1) by omega)
  have hSpace : Kd * n + 3 * n + 2 * D ≤ L :=
    calc
      _ ≤ (Kd + 3) * (n + D) := by
        rw [Nat.mul_add, Nat.add_mul Kd 3 n]
        have h := Nat.mul_le_mul_right D (show 2 ≤ Kd + 3 by omega)
        omega
      _ ≤ K * (n + D) := Nat.mul_le_mul_right _ (by dsimp only [K]; omega)
      _ ≤ L := hL
  have hAddrLe : 4 + Q + D + R ≤ L := by omega
  have hPoly : 8 * J ^ 2 + 8 ≤ L := by
    have hPolyLe : J * J + 2 ≤ TwoClient.clientSizesWordBound n :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hMul := Nat.mul_le_mul_left 8 (hPolyLe.trans hKd)
    have hL' : 8 * (Kd * n) ≤ L := by
      apply le_trans _ hL
      dsimp only [K]
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_add_right _ _))
    rw [pow_two]
    omega
  have hspace : 4 + Q + D + R + D + n ≤ L := by omega
  exact ⟨hWpos, RAddr.fits_of_address_admission hW (by omega),
    hfit _ (by omega), hfit _ (max_le hPoly ((scannedPairs_le_payload n jStar).trans hDle)),
    hfit _ hAddrLe, hfit _ hDle, hspace⟩

set_option maxHeartbeats 1000000 in
private theorem paddedOnline_callback {n jStar W L : ℕ} (hn : 2 ≤ n)
    (hjStar : 1 ≤ jStar) (hJ : jStar < firstTreeStage n) (hW : n + L ≤ 2 ^ W)
    (hWidths : PaddedOnlineWidths n jStar W L)
    (hRegion : (16 + 9 * 2 ^ jStar) * truncationBlocks (firstTreeStage n) jStar ^ 2 ≤
      prepRegionBits n jStar)
    (hWorkspace : ∀ base, twoSummaryWorkspaceEnd (firstTreeStage n) jStar base ≤ base + n)
    (T : TwoBuild.Truncation (firstTreeStage n) jStar) (b : Fin 2)
    (query : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n))))
    (stored : Bits (TwoBuild.paddedLength (firstTreeStage n) jStar)) :
    WideServerContributionSpecBounded twoServerBank false W L n jStar
      (canonicalOnlineContributionTime n jStar) (Fintype.card (TwoBuild.AnswerCoord (firstTreeStage n)))
      ([n, b.val] ++ pack W query ++ pack W stored) (onlineContribution hjStar hJ T stored query)
      (wideOnlineContributionCode jStar) := by
  let J := firstTreeStage n
  let D := payloadLength false n jStar
  let H := serverOutputHeader false W n jStar + 1 + packedWordCount W (TwoClient.answerLength J)
  let base := twoPrepGeometryEnd H J jStar
  let endAddr := twoSummaryWorkspaceEnd J jStar base
  obtain ⟨hDegree, hWidth⟩ := prepDecoder_width hn
    (logWidth_five_le_of_padded_length_fits hn hjStar hJ.le hWidths.payload)
  have hSummary : summaryLength jStar 2 ≤ W := by
    have hPow : Fits W (2 ^ (truncationBlocks J jStar * summaryLength jStar 2)) :=
      hWidths.payload.of_le (prepRegionBits_le_payload n jStar)
    have hExp := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hPow
    exact (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans hExp.le
  have hCoord : Fits W (2 * (lagrangeWidth J + 1) * TwoClient.tableLength (lagrangeWidth J) J) := by
    apply hWidths.sizes.of_le
    apply le_trans _ ((le_max_right _ _).trans (le_max_right _ _))
    apply Nat.mul_le_mul_left
    exact Nat.le_add_left _ _
  have hBase : base ≤ H + D :=
    (twoPrepGeometryEnd_le H J jStar hJ.le).trans (Nat.add_le_add_left
      (hRegion.trans (prepRegionBits_le_payload n jStar)) H)
  have hEndLe : endAddr ≤ H + D + n :=
    (hWorkspace base).trans (Nat.add_le_add_right hBase _)
  have hHle : H ≤ 4 + TwoClient.queryLength J + D + TwoClient.answerLength J :=
    onlineHeader_le hWidths.word_pos
  have hEndL : endAddr ≤ L := hEndLe.trans
    ((Nat.add_le_add_right (Nat.add_le_add_right hHle D) n).trans hWidths.space)
  have hEndFit : Fits W endAddr := RAddr.fits_of_address_admission hW (by omega)
  have hTree : twoPathRoot H + nodeWorkspaceWords jStar (J - jStar) ≤ base := by
    apply (twoPathRoot_workspace_le_stack (J := J) hJ.le).trans
    exact (Nat.le_add_right (twoPathStack H J jStar) _).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hG := twoSummaryGeneratorBounds_of_workspace
    (W := W) (L := L) (J := J) (jStar := jStar) (base := base)
    (tree := twoPathRoot H) (positions := twoPrepGeometryBase H J jStar + truncationBlocks J jStar)
    hjStar hJ.le hWidth hDegree hTree hEndFit hEndL
  exact wideOnlineContributionCode_spec (W := W) (L := L) (n := n)
    (genTime := entryGeneratorCost jStar (J - jStar)) hjStar hJ T b query stored hWidth hDegree hSummary
    (hWidths.scan.of_le (le_max_right _ _)) hCoord hWidths.payload hEndFit hEndL
    (fun p => twoSummaryGeneratorSpec_of_bounds T p.1 hG)

set_option maxHeartbeats 1000000 in
private theorem paddedOnline_execute {n jStar W L timeLimit : ℕ} (hn : 2 ≤ n)
    (hjStar : 1 ≤ jStar) (hJ : jStar < firstTreeStage n) (hW : n + L ≤ 2 ^ W)
    (hWidths : PaddedOnlineWidths n jStar W L)
    (hRegion : (16 + 9 * 2 ^ jStar) * truncationBlocks (firstTreeStage n) jStar ^ 2 ≤
      prepRegionBits n jStar)
    (hWorkspace : ∀ base, twoSummaryWorkspaceEnd (firstTreeStage n) jStar base ≤ base + n)
    (hTime : serverFoldSteps n jStar (canonicalOnlineContributionTime n jStar) ≤ timeLimit)
    (T : TwoBuild.Truncation (firstTreeStage n) jStar) (b : Fin 2)
    (query : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n))))
    (stored : Bits (TwoBuild.paddedLength (firstTreeStage n) jStar)) :
    let input := [n, b.val] ++ pack W query ++ pack W stored
    let s := TwoBuild.paddedStorage n jStar (TwoBuild.summaries T) T.dataValid.labels_valid
      (TwoBuild.canonicalAddress hjStar hJ T)
    let output := pack W (s.answer stored query)
    InputFits W input ∧ ∀ (x : Data 160), x.mem = (Data.init input : Data 160).mem →
      ∃ y steps, ExecBoundedExact W L (paddedOnlineCode jStar) x y steps ∧
        steps + 1 ≤ timeLimit ∧ outputList y.mem (y.regs (twoServerBank 22)) = output ∧
        y.regs (twoServerBank 22) + output.length < L := by
  let J := firstTreeStage n
  let D := payloadLength false n jStar
  let Q := TwoClient.queryLength J
  let R := TwoClient.answerLength J
  let input := [n, b.val] ++ pack W query ++ pack W stored
  have hq : Fintype.card (TwoBuild.QueryCoord J) = Q := (TwoClient.query_length_eq_card J).symm
  have ha : Fintype.card (TwoBuild.AnswerCoord J) = R := (TwoClient.answer_length_eq_card J).symm
  have hd : TwoBuild.paddedLength J jStar = D := padded_length_eq J jStar
  have hWpos := hWidths.word_pos
  have hAddress : Fits W (4 + Q + D + R) := hWidths.address
  have hb : Fits W b.val := hWidths.database.of_le (by have := b.isLt; omega)
  have hInput : InputFits W input := by
    unfold input
    rw [List.append_assoc]
    apply TwoMain.inputFits_header hWidths.database hb
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact RamKit.pack_fits query ha
      · exact RamKit.pack_fits stored ha
    · apply hAddress.of_le
      have hQueryWords : (pack W query).length ≤ Q :=
        (RamKit.length_pack_le hWpos query).trans_eq hq
      have hStoredWords : (pack W stored).length ≤ D :=
        (RamKit.length_pack_le hWpos stored).trans_eq hd
      rw [List.length_append]
      omega
  refine ⟨hInput, ?_⟩
  intro x hmem
  have hx : x.mem 1 = n := by rw [hmem]; rfl
  have hlen : input.length + 1 = serverOutputHeader false W n jStar := by
    change ([n, b.val] ++ pack W query ++ pack W stored).length + 1 =
      3 + packedWordCount W Q + packedWordCount W D
    have hQueryPack : (pack W query).length = packedWordCount W Q :=
      (RamKit.length_pack hWpos query).trans (congrArg (packedWordCount W) hq)
    have hStoredPack : (pack W stored).length = packedWordCount W D :=
      (RamKit.length_pack hWpos stored).trans (congrArg (packedWordCount W) hd)
    simp only [List.length_append, List.length_cons, List.length_nil, hQueryPack, hStoredPack]
    omega
  have hBelow : serverOutputHeader false W n jStar + 1 +
      packedWordCount W (Fintype.card (TwoBuild.AnswerCoord J)) ≤ L := by
    rw [ha]
    exact (onlineHeader_le hWpos).trans (by
      have hSpace : 4 + Q + D + R + D + n ≤ L := hWidths.space
      change 4 + Q + D + R ≤ L
      omega)
  have hemit := paddedOnline_callback hn hjStar hJ hW hWidths hRegion hWorkspace T b query stored
  obtain ⟨y, steps, he, hsteps, hout, hreturn⟩ := wideServerFoldCode_execBounded twoServerBank
    twoServerBank_inj (fromDatabase := false) (W := W) (L := L) (n := n) (jStar := jStar)
    (time := canonicalOnlineContributionTime n jStar)
    (len := Fintype.card (TwoBuild.AnswerCoord J)) (input := input) (init := x)
    (wideOnlineContributionCode jStar) (onlineContribution hjStar hJ T stored query)
    hWpos hn hjStar hJ.le hmem hx hlen ha hWidths.sizes hWidths.scan hAddress hBelow hemit
  have hfold := onlineContribution_fold (n := n) hjStar hJ T stored query
  rw [hfold] at hout hreturn
  exact ⟨y, steps, he, hsteps.trans hTime, hout, hreturn⟩

set_option maxHeartbeats 1500000 in
/-- Each padded answer is computed at every address-admitted width, including the final
returned list. The scratch frontier is bounded using the actual padded storage length. -/
theorem paddedOnlineTail (ε : ℝ) (hε : 0 < ε) (jStar : ℕ) (hjStar : 1 ≤ jStar)
    (hcut : (truncationConstant jStar : ℝ) + 2 * jStar + 3 ≤ ε * 2 ^ jStar) :
    ∃ K N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ W L : ℕ,
      let P := commonTwoScheme n jStar hjStar
      K * (n + P.dlen) ≤ L → n + L ≤ 2 ^ W → ∀ (b : Fin 2)
        (a : Bits n × Bits (P.qlen b)),
        let input := serverInput P.toPreprocessedPIRScheme b W a
        let output := pack W (P.answer b (P.prep a.1) a.2)
        InputFits W input ∧ ∀ (x : Data 160), x.mem = (Data.init input : Data 160).mem →
          ∃ y steps, ExecBoundedExact W L (paddedOnlineCode jStar) x y steps ∧
            steps + 1 ≤ ⌊(1 + (2 : ℝ) ^ ε) * (n : ℝ) ^ ε⌋₊ ∧
            outputList y.mem (y.regs (twoServerBank 22)) = output ∧
            y.regs (twoServerBank 22) + output.length < L := by
  obtain ⟨Kd, hKd⟩ := RAddr.exists_clientSizesWordBound_linear
  let K := 8 * (Kd + 1)
  obtain ⟨N, hN, hTail⟩ := onlineTail_threshold ε hε jStar hjStar hcut
  refine ⟨K, N, hN, ?_⟩
  intro n hn W L
  obtain ⟨hn2, hJ, hRegion, hWorkspace, hTime⟩ := hTail n hn
  let T := TwoBuild.canonicalTruncation Legacy.prop_truncation hjStar hJ
  let s := TwoBuild.paddedStorage n jStar (TwoBuild.summaries T) T.dataValid.labels_valid
    (TwoBuild.canonicalAddress hjStar hJ T)
  have hP : commonTwoScheme n jStar hjStar = commonTwoStorageScheme s :=
    commonTwoScheme_eq_padded n jStar hjStar hJ
  dsimp only
  rw [hP]
  dsimp only [commonTwoStorageScheme, CommonPreprocessedPIRScheme.toPreprocessedPIRScheme, serverInput]
  intro hL hW b a
  change K * (n + TwoBuild.paddedLength (firstTreeStage n) jStar) ≤ L at hL
  rw [TwoBuild.paddedLength, padded_length_eq] at hL
  have hWidths : PaddedOnlineWidths n jStar W L := paddedOnline_widths hn2 (hKd n hn2) hL hW
  exact paddedOnline_execute (timeLimit := ⌊(1 + (2 : ℝ) ^ ε) * (n : ℝ) ^ ε⌋₊)
    hn2 hjStar hJ hW hWidths hRegion hWorkspace hTime T b a.2 (s.preprocess a.1)

end DesignPIR.Lib.RTwoTime
