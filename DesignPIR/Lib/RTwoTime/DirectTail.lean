import DesignPIR.Lib.RAddr.TwoClientWidths
import DesignPIR.Lib.RTimingFacts.Two
import DesignPIR.Lib.RTwoTime.ServerFold
import DesignPIR.Lib.TwoServers.CanonicalContributions
import DesignPIR.Lib.TwoServers.ServerCost
import DesignPIR.Lib.TwoMain.ServerInputs

/-! The bounded direct-server fold on the padded two-server construction. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM DesignPIR.WordRAM Filter RamKit TwoServers RTimingFacts

/-- The direct callback supplies the canonical contribution at every admitted width. -/
def DirectEmitterWithinAddressBound {r : ℕ} (bank : Fin 64 → Fin r)
    {jStar : ℕ} (hjStar : 1 ≤ jStar)
    (emit : Code Basis.standard r) (cost : ℕ → ℕ) (K n₀ frontier : ℕ) : Prop :=
  ∀ n ≥ n₀, ∀ hJ : jStar < firstTreeStage n, ∀ W, n + K * n ≤ 2 ^ W →
    ∀ (b : Fin 2) (db : Bits n) (q : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n)))),
      let T := TwoBuild.canonicalTruncation Legacy.prop_truncation hjStar hJ
      WideServerContributionSpecBounded bank true W (frontier * n) n jStar (cost n) _
        ([n, b.val] ++ pack W q ++ pack W db) (directContribution hjStar hJ T db q) emit

private theorem directHeader_le {W n jStar : ℕ} (hW : 0 < W) :
    serverOutputHeader true W n jStar + 1 + packedWordCount W (TwoClient.answerLength (firstTreeStage n)) ≤
      4 + TwoClient.queryLength (firstTreeStage n) + n + TwoClient.answerLength (firstTreeStage n) := by
  have hq := packed_word_count_le hW (TwoClient.queryLength (firstTreeStage n))
  have hd := packed_word_count_le hW n
  have ha := packed_word_count_le hW (TwoClient.answerLength (firstTreeStage n))
  unfold serverOutputHeader serverPayloadBase payloadLength
  simp only [↓reduceIte]
  omega

private theorem contribution_bound_mono {r : ℕ} {bank : Fin 64 → Fin r}
    {W n jStar time len L L' : ℕ} {input : List ℕ} {value : ℕ → Contribution len}
    {emit : Code Basis.standard r} (hL : L ≤ L')
    (h : WideServerContributionSpecBounded bank true W L n jStar time len input value emit) :
    WideServerContributionSpecBounded bank true W L' n jStar time len input value emit := by
  intro i s hi hs hInput hOutput
  obtain ⟨y, hy, hState⟩ := h i s hi hs hInput hOutput
  exact ⟨y, ExecBounded.mono_bound hL hy, hState⟩

private theorem scannedPairs_le_twice {n jStar : ℕ} {ε : ℝ} (hn : 2 ≤ n)
    (hJ : jStar ≤ firstTreeStage n) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hcut : (truncationConstant jStar : ℝ) + 2 * jStar + 3 ≤ ε * 2 ^ jStar) :
    scannedPairs (firstTreeStage n) jStar ≤ 2 * n := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hSlack : scannedPairs (firstTreeStage n) jStar ≤
      scannedPairs (firstTreeStage n) jStar * 2 ^ truncationBlocks (firstTreeStage n) jStar := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (scannedPairs (firstTreeStage n) jStar)
      Nat.one_le_two_pow
  apply hSlack.trans
  have h := scannedPairs_mul_slack_le_rpow hn hJ hε hcut
  have hTwo : (2 : ℝ) ^ ε ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two hε₁
  have hDb : (n : ℝ) ^ ε ≤ n := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn₁ hε₁
  exact_mod_cast h.trans (mul_le_mul hTwo hDb (by positivity) (by norm_num))

set_option maxHeartbeats 4000000 in
/-- Once the padded-stage sizes fit linear storage, the direct fold runs at every
admitted width and returns the composed answer from the raw database. -/
theorem paddedDirectTail {r : ℕ} (bank : Fin 64 → Fin r) (hbank : Function.Injective bank)
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) (jStar : ℕ) (hjStar : 1 ≤ jStar)
    (hcut : (truncationConstant jStar : ℝ) + 2 * jStar + 3 ≤ ε * 2 ^ jStar)
    {emit : Code Basis.standard r} {cost : ℕ → ℕ} {Kprep n₀ frontier m : ℕ} {C : ℝ}
    (hEmit : DirectEmitterWithinAddressBound bank hjStar emit cost Kprep n₀ frontier)
    (hCost : ∀ᶠ n : ℕ in atTop, (cost n + 11 : ℝ) ≤
      (n : ℝ) * (2 : ℝ) ^ (C * (firstTreeStage n : ℝ) ^ m)) :
    ∃ K N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ W L : ℕ,
      let P := commonTwoScheme n jStar hjStar
      K * n ≤ L → n + L ≤ 2 ^ W → ∀ (b : Fin 2) (a : Bits n × Bits (P.qlen b)),
        let input := serverDBInput P.toPreprocessedPIRScheme b W a
        let output := pack W (P.answer b (P.prep a.1) a.2)
        InputFits W input ∧ ∀ (x : Data r), x.mem = (Data.init input : Data r).mem →
          ∃ y steps, ExecBoundedExact W L (wideServerFoldCode bank true jStar emit) x y steps ∧
            steps + 1 ≤ ⌊(1 + (2 : ℝ) ^ ε) * (n : ℝ) ^ (1 + ε)⌋₊ ∧
            outputList y.mem (y.regs (bank 22)) = output ∧
            y.regs (bank 22) + output.length < L := by
  let K := max (max Kprep frontier) 8
  obtain ⟨NT, hNT⟩ := eventually_atTop.mp (eventually_directFold_steps_le C cost hjStar hε hcut hCost)
  obtain ⟨NJ, hNJ⟩ := eventually_atTop.mp (TwoBuild.eventually_lt_firstTreeStage jStar)
  obtain ⟨ND, hND⟩ := eventually_atTop.mp RAddr.eventually_two_client_dimensions_le
  let N := max 2 (max n₀ (max NT (max NJ ND)))
  refine ⟨K, N, le_max_left _ _, ?_⟩
  intro n hn W L
  have hn₂ : 2 ≤ n := by dsimp only [N] at hn; omega
  have hn₀ : n₀ ≤ n := by dsimp only [N] at hn; omega
  have hnT : NT ≤ n := by dsimp only [N] at hn; omega
  have hnJ : NJ ≤ n := by dsimp only [N] at hn; omega
  have hnD : ND ≤ n := by dsimp only [N] at hn; omega
  let J := firstTreeStage n
  have hJ : jStar < J := hNJ n hnJ
  dsimp only
  rw [commonTwoScheme_eq_padded n jStar hjStar hJ]
  let T := TwoBuild.canonicalTruncation Legacy.prop_truncation hjStar hJ
  let s := TwoBuild.paddedStorage n jStar (TwoBuild.summaries T) T.dataValid.labels_valid
    (TwoBuild.canonicalAddress hjStar hJ T)
  let P := commonTwoStorageScheme s
  let Q := TwoClient.queryLength J
  let R := TwoClient.answerLength J
  intro hL hW b a
  have hWpos : 0 < W := by
    by_contra! h
    have hw : W = 0 := by omega
    simp [hw] at hW
    omega
  have h8 : 8 * n ≤ L := (Nat.mul_le_mul_right n (le_max_right _ _)).trans hL
  have hFront : frontier * n ≤ L :=
    (Nat.mul_le_mul_right n ((le_max_right Kprep frontier).trans (le_max_left _ _))).trans hL
  have hWprep : n + Kprep * n ≤ 2 ^ W :=
    (Nat.add_le_add_left
      ((Nat.mul_le_mul_right n ((le_max_left Kprep frontier).trans (le_max_left _ _))).trans hL) n).trans hW
  have hFit (a : ℕ) (ha : a ≤ L) : Fits W a :=
    RAddr.fits_of_address_admission hW (by omega)
  obtain ⟨hJsize, hMsgSize⟩ := hND n hnD
  change J * J + 2 ≤ n at hJsize
  have hQR : Q + R ≤ n := by
    have hm : 1 * (Q + R) ≤ 2 * (lagrangeWidth J + 1) * (Q + R) :=
      Nat.mul_le_mul_right (Q + R) (by omega)
    simpa only [Nat.one_mul] using hm.trans hMsgSize
  have hSizeLe : TwoClient.clientSizesWordBound n ≤ 2 * n :=
    max_le le_rfl (max_le (hJsize.trans (by omega)) (hMsgSize.trans (by omega)))
  have hN : Fits W n := hFit n (by omega)
  have hSize : Fits W (TwoClient.clientSizesWordBound n) := hFit _ (hSizeLe.trans (by omega))
  have hScan : Fits W (max (8 * J ^ 2 + 8) (scannedPairs J jStar)) := by
    apply hFit
    apply max_le
    · rw [pow_two]
      omega
    · exact (scannedPairs_le_twice hn₂ hJ.le hε.le hε₁ hcut).trans (by omega)
  have hAddress : Fits W (4 + Q + n + R) := hFit _ (by omega)
  have hHeader : serverOutputHeader true W n jStar + 1 + packedWordCount W R ≤ 4 + Q + n + R :=
    directHeader_le hWpos
  have hBelow : serverOutputHeader true W n jStar + 1 +
      packedWordCount W (Fintype.card (TwoBuild.AnswerCoord J)) ≤ L := by
    rw [← TwoClient.answer_length_eq_card]
    change serverOutputHeader true W n jStar + 1 + packedWordCount W R ≤ L
    omega
  change Bits n × Bits (P.qlen b) at a
  have hq : P.qlen b = Q := (TwoClient.query_length_eq_card J).symm
  have ha : P.alen b = R := (TwoClient.answer_length_eq_card J).symm
  let input := serverDBInput P.toPreprocessedPIRScheme b W a
  let output := pack W (P.answer b (P.prep a.1) a.2)
  change InputFits W input ∧ _
  have hb : Fits W b.val := hN.of_le (by have := b.isLt; omega)
  have hInputFit : Fits W (P.qlen b + n + 2) := by
    rw [hq]
    exact hAddress.of_le (by omega)
  refine ⟨TwoMain.server_db_input_fits P.toPreprocessedPIRScheme b hWpos hb hInputFit a, ?_⟩
  intro x hmem
  have hx : x.mem 1 = n := by rw [hmem]; rfl
  have hLen : input.length + 1 = serverOutputHeader true W n jStar := by
    change ([n, b.val] ++ pack W a.2 ++ pack W a.1).length + 1 =
      3 + packedWordCount W Q + packedWordCount W n
    simp only [List.length_append, List.length_cons, List.length_nil, RamKit.length_pack hWpos]
    rw [hq]
    omega
  let q : Bits (Fintype.card (TwoBuild.QueryCoord J)) := a.2
  have hEmitter := contribution_bound_mono hFront (hEmit n hn₀ hJ W hWprep b a.1 q)
  obtain ⟨y, steps, he, hSteps, hOut, hReturn⟩ :=
    wideServerFoldCode_execBounded bank hbank emit
      (directContribution hjStar hJ T a.1 q) hWpos hn₂ hjStar hJ.le hmem hx hLen ha hSize hScan
      hAddress hBelow hEmitter
  have hFold := directContribution_fold hjStar hJ T a.1 q
  rw [hFold] at hOut hReturn
  have hOutput : output = pack W (s.answer (s.preprocess a.1) q) := rfl
  rw [← hOutput] at hOut hReturn
  exact ⟨y, steps, he, hSteps.trans (hNT n hnT), hOut, hReturn⟩

end DesignPIR.Lib.RTwoTime
