import DesignPIR.Lib.DepirTwo.Assembly
import DesignPIR.Lib.TwoBuild.Construction
import DesignPIR.Lib.TwoMain.ClientSizesBounds
import DesignPIR.Lib.TwoClient.Sizes
import DesignPIR.Lib.TwoServers.Bounds
import DesignPIR.Lib.TwoServers.StoredLength

/-! # A shared width multiplier for packed inputs of the two-server construction -/

namespace DesignPIR.Lib.TwoMain

open Cslib.WordRAM Filter

private theorem fits_add_two {W x y : ℕ} (hx : Fits W x) (hy : Fits W y) :
    Fits (W + 2) (x + y + 2) := by
  unfold Fits at *
  rw [pow_add]
  norm_num
  have h : 0 < 2 ^ W := by positivity
  omega

/-- The two-server storage cutoff determines a width multiplier that fits the input lengths
of all three server programs, including the headers and the database size itself. -/
theorem eventually_canonical_input_widths (truncation : Legacy.Statements.prop_truncation)
    (jStar : ℕ) (hjStar : 1 ≤ jStar) :
    let k := max 3 (TwoServers.storageStride jStar + 1) + 2
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ {W : ℕ}, logWidth k n ≤ W →
      let P := TwoBuild.scheme truncation n jStar hjStar
      0 < W ∧ Fits W n ∧ Fits W 1 ∧ Fits W (n + 2) ∧
      ∀ b : Fin 2, Fits W (P.qlen b + P.dlen b + 2) ∧ Fits W (P.qlen b + n + 2) := by
  intro k
  obtain ⟨nC, hnC, hC⟩ := eventually_client_sizes_fits
  refine ⟨max nC (2 ^ (lagrangeWidth jStar + 1)), hnC.trans (le_max_left _ _), ?_⟩
  intro n hn W hW
  let J := firstTreeStage n
  let Q := Fintype.card (TwoBuild.QueryCoord J)
  let A := Fintype.card (TwoBuild.AnswerCoord J)
  let P := TwoBuild.scheme truncation n jStar hjStar
  let k₀ := max 3 (TwoServers.storageStride jStar + 1)
  let W₀ := logWidth k₀ n
  have hn2 : 2 ≤ n := hnC.trans (le_of_max_le_left hn)
  have hstage : jStar < J := DepirTwo.lt_firstTreeStage_of_large (le_of_max_le_right hn)
    (Lagrange.first_tree_stage_bounds hn2).1
  have hw₀ : W₀ + 2 ≤ W := by
    have h : W₀ + 2 ≤ logWidth k n := by
      change W₀ + 2 ≤ logWidth (k₀ + 2) n
      rw [show logWidth (k₀ + 2) n = W₀ + 2 * (Nat.log 2 n + 1) by simp [W₀, logWidth, Nat.add_mul]]
      omega
    exact h.trans hW
  have h3 : logWidth 3 n ≤ W₀ := logWidth_mono (le_max_left _ _) le_rfl
  have hsize := hC n (le_of_max_le_left hn) h3
  have hQ : Fits W₀ Q := by
    have hQA : Q + A ≤ 2 * (lagrangeWidth J + 1) * (Q + A) := by
      simpa only [one_mul] using Nat.mul_le_mul_right (Q + A)
        (show 1 ≤ 2 * (lagrangeWidth J + 1) by omega)
    exact hsize.of_le ((Nat.le_add_right Q A).trans
      (hQA.trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hN : Fits W₀ n :=
    hsize.of_le ((show n ≤ 2 * n by omega).trans (le_max_left _ _))
  have hD : Fits W₀ (TwoBuild.paddedLength J jStar) := by
    rw [TwoBuild.paddedLength, TwoServers.padded_length_eq]
    exact TwoServers.padded_length_fits hn2 (logWidth_mono (le_max_right _ _) le_rfl)
  have hW₀W : W₀ ≤ W := (Nat.le_add_right W₀ 2).trans hw₀
  have hfN := hN.mono hW₀W
  have hz : Fits W₀ 0 := by unfold Fits; positivity
  have hprep : Fits W (n + 2) := by simpa using (fits_add_two hN hz).mono hw₀
  refine ⟨(show 0 < W₀ + 2 by omega).trans_le hw₀, hfN, hfN.of_le (by omega), hprep, ?_⟩
  intro b
  have hq : P.qlen b = Q := rfl
  have hd : P.dlen b = TwoBuild.paddedLength J jStar := by
    rw [TwoBuild.scheme_dlen, ite_eq_right (Nat.not_le_of_gt hstage)]
  rw [hq, hd]
  exact ⟨(fits_add_two hQ hD).mono hw₀, (fits_add_two hQ hN).mono hw₀⟩

private theorem fits_buffer_sum {W x y z : ℕ} (hx : Fits W x) (hy : Fits W y) (hz : Fits W z) :
    Fits (W + 3) (4 + x + y + z) := by
  unfold Fits at *
  rw [pow_add]
  norm_num
  have h : 0 < 2 ^ W := by positivity
  omega

private theorem scanned_pairs_le_padded_length (J jStar : ℕ) :
    TwoServers.scannedPairs J jStar ≤
      2 ^ (TwoServers.storageStride jStar * truncationBlocks J jStar) := by
  have h₁ : TwoServers.scannedPairs J jStar ≤
      TwoServers.scannedPairs J jStar * 2 ^ truncationBlocks J jStar := by
    simpa only [mul_one] using Nat.mul_le_mul_left (TwoServers.scannedPairs J jStar)
      (Nat.one_le_two_pow (n := truncationBlocks J jStar))
  have h₂ : tabulationPairBound J jStar 2 ≤ TwoBuild.paddedLength J jStar := by
    unfold TwoBuild.paddedLength
    simpa only [mul_one] using Nat.mul_le_mul_left (tabulationPairBound J jStar 2)
      (Nat.one_le_two_pow (n := truncationBlocks J jStar * summaryLength jStar 2))
  rw [TwoBuild.paddedLength, TwoServers.padded_length_eq] at h₂
  exact h₁.trans ((TwoServers.scannedPairs_mul_slack_le J jStar).trans h₂)

/-- The online server setup uses the same width for its stage arithmetic and the counts for
all scanned pairs. The input and output fit when the payload is either the database or the
padded storage. -/
theorem eventually_server_setup_fits (jStar : ℕ) (hjStar : 1 ≤ jStar) :
    let k := max 3 (TwoServers.storageStride jStar + 1) + 3
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ (fromDatabase : Bool) {W : ℕ}, logWidth k n ≤ W →
      let J := firstTreeStage n
      let Q := TwoClient.queryLength J
      let A := TwoClient.answerLength J
      let D := if fromDatabase then n else
        2 ^ (TwoServers.storageStride jStar * truncationBlocks J jStar)
      0 < W ∧ Fits W (TwoClient.clientSizesWordBound n) ∧
        Fits W (max (8 * J ^ 2 + 8) (TwoServers.scannedPairs J jStar)) ∧
        Fits W (4 + Q + D + A) ∧ jStar < J := by
  intro k
  obtain ⟨nC, hnC, hC⟩ := eventually_client_sizes_fits
  obtain ⟨nD, hD⟩ := eventually_atTop.1 (TwoServers.eventually_stage_pow_le_blocks jStar 2 16)
  refine ⟨max nC (max nD (2 ^ (lagrangeWidth jStar + 1))), hnC.trans (le_max_left _ _), ?_⟩
  intro n hn fromDatabase W hW
  let J := firstTreeStage n
  let Q := TwoClient.queryLength J
  let A := TwoClient.answerLength J
  let d := truncationBlocks J jStar
  let padded := 2 ^ (TwoServers.storageStride jStar * d)
  let D := if fromDatabase then n else padded
  let k₀ := max 3 (TwoServers.storageStride jStar + 1)
  let W₀ := logWidth k₀ n
  have hn2 : 2 ≤ n := hnC.trans (le_of_max_le_left hn)
  have hJ : jStar < J := DepirTwo.lt_firstTreeStage_of_large
    ((le_max_right nD _).trans (le_of_max_le_right hn)) (Lagrange.first_tree_stage_bounds hn2).1
  have hwidth : W₀ + 3 ≤ W := by
    have h : W₀ + 3 ≤ logWidth k n := by
      change W₀ + 3 ≤ logWidth (k₀ + 3) n
      rw [show logWidth (k₀ + 3) n = W₀ + 3 * (Nat.log 2 n + 1) by simp [W₀, logWidth, Nat.add_mul]]
      omega
    exact h.trans hW
  have hwidth' : W₀ ≤ W := (Nat.le_add_right W₀ 3).trans hwidth
  have hsize : Fits W₀ (TwoClient.clientSizesWordBound n) := by
    simpa only [TwoClient.clientSizesWordBound, TwoClient.query_length_eq_card,
      TwoClient.answer_length_eq_card] using
      hC n (le_of_max_le_left hn) (logWidth_mono (le_max_left 3 _) le_rfl : logWidth 3 n ≤ W₀)
  have hN : Fits W₀ n :=
    hsize.of_le ((show n ≤ 2 * n by omega).trans (le_max_left _ _))
  have hQA : Fits W₀ (Q + A) := by
    have hmul : Q + A ≤ 2 * (lagrangeWidth J + 1) * (Q + A) := by
      simpa only [one_mul] using Nat.mul_le_mul_right (Q + A)
        (show 1 ≤ 2 * (lagrangeWidth J + 1) by omega)
    exact hsize.of_le (hmul.trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hPadded : Fits W₀ padded :=
    TwoServers.padded_length_fits hn2 (logWidth_mono (le_max_right _ _) le_rfl)
  have hPayload : Fits W₀ D := by
    dsimp only [D]
    split
    · exact hN
    · exact hPadded
  have hPoly : 16 * J ^ 2 ≤ d := by
    exact_mod_cast hD n ((le_max_left nD _).trans (le_of_max_le_right hn))
  have hJpos : 1 ≤ J := hjStar.trans hJ.le
  have hJpow : 1 ≤ J ^ 2 := Nat.one_le_pow _ _ hJpos
  have hStride : 1 ≤ TwoServers.storageStride jStar := by unfold TwoServers.storageStride; omega
  have hdPad : d ≤ padded := by
    have hm : d ≤ TwoServers.storageStride jStar * d := by
      simpa only [one_mul] using Nat.mul_le_mul_right d hStride
    exact hm.trans (Nat.lt_two_pow_self (n := TwoServers.storageStride jStar * d)).le
  have hCount : max (8 * J ^ 2 + 8) (TwoServers.scannedPairs J jStar) ≤ padded :=
    max_le (by omega) (scanned_pairs_le_padded_length J jStar)
  refine ⟨(show 0 < W₀ + 3 by omega).trans_le hwidth, hsize.mono hwidth',
    (hPadded.of_le hCount).mono hwidth', ?_, hJ⟩
  exact (fits_buffer_sum (hQA.of_le (Nat.le_add_right Q A)) hPayload
    (hQA.of_le (Nat.le_add_left A Q))).mono hwidth

end DesignPIR.Lib.TwoMain
