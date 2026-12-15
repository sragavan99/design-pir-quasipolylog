import DesignPIR.Lib.TwoServers.CanonicalContributions
import DesignPIR.Lib.TwoServers.ServerCost
import DesignPIR.Lib.TwoServers.WideServerFold
import DesignPIR.Lib.TwoMain.ServerInputs
import DesignPIR.Lib.TwoMain.ServerWidths

/-! # The frozen online-server bound from a canonical contribution callback -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM Filter

/-- Online work left to one callback. It reads the canonical packed query and stored string and
returns the contribution for the candidate pair code and current query. -/
def CanonicalWideOnlineEmitter {r : ℕ} (bank : Fin 64 → Fin r) (truncation : Legacy.Statements.prop_truncation) (jStar : ℕ) (hjStar : 1 ≤ jStar)
    (emit : Code Basis.standard r) (cost : ℕ → ℕ) (k n₀ : ℕ) : Prop :=
  ∀ n ≥ n₀, ∀ hJ : jStar < firstTreeStage n, ∀ W, logWidth k n ≤ W →
    ∀ (b : Fin 2) (db : Bits n) (q : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n)))),
      let T := TwoBuild.canonicalTruncation truncation hjStar hJ
      let s := TwoBuild.paddedStorage n jStar (TwoBuild.summaries T) T.dataValid.labels_valid
        (TwoBuild.canonicalAddress hjStar hJ T)
      WideServerContributionSpecBounded bank false W (2 ^ W) n jStar (cost n) _
        ([n, b.val] ++ pack W q ++ pack W (s.preprocess db))
        (onlineContribution hjStar hJ T (s.preprocess db) q) emit

set_option maxHeartbeats 1000000 in
/-- A callback with the canonical per-pair specification suffices for the full online role. -/
theorem canonicalWideOnlineWithin_of_emitter {r : ℕ} (bank : Fin 64 → Fin r)
    (hbank : Function.Injective bank) (truncation : Legacy.Statements.prop_truncation)
    {jStar : ℕ} (hjStar : 1 ≤ jStar) {ε : ℝ} (hε : 0 < ε)
    (hcut : (truncationConstant jStar : ℝ) + 2 * jStar + 3 ≤ ε * 2 ^ jStar)
    {emit : Code Basis.standard r} {cost : ℕ → ℕ} {k n₀ m : ℕ} {C : ℝ}
    (hcallback : CanonicalWideOnlineEmitter bank truncation jStar hjStar emit cost k n₀)
    (hcost : ∀ᶠ n : ℕ in atTop,
      (cost n + 11 : ℝ) ≤ (2 : ℝ) ^ (C * (firstTreeStage n : ℝ) ^ m)) :
    ∃ k' n', ∀ n ≥ n', ServerWithin (wideServerFoldProgram bank false jStar emit) k'
      (TwoBuild.scheme truncation n jStar hjStar) ⌊(1 + (2 : ℝ) ^ ε) * (n : ℝ) ^ ε⌋₊ := by
  let kset := max 3 (storageStride jStar + 1) + 3
  obtain ⟨nset, hsmall, hset⟩ := TwoMain.eventually_server_setup_fits jStar hjStar
  obtain ⟨ntime, htime⟩ := eventually_atTop.mp (eventually_serverFold_steps_le C cost hjStar hε hcut hcost)
  let N := max nset (max n₀ ntime)
  refine ⟨max kset k, N, fun n hn => ?_⟩
  have hnset : nset ≤ n := (le_max_left _ _).trans hn
  have hn0 : n₀ ≤ n := ((le_max_left _ _).trans (le_max_right nset _)).trans hn
  have hnt : ntime ≤ n := ((le_max_right _ _).trans (le_max_right nset _)).trans hn
  have hJ := (hset n hnset false (W := logWidth kset n) le_rfl).2.2.2.2
  have htwo : 2 ≤ n := hsmall.trans hnset
  let J := firstTreeStage n
  let T := TwoBuild.canonicalTruncation truncation hjStar hJ
  let s := TwoBuild.paddedStorage n jStar (TwoBuild.summaries T) T.dataValid.labels_valid
    (TwoBuild.canonicalAddress hjStar hJ T)
  rw [TwoBuild.scheme_eq_padded truncation n jStar hjStar hJ]
  change ServerWithin _ _ (TwoBuild.storageScheme s) _
  intro b W hW
  have hWset : logWidth kset n ≤ W := (logWidth_mono (le_max_left _ _) le_rfl).trans hW
  have hWcall : logWidth k n ≤ W := (logWidth_mono (le_max_right _ _) le_rfl).trans hW
  obtain ⟨hwidth, hsize, hscan, haddress, _⟩ := hset n hnset false hWset
  change Fits W (4 + TwoClient.queryLength J + payloadLength false n jStar +
    TwoClient.answerLength J) at haddress
  have hq : (TwoBuild.storageScheme s).qlen b = TwoClient.queryLength J :=
    (TwoClient.query_length_eq_card J).symm
  have ha : (TwoBuild.storageScheme s).alen b = TwoClient.answerLength J :=
    (TwoClient.answer_length_eq_card J).symm
  have hd : (TwoBuild.storageScheme s).dlen b = payloadLength false n jStar :=
    padded_length_eq J jStar
  have hfitI : Fits W ((TwoBuild.storageScheme s).qlen b + (TwoBuild.storageScheme s).dlen b + 2) := by
    rw [hq, hd]
    exact haddress.of_le (by omega)
  have hfN : Fits W n := hsize.of_le ((show n ≤ 2 * n by omega).trans (le_max_left _ _))
  have hfB : Fits W b.val := hfN.of_le (by have := b.isLt; omega)
  change (∀ a, InputFits W (serverInput (TwoBuild.storageScheme s) b W a)) ∧ _
  refine ⟨TwoMain.server_input_fits _ b hwidth hfN hfB hfitI, ?_⟩
  intro a w hw _
  subst w
  let input := serverInput (TwoBuild.storageScheme s) b W a
  have hmem : (Data.init input : Data r).mem 1 = n := by
    rw [Data.init_mem_succ]
    rfl
  have hlen : input.length + 1 = serverOutputHeader false W n jStar := by
    change ([n, b.val] ++ pack W a.2 ++ pack W ((TwoBuild.storageScheme s).prep b a.1)).length + 1 =
      3 + RamKit.packedWordCount W (TwoClient.queryLength J) +
        RamKit.packedWordCount W (payloadLength false n jStar)
    simp only [List.length_append, List.length_cons, List.length_nil, RamKit.length_pack hwidth]
    rw [hq, hd]
    omega
  let stored : Bits (TwoBuild.paddedLength J jStar) := s.preprocess a.1
  let query : Bits (Fintype.card (TwoBuild.QueryCoord J)) := a.2
  have hbelow : serverOutputHeader false W n jStar + 1 +
      RamKit.packedWordCount W (Fintype.card (TwoBuild.AnswerCoord J)) ≤ 2 ^ W := by
    have hq' := RamKit.packed_word_count_le hwidth (TwoClient.queryLength J)
    have hp' := RamKit.packed_word_count_le hwidth (payloadLength false n jStar)
    have ha' := RamKit.packed_word_count_le hwidth (Fintype.card (TwoBuild.AnswerCoord J))
    rw [serverOutputHeader, serverPayloadBase]
    exact (haddress.of_le (by
      have hh : Fintype.card (TwoBuild.AnswerCoord J) = TwoClient.answerLength J :=
        (TwoClient.answer_length_eq_card J).symm
      change 3 + RamKit.packedWordCount W (TwoClient.queryLength J) +
        RamKit.packedWordCount W (payloadLength false n jStar) + 1 +
        RamKit.packedWordCount W (Fintype.card (TwoBuild.AnswerCoord J)) ≤ _
      omega)).le
  obtain ⟨steps, he, hsteps, _⟩ := wideServerFoldProgram_executesList_bounded bank hbank emit
    (onlineContribution hjStar hJ T stored query)
    hwidth htwo hjStar hJ.le hmem hlen ha hsize hscan haddress hbelow
    (hcallback n hn0 hJ W hWcall b a.1 a.2)
  have hb := onlineContribution_fold (n := n) hjStar hJ T stored query
  have heFinal := hb ▸ he
  exact ⟨steps, heFinal, hsteps.trans (htime n hnt)⟩

end DesignPIR.Lib.TwoServers
