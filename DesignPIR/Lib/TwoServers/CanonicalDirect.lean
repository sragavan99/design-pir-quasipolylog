import DesignPIR.Lib.TwoServers.CanonicalContributions
import DesignPIR.Lib.TwoServers.BoundedServerFold
import DesignPIR.Lib.TwoServers.ServerCost
import DesignPIR.Lib.TwoMain.ServerInputs
import DesignPIR.Lib.TwoMain.ServerWidths

/-! # The frozen direct-server time and address bounds from a pair-first callback -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM Filter

/-- The direct callback computes one pair's fiber sum from the original database, and
all its accesses fit a linear address frontier that also contains the packed output. -/
def CanonicalDirectEmitter (truncation : Legacy.Statements.prop_truncation) (jStar : ℕ) (hjStar : 1 ≤ jStar)
    (emit : Code Basis.standard 64) (cost : ℕ → ℕ) (k n₀ frontier : ℕ) : Prop :=
  ∀ n ≥ n₀, ∀ hJ : jStar < firstTreeStage n, ∀ W, logWidth k n ≤ W →
    (serverOutputHeader true W n jStar + 1 +
      RamKit.packedWordCount W (Fintype.card (TwoBuild.AnswerCoord (firstTreeStage n))) ≤ frontier * n) ∧
      ∀ (b : Fin 2) (db : Bits n) (q : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n)))),
        let T := TwoBuild.canonicalTruncation truncation hjStar hJ
        ServerContributionSpecBounded true W (frontier * n) n jStar (cost n) _
          ([n, b.val] ++ pack W q ++ pack W db)
          (directContribution hjStar hJ T db q) emit

set_option maxHeartbeats 1000000 in
/-- Any direct callback with the canonical pair sum and a linear address frontier suffices
for the direct role of the same padded two-server scheme. -/
theorem canonicalDirectWithin_of_emitter (truncation : Legacy.Statements.prop_truncation)
    {jStar : ℕ} (hjStar : 1 ≤ jStar) {ε : ℝ} (hε : 0 < ε)
    (hcut : (truncationConstant jStar : ℝ) + 2 * jStar + 3 ≤ ε * 2 ^ jStar)
    {emit : Code Basis.standard 64} {cost : ℕ → ℕ} {k n₀ frontier m : ℕ} {C : ℝ}
    (hcallback : CanonicalDirectEmitter truncation jStar hjStar emit cost k n₀ frontier)
    (hcost : ∀ᶠ n : ℕ in atTop,
      (cost n + 11 : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (C * (firstTreeStage n : ℝ) ^ m)) :
    ∃ k' n', ∀ n ≥ n', ServerFromDBWithin (serverFoldProgram true jStar emit) k'
      (TwoBuild.scheme truncation n jStar hjStar)
      ⌊(1 + (2 : ℝ) ^ ε) * (n : ℝ) ^ (1 + ε)⌋₊ ⌊(frontier : ℝ) * (n : ℝ)⌋₊ := by
  let kset := max 3 (storageStride jStar + 1) + 3
  obtain ⟨nset, hsmall, hset⟩ := TwoMain.eventually_server_setup_fits jStar hjStar
  obtain ⟨ntime, htime⟩ := eventually_atTop.mp (eventually_directFold_steps_le C cost hjStar hε hcut hcost)
  let N := max nset (max n₀ ntime)
  refine ⟨max kset k, N, fun n hn => ?_⟩
  have hnset : nset ≤ n := (le_max_left _ _).trans hn
  have hn0 : n₀ ≤ n := ((le_max_left _ _).trans (le_max_right nset _)).trans hn
  have hnt : ntime ≤ n := ((le_max_right _ _).trans (le_max_right nset _)).trans hn
  have hJ := (hset n hnset true (W := logWidth kset n) le_rfl).2.2.2.2
  have htwo : 2 ≤ n := hsmall.trans hnset
  let J := firstTreeStage n
  let T := TwoBuild.canonicalTruncation truncation hjStar hJ
  let s := TwoBuild.paddedStorage n jStar (TwoBuild.summaries T) T.dataValid.labels_valid
    (TwoBuild.canonicalAddress hjStar hJ T)
  rw [TwoBuild.scheme_eq_padded truncation n jStar hjStar hJ]
  change ServerFromDBWithin _ _ (TwoBuild.storageScheme s) _ _
  rw [← Nat.cast_mul, Nat.floor_natCast]
  intro b
  have hq : (TwoBuild.storageScheme s).qlen b = TwoClient.queryLength J :=
    (TwoClient.query_length_eq_card J).symm
  have ha : (TwoBuild.storageScheme s).alen b = TwoClient.answerLength J :=
    (TwoClient.answer_length_eq_card J).symm
  have hwidth_setup (W : ℕ) (hW : logWidth (max kset k) n ≤ W) :=
    hset n hnset true (W := W) ((logWidth_mono (le_max_left kset k) le_rfl).trans hW)
  have hinput (W : ℕ) (hW : logWidth (max kset k) n ≤ W)
      (a : Bits n × Bits ((TwoBuild.storageScheme s).qlen b)) :
      InputFits W (serverDBInput (TwoBuild.storageScheme s) b W a) := by
    obtain ⟨hwidth, hsize, _, haddress, _⟩ := hwidth_setup W hW
    change Fits W (4 + TwoClient.queryLength J + n + TwoClient.answerLength J) at haddress
    have hfN : Fits W n := hsize.of_le ((show n ≤ 2 * n by omega).trans (le_max_left _ _))
    have hfB : Fits W b.val := hfN.of_le (by have := b.isLt; omega)
    refine TwoMain.server_db_input_fits _ b hwidth hfB (haddress.of_le ?_) a
    rw [hq]
    omega
  have hrun (W : ℕ) (hW : logWidth (max kset k) n ≤ W)
      (a : Bits n × Bits ((TwoBuild.storageScheme s).qlen b)) :
      let input := serverDBInput (TwoBuild.storageScheme s) b W a
      ∃ steps, ExecutesList W (serverFoldProgram true jStar emit) (.init input)
        (pack W (s.answer (s.preprocess a.1) a.2)) steps ∧
        steps ≤ serverFoldSteps n jStar (cost n) ∧
        AddressesBelow W (serverFoldProgram true jStar emit) input (frontier * n) := by
    intro input
    obtain ⟨hwidth, hsize, hscan, haddress, _⟩ := hwidth_setup W hW
    have hWcall : logWidth k n ≤ W := (logWidth_mono (le_max_right _ _) le_rfl).trans hW
    obtain ⟨hbelow, hcall⟩ := hcallback n hn0 hJ W hWcall
    have hmem : (Data.init input : Data 64).mem 1 = n := by
      rw [Data.init_mem_succ]
      rfl
    have hlen : input.length + 1 = serverOutputHeader true W n jStar := by
      change ([n, b.val] ++ pack W a.2 ++ pack W a.1).length + 1 =
        3 + RamKit.packedWordCount W (TwoClient.queryLength J) + RamKit.packedWordCount W n
      simp only [List.length_append, List.length_cons, List.length_nil, RamKit.length_pack hwidth]
      rw [hq]
      omega
    let query : Bits (Fintype.card (TwoBuild.QueryCoord J)) := a.2
    obtain ⟨steps, he, hsteps, haddr⟩ := serverFoldProgram_executesList_bounded emit
      (directContribution hjStar hJ T a.1 query) hwidth htwo hjStar hJ.le hmem hlen ha hsize hscan
      haddress hbelow (hcall b a.1 query)
    have hb := directContribution_fold hjStar hJ T a.1 query
    have heFinal := hb ▸ he
    exact ⟨steps, heFinal, hsteps, haddr⟩
  refine ⟨fun W hW => ⟨hinput W hW, ?_⟩, ?_⟩
  · intro a w hw _
    subst w
    obtain ⟨steps, he, hsteps, _⟩ := hrun W hW a
    exact ⟨steps, he, hsteps.trans (htime n hnt)⟩
  · intro a W hW _
    obtain ⟨_, _, _, haddr⟩ := hrun W hW a
    exact haddr

end DesignPIR.Lib.TwoServers
