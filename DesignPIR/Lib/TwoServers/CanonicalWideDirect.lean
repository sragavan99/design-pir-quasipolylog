import DesignPIR.Lib.TwoServers.WideDirectArrays
import DesignPIR.Lib.TwoServers.ServerCost
import DesignPIR.Lib.TwoMain.ServerInputs
import DesignPIR.Lib.TwoMain.ServerWidths

/-! # The frozen direct-server time and address bounds from a pair-first callback -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM Filter

/-- The direct callback computes one pair's fiber sum from the original database, and
all its accesses fit a linear address frontier that also contains the packed output. -/
def CanonicalWideDirectEmitter {r : ℕ} (bank : Fin 64 → Fin r)
    (truncation : Legacy.Statements.prop_truncation) (jStar : ℕ) (hjStar : 1 ≤ jStar)
    (emit : Code Basis.standard r) (cost : ℕ → ℕ) (k n₀ frontier : ℕ) : Prop :=
  ∀ n ≥ n₀, ∀ hJ : jStar < firstTreeStage n, ∀ W, logWidth k n ≤ W →
    (serverOutputHeader true W n jStar + 1 +
      RamKit.packedWordCount W (Fintype.card (TwoBuild.AnswerCoord (firstTreeStage n))) ≤ frontier * n) ∧
      ∀ (b : Fin 2) (db : Bits n) (q : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n)))),
        let T := TwoBuild.canonicalTruncation truncation hjStar hJ
        WideServerContributionSpecBounded bank true W (frontier * n) n jStar (cost n) _
          ([n, b.val] ++ pack W q ++ pack W db)
          (directContribution hjStar hJ T db q) emit

/-- The array producer works uniformly in the database size and word width.
Its single frontier encloses the answer and all per-pair input and scratch accesses. -/
def CanonicalWideDirectArrays {r : ℕ} (bank : Fin 64 → Fin r)
    (truncation : Legacy.Statements.prop_truncation) (jStar : ℕ) (hjStar : 1 ≤ jStar)
    (prepare : Code Basis.standard r) (cost : ℕ → ℕ) (k n₀ frontier : ℕ) : Prop :=
  ∀ n ≥ n₀, ∀ hJ : jStar < firstTreeStage n, ∀ W, logWidth k n ≤ W →
    (serverOutputHeader true W n jStar + 1 +
      RamKit.packedWordCount W (Fintype.card (TwoBuild.AnswerCoord (firstTreeStage n))) ≤ frontier * n) ∧
      ∀ (b : Fin 2) (db : Bits n) (q : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n)))),
        let T := TwoBuild.canonicalTruncation truncation hjStar hJ
        WideDirectPairArrayPrepareSpec bank W (frontier * n) (cost n) hjStar hJ T b db q prepare

/-- The width for the wide array producer can be enlarged once to accommodate the
bounded scan and the server metadata. The frontier and canonical output stay the same. -/
theorem canonicalWideDirectEmitter_of_arrays {r : ℕ} (bank : Fin 64 → Fin r)
    (hbank : Function.Injective bank) (truncation : Legacy.Statements.prop_truncation)
    {jStar : ℕ} (hjStar : 1 ≤ jStar) {prepare : Code Basis.standard r}
    {cost : ℕ → ℕ} {k n₀ frontier : ℕ}
    (hprep : CanonicalWideDirectArrays bank truncation jStar hjStar prepare cost k n₀ frontier) :
    ∃ k' n', CanonicalWideDirectEmitter bank truncation jStar hjStar
      (wideDirectArrayContributionCode bank jStar prepare)
      (directPreparedCost jStar (fun n => cost n + 9)) k' n' frontier := by
  let K := max 3 (storageStride jStar + 1) + 3
  let k' := max k (max K (terminalTableSize jStar))
  obtain ⟨N, _, hN⟩ := TwoMain.eventually_server_setup_fits jStar hjStar
  refine ⟨k', max n₀ N, fun n hn hJ W hW => ?_⟩
  have hW₀ : logWidth k n ≤ W := (logWidth_mono (le_max_left k _) le_rfl).trans hW
  have hW₁ : logWidth K n ≤ W :=
    (logWidth_mono ((le_max_left K _).trans (le_max_right k _)) le_rfl).trans hW
  have hTable : terminalTableSize jStar ≤ W := by
    have hk : terminalTableSize jStar ≤ k' := (le_max_right K _).trans (le_max_right k _)
    exact (hk.trans (Nat.le_mul_of_pos_right k' (Nat.succ_pos _))).trans hW
  obtain ⟨hwidth, hsize, _, hfit, _⟩ := hN n (le_of_max_le_right hn) true hW₁
  have hnFit : Fits W n := hsize.of_le ((show n ≤ 2 * n by omega).trans (le_max_left _ _))
  change Fits W (4 + TwoClient.queryLength (firstTreeStage n) + n +
    TwoClient.answerLength (firstTreeStage n)) at hfit
  have hheader : Fits W (serverOutputHeader true W n jStar) := hfit.of_le (by
    have hq := RamKit.packed_word_count_le hwidth (TwoClient.queryLength (firstTreeStage n))
    have hd := RamKit.packed_word_count_le hwidth n
    unfold serverOutputHeader serverPayloadBase payloadLength
    simp only [↓reduceIte]
    omega)
  obtain ⟨hbelow, hcall⟩ := hprep n (le_of_max_le_left hn) hJ W hW₀
  have hheaderBelow : serverOutputHeader true W n jStar ≤ frontier * n := by omega
  exact ⟨hbelow, fun b db q => wideDirectArrayContributionCode_spec bank hbank hjStar hJ _ b db q
    prepare hwidth hTable hnFit hheader hheaderBelow (hcall b db q)⟩

/-- Installing the scan arguments adds nine instructions. Together with the scan
and the fold update, this fits the per-pair allowance used by the direct server. -/
theorem eventually_wideDirectArrayContributionCost_bound (jStar : ℕ) (cost : ℕ → ℕ)
    {m : ℕ} {C : ℝ}
    (hprep : ∀ᶠ n : ℕ in atTop, (cost n : ℝ) ≤
      (n : ℝ) * (2 : ℝ) ^ (C * (firstTreeStage n : ℝ) ^ m)) :
    ∃ (m' : ℕ) (C' : ℝ), ∀ᶠ n : ℕ in atTop,
      (directPreparedCost jStar (fun n => cost n + 9) n + 11 : ℝ) ≤
        (n : ℝ) * (2 : ℝ) ^ (C' * (firstTreeStage n : ℝ) ^ m') := by
  apply eventually_directPreparedCost_bound (C := max C 0 + 4) (m := m)
  filter_upwards [hprep, eventually_ge_atTop (1 : ℕ),
    DepirT.tendsto_firstTreeStage.eventually_ge_atTop 1] with n hn hn₁ hJ
  let J := firstTreeStage n
  let E := max C 0 * (J : ℝ) ^ m
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hE : 0 ≤ E := mul_nonneg (le_max_right _ _) (by positivity)
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ E := Real.one_le_rpow one_le_two hE
  have hwork : (1 : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ E :=
    one_le_mul_of_one_le_of_one_le hN hpow
  have hcost : (cost n : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ E := hn.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) (by positivity))
  have hE' : E + 4 ≤ (max C 0 + 4) * (J : ℝ) ^ m := by
    have hJm : (1 : ℝ) ≤ (J : ℝ) ^ m := one_le_pow₀ hJ'
    have hFour : (4 : ℝ) ≤ 4 * (J : ℝ) ^ m :=
      le_mul_of_one_le_right (by norm_num : (0 : ℝ) ≤ 4) hJm
    rw [add_mul]
    exact add_le_add le_rfl hFour
  calc
    _ = (cost n : ℝ) + 9 := by push_cast; rfl
    _ ≤ (n : ℝ) * (2 : ℝ) ^ E * 16 := by linarith
    _ = (n : ℝ) * (2 : ℝ) ^ (E + 4) := by rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two hE') (by positivity)

set_option maxHeartbeats 1000000 in
/-- Any direct callback with the canonical pair sum and a linear address frontier suffices
for the direct role of the same padded two-server scheme. -/
theorem canonicalWideDirectWithin_of_emitter {r : ℕ} (bank : Fin 64 → Fin r)
    (hbank : Function.Injective bank) (truncation : Legacy.Statements.prop_truncation)
    {jStar : ℕ} (hjStar : 1 ≤ jStar) {ε : ℝ} (hε : 0 < ε)
    (hcut : (truncationConstant jStar : ℝ) + 2 * jStar + 3 ≤ ε * 2 ^ jStar)
    {emit : Code Basis.standard r} {cost : ℕ → ℕ} {k n₀ frontier m : ℕ} {C : ℝ}
    (hcallback : CanonicalWideDirectEmitter bank truncation jStar hjStar emit cost k n₀ frontier)
    (hcost : ∀ᶠ n : ℕ in atTop,
      (cost n + 11 : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (C * (firstTreeStage n : ℝ) ^ m)) :
    ∃ k' n', ∀ n ≥ n', ServerFromDBWithin (wideServerFoldProgram bank true jStar emit) k'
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
      ∃ steps, ExecutesList W (wideServerFoldProgram bank true jStar emit) (.init input)
        (pack W (s.answer (s.preprocess a.1) a.2)) steps ∧
        steps ≤ serverFoldSteps n jStar (cost n) ∧
        AddressesBelow W (wideServerFoldProgram bank true jStar emit) input (frontier * n) := by
    intro input
    obtain ⟨hwidth, hsize, hscan, haddress, _⟩ := hwidth_setup W hW
    have hWcall : logWidth k n ≤ W := (logWidth_mono (le_max_right _ _) le_rfl).trans hW
    obtain ⟨hbelow, hcall⟩ := hcallback n hn0 hJ W hWcall
    have hmem : (Data.init input : Data r).mem 1 = n := by
      rw [Data.init_mem_succ]
      rfl
    have hlen : input.length + 1 = serverOutputHeader true W n jStar := by
      change ([n, b.val] ++ pack W a.2 ++ pack W a.1).length + 1 =
        3 + RamKit.packedWordCount W (TwoClient.queryLength J) + RamKit.packedWordCount W n
      simp only [List.length_append, List.length_cons, List.length_nil, RamKit.length_pack hwidth]
      rw [hq]
      omega
    let query : Bits (Fintype.card (TwoBuild.QueryCoord J)) := a.2
    obtain ⟨steps, he, hsteps, haddr⟩ := wideServerFoldProgram_executesList_bounded bank hbank emit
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
