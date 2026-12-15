import DesignPIR.Statements.ClientTime
import DesignPIR.Lib.Legacy.Statements.ClientTime
import DesignPIR.Lib.TwoClient.Executions
import DesignPIR.Lib.TwoMain.Bounds
import DesignPIR.Lib.TwoMain.ClientInputs
import DesignPIR.Lib.TwoBuild.Properties
import DesignPIR.Lib.TwoServers.CanonicalLengths
import DesignPIR.Lib.TwoServers.CanonicalWideRegion
import DesignPIR.Lib.Legacy.Proofs.cor_lagrange_tower
import DesignPIR.Lib.Legacy.Proofs.prop_truncation
import DesignPIR.Lib.Legacy.Proofs.lem_block_summary
import DesignPIR.Lib.Legacy.Proofs.lem_tabulated_answer

namespace DesignPIR.Legacy

open Cslib.WordRAM DesignPIR.WordRAM Filter
open DesignPIR.Lib DesignPIR.Lib.TwoClient DesignPIR.Lib.TwoServers

namespace TwoClient

private theorem positive_client_width {n W : ℕ} (hW : logWidth clientWidth n ≤ W) :
    0 < W := by
  unfold logWidth clientWidth at hW
  omega

/-- Verified executions of the fixed query code give the uniform frozen query predicate. -/
theorem eventually_client_query_within :
    ∃ N, 2 ≤ N ∧ ∀ n ≥ N,
      let P := TwoBuild.directScheme n
      ClientQueryWithin queryProgram clientWidth P
        (clientBudget (firstTreeStage n) P.toPIRScheme.comm) := by
  obtain ⟨nF, hNF, hfit⟩ := TwoMain.eventually_client_sizes_fits
  obtain ⟨nI, hNI, hinput⟩ := TwoMain.eventually_direct_client_inputs_fit
  refine ⟨max nF nI, hNF.trans (le_max_left _ _), ?_⟩
  intro n hn
  dsimp only
  intro W hw
  refine ⟨(hinput n (le_of_max_le_right hn) hw).1, ?_⟩
  intro a w hww _
  subst w
  have hF : Fits W (clientSizesWordBound n) := by
    simpa only [clientSizesWordBound, query_length_eq_card, answer_length_eq_card] using
      hfit n (le_of_max_le_left hn) hw
  obtain ⟨y, m, he, hout, hlist, hf, ht⟩ :=
    client_query_code_exec (hNF.trans (le_of_max_le_left hn)) (positive_client_width hw) hF a
  have hf' : Fits W (y.regs 29 + (outputList y.mem (y.regs 29)).length) := by rwa [hout, hlist]
  have hExec := he.executesList 29 hf'
  rw [hout, hlist] at hExec
  exact ⟨m + 1, hExec, ht⟩

/-- Verified executions of the fixed reconstruction code give the uniform frozen predicate. -/
theorem eventually_client_reconstruct_within :
    ∃ N, 2 ≤ N ∧ ∀ n ≥ N,
      let P := TwoBuild.directScheme n
      ClientReconstructWithin reconstructProgram clientWidth P
        (clientBudget (firstTreeStage n) P.toPIRScheme.comm) := by
  obtain ⟨nF, hNF, hfit⟩ := TwoMain.eventually_client_sizes_fits
  obtain ⟨nI, hNI, hinput⟩ := TwoMain.eventually_direct_client_inputs_fit
  refine ⟨max nF nI, hNF.trans (le_max_left _ _), ?_⟩
  intro n hn
  dsimp only
  intro W hw
  refine ⟨(hinput n (le_of_max_le_right hn) hw).2, ?_⟩
  intro a w hww _
  subst w
  have hW := positive_client_width hw
  have hF : Fits W (clientSizesWordBound n) := by
    simpa only [clientSizesWordBound, query_length_eq_card, answer_length_eq_card] using
      hfit n (le_of_max_le_left hn) hw
  obtain ⟨y, m, he, hout, hlist, ht⟩ :=
    client_reconstruct_code_exec (hNF.trans (le_of_max_le_left hn)) hW hF a
  have hf' : Fits W (y.regs 29 + (outputList y.mem (y.regs 29)).length) := by
    have hf : Fits W 3 := RamKit.fits_of_lt_succ_pow hw
      (show 3 < (n + 1) ^ 3 from (show 3 < 3 ^ 3 by decide).trans_le
        (Nat.pow_le_pow_left (by omega) 3))
    simpa only [hout, hlist, List.length_singleton] using hf
  have hExec := he.executesList 29 hf'
  rw [hout, hlist] at hExec
  exact ⟨m + 1, hExec, ht⟩

end TwoClient

open DesignPIR.Lib.TwoClient DesignPIR.Legacy.TwoClient DesignPIR.Lib.TwoServers

private def preparedRegionOverhead (jStar : ℕ) : ℕ :=
  let w := lagrangeWidth jStar
  12 * (w + 1) + 26 * w + 76 + 110 * 2 ^ w + 109

private theorem preparedRegionSteps_le {n jStar time : ℕ}
    (hJ : jStar + 2 ≤ firstTreeStage n) :
    preparedRegionSteps n jStar (prepDecodedRegionSteps n jStar time) ≤
      time + preparedRegionOverhead jStar *
        (truncationBlocks (firstTreeStage n) jStar * regionBits (firstTreeStage n) jStar) := by
  let d := truncationBlocks (firstTreeStage n) jStar
  let w := lagrangeWidth jStar
  let A := 12 * (w + 1) + 26 * w + 76
  let q := 2 ^ w
  let B := regionBits (firstTreeStage n) jStar
  have hd : 1 ≤ d := Nat.one_le_two_pow
  have hB : 1 ≤ B := regionBits_pos _ _
  have hdB : 1 ≤ d * B := Nat.mul_pos hd hB
  have hB_le : B ≤ d * B := Nat.le_mul_of_pos_left _ hd
  have hArray : prepRegionArrayUniformSteps n jStar ≤ A * (d * B) :=
    prepRegionArrayUniformSteps_le (by omega)
  have hd4 : 4 ≤ d := Nat.pow_le_pow_right two_pos (by omega : 2 ≤ firstTreeStage n - jStar)
  have hFactor : prepRegionFactorsSteps n jStar ≤ 67 * (d * B) := by
    have hFactorBits : d * (2 ^ summaryLength jStar 2 * q) ≤ B := prepRegion_factorBits_le hd4
    change 8 + d * (2 ^ summaryLength jStar 2 * q) * 59 ≤ _
    have hWork := Nat.mul_le_mul_right 59 (hFactorBits.trans hB_le)
    have hStart := Nat.mul_le_mul_left 8 hdB
    omega
  have hCopy := Nat.mul_le_mul_left 24 hB_le
  have hBranch := Nat.mul_le_mul_left 9 hdB
  change time + (prepRegionArrayUniformSteps n jStar + prepRegionFactorsSteps n jStar + 9) +
    110 * (d * q * B) + 24 * B + 9 ≤ time + (A + 110 * q + 109) * (d * B)
  calc
    _ ≤ time + (A * (d * B) + 67 * (d * B) + 9 * (d * B)) + 110 * (d * q * B) +
        24 * (d * B) + 9 * (d * B) := by omega
    _ = _ := by ring

private theorem eventually_preparedRegionSteps_le (jStar : ℕ) {K : ℝ} {cost : ℕ → ℕ}
    (hcost : ∀ᶠ n : ℕ in atTop, (cost n : ℝ) ≤ K * (regionBits (firstTreeStage n) jStar : ℝ) *
      truncationBlocks (firstTreeStage n) jStar) :
    ∀ᶠ n : ℕ in atTop,
      (preparedRegionSteps n jStar (prepDecodedRegionSteps n jStar (cost n)) : ℝ) ≤
        (K + (preparedRegionOverhead jStar : ℝ)) * (regionBits (firstTreeStage n) jStar : ℝ) *
          truncationBlocks (firstTreeStage n) jStar := by
  filter_upwards [hcost, Lib.DepirT.tendsto_firstTreeStage.eventually_ge_atTop (jStar + 2)] with n hcost hJ
  let d := truncationBlocks (firstTreeStage n) jStar
  let B := regionBits (firstTreeStage n) jStar
  let C := preparedRegionOverhead jStar
  calc
    _ ≤ (cost n : ℝ) + (C : ℝ) * (d * (B : ℝ)) := by
      exact_mod_cast preparedRegionSteps_le (time := cost n) hJ
    _ ≤ K * (B : ℝ) * d + (C : ℝ) * (d * (B : ℝ)) := add_le_add hcost le_rfl
    _ = _ := by ring

/-- Decode each candidate pair and retain its geometry and terminal multipliers. -/
theorem lem_client_time_1_prep_decode (jStar : ℕ) (hjStar : 1 ≤ jStar) :
    ∃ (K : ℝ) (decode : Code Basis.standard 160) (cost : ℕ → ℕ) (k N : ℕ),
      CanonicalWideRegionDecode twoServerBank Legacy.prop_truncation jStar hjStar decode cost k N ∧
      ∀ᶠ n : ℕ in atTop, (cost n : ℝ) ≤ K * (regionBits (firstTreeStage n) jStar : ℝ) *
        truncationBlocks (firstTreeStage n) jStar := by
  obtain ⟨N, hdecode⟩ := canonicalWideRegionDecode Legacy.prop_truncation jStar hjStar
  let cost (n : ℕ) := wideRegionDecodeSteps n jStar
  refine ⟨1, wideRegionDecodeCode jStar, cost, prepRegionWidth jStar, N, hdecode, ?_⟩
  have hsteps : ∀ᶠ n : ℕ in atTop, cost n ≤ prepRegionBits n jStar := by
    simpa only [cost, wideRegionDecodeSteps, terminalWeightArrayBudget] using
      eventually_twoPrepDecoderSteps_le_region_with_weights jStar 500
  filter_upwards [hsteps] with n hn
  have hcost : (cost n : ℝ) ≤ (regionBits (firstTreeStage n) jStar : ℝ) := by
    exact_mod_cast hn
  have hblocks : (1 : ℝ) ≤ truncationBlocks (firstTreeStage n) jStar := by
    exact_mod_cast (Nat.one_le_two_pow : 1 ≤ truncationBlocks (firstTreeStage n) jStar)
  simpa only [one_mul] using hcost.trans (le_mul_of_one_le_right (by positivity) hblocks)

/-- Fill one candidate region in the canonical padded output within the per-region allowance. -/
theorem lem_client_time_1_prep_emitter (jStar : ℕ) (hjStar : 1 ≤ jStar) :
    ∃ (K : ℝ) (emit : Code Basis.standard 160) (cost : ℕ → ℕ) (k N : ℕ),
      WideCanonicalPrepEmitter twoServerBank Legacy.prop_truncation jStar hjStar emit cost k N ∧
      ∀ᶠ n : ℕ in atTop, (cost n : ℝ) ≤ K * (regionBits (firstTreeStage n) jStar : ℝ) *
        truncationBlocks (firstTreeStage n) jStar := by
  obtain ⟨K, decode, cost, k, N, hDecode, hCost⟩ := lem_client_time_1_prep_decode jStar hjStar
  obtain ⟨k', N', hEmitter⟩ := canonicalWidePrepEmitter_of_decode twoServerBank twoServerBank_inj
    Legacy.prop_truncation hjStar hDecode
  exact ⟨K + (preparedRegionOverhead jStar : ℝ), _, _, k', N', hEmitter,
    eventually_preparedRegionSteps_le jStar hCost⟩

/-- Preprocessing for the same fixed two-server construction, as in lem:preprocess-time and
the storage layout preceding lem:depir-two-time. -/
theorem lem_client_time_1_prep_on_scheme (jStar : ℕ) (hjStar : 1 ≤ jStar) :
    ∃ (Kprep : ℝ) (rP : ℕ) (pP : Program Basis.standard rP) (kP N : ℕ),
      ∀ n ≥ N,
        let P := Lib.TwoBuild.scheme Legacy.prop_truncation n jStar hjStar
        PrepWithin pP kP P ⌊Kprep * (P.dlen 0 : ℝ) * Real.logb 2 n⌋₊ := by
  obtain ⟨K, emit, cost, k, N, hEmitter, hCost⟩ := lem_client_time_1_prep_emitter jStar hjStar
  obtain ⟨kP, NP, hPrep⟩ := canonicalPrepWithin_of_wide_emitter twoServerBank twoServerBank_inj
    Legacy.prop_truncation hjStar hEmitter hCost
  exact ⟨max K 0 + 4, 160, widePrepFoldProgram twoServerBank jStar emit, kP, NP, hPrep⟩

theorem lem_client_time_1 : Legacy.Statements.lem_client_time_1 := by
  obtain ⟨Cα, hα⟩ := Lib.DepirTwo.exists_storageExponent_bound
  obtain ⟨Ccomm, nT, _, _, hTower⟩ := Lib.DepirTwo.lagrange_tower_bounds Legacy.cor_lagrange_tower
  obtain ⟨Klengths, hlengths⟩ := Lib.TwoServers.two_server_lengths Legacy.prop_truncation
  obtain ⟨nQ, _, hquery⟩ := eventually_client_query_within
  obtain ⟨nR, _, hreconstruct⟩ := eventually_client_reconstruct_within
  obtain ⟨nCL, _, hclientLengths⟩ := eventually_client_lengths_within
  let Kclient := max clientTimeConstant Klengths
  refine ⟨Cα, Ccomm, Kclient, 48, 48, 16, queryProgram, reconstructProgram,
    clientLengthsProgram, clientWidth, ?_⟩
  intro ε hε hε1
  obtain ⟨jStar, hleast, hα⟩ := hα ε hε hε1
  have hjStar : 1 ≤ jStar := hleast.1.1
  let α := Lib.DepirTwo.storageExponent ε jStar
  obtain ⟨rL, pL, kL, nL, hlengths⟩ := hlengths jStar hjStar
  obtain ⟨Kprep, rP, pP, kP, nP, hprep⟩ := lem_client_time_1_prep_on_scheme jStar hjStar
  let k := max kP kL
  let nStage := 2 ^ (lagrangeWidth jStar + 1)
  let n₀ := max 2 (max nT (max nStage (max nQ (max nR (max nCL (max nP nL))))))
  refine ⟨α, 2 ^ α, 2 ^ ε, max Kprep 0 * 2 ^ α, rP, rL, pP, pL, k, n₀, hα,
    le_max_left _ _, ?_⟩
  intro n hn
  dsimp only [n₀] at hn
  have hn2 : 2 ≤ n := by omega
  obtain ⟨hw₁, hw₂, hLag⟩ := hTower n (by omega)
  have hj := Lib.DepirTwo.lt_firstTreeStage_of_large (n := n) (jStar := jStar) (by omega) hw₁
  let P := Lib.TwoBuild.scheme Legacy.prop_truncation n jStar hjStar
  have hconcl : P.DepirTwoConclusion α ε Ccomm (2 ^ α) (2 ^ ε) :=
    Lib.TwoBuild.scheme_depirTwoConclusion Legacy.prop_truncation Legacy.lem_block_summary Legacy.lem_tabulated_answer
      (by omega) hε.le hjStar hj hleast.1.2 hw₂ hLag
  have hscheme : IsLagrangePIRScheme (firstTreeStage n) P.toPIRScheme :=
    Lib.TwoBuild.scheme_isLagrange Legacy.prop_truncation Legacy.lem_block_summary Legacy.lem_tabulated_answer n jStar hjStar
  have hbudget (K : ℝ) (hK : K ≤ Kclient) :
      ⌊K * (P.toPIRScheme.comm : ℝ) * lagrangeQueryCap (firstTreeStage n)⌋₊ ≤
        ⌊Kclient * (P.toPIRScheme.comm : ℝ) * lagrangeQueryCap (firstTreeStage n)⌋₊ :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK (by positivity)) (by positivity))
  have hC := hbudget clientTimeConstant (le_max_left _ _)
  have hQ : ClientQueryWithin queryProgram clientWidth P
      (clientBudget (firstTreeStage n) P.toPIRScheme.comm) := hquery n (by omega)
  have hR : ClientReconstructWithin reconstructProgram clientWidth P
      (clientBudget (firstTreeStage n) P.toPIRScheme.comm) := hreconstruct n (by omega)
  have hCL : ClientLengthsWithin clientLengthsProgram clientWidth P
      (clientBudget (firstTreeStage n) P.toPIRScheme.comm) := hclientLengths n (by omega)
  have hL := hlengths n (by omega)
  refine ⟨P, hconcl, hscheme, lagrange_comm_le P.toPIRScheme hscheme, ?_, ?_, ?_, ?_, ?_⟩
  · exact Lib.TwoMain.runsWithin_mono hQ le_rfl hC
  · exact Lib.TwoMain.runsWithin_mono hR le_rfl hC
  · exact Lib.TwoMain.runsWithin_mono hCL le_rfl hC
  · exact Lib.TwoMain.prepWithin_of_storage_bound hn2 (le_max_left _ _)
      (hconcl.2.2 0).2.1 (hprep n (by omega))
  · exact Lib.TwoMain.runsWithin_mono hL (le_max_right _ _) (hbudget Klengths (le_max_right _ _))

end DesignPIR.Legacy
