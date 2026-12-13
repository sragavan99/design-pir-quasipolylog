import DesignPIR.Proofs.lem_depir_two_time
import DesignPIR.Lib.TreeMain.Assembly
import DesignPIR.Lib.TwoServers.DirectEmitter

namespace DesignPIR

open Cslib.WordRAM DesignPIR.WordRAM Lib Filter

/-- Prepare the exact geometry, summaries and terminal multipliers for the current
canonical pair while retaining the packed query, database and answer prefix. -/
theorem two_server_direct_prepare_gap (jStar : ℕ) (hjStar : 1 ≤ jStar) :
    ∃ (r : ℕ) (bank : Fin 64 → Fin r) (prepare : Code Basis.standard r)
      (cost : ℕ → ℕ) (k n₀ frontier m : ℕ) (C : ℝ),
      Function.Injective bank ∧
      TwoServers.CanonicalWideDirectArrays bank prop_truncation jStar hjStar prepare cost k n₀ frontier ∧
      ∀ᶠ n : ℕ in atTop,
        (cost n : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (C * (firstTreeStage n : ℝ) ^ m) := by
  obtain ⟨k, n₀, hprep⟩ := TwoServers.canonicalWideDirectArrays prop_truncation hjStar
  exact ⟨160, TwoServers.twoServerBank, TwoServers.wideDirectPrepareCode jStar,
    fun n => TwoServers.canonicalDirectPrepareTime n jStar, k, n₀, 5, 3, 93,
    TwoServers.twoServerBank_inj, hprep, TwoServers.eventually_canonicalDirectPrepareTime_le hjStar⟩

/-- The prepared arrays supply the bounded database scan for each valid pair. -/
theorem two_server_direct_emitter_gap (jStar : ℕ) (hjStar : 1 ≤ jStar) :
    ∃ (r : ℕ) (bank : Fin 64 → Fin r) (emit : Code Basis.standard r)
      (cost : ℕ → ℕ) (k n₀ frontier m : ℕ) (C : ℝ),
      Function.Injective bank ∧
      TwoServers.CanonicalWideDirectEmitter bank prop_truncation jStar hjStar emit cost k n₀ frontier ∧
      ∀ᶠ n : ℕ in atTop,
        (cost n + 11 : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (C * (firstTreeStage n : ℝ) ^ m) := by
  obtain ⟨r, bank, prepare, cost, k, n₀, frontier, m, C, hbank, hprep, hcost⟩ :=
    two_server_direct_prepare_gap jStar hjStar
  obtain ⟨k', n', hemit⟩ :=
    TwoServers.canonicalWideDirectEmitter_of_arrays bank hbank prop_truncation hjStar hprep
  obtain ⟨m', C', hsteps⟩ := TwoServers.eventually_wideDirectArrayContributionCost_bound jStar cost hcost
  exact ⟨r, bank, TwoServers.wideDirectArrayContributionCode bank jStar prepare,
    TwoServers.directPreparedCost jStar (fun n => cost n + 9), k', n', frontier, m', C', hbank, hemit, hsteps⟩

/-- The direct server scans the original database for each valid pair and keeps
the current pair's workspace within a linear address frontier. -/
theorem two_server_direct_gap (ε : ℝ) (hε : 0 < ε) (_hε1 : ε ≤ 1)
    (jStar : ℕ) (hjStar : 1 ≤ jStar)
    (hleast : IsLeast {j : ℕ | 1 ≤ j ∧
      (truncationConstant j : ℝ) + 2 * j + 3 ≤ ε * 2 ^ j} jStar) :
    ∃ (Kserver Kaddr : ℝ) (rS : ℕ) (pS : Program Basis.standard rS) (kS n₀ : ℕ), ∀ n ≥ n₀,
      ServerFromDBWithin pS kS (TwoBuild.scheme prop_truncation n jStar hjStar)
        ⌊Kserver * (n : ℝ) ^ (1 + ε)⌋₊ ⌊Kaddr * (n : ℝ)⌋₊ := by
  obtain ⟨r, bank, emit, cost, k, n₀, frontier, m, C, hbank, hem, hcost⟩ :=
    two_server_direct_emitter_gap jStar hjStar
  obtain ⟨k', n', hrun⟩ :=
    TwoServers.canonicalWideDirectWithin_of_emitter bank hbank prop_truncation hjStar hε hleast.1.2 hem hcost
  exact ⟨1 + (2 : ℝ) ^ ε, frontier, r, TwoServers.wideServerFoldProgram bank true jStar emit, k', n', hrun⟩

set_option maxHeartbeats 300000 in
theorem lem_depir_no_prep_time : Statements.lem_depir_no_prep_time := by
  obtain ⟨Cα, Ccomm, hbuild⟩ := two_server_conclusion_on_scheme
  obtain ⟨Klengths, hlengths⟩ := TwoServers.two_server_lengths prop_truncation
  obtain ⟨Cclient, hclientTime⟩ := TwoMain.exists_client_time_exponent (Ccomm + 1) Klengths
  refine ⟨Cα, Ccomm, Cclient, fun ε hε hε1 => ?_⟩
  obtain ⟨jStar, hjStar, nB, hleast, hα, hP⟩ := hbuild ε hε hε1
  obtain ⟨Ks, Ka, rS, pS, kS, nS, hS⟩ := two_server_direct_gap ε hε hε1 jStar hjStar hleast
  obtain ⟨Kp, rP, pP, kP, nP, hprep⟩ := lem_client_time_1_prep_on_scheme jStar hjStar
  obtain ⟨rL, pL, kL, nL, hL⟩ := hlengths jStar hjStar
  let α := DepirTwo.storageExponent ε jStar
  let k := max kS (max kP kL)
  let n₀ := max (max 4 nB) (max nS (max nP nL))
  refine ⟨α, (2 : ℝ) ^ α, (2 : ℝ) ^ ε, Ks, Ka, Kp, jStar, rS, rP, rL, pS, pP, pL, k, n₀,
    hleast, hα, by dsimp [n₀]; omega, ?_⟩
  intro n hn
  have hn4 : 4 ≤ n := by dsimp [n₀] at hn; omega
  have hB : nB ≤ n := by dsimp [n₀] at hn; omega
  have hSn : nS ≤ n := by dsimp [n₀] at hn; omega
  have hPn : nP ≤ n := by dsimp [n₀] at hn; omega
  have hLn : nL ≤ n := by dsimp [n₀] at hn; omega
  let P := TwoBuild.scheme prop_truncation n jStar hjStar
  have hc : P.DepirTwoConclusion α ε Ccomm ((2 : ℝ) ^ α) ((2 : ℝ) ^ ε) := hP n hB
  have hcomm := DepirTwo.comm_le_of_per_server (P := P.toPIRScheme) (C := Ccomm) hn4
    (fun b => (hc.2.2 b).1)
  refine ⟨P, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hc
  · exact TwoBuild.scheme_isLagrange prop_truncation lem_block_summary lem_tabulated_answer n jStar hjStar
  · intro b
    exact TwoBuild.scheme_dlen prop_truncation n jStar hjStar b
  · exact TwoBuild.scheme_common_storage prop_truncation n jStar hjStar
  · exact TreeMain.serverFromDBWithin_mono (hS n hSn) (le_max_left _ _) le_rfl le_rfl
  · intro b
    exact TwoMain.runsWithin_mono (hprep n hPn b) ((le_max_left _ _).trans (le_max_right _ _)) le_rfl
  · exact TwoMain.runsWithin_mono (hL n hLn) ((le_max_right _ _).trans (le_max_right _ _))
      (hclientTime n hn4 P.toPIRScheme.comm hcomm)

end DesignPIR
