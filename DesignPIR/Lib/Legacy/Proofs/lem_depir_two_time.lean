import DesignPIR.Statements.ServerTime
import DesignPIR.Lib.Legacy.Statements.ServerTime
import DesignPIR.Lib.TwoBuild.Properties
import DesignPIR.Lib.TwoServers.CanonicalLengths
import DesignPIR.Lib.TwoServers.OnlineEmitter
import DesignPIR.Lib.TwoMain.Bounds
import DesignPIR.Lib.Legacy.Proofs.cor_lagrange_tower
import DesignPIR.Lib.Legacy.Proofs.lem_block_summary
import DesignPIR.Lib.Legacy.Proofs.lem_client_time_1
import DesignPIR.Lib.Legacy.Proofs.lem_tabulated_answer
import DesignPIR.Lib.Legacy.Proofs.prop_truncation

namespace DesignPIR.Legacy

open Cslib.WordRAM DesignPIR.WordRAM DesignPIR.Lib Filter

/-- The padded online scan in the proof of `lem:depir-two-time`. The scan decodes candidate path
codes, computes each block summary for the query, and adds the addressed stored bit to its answer
coordinate. -/
theorem two_server_online_gap (ε : ℝ) (hε : 0 < ε) (_hε1 : ε ≤ 1)
    (jStar : ℕ) (hjStar : 1 ≤ jStar)
    (hleast : IsLeast {j : ℕ | 1 ≤ j ∧
      (truncationConstant j : ℝ) + 2 * j + 3 ≤ ε * 2 ^ j} jStar) :
    ∃ (Kserver : ℝ) (rS : ℕ) (pS : Program Basis.standard rS) (kS n₀ : ℕ), ∀ n ≥ n₀,
      ServerWithin pS kS (TwoBuild.scheme Legacy.prop_truncation n jStar hjStar) ⌊Kserver * (n : ℝ) ^ ε⌋₊ := by
  obtain ⟨k, n₀, hem⟩ := TwoServers.canonicalWideOnlineEmitter Legacy.prop_truncation hjStar
  obtain ⟨k', n', hrun⟩ := TwoServers.canonicalWideOnlineWithin_of_emitter
    TwoServers.twoServerBank TwoServers.twoServerBank_inj Legacy.prop_truncation hjStar hε hleast.1.2 hem
    (TwoServers.eventually_canonicalOnlineContributionTime_le hjStar)
  exact ⟨1 + (2 : ℝ) ^ ε, 160,
    TwoServers.wideServerFoldProgram TwoServers.twoServerBank false jStar
      (TwoServers.wideOnlineContributionCode jStar), k', n', hrun⟩

/-- The preprocessing loop in `lem:preprocess-time` for the layout of `lem:depir-two-time`.
Every valid path and shared-word code supplies one input table and the terminal factors for
partial summation by `lem:tabulate`. Unused code regions contain zeros. -/
theorem two_server_preprocess_gap (jStar : ℕ) (hjStar : 1 ≤ jStar) :
    ∃ (Kprep : ℝ) (rP : ℕ) (pP : Program Basis.standard rP) (kP n₀ : ℕ), ∀ n ≥ n₀,
      let P := TwoBuild.scheme Legacy.prop_truncation n jStar hjStar
      PrepWithin pP kP P ⌊Kprep * (P.dlen 0 : ℝ) * Real.logb 2 n⌋₊ :=
  lem_client_time_1_prep_on_scheme jStar hjStar

/-- The fixed two-server scheme satisfies the probe conclusion at the least admissible cutoff. -/
theorem two_server_conclusion_on_scheme :
    ∃ (Cα Ccomm : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ (jStar : ℕ) (hjStar : 1 ≤ jStar) (n₀ : ℕ),
        IsLeast {j : ℕ | 1 ≤ j ∧ (truncationConstant j : ℝ) + 2 * j + 3 ≤ ε * 2 ^ j} jStar ∧
        DepirTwo.storageExponent ε jStar ≤ (2 : ℝ) ^ (Cα * Real.logb 2 (2 / ε) ^ 3) ∧
        ∀ n ≥ n₀,
          let α := DepirTwo.storageExponent ε jStar
          (TwoBuild.scheme Legacy.prop_truncation n jStar hjStar).DepirTwoConclusion α ε Ccomm
            ((2 : ℝ) ^ α) ((2 : ℝ) ^ ε) := by
  obtain ⟨Cα, hα⟩ := DepirTwo.exists_storageExponent_bound
  obtain ⟨Ccomm, nB, _, hnB, hLag⟩ := DepirTwo.lagrange_tower_bounds Legacy.cor_lagrange_tower
  refine ⟨Cα, Ccomm, fun ε hε hε1 => ?_⟩
  obtain ⟨jStar, hleast, hstorage⟩ := hα ε hε hε1
  refine ⟨jStar, hleast.1.1, max nB (2 ^ (lagrangeWidth jStar + 1)), hleast, hstorage, ?_⟩
  intro n hn
  have hsize : nB ≤ n := le_of_max_le_left hn
  obtain ⟨hrecord, hwidth, hP⟩ := hLag n hsize
  have hJ := DepirTwo.lt_firstTreeStage_of_large (le_of_max_le_right hn) hrecord
  exact TwoBuild.scheme_depirTwoConclusion Legacy.prop_truncation Legacy.lem_block_summary Legacy.lem_tabulated_answer
    (by omega) hε.le hleast.1.1 hJ hleast.1.2 hwidth hP

set_option maxHeartbeats 300000 in
theorem lem_depir_two_time : Legacy.Statements.lem_depir_two_time := by
  obtain ⟨Cα, Ccomm, hbuild⟩ := two_server_conclusion_on_scheme
  obtain ⟨Klengths, hlengths⟩ := TwoServers.two_server_lengths Legacy.prop_truncation
  obtain ⟨Cclient, hclientTime⟩ := TwoMain.exists_client_time_exponent (Ccomm + 1) Klengths
  refine ⟨Cα, Ccomm, Cclient, fun ε hε hε1 => ?_⟩
  obtain ⟨jStar, hjStar, nB, hleast, hα, hP⟩ := hbuild ε hε hε1
  obtain ⟨Ks, rS, pS, kS, nS, hS⟩ := two_server_online_gap ε hε hε1 jStar hjStar hleast
  obtain ⟨Kp, rP, pP, kP, nP, hprep⟩ := two_server_preprocess_gap jStar hjStar
  obtain ⟨rL, pL, kL, nL, hL⟩ := hlengths jStar hjStar
  let α := DepirTwo.storageExponent ε jStar
  let k := max kS (max kP kL)
  let n₀ := max (max 4 nB) (max nS (max nP nL))
  refine ⟨α, (2 : ℝ) ^ α, (2 : ℝ) ^ ε, Ks, Kp, jStar, rS, rP, rL, pS, pP, pL, k, n₀,
    hleast, hα, by dsimp [n₀]; omega, ?_⟩
  intro n hn
  have hn4 : 4 ≤ n := by dsimp [n₀] at hn; omega
  have hB : nB ≤ n := by dsimp [n₀] at hn; omega
  have hSn : nS ≤ n := by dsimp [n₀] at hn; omega
  have hPn : nP ≤ n := by dsimp [n₀] at hn; omega
  have hLn : nL ≤ n := by dsimp [n₀] at hn; omega
  let P := TwoBuild.scheme Legacy.prop_truncation n jStar hjStar
  have hc : P.DepirTwoConclusion α ε Ccomm ((2 : ℝ) ^ α) ((2 : ℝ) ^ ε) := hP n hB
  have hcomm := DepirTwo.comm_le_of_per_server (P := P.toPIRScheme) (C := Ccomm) hn4
    (fun b => (hc.2.2 b).1)
  refine ⟨P, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hc
  · exact TwoBuild.scheme_isLagrange Legacy.prop_truncation Legacy.lem_block_summary Legacy.lem_tabulated_answer n jStar hjStar
  · intro b
    exact TwoBuild.scheme_dlen Legacy.prop_truncation n jStar hjStar b
  · exact TwoBuild.scheme_common_storage Legacy.prop_truncation n jStar hjStar
  · intro b
    exact TwoMain.runsWithin_mono (hS n hSn b) (le_max_left _ _) le_rfl
  · intro b
    exact TwoMain.runsWithin_mono (hprep n hPn b) ((le_max_left _ _).trans (le_max_right _ _)) le_rfl
  · exact TwoMain.runsWithin_mono (hL n hLn) ((le_max_right _ _).trans (le_max_right _ _))
      (hclientTime n hn4 P.toPIRScheme.comm hcomm)

end DesignPIR.Legacy
