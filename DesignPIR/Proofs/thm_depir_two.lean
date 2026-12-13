import DesignPIR.Lib.TwoBuild.Properties
import DesignPIR.Lib.TwoClient.Budget
import DesignPIR.Lib.TwoServers.CanonicalLengths
import DesignPIR.Lib.TwoMain.Assembly
import DesignPIR.Proofs.cor_lagrange_tower
import DesignPIR.Proofs.lem_block_summary
import DesignPIR.Proofs.lem_client_time_1
import DesignPIR.Proofs.lem_depir_two_time
import DesignPIR.Proofs.lem_tabulated_answer
import DesignPIR.Proofs.prop_truncation

namespace DesignPIR

open Cslib.WordRAM DesignPIR.WordRAM
open Lib

/-- The theorem's witness is the fixed two-server tabulation at the least permitted cutoff. -/
theorem thm_depir_two_on_scheme :
    ∃ (Cα Ccomm Cclient : ℝ) (kC : ℕ), ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ (α Kstorage Kanswer Kserver Kprep : ℝ) (jStar rQ rR rS rP rL : ℕ)
        (hjStar : 1 ≤ jStar) (pQ : Program Basis.standard rQ)
        (pR : Program Basis.standard rR) (pS : Program Basis.standard rS)
        (pP : Program Basis.standard rP) (pL : Program Basis.standard rL) (k n₀ : ℕ),
        IsLeast {j : ℕ | 1 ≤ j ∧ (truncationConstant j : ℝ) + 2 * j + 3 ≤ ε * 2 ^ j} jStar ∧
        α ≤ (2 : ℝ) ^ (Cα * Real.logb 2 (2 / ε) ^ 3) ∧ 2 ≤ n₀ ∧
        ∀ n ≥ n₀,
          let P := TwoBuild.scheme prop_truncation n jStar hjStar
          let T := ⌊(2 : ℝ) ^ (Cclient * loglog n ^ 3)⌋₊
          P.DepirTwoConclusion α ε Ccomm Kstorage Kanswer ∧
          ClientQueryWithin pQ kC P T ∧
          ClientReconstructWithin pR kC P T ∧
          ServerWithin pS k P ⌊Kserver * (n : ℝ) ^ ε⌋₊ ∧
          PrepWithin pP k P ⌊Kprep * (n : ℝ) ^ α * Real.logb 2 n⌋₊ ∧
          LengthsWithin pL k P T := by
  refine TwoMain.thm_depir_two_on_scheme_of_party_bounds (TwoBuild.scheme prop_truncation)
    ?_ ?_ two_server_online_gap two_server_preprocess_gap
    (TwoServers.two_server_lengths prop_truncation)
  · obtain ⟨Ccomm, nB, _, hnB, hLag⟩ := DepirTwo.lagrange_tower_bounds cor_lagrange_tower
    refine ⟨Ccomm, fun ε hε _ jStar hjStar hleast => ?_⟩
    refine ⟨max nB (2 ^ (lagrangeWidth jStar + 1)), fun n hn => ?_⟩
    have hsize : nB ≤ n := le_of_max_le_left hn
    obtain ⟨hrecord, hwidth, hP⟩ := hLag n hsize
    have hJ := DepirTwo.lt_firstTreeStage_of_large (le_of_max_le_right hn) hrecord
    exact TwoBuild.scheme_depirTwoConclusion prop_truncation lem_block_summary lem_tabulated_answer
      (by omega) hε.le hjStar hJ hleast.1.2 hwidth hP
  · obtain ⟨nQ, _, hQ⟩ := TwoClient.eventually_client_query_within
    obtain ⟨nR, _, hR⟩ := TwoClient.eventually_client_reconstruct_within
    refine ⟨TwoClient.clientTimeConstant, 48, 48, TwoClient.queryProgram, TwoClient.reconstructProgram,
      TwoClient.clientWidth, fun _ _ => ⟨max nQ nR, fun n hn => ?_⟩⟩
    exact ⟨hQ n (le_of_max_le_left hn), hR n (le_of_max_le_right hn)⟩

theorem thm_depir_two : Statements.thm_depir_two := by
  obtain ⟨Cα, Ccomm, Cclient, kC, h⟩ := thm_depir_two_on_scheme
  refine ⟨Cα, Ccomm, Cclient, kC, fun ε hε hε1 => ?_⟩
  obtain ⟨α, Kstorage, Kanswer, Kserver, Kprep, jStar, rQ, rR, rS, rP, rL, hjStar,
    pQ, pR, pS, pP, pL, k, n₀, _, hα, hn₀, hn⟩ := h ε hε hε1
  exact ⟨α, Kstorage, Kanswer, Kserver, Kprep, rQ, rR, rS, rP, rL, pQ, pR, pS, pP, pL, k, n₀,
    hα, hn₀, fun n hn' => ⟨TwoBuild.scheme prop_truncation n jStar hjStar, hn n hn'⟩⟩

end DesignPIR
