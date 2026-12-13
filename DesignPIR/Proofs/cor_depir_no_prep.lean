import DesignPIR.Lib.TreeMain.DirectLengths
import DesignPIR.Lib.TreeMain.NoPrep
import DesignPIR.Lib.TwoMain.Direct
import DesignPIR.Proofs.cor_lagrange_tower
import DesignPIR.Proofs.lem_block_summary
import DesignPIR.Proofs.lem_tabulated_answer
import DesignPIR.Proofs.lem_client_time_1
import DesignPIR.Proofs.lem_depir_no_prep_time
import DesignPIR.Proofs.lem_depir_no_prep_t_time
import DesignPIR.Proofs.prop_truncation
import DesignPIR.Proofs.thm_depir_two
import DesignPIR.Proofs.thm_depir_t

namespace DesignPIR

open Cslib.WordRAM WordRAM Lib Filter

/-- The direct server of lem:depir-no-prep-time computes the tower answer with the raw
database as input. The composite scheme is independent of the cutoff used by the server. -/
private theorem no_prep_two_direct (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ (Kserver Kaddr : ℝ) (rS : ℕ) (pS : Program Basis.standard rS) (kS n₀ : ℕ),
      ∀ n ≥ n₀, ServerFromDBWithin pS kS (TwoBuild.directScheme n)
        ⌊Kserver * (n : ℝ) ^ (1 + ε)⌋₊ ⌊Kaddr * n⌋₊ := by
  obtain ⟨_, hstage⟩ := DepirTwo.exists_storageExponent_bound
  obtain ⟨jStar, hleast, _⟩ := hstage ε hε hε₁
  have hjStar : 1 ≤ jStar := hleast.1.1
  obtain ⟨Kserver, Kaddr, rS, pS, kS, n₀, hs⟩ :=
    two_server_direct_gap ε hε hε₁ jStar hjStar hleast
  refine ⟨Kserver, Kaddr, rS, pS, kS, n₀, fun n hn => ?_⟩
  exact TwoMain.serverFromDBWithin_of_toPIRScheme_eq
    (TwoBuild.scheme_toPIRScheme prop_truncation lem_block_summary lem_tabulated_answer n jStar hjStar)
    (hs n hn)

/-- Use the direct execution of lem:depir-no-prep-t-time on the fixed per-leaf family. -/
private theorem no_prep_tree_direct (t : ℕ) (ht : 2 ≤ t) (ε : ℝ) (hε : 0 < ε) :
    ∃ (Kdirect Kaddr : ℝ) (rD : ℕ) (pD : Program Basis.standard rD) (kD : ℕ),
      ∀ᶠ n in atTop, ∀ hn : depirTreeRange t ε hε n,
        ServerFromDBWithin pD kD (depirTreeScheme t ht ε hε n hn)
          ⌊Kdirect * (n : ℝ) ^ (1 + ε)⌋₊ ⌊Kaddr * n⌋₊ := by
  obtain ⟨Kdirect, Kaddr, rD, pD, kD, nD, hd⟩ := tree_direct_for lem_tree_arrays ht hε
  exact ⟨Kdirect, Kaddr, rD, pD, kD, (eventually_ge_atTop nD).mono fun n hn hR =>
    hd n hn ((show 2 ≤ 4 by decide).trans hR.1) hR.2⟩

theorem cor_depir_no_prep : Statements.cor_depir_no_prep := by
  constructor
  · obtain ⟨Ccomm, nA, _, hA⟩ := TreeMain.directScheme_conclusion cor_lagrange_tower
    obtain ⟨nQ, _, hQ⟩ := TwoClient.eventually_client_query_within
    obtain ⟨nR, _, hR⟩ := TwoClient.eventually_client_reconstruct_within
    obtain ⟨nL, _, hL⟩ := TreeMain.eventually_directLengthsWithin
    let Kclient := TwoClient.clientTimeConstant
    obtain ⟨Cclient, htime⟩ := TwoMain.exists_client_time_exponent (Ccomm + 1) Kclient
    let n₀ := max 4 (max nA (max nQ (max nR nL)))
    refine ⟨Ccomm, Cclient, 48, 48, 16, TwoClient.queryProgram, TwoClient.reconstructProgram,
      TreeMain.directLengthsProgram, TwoClient.clientWidth, n₀,
      TwoBuild.directScheme, ?_, fun n => ⟨fun _ => rfl, fun _ _ => rfl⟩, ?_, ?_⟩
    · exact (show 2 ≤ 4 by decide).trans (le_max_left _ _)
    · intro n hn
      dsimp only [n₀] at hn
      let P := TwoBuild.directScheme n
      obtain ⟨hcorrect, hprivate, hcomm⟩ := hA n (by omega)
      have htotal := DepirTwo.comm_le_of_per_server (P := P.toPIRScheme) (by omega) hcomm
      have hbound (K : ℝ) (hK : K ≤ Kclient) :
          ⌊K * (P.toPIRScheme.comm : ℝ) * lagrangeQueryCap (firstTreeStage n)⌋₊ ≤
            ⌊(2 : ℝ) ^ (Cclient * loglog n ^ 3)⌋₊ :=
        (Nat.floor_le_floor (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hK (by positivity)) (by positivity))).trans
          (htime n (by omega) _ htotal)
      refine ⟨TwoBuild.directScheme_isLagrange n, hcorrect, hprivate, hcomm, ?_, ?_, ?_⟩
      · exact TwoMain.runsWithin_mono (hQ n (by omega)) le_rfl (hbound Kclient le_rfl)
      · exact TwoMain.runsWithin_mono (hR n (by omega)) le_rfl (hbound Kclient le_rfl)
      · exact TwoMain.runsWithin_mono (hL n (by omega)) le_rfl
          (hbound 100 (by norm_num [Kclient, TwoClient.clientTimeConstant]))
    · intro ε hε hε₁
      obtain ⟨Kserver, Kaddr, rS, pS, kS, nD, hD⟩ := no_prep_two_direct ε hε hε₁
      exact ⟨Kserver, Kaddr, rS, pS, kS, max n₀ nD, le_max_left _ _,
        fun n hn => hD n (le_of_max_le_right hn)⟩
  · intro t ht ε hε
    by_cases hOne : t = 1
    · subst t
      let ε' := min 1 ε
      have hε' : 0 < ε' := lt_min one_pos hε
      have hε'₁ : ε' ≤ 1 := min_le_left _ _
      have hε'ε : ε' ≤ ε := min_le_right _ _
      obtain ⟨_, Ccomm, Cclient, kC, htwo⟩ := thm_depir_two_on_scheme
      obtain ⟨α, Ks, Ka, Kserver, Kprep, jStar, rQ, rR, rS, rP, rL, hjStar, pQ, pR, pS, pP, pL,
        k, nT, -, -, hnT, hT⟩ := htwo ε' hε' hε'₁
      obtain ⟨Kdirect, Kaddr, rD, pD, kD, nD, hD⟩ := no_prep_two_direct ε' hε' hε'₁
      let n₀ := max 4 (max nT nD)
      let F (n : ℕ) := TwoBuild.scheme prop_truncation n jStar hjStar
      have hdirect (n : ℕ) (hn : nD ≤ n) :
          ServerFromDBWithin pD kD (F n) ⌊Kdirect * (n : ℝ) ^ (1 + ε')⌋₊ ⌊Kaddr * n⌋₊ := by
        have heq := TwoBuild.scheme_toPIRScheme prop_truncation lem_block_summary lem_tabulated_answer
          n jStar hjStar
        exact TwoMain.serverFromDBWithin_of_toPIRScheme_eq heq.symm (hD n hn)
      refine ⟨α, Ccomm + 1, Ks, max Ka 0, Cclient, max Kserver 0, Kprep, max Kdirect 0, Kaddr,
        rQ, rR, rS, rP, rL, rD, pQ, pR, pS, pP, pL, pD, max k kD, kC, n₀,
        (show 2 ≤ 4 by decide).trans (le_max_left _ _), fun n hn => ?_⟩
      exact ⟨F n, TreeMain.depth_one_with_direct F hε'ε hT hdirect n hn⟩
    · have ht₂ : 2 ≤ t := by omega
      have hTimed := thm_depir_t_on_scheme t ht₂ ε hε
      obtain ⟨Cclient, Kserver, Kprep, Kdirect, Kaddr, rQ, rR, rS, rP, rL, rD,
        pQ, pR, pS, pP, pL, pD, k, kC, n₀, hn₀, h⟩ :=
        TreeMain.with_direct_servers (depirTreeScheme t ht₂ ε hε) hTimed
          (no_prep_tree_direct t ht₂ ε hε)
      let r := Nat.clog 2 (t + 1)
      let jStar := TreeBuild.leastStage t ε hε
      let α := DepirT.storageExponent r jStar
      refine ⟨α, DepirT.commCoefficient r jStar, (2 : ℝ) ^ α, 2, Cclient, Kserver, Kprep, Kdirect, Kaddr,
        rQ, rR, rS, rP, rL, rD, pQ, pR, pS, pP, pL, pD, k, kC, n₀, hn₀, fun n hn => ?_⟩
      obtain ⟨hnR, h⟩ := h n hn
      exact ⟨depirTreeScheme t ht₂ ε hε n hnR, h⟩

end DesignPIR
