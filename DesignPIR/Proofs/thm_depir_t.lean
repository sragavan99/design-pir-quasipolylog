import DesignPIR.Lib.TreeBuild.Configuration
import DesignPIR.Lib.TreeBuild.Scheme
import DesignPIR.Lib.TreeMain.TreeAssembly
import DesignPIR.Lib.TreeServers.Contracts
import DesignPIR.Proofs.lem_client_time_2
import DesignPIR.Proofs.lem_depir_counts
import DesignPIR.Proofs.lem_depir_t_time
import DesignPIR.Proofs.lem_depir_tree
import DesignPIR.Proofs.lem_tower
import DesignPIR.Proofs.prop_truncation
import DesignPIR.Proofs.thm_depir_two

namespace DesignPIR

open Cslib.WordRAM WordRAM Lib Filter

/-- The stage arguments on which the fixed per-leaf scheme is defined. -/
abbrev depirTreeRange (t : ℕ) (ε : ℝ) (hε : 0 < ε) (n : ℕ) : Prop :=
  4 ≤ n ∧ Nat.clog 2 (t + 1) * TreeBuild.leastStage t ε hε < firstTreeStage n

/-- The fixed balanced per-leaf scheme at the least stage of thm:depir-t. -/
noncomputable abbrev depirTreeScheme (t : ℕ) (ht : 2 ≤ t) (ε : ℝ) (hε : 0 < ε)
    (n : ℕ) (hn : depirTreeRange t ε hε n) : PreprocessedPIRScheme n (t + 1) :=
  TreeBuild.scheme (TreeBuild.configuration lem_tower prop_truncation (TreeBuild.leastStage_pos t ε hε))
    n t (by have := hn.1; omega) ht hn.2

/-- The tree branch of thm:depir-t uses the fixed per-leaf scheme after the standing
inequalities hold. -/
theorem thm_depir_t_on_scheme (t : ℕ) (ht : 2 ≤ t) (ε : ℝ) (hε : 0 < ε) :
    let r := Nat.clog 2 (t + 1)
    let jStar := TreeBuild.leastStage t ε hε
    let α := DepirT.storageExponent r jStar
    let Ccomm := DepirT.commCoefficient r jStar
    ∃ (Cclient Kserver Kprep : ℝ) (rQ rR rS rP rL : ℕ)
      (pQ : Program Basis.standard rQ) (pR : Program Basis.standard rR)
      (pS : Program Basis.standard rS) (pP : Program Basis.standard rP)
      (pL : Program Basis.standard rL) (k kC n₀ : ℕ), 2 ≤ n₀ ∧
      ∀ n ≥ n₀, ∃ hn : depirTreeRange t ε hε n,
        let P := depirTreeScheme t ht ε hε n hn
        let clientTime := ⌊(2 : ℝ) ^ (Cclient * loglog n ^ (2 * r + 1))⌋₊
        P.DepirTConclusion α ε Ccomm ((2 : ℝ) ^ α) 2 ∧
        ClientQueryWithin pQ kC P clientTime ∧
        ClientReconstructWithin pR kC P clientTime ∧
        ServerWithin pS k P ⌊Kserver * (n : ℝ) ^ ε⌋₊ ∧
        PrepWithin pP k P ⌊Kprep * (n : ℝ) ^ α * Real.logb 2 n⌋₊ ∧
        LengthsWithin pL k P clientTime := by
  let cfg := TreeBuild.configuration lem_tower prop_truncation (TreeBuild.leastStage_pos t ε hε)
  have hstand := TreeBuild.eventually_standing ht hε
  refine TreeMain.timed_tree_of_programs (depirTreeScheme t ht ε hε) lem_depir_counts hε
    (hstand.mono fun _ h => ⟨h.1, h.2.1⟩) ?_ ?_ ?_ ?_ ?_
  · refine hstand.mono fun n h hn => ?_
    exact TreeBuild.scheme_conclusion lem_depir_tree lem_depir_counts cfg
      hn.1 ht hn.2 hε (TreeBuild.leastStage_spec t ε hε).1 h.2.2.1
  · obtain ⟨KQ, hquery⟩ := tree_query_time
    obtain ⟨KR, hreconstruct⟩ := tree_reconstruct_time
    have hj := TreeBuild.leastStage_pos t ε hε
    obtain ⟨rQ, pQ, nQ, hQ⟩ := hquery ht hj
    obtain ⟨rR, pR, nR, hR⟩ := hreconstruct ht hj
    refine ⟨max KQ KR, rQ, rR, pQ, pR, TreeClient.clientWidth,
      (eventually_ge_atTop (max nQ nR)).mono fun n hn hRange => ?_⟩
    have h₂ : 2 ≤ n := (show 2 ≤ 4 by decide).trans hRange.1
    let P := depirTreeScheme t ht ε hε n hRange
    exact ⟨TwoMain.runsWithin_mono (hQ n (le_of_max_le_left hn) h₂ hRange.2) le_rfl
      (TreeClient.clientTime_mono P (le_max_left _ _)),
      TwoMain.runsWithin_mono (hR n (le_of_max_le_right hn) h₂ hRange.2) le_rfl
        (TreeClient.clientTime_mono P (le_max_right _ _))⟩
  · obtain ⟨Cserver, rS, pS, kS, nS, hS⟩ := tree_online_for ht (TreeBuild.leastStage_pos t ε hε)
    refine ⟨Cserver, rS, pS, kS, (eventually_ge_atTop nS).mono fun n hn hR b => ?_⟩
    have h₂ : 2 ≤ n := (show 2 ≤ 4 by decide).trans hR.1
    obtain ⟨ℓ, hdepth, _⟩ := TreeBuild.scheme_leaf_bounds cfg h₂ ht hR.2 lem_depir_tree b
    exact ⟨ℓ, hS n hn h₂ hR.2 b ℓ hdepth⟩
  · obtain ⟨Kprep, rP, pP, kP, nP, hP⟩ :=
      tree_prep_for ht (TreeBuild.leastStage_pos t ε hε)
    exact ⟨Kprep, rP, pP, kP, (eventually_ge_atTop nP).mono fun n hn hR =>
      hP n hn ((show 2 ≤ 4 by decide).trans hR.1) hR.2⟩
  · obtain ⟨Klengths, hlengths⟩ := tree_lengths_for
    obtain ⟨rL, pL, kL, nL, hL⟩ := hlengths ht cfg
    exact ⟨Klengths, rL, pL, kL, (eventually_ge_atTop nL).mono fun n hn hR =>
      hL n hn ((show 2 ≤ 4 by decide).trans hR.1) hR.2⟩

theorem thm_depir_t : Statements.thm_depir_t := by
  intro t ht ε hε
  by_cases h : t = 1
  · subst t
    exact TreeMain.thm_depir_t_one_of_thm_depir_two thm_depir_two ε hε
  · have ht₂ : 2 ≤ t := by omega
    obtain ⟨Cclient, Kserver, Kprep, rQ, rR, rS, rP, rL, pQ, pR, pS, pP, pL, k, kC, n₀,
      hn₀, h⟩ := thm_depir_t_on_scheme t ht₂ ε hε
    let r := Nat.clog 2 (t + 1)
    let jStar := TreeBuild.leastStage t ε hε
    let α := DepirT.storageExponent r jStar
    refine ⟨α, DepirT.commCoefficient r jStar, (2 : ℝ) ^ α, 2,
      Cclient, Kserver, Kprep, rQ, rR, rS, rP, rL, pQ, pR, pS, pP, pL, k, kC, n₀,
      hn₀, fun n hn => ?_⟩
    obtain ⟨hnR, hP⟩ := h n hn
    exact ⟨depirTreeScheme t ht₂ ε hε n hnR, hP⟩

end DesignPIR
