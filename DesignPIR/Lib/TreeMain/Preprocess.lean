import DesignPIR.Lib.TreeServers.Contracts
import DesignPIR.Lib.TwoBuild.Properties
import DesignPIR.Lib.TwoMain.Bounds
import DesignPIR.Lib.TwoServers.CanonicalLengths

/-! Project the preprocessing and lengths programs for the two paper layouts. -/

namespace DesignPIR.Lib.TreeMain

open Cslib.WordRAM DesignPIR.WordRAM DesignPIR.Statements Filter

/-- The preprocessing lemma only uses the stored layouts, preprocessing and lengths
programs of its two server constructions. -/
theorem lem_preprocess_time_of_programs
    (truncation : prop_truncation) (block : lem_block_summary) (tabulate : lem_tabulated_answer)
    (htree : lem_depir_tree) (hcounts : lem_depir_counts)
    (cfg : ∀ {jStar : ℕ}, 1 ≤ jStar → TreeBuild.Configuration jStar)
    (htwo : ∃ Cα Ccomm : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ (jStar : ℕ) (hj : 1 ≤ jStar) (n₀ : ℕ),
        IsLeast {j : ℕ | 1 ≤ j ∧ (truncationConstant j : ℝ) + 2 * j + 3 ≤ ε * 2 ^ j} jStar ∧
        DepirTwo.storageExponent ε jStar ≤ (2 : ℝ) ^ (Cα * Real.logb 2 (2 / ε) ^ 3) ∧
        ∀ n ≥ n₀,
          let α := DepirTwo.storageExponent ε jStar
          (TwoBuild.scheme truncation n jStar hj).DepirTwoConclusion α ε Ccomm
            ((2 : ℝ) ^ α) ((2 : ℝ) ^ ε))
    (htwoPrep : ∀ (jStar : ℕ) (hj : 1 ≤ jStar),
      ∃ (Kprep : ℝ) (rP : ℕ) (pP : Program Basis.standard rP) (kP n₀ : ℕ), ∀ n ≥ n₀,
        let P := TwoBuild.scheme truncation n jStar hj
        PrepWithin pP kP P ⌊Kprep * (P.dlen 0 : ℝ) * Real.logb 2 n⌋₊)
    (htreePrep : ∀ {t jStar : ℕ} (ht : 2 ≤ t) (hj : 1 ≤ jStar), TreeServers.PrepFor (cfg hj) ht)
    (htreeLengths : ∃ Klengths : ℝ, ∀ {t jStar : ℕ} (ht : 2 ≤ t) (data : TreeBuild.Configuration jStar),
      TreeServers.LengthsFor Klengths data ht) :
    lem_preprocess_time := by
  constructor
  · obtain ⟨Cα, Ccomm, htwo⟩ := htwo
    obtain ⟨Klengths, hlengths⟩ := TwoServers.two_server_lengths truncation
    obtain ⟨Cclient, hbudget⟩ := TwoMain.exists_client_time_exponent (Ccomm + 1) Klengths
    refine ⟨Cα, Ccomm, Cclient, fun ε hε hε₁ => ?_⟩
    obtain ⟨jStar, hjStar, nB, hleast, hα, hB⟩ := htwo ε hε hε₁
    obtain ⟨Kprep, rP, pP, kP, nP, hP⟩ := htwoPrep jStar hjStar
    obtain ⟨rL, pL, kL, nL, hL⟩ := hlengths jStar hjStar
    let α := DepirTwo.storageExponent ε jStar
    let n₀ := max 4 (max nB (max nP nL))
    refine ⟨α, (2 : ℝ) ^ α, (2 : ℝ) ^ ε, Kprep, jStar, rP, rL, pP, pL, max kP kL, n₀,
      hleast, hα, (show 2 ≤ 4 by decide).trans (le_max_left _ _), fun n hn => ?_⟩
    dsimp only [n₀] at hn
    let P := TwoBuild.scheme truncation n jStar hjStar
    have hconcl := hB n (by omega)
    have hcomm := DepirTwo.comm_le_of_per_server (P := P.toPIRScheme) (by omega) (fun b => (hconcl.2.2 b).1)
    refine ⟨P, hconcl, TwoBuild.scheme_isLagrange truncation block tabulate n jStar hjStar,
      TwoBuild.scheme_dlen truncation n jStar hjStar,
      TwoBuild.scheme_common_storage truncation n jStar hjStar, ?_, ?_⟩
    · exact fun b => TwoMain.runsWithin_mono (hP n (by omega) b) (le_max_left _ _) le_rfl
    · exact TwoMain.runsWithin_mono (hL n (by omega)) (le_max_right _ _)
        (hbudget n (by omega) _ hcomm)
  · obtain ⟨Klengths, hlengths⟩ := htreeLengths
    refine ⟨Klengths, fun t ht ε hε => ?_⟩
    let r := Nat.clog 2 (t + 1)
    let jStar := TreeBuild.leastStage t ε hε
    have hj := TreeBuild.leastStage_pos t ε hε
    let data := cfg hj
    obtain ⟨Kprep, rP, pP, kP, nP, hP⟩ := htreePrep ht hj
    obtain ⟨rL, pL, kL, nL, hL⟩ := hlengths ht data
    obtain ⟨N, hstand⟩ := eventually_atTop.1 (TreeBuild.eventually_standing ht hε)
    let α := DepirT.storageExponent r jStar
    let n₀ := max 2 (max N (max nP nL))
    refine ⟨α, DepirT.commCoefficient r jStar, (2 : ℝ) ^ α, 2,
      jStar, TreeBuild.tree t, TreeBuild.leaves t, Kprep, rP, rL, pP, pL, max kP kL, n₀,
      TreeBuild.leastStage_spec t ε hε, TreeBuild.tree_numLeaves t, TreeBuild.tree_height_le t,
      TreeBuild.leaves_val t, le_max_left _ _, fun n hn => ?_⟩
    dsimp only [n₀] at hn
    obtain ⟨hn₄, hJ, hcondition₂, _⟩ := hstand n (by omega)
    have hn₂ : 2 ≤ n := by omega
    let P := TreeBuild.scheme data n t hn₂ ht hJ
    refine ⟨P, TreeBuild.scheme_conclusion htree hcounts data hn₄ ht hJ hε
      (TreeBuild.leastStage_spec t ε hε).1 hcondition₂,
      TreeBuild.scheme_followsMaskedTree data hn₂ ht hJ, ?_, ?_, ?_⟩
    · intro b
      obtain ⟨ℓ, hdepth, _, _, hlen, _⟩ := TreeBuild.scheme_leaf_bounds data hn₂ ht hJ htree b
      exact ⟨ℓ, hdepth, hlen⟩
    · exact fun b => TwoMain.runsWithin_mono (hP n (by omega) hn₂ hJ b) (le_max_left _ _) le_rfl
    · exact TwoMain.runsWithin_mono (hL n (by omega) hn₂ hJ) (le_max_right _ _) le_rfl

end DesignPIR.Lib.TreeMain
