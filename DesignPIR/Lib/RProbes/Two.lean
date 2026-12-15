import DesignPIR.Lib.RTimingFacts.Two
import DesignPIR.Lib.TwoBuild.Properties
import DesignPIR.Lib.DepirTwo.Intro
import DesignPIR.Lib.Legacy.Proofs.cor_lagrange_tower
import DesignPIR.Lib.Legacy.Proofs.lem_block_summary
import DesignPIR.Lib.Legacy.Proofs.lem_tabulated_answer

/-! # Probe bounds for the common two-server construction -/

namespace DesignPIR.Lib.RProbes

open RTimingFacts

/-- The padded two-server table satisfies the probe conclusion above a threshold depending
only on the chosen tolerance. The exponent and communication coefficients are absolute. -/
theorem twoScheme_probe_bounds :
    ∃ Cα Ccomm : ℝ, ∀ (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1),
      let jStar := TwoBuild.leastStage ε hε hε₁
      let α := DepirTwo.storageExponent ε jStar
      α ≤ (2 : ℝ) ^ (Cα * Real.logb 2 (2 / ε) ^ 3) ∧
      ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n ≥ n₀,
        (commonTwoScheme n jStar (TwoBuild.leastStage_pos ε hε hε₁)).DepirTwoConclusion
          α ε Ccomm ((2 : ℝ) ^ α) ((2 : ℝ) ^ ε) := by
  obtain ⟨Cα, hα⟩ := TwoBuild.storageExponent_le_at_leastStage
  obtain ⟨Ccomm, nComm, -, hnComm, hLag⟩ := DepirTwo.lagrange_tower_bounds Legacy.cor_lagrange_tower
  refine ⟨Cα, Ccomm, ?_⟩
  intro ε hε hε₁
  let jStar := TwoBuild.leastStage ε hε hε₁
  let n₀ := max nComm (2 ^ (lagrangeWidth jStar + 1))
  have hn₀ : 2 ≤ n₀ := hnComm.trans (le_max_left _ _)
  refine ⟨hα ε hε hε₁, n₀, hn₀, fun n hn => ?_⟩
  obtain ⟨hrecord, hwidth, hP⟩ := hLag n ((le_max_left _ _).trans hn)
  have hJ := DepirTwo.lt_firstTreeStage_of_large ((le_max_right _ _).trans hn) hrecord
  apply (commonTwoScheme_depirTwoConclusion_iff (TwoBuild.leastStage_pos ε hε hε₁)).2
  exact TwoBuild.scheme_depirTwoConclusion Legacy.prop_truncation Legacy.lem_block_summary
    Legacy.lem_tabulated_answer (by omega) hε.le (TwoBuild.leastStage_pos ε hε hε₁) hJ
    (TwoBuild.leastStage_spec ε hε hε₁).1.2 hwidth hP

/-- Aggregate communication over the two servers of a common-storage scheme. -/
theorem introConclusion_of_two {n : ℕ} (hn : 4 ≤ n) {P : CommonPreprocessedPIRScheme n 2}
    {α ε C Ks Ka : ℝ} (h : P.DepirTwoConclusion α ε C Ks Ka) :
    P.IntroDepirConclusion α (C + 1) Ks :=
  ⟨h.1, h.2.1, DepirTwo.comm_le_of_per_server hn (fun b => (h.2.2.2 b).1), h.2.2.1⟩

/-- At depth one, the two-server bounds give the common-storage tree conclusion. -/
theorem depirTConclusion_of_two {n : ℕ} (hn : 4 ≤ n) {P : CommonPreprocessedPIRScheme n 2}
    {α ε' ε C Ks Ka : ℝ} (hε : ε' ≤ ε) (h : P.DepirTwoConclusion α ε' C Ks Ka) :
    P.DepirTConclusion (t := 1) α ε (C + 1) Ks (max Ka 0) := by
  obtain ⟨hc, hprivate, hcomm, hstorage⟩ := introConclusion_of_two hn h
  have hdepth : Nat.clog 2 (1 + 1) = 1 := by decide
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  refine ⟨hc, hprivate, by simpa only [hdepth] using hcomm, hstorage, fun b => ?_⟩
  obtain ⟨p, g, hp, hg, hread⟩ := (h.2.2.2 b).2
  have hbound : Ka * (n : ℝ) ^ ε' ≤ max Ka 0 * (n : ℝ) ^ ε :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hε) (le_max_right _ _))
  exact ⟨p, g, hp.trans hbound, hg.trans hbound, hread⟩

end DesignPIR.Lib.RProbes
