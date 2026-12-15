import DesignPIR.Statements.Depir
import DesignPIR.Lib.RProbes.Two

namespace DesignPIR

theorem thm_depir_two_probes : Statements.thm_depir_two_probes := by
  obtain ⟨Cα, Ccomm, hTwo⟩ := Lib.RProbes.twoScheme_probe_bounds
  refine ⟨Cα, Ccomm, fun ε hε hε₁ => ?_⟩
  let jStar := Lib.TwoBuild.leastStage ε hε hε₁
  let α := Lib.DepirTwo.storageExponent ε jStar
  obtain ⟨hα, n₀, hn₀, hP⟩ := hTwo ε hε hε₁
  refine ⟨α, (2 : ℝ) ^ α, (2 : ℝ) ^ ε, n₀, hα, hn₀, fun n hn => ?_⟩
  exact ⟨Lib.RTimingFacts.commonTwoScheme n jStar (Lib.TwoBuild.leastStage_pos ε hε hε₁), hP n hn⟩

end DesignPIR
