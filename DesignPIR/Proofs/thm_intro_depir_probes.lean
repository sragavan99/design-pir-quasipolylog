import DesignPIR.Proofs.thm_depir_two_probes
import DesignPIR.Lib.RProbes.Two

namespace DesignPIR

theorem thm_intro_depir_probes : Statements.thm_intro_depir_probes := by
  obtain ⟨Cα, Ccomm, hTwo⟩ := thm_depir_two_probes
  refine ⟨Cα, Ccomm + 1, fun ε hε hε₁ => ?_⟩
  obtain ⟨α, Ks, _, n₀, hα, hn₀, hTwo⟩ := hTwo ε hε hε₁
  refine ⟨α, Ks, max n₀ 4, hα, hn₀.trans (le_max_left _ _), fun n hn => ?_⟩
  obtain ⟨P, hP⟩ := hTwo n (le_of_max_le_left hn)
  exact ⟨P, Lib.RProbes.introConclusion_of_two (le_of_max_le_right hn) hP⟩

end DesignPIR
