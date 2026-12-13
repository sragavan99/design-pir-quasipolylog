import DesignPIR.Proofs.thm_depir_two_probes
import DesignPIR.Lib.DepirTwo.Intro

namespace DesignPIR

theorem thm_intro_depir_probes : Statements.thm_intro_depir_probes := by
  obtain ⟨Cα, Ccomm, h⟩ := thm_depir_two_probes
  refine ⟨Cα, Ccomm + 1, ?_⟩
  intro ε hε hε1
  obtain ⟨α, Kstorage, Kanswer, n₀, hα, _, hn⟩ := h ε hε hε1
  refine ⟨α, Kstorage, max 4 n₀, hα, by omega, ?_⟩
  intro n hN
  obtain ⟨P, hP⟩ := hn n (le_trans (le_max_right _ _) hN)
  exact ⟨P, Lib.DepirTwo.intro_conclusion_of_depir_two (le_trans (le_max_left _ _) hN) hP⟩

end DesignPIR
