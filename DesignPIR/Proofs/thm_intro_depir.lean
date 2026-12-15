import DesignPIR.Statements.DepirTime
import DesignPIR.Lib.DepirTwo.Intro
import DesignPIR.Proofs.thm_depir_two

namespace DesignPIR

theorem thm_intro_depir : Statements.thm_intro_depir := by
  obtain ⟨Cα, Ccomm, Cclient, KclientAddr, degree, htwo⟩ := thm_depir_two
  refine ⟨Cα, Ccomm + 1, Cclient, KclientAddr, degree, fun ε hε hε₁ => ?_⟩
  obtain ⟨α, Kstorage, _, Kserver, Kprep, KstoredAddr, rQ, rR, rS, rP, rL,
    pQ, pR, pS, pP, pL, n₀, hα, hn₀, h⟩ := htwo ε hε hε₁
  refine ⟨α, Kstorage, Kserver, Kprep, KstoredAddr, rQ, rR, rS, rP, rL,
    pQ, pR, pS, pP, pL, max n₀ 4, hα, hn₀.trans (le_max_left _ _), fun n hn => ?_⟩
  obtain ⟨P, hc, hcanonical, hq, hr, hs, hp, hl⟩ := h n (le_of_max_le_left hn)
  exact ⟨P, ⟨hc.1, hc.2.1,
    Lib.DepirTwo.comm_le_of_per_server (le_of_max_le_right hn) (fun b => (hc.2.2.2 b).1),
    hc.2.2.1⟩, hcanonical, hq, hr, hs, hp, hl⟩

end DesignPIR
