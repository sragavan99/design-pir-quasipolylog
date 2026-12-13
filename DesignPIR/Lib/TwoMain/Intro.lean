import DesignPIR.Lib.DepirTwo.Intro
import DesignPIR.Statements.DepirTime

/-! # The introductory two-server theorem with running times -/

namespace DesignPIR.Lib.TwoMain

/-- The introductory bound sums the two servers' communication bounds. The scheme,
programs, and their width and time allowances are those of the two-server theorem. -/
theorem thm_intro_depir_of_thm_depir_two :
    Statements.thm_depir_two → Statements.thm_intro_depir := by
  rintro ⟨Cα, Ccomm, Cclient, kC, h⟩
  refine ⟨Cα, Ccomm + 1, Cclient, kC, fun ε hε hε1 => ?_⟩
  obtain ⟨α, Ks, _, Kserver, Kprep, rQ, rR, rS, rP, rL, pQ, pR, pS, pP, pL, k, n₀,
    hα, hn₀, hn⟩ := h ε hε hε1
  refine ⟨α, Ks, Kserver, Kprep, rQ, rR, rS, rP, rL, pQ, pR, pS, pP, pL, k, max n₀ 4, hα,
    hn₀.trans (le_max_left _ _), fun n hn' => ?_⟩
  obtain ⟨P, hc, hq, hr, hs, hp, hl⟩ := hn n (le_of_max_le_left hn')
  exact ⟨P, DepirTwo.intro_conclusion_of_depir_two (le_of_max_le_right hn') hc, hq, hr, hs, hp, hl⟩

end DesignPIR.Lib.TwoMain
