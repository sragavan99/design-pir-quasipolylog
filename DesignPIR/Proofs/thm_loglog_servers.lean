import DesignPIR.Proofs.lem_onesided_chain
import DesignPIR.Lib.LoglogServers.Scheme

namespace DesignPIR

open Lib.LoglogServers

theorem thm_loglog_servers : Statements.thm_loglog_servers := by
  classical
  let K := 10 * (2 * logBaseRatio + 8) ^ 2
  refine ⟨K, 4, ?_, ?_⟩
  · have := logBaseRatio_pos
    dsimp [K]
    positivity
  · intro n hn
    let w := ⌈Real.logb 2 n⌉₊
    obtain ⟨hw, hnw⟩ := log_width_bounds hn
    obtain ⟨R, hRpos, hR, T, hT0, hTR, _, hsteps⟩ := lem_onesided_chain w hw
    choose f hf using hsteps
    obtain ⟨P, hcorrect, hprivate, hlinear, hxor, hlength, hlast, hseed, hcomm⟩ :=
      exists_one_sided_scheme n w R hnw T hT0 hTR f hf
    refine ⟨R, hRpos, hR, P, hcorrect, hprivate, hlinear, hxor, hlength, hlast, hseed, ?_⟩
    intro hn₀
    refine le_trans ?_ (one_sided_comm_bound hn₀ hR)
    exact Nat.cast_le.mpr hcomm

end DesignPIR
