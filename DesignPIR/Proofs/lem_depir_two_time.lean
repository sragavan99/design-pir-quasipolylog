import DesignPIR.Statements.ServerTime
import DesignPIR.Proofs.lem_client_time_1
import DesignPIR.Lib.RTwoTime.Online

namespace DesignPIR

open Cslib.WordRAM DesignPIR.WordRAM
open DesignPIR.Lib DesignPIR.Lib.RTwoTime DesignPIR.Lib.RTimingFacts

set_option maxHeartbeats 800000 in
theorem lem_depir_two_time : Statements.lem_depir_two_time := by
  obtain ⟨Cα, Ccomm, htail⟩ := commonTwoScheme_tail
  obtain ⟨Cclient, Klengths, htime⟩ := exists_two_length_exponent 100
  refine ⟨Cα, Ccomm, Cclient, ?_⟩
  intro ε hε hε₁
  obtain ⟨jStar, hjStar, n₀, hLeast, hn₀, hα, htail⟩ := htail ε hε hε₁
  let α := DepirTwo.storageExponent ε jStar
  obtain ⟨Ks, KserverAddr, rS, pS, hs⟩ := twoOnlineBounds ε hε hε₁ jStar hjStar hLeast
  obtain ⟨Kp, KprepAddr, rP, pP, hp⟩ := twoPrepBounds jStar hjStar
  obtain ⟨KL, hL⟩ := commonLengthsWithin_on_scheme jStar hjStar
  let Kaddr := max KserverAddr (max KprepAddr KL)
  refine ⟨α, (2 : ℝ) ^ α, (2 : ℝ) ^ ε, Ks, Kp, Kaddr, Klengths, rS, rP, 16, n₀,
    pS, pP, commonLengthsProgram jStar, hα, hn₀, ?_⟩
  intro n hn
  let P := commonTwoScheme n jStar hjStar
  have hFollow : P.FollowsCanonicalTwo ε := commonTwoScheme_followsCanonicalTwo hLeast
  obtain ⟨hCorrect, hPrivate, _⟩ := commonTwoScheme_properties hn hjStar
  have hKs : KserverAddr ≤ Kaddr := le_max_left _ _
  have hKp : KprepAddr ≤ Kaddr := (le_max_left _ _).trans (le_max_right _ _)
  have hKL : KL ≤ Kaddr := (le_max_right _ _).trans (le_max_right _ _)
  have hT : ⌊100 * (P.toPIRScheme.comm : ℝ) * lagrangeQueryCap (firstTreeStage n)⌋₊ ≤
      ⌊Klengths * (2 : ℝ) ^ (Cclient * loglog n ^ 3)⌋₊ := by
    rw [commonTwoScheme_toPIRScheme_eq n jStar hjStar]
    exact htime n hn
  exact ⟨P, hFollow, hCorrect, hPrivate, htail n,
    fun b => RAddr.runsWithinAddressBound_mono (hs n hn b) (storedAddressBound_mono hKs) le_rfl,
    RAddr.runsWithinAddressBound_mono (hp n hn) (storedAddressBound_mono hKp) le_rfl,
    RAddr.runsWithinAddressBound_mono (hL n hn) (storedAddressBound_mono hKL) hT⟩

end DesignPIR
