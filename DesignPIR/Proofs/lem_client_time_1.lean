import DesignPIR.Statements.ClientTime
import DesignPIR.Lib.RTwoTime.Construction
import DesignPIR.Lib.RTwoTime.Lengths
import DesignPIR.Lib.RTwoTime.Client
import DesignPIR.Lib.RTwoTime.Prep
import DesignPIR.Lib.RTimingFacts.TwoOrder

namespace DesignPIR

open Cslib.WordRAM DesignPIR.WordRAM
open DesignPIR.Lib DesignPIR.Lib.RTwoTime DesignPIR.Lib.RTimingFacts

set_option maxHeartbeats 800000 in
theorem lem_client_time_1 : Statements.lem_client_time_1 := by
  obtain ⟨Cα, Ccomm, htail⟩ := commonTwoScheme_tail
  obtain ⟨KclientAddr, degree, hclient⟩ := twoClientBounds
  obtain ⟨KCL, hCL⟩ := clientLengthsWithin_on_scheme
  refine ⟨Cα, Ccomm, TwoClient.clientTimeConstant, KclientAddr, degree, 48, 48, 16,
    TwoClient.queryProgram, TwoClient.reconstructProgram, TwoClient.clientLengthsProgram,
    ?_⟩
  intro ε hε hε₁
  obtain ⟨jStar, hjStar, n₀, hLeast, hsmall, hα, htail⟩ := htail ε hε hε₁
  let α := DepirTwo.storageExponent ε jStar
  obtain ⟨Kp, KprepAddr, rP, pP, hp⟩ := twoPrepBounds jStar hjStar
  obtain ⟨KL, hL⟩ := commonLengthsWithin_on_scheme jStar hjStar
  let Kaddr := max KprepAddr (max KCL KL)
  refine ⟨α, (2 : ℝ) ^ α, (2 : ℝ) ^ ε, Kp, Kaddr, rP, 16, n₀, pP,
    commonLengthsProgram jStar, hα, hsmall, ?_⟩
  intro n hn
  let P := commonTwoScheme n jStar hjStar
  have hFollow : P.FollowsCanonicalTwo ε := commonTwoScheme_followsCanonicalTwo hLeast
  obtain ⟨hCorrect, hPrivate, hComm⟩ := commonTwoScheme_properties hn hjStar
  obtain ⟨hQ, hR⟩ := hclient jStar hjStar n hn
  have hKp : KprepAddr ≤ Kaddr := le_max_left _ _
  have hKCL : KCL ≤ Kaddr := (le_max_left _ _).trans (le_max_right _ _)
  have hKL : KL ≤ Kaddr := (le_max_right _ _).trans (le_max_right _ _)
  have htime :
      ⌊100 * (P.toPIRScheme.comm : ℝ) * lagrangeQueryCap (firstTreeStage n)⌋₊ ≤
      TwoClient.clientBudget (firstTreeStage n) P.toPIRScheme.comm := by
    unfold TwoClient.clientBudget TwoClient.clientTimeConstant
    exact Nat.floor_le_floor (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity))
  exact ⟨P, hFollow, hCorrect, hPrivate, htail n, hComm, hQ, hR,
    RAddr.runsWithinAddressBound_mono (hCL jStar hjStar n hn) (storedAddressBound_mono hKCL) le_rfl,
    RAddr.runsWithinAddressBound_mono (hp n hn) (storedAddressBound_mono hKp) le_rfl,
    RAddr.runsWithinAddressBound_mono (hL n hn) (storedAddressBound_mono hKL) htime⟩

end DesignPIR
