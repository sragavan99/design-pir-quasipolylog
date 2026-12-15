import DesignPIR.Lib.RTwoTime.FiniteTwoRoles
import DesignPIR.Lib.RTwoTime.PrepRegionCompose
import DesignPIR.Lib.RTwoTime.PrepTail

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM DesignPIR.WordRAM RTimingFacts TwoServers

/-- The whole common string is prepared from the packed database and its length.
The padded case is the region loop in lem:preprocess-time. The finite cases
prepare the exact ordered tables of lem:depir-two-time. -/
theorem twoPrepBounds (jStar : ℕ) (hjStar : 1 ≤ jStar) :
    ∃ (Kprep Kaddr : ℝ) (rP : ℕ) (pP : Program Basis.standard rP), ∀ n ≥ 2,
      let P := commonTwoScheme n jStar hjStar
      PrepWithinAddressBound pP P (storedAddressBound n P.dlen Kaddr)
        ⌊Kprep * (P.dlen : ℝ) * Real.logb 2 n⌋₊ := by
  obtain ⟨K, emit, cost, Kaddr, N, hEmit, hCost⟩ := twoPrepEmitterBounds jStar hjStar
  obtain ⟨Kspace, N', _, hTail⟩ := paddedPrepTail_of_emitter jStar hjStar hEmit hCost
  obtain ⟨Kprep, Ka, pP, hp⟩ := twoPrep_of_paddedTail jStar hjStar
    (Kspace := Kspace) (N := N') (tail := paddedPrepCode jStar emit)
    (twoServerBank 22) hTail
  exact ⟨Kprep, Ka, 160, pP, hp⟩

end DesignPIR.Lib.RTwoTime
