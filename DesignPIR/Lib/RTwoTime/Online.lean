import DesignPIR.Lib.RTwoTime.FiniteTwoRoles
import DesignPIR.Lib.RTwoTime.OnlineTail

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM DesignPIR.WordRAM RTimingFacts TwoServers

set_option maxHeartbeats 800000 in
/-- The online server computes the padded address and its contribution, with a dense
answer-table branch for small stages, as in lem:depir-two-time. -/
theorem twoOnlineBounds (ε : ℝ) (hε : 0 < ε) (_hε₁ : ε ≤ 1) (jStar : ℕ)
    (hjStar : 1 ≤ jStar) (hLeast : IsLeast (twoTimingStages ε) jStar) :
    ∃ (Kserver Kaddr : ℝ) (rS : ℕ) (pS : Program Basis.standard rS), ∀ n ≥ 2,
      let P := commonTwoScheme n jStar hjStar
      ServerWithinAddressBound pS P (storedAddressBound n P.dlen Kaddr)
        ⌊Kserver * (n : ℝ) ^ ε⌋₊ := by
  obtain ⟨Kspace, N, _, hTail⟩ := paddedOnlineTail ε hε jStar hjStar hLeast.1.2
  let space (n : ℕ) := n + (commonTwoScheme n jStar hjStar).dlen
  let work (n : ℕ) := (n : ℝ) ^ ε
  have hspace : ∀ n ≥ 2, 1 ≤ space n := by
    intro n hn
    exact (show 1 ≤ n by omega).trans (Nat.le_add_right _ _)
  have hwork : ∀ n ≥ 2, 1 ≤ work n := by
    intro n hn
    exact Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) hε.le
  obtain ⟨Ks, Ka, p, hp⟩ := twoServer_of_tail false jStar hjStar
    (N := N) (Kspace := Kspace) (Ktime := 1 + (2 : ℝ) ^ ε)
    (tail := paddedOnlineCode jStar) 0 1 (twoServerBank 22) (by decide)
    space work hspace hwork hTail
  refine ⟨Ks, Ka, 160, p, fun n hn => ?_⟩
  dsimp only
  let P := commonTwoScheme n jStar hjStar
  intro b
  change ServerAtWithinAddressBound p P b (storedAddressBound n P.dlen Ka) ⌊Ks * work n⌋₊
  have hInput : twoServerInput false P b = serverInput P.toPreprocessedPIRScheme b := rfl
  unfold ServerAtWithinAddressBound
  rw [← hInput]
  simpa only [P, storedAddressBound, space, Nat.cast_add] using! hp n hn b

end DesignPIR.Lib.RTwoTime
