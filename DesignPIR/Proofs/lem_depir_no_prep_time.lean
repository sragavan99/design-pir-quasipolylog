import DesignPIR.Statements.ServerTime
import DesignPIR.Proofs.lem_client_time_1
import DesignPIR.Lib.RTwoTime.DirectGeneratorCompose

namespace DesignPIR

open Cslib.WordRAM DesignPIR.WordRAM
open DesignPIR.Lib DesignPIR.Lib.RTwoTime DesignPIR.Lib.RTimingFacts Filter
open DesignPIR.Lib.TwoServers

set_option maxHeartbeats 800000 in
/-- The direct server evaluates the composed answer on the original packed database
with the linear memory bound of lem:depir-no-prep-time, including the finite branch. -/
theorem twoDirectBounds (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) (jStar : ℕ)
    (hjStar : 1 ≤ jStar) (hLeast : IsLeast (twoTimingStages ε) jStar) :
    ∃ (Kserver KdirectAddr : ℝ) (rS : ℕ) (pS : Program Basis.standard rS), ∀ n ≥ 2,
      let P := commonTwoScheme n jStar hjStar
      ServerFromDBWithinAddressBound pS P ⌊KdirectAddr * (n : ℝ)⌋₊
        ⌊Kserver * (n : ℝ) ^ (1 + ε)⌋₊ := by
  obtain ⟨r, bank, emit, cost, _, _, _, m, C, hbank, hEmit, hCost⟩ :=
    twoDirectEmitterBounds ε hε hε₁ jStar hjStar hLeast.1.2
  obtain ⟨Kspace, N, _, hTail⟩ := paddedDirectTail bank hbank
    ε hε hε₁ jStar hjStar hLeast.1.2 (m := m) (C := C) hEmit hCost
  let work (n : ℕ) := (n : ℝ) ^ (1 + ε)
  have hspace : ∀ n ≥ 2, 1 ≤ n := fun n hn => by omega
  have hwork : ∀ n ≥ 2, 1 ≤ work n := by
    intro n hn
    exact Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by linarith)
  obtain ⟨Ks, Ka, p, hp⟩ := twoServer_of_tail true jStar hjStar
    (N := N) (Kspace := Kspace) (Ktime := 1 + (2 : ℝ) ^ ε)
    (tail := wideServerFoldCode bank true jStar emit) (bank 0) (bank 1) (bank 22)
    (fun h => (by decide : (0 : Fin 64) ≠ 1) (hbank h))
    id work hspace hwork hTail
  refine ⟨Ks, Ka, r, p, fun n hn => ?_⟩
  let P := commonTwoScheme n jStar hjStar
  have hInput (b : Fin 2) :
      twoServerInput true P b = serverDBInput P.toPreprocessedPIRScheme b := rfl
  simpa only [ServerFromDBWithinAddressBound, ← hInput, id_eq, work] using! hp n hn

set_option maxHeartbeats 800000 in
theorem lem_depir_no_prep_time : Statements.lem_depir_no_prep_time := by
  obtain ⟨Cα, Ccomm, htail⟩ := commonTwoScheme_tail
  obtain ⟨Cclient, Klengths, htime⟩ := exists_two_length_exponent 100
  refine ⟨Cα, Ccomm, Cclient, ?_⟩
  intro ε hε hε₁
  obtain ⟨jStar, hjStar, n₀, hLeast, hn₀, hα, htail⟩ := htail ε hε hε₁
  let α := DepirTwo.storageExponent ε jStar
  obtain ⟨Ks, KdirectAddr, rS, pS, hs⟩ := twoDirectBounds ε hε hε₁ jStar hjStar hLeast
  obtain ⟨Kp, KprepAddr, rP, pP, hp⟩ := twoPrepBounds jStar hjStar
  obtain ⟨KL, hL⟩ := commonLengthsWithin_on_scheme jStar hjStar
  let Kaddr := max KprepAddr KL
  refine ⟨α, (2 : ℝ) ^ α, (2 : ℝ) ^ ε, Ks, KdirectAddr, Kp, Kaddr, Klengths, rS, rP, 16, n₀,
    pS, pP, commonLengthsProgram jStar, hα, hn₀, ?_⟩
  intro n hn
  let P := commonTwoScheme n jStar hjStar
  have hFollow : P.FollowsCanonicalTwo ε := commonTwoScheme_followsCanonicalTwo hLeast
  obtain ⟨hCorrect, hPrivate, _⟩ := commonTwoScheme_properties hn hjStar
  have hKp : KprepAddr ≤ Kaddr := le_max_left _ _
  have hKL : KL ≤ Kaddr := le_max_right _ _
  have hT : ⌊100 * (P.toPIRScheme.comm : ℝ) * lagrangeQueryCap (firstTreeStage n)⌋₊ ≤
      ⌊Klengths * (2 : ℝ) ^ (Cclient * loglog n ^ 3)⌋₊ := by
    rw [commonTwoScheme_toPIRScheme_eq n jStar hjStar]
    exact htime n hn
  exact ⟨P, hFollow, hCorrect, hPrivate, htail n, hs n hn,
    RAddr.runsWithinAddressBound_mono (hp n hn) (storedAddressBound_mono hKp) le_rfl,
    RAddr.runsWithinAddressBound_mono (hL n hn) (storedAddressBound_mono hKL) hT⟩

end DesignPIR
