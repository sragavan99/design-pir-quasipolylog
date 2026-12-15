import DesignPIR.Lib.RMain.Direct
import DesignPIR.Lib.RMain.Tree
import DesignPIR.Lib.RMain.Two
import DesignPIR.Lib.TreeMain.NoPrep

/-! Attach direct answering to the two fixed timed constructions. -/

namespace DesignPIR.Lib.RMain

open Cslib.WordRAM DesignPIR.WordRAM RTimingFacts RTreeTime

set_option maxHeartbeats 2200000 in
/-- The raw-storage family has one threshold for every server tolerance. The tree case
retains the chosen leaf layout for preprocessing and both server programs. -/
theorem cor_depir_no_prep_of_party_bounds
    (hCanonical : ∀ {n jStar : ℕ} {ε : ℝ} (hLeast : IsLeast (twoTimingStages ε) jStar),
      (commonTwoScheme n jStar hLeast.1.1).FollowsCanonicalTwo ε)
    (hAgree : ∀ {n : ℕ} {ε : ℝ} {P Q : CommonPreprocessedPIRScheme n 2},
      P.FollowsCanonicalTwo ε → Q.FollowsCanonicalTwo ε → P.toPIRScheme = Q.toPIRScheme)
    (hClient : TwoClientBounds)
    (hTwoDirect : ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
      ∀ (jStar : ℕ) (hStar : 1 ≤ jStar), IsLeast (twoTimingStages ε) jStar →
      ∃ (Kserver Kaddr : ℝ) (rD : ℕ) (pD : Program Basis.standard rD),
        ∀ n ≥ 2, ServerFromDBWithinAddressBound pD (commonTwoScheme n jStar hStar)
          ⌊Kaddr * (n : ℝ)⌋₊ ⌊Kserver * (n : ℝ) ^ (1 + ε)⌋₊)
    (hTimed : Statements.thm_depir_t)
    (hTree : ∀ {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε), TreeTimed ht hε)
    (hTreeDirect : ∀ {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε), TreeDirectPrograms ht hε) :
    Statements.cor_depir_no_prep := by
  have hToDirect {n : ℕ} {ε : ℝ} {P : CommonPreprocessedPIRScheme n 2}
      (hP : P.FollowsCanonicalTwo ε) : P.toPIRScheme = (commonDirectScheme n).toPIRScheme := by
    have hWitness := hP
    obtain ⟨jStar, _, hLeast, _⟩ := hWitness
    exact (hAgree hP (hCanonical hLeast)).trans (commonTwoScheme_toDirect n jStar hLeast.1.1)
  have hDirect (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
      ∃ (Kserver Kaddr : ℝ) (rD : ℕ) (pD : Program Basis.standard rD),
        ∀ n ≥ 2, ServerFromDBWithinAddressBound pD (commonDirectScheme n)
          ⌊Kaddr * (n : ℝ)⌋₊ ⌊Kserver * (n : ℝ) ^ (1 + ε)⌋₊ := by
    let jStar := TwoBuild.leastStage ε hε hε₁
    have hLeast : IsLeast (twoTimingStages ε) jStar := leastTwoStage_spec ε hε hε₁
    obtain ⟨Kserver, Kaddr, rD, pD, hD⟩ := hTwoDirect ε hε hε₁ jStar hLeast.1.1 hLeast
    exact ⟨Kserver, Kaddr, rD, pD, fun n hn₂ =>
      serverFromDBWithinAddressBound_of_toPIRScheme_eq
        (commonTwoScheme_toDirect n jStar hLeast.1.1) (hD n hn₂)⟩
  constructor
  · obtain ⟨Ccomm, n₀, hn₀, hConclusion⟩ :=
      TreeMain.directScheme_conclusion Legacy.cor_lagrange_tower
    obtain ⟨Cclient, hTime⟩ :=
      TwoMain.exists_client_time_exponent (Ccomm + 1) TwoClient.clientTimeConstant
    obtain ⟨KclientAddr, degree, hClient⟩ := hClient
    obtain ⟨KlengthsAddr, hLengths⟩ := commonDirectLengthsWithin
    let jStar := TwoBuild.leastStage 1 one_pos le_rfl
    have hLeast : IsLeast (twoTimingStages 1) jStar := leastTwoStage_spec 1 one_pos le_rfl
    refine ⟨Ccomm, Cclient, KclientAddr, KlengthsAddr, degree, 48, 48, 16,
      TwoClient.queryProgram, TwoClient.reconstructProgram, commonDirectLengthsProgram,
      max n₀ 4, commonDirectScheme, hn₀.trans (le_max_left _ _),
      commonDirectScheme_storesDatabase, ?_, ?_⟩
    · intro n hn
      have hn₄ := le_of_max_le_right hn
      have hn₂ : 2 ≤ n := by omega
      let P := commonDirectScheme n
      let Q := commonTwoScheme n jStar hLeast.1.1
      have hEq : Q.toPIRScheme = P.toPIRScheme := commonTwoScheme_toDirect n jStar hLeast.1.1
      obtain ⟨_, C, _, hFits, _⟩ := hCanonical (n := n) hLeast
      have hCanon : IsCanonicalLagrangePIRScheme (firstTreeStage n) P.toPIRScheme := by
        rw [← hEq]
        exact ⟨C, hFits⟩
      obtain ⟨hCorrect, hPrivate, hComm⟩ := hConclusion n (le_of_max_le_left hn)
      have hCommTotal := DepirTwo.comm_le_of_per_server (P := P.toPIRScheme) hn₄ hComm
      have hBudget := hTime n hn₄ P.toPIRScheme.comm hCommTotal
      have hLengthBudget :
          ⌊100 * (P.toPIRScheme.comm : ℝ) * lagrangeQueryCap (firstTreeStage n)⌋₊ ≤
            ⌊(2 : ℝ) ^ (Cclient * loglog n ^ 3)⌋₊ :=
        (Nat.floor_le_floor (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (show (100 : ℝ) ≤ TwoClient.clientTimeConstant by norm_num [TwoClient.clientTimeConstant])
          (by positivity)) (by positivity))).trans hBudget
      obtain ⟨hq, hr⟩ := hClient jStar hLeast.1.1 n hn₂
      obtain ⟨hq, hr⟩ := clientWithinAddressBound_of_toPIRScheme_eq hEq hq hr
      rw [hEq] at hq hr
      exact ⟨hCanon, commonDirectScheme_hasSeed n, hCorrect, hPrivate, hComm,
        RAddr.runsWithinAddressBound_mono hq le_rfl hBudget,
        RAddr.runsWithinAddressBound_mono hr le_rfl hBudget,
        RAddr.runsWithinAddressBound_mono (hLengths n hn₂) le_rfl hLengthBudget⟩
    · intro ε hε hε₁
      obtain ⟨Kserver, Kaddr, rD, pD, hD⟩ := hDirect ε hε hε₁
      exact ⟨Kserver, Kaddr, rD, pD, fun n hn => hD n (hn₀.trans (le_of_max_le_left hn))⟩
  · intro t ht ε hε
    by_cases hOne : t = 1
    · subst t
      obtain ⟨α, Ccomm, Kstorage, Kanswer, Cclient, Kserver, Kprep, KclientAddr, KstoredAddr,
        degree, rQ, rR, rS, rP, rL, pQ, pR, pS, pP, pL, n₀, hn₀, h⟩ :=
        hTimed 1 le_rfl ε hε
      obtain ⟨Kdirect, Kaddr, rD, pD, hD⟩ :=
        hDirect (min 1 ε) (lt_min one_pos hε) (min_le_left _ _)
      refine ⟨α, Ccomm, Kstorage, Kanswer, Cclient, Kserver, Kprep, KclientAddr, KstoredAddr,
        max Kdirect 0, Kaddr, degree, rQ, rR, rS, rP, rL, rD, pQ, pR, pS, pP, pL, pD,
        n₀, hn₀, fun n hn => ?_⟩
      obtain ⟨P, hC, hCanonical, hL, hq, hr, hs, hp, hl⟩ := h n hn
      have hn₂ := hn₀.trans hn
      have hServer := serverFromDBWithinAddressBound_of_toPIRScheme_eq
        (hToDirect (hCanonical rfl)).symm (hD n hn₂)
      refine ⟨P, hC, hCanonical, hL, hq, hr, hs, hp, hl, fun b => ?_⟩
      exact RAddr.runsWithinAddressBound_mono (hServer b) le_rfl
        (Nat.floor_le_floor (TreeMain.mul_rpow_le_max_zero (by omega)
          (add_le_add (le_refl (1 : ℝ)) (min_le_right _ _))))
    · have ht₂ : 2 ≤ t := by omega
      obtain ⟨Cclient, Kserver, Kprep, KclientAddr, KstoredAddr, degree, rQ, rR, rS, rP, rL,
        pQ, pR, pS, pP, pL, n₀, hn₀, h⟩ := hTree ht₂ hε
      obtain ⟨Kdirect, Kaddr, rD, nD, pD, hD⟩ := hTreeDirect ht₂ hε
      let r := Nat.clog 2 (t + 1)
      let jStar := TreeBuild.leastStage t ε hε
      let α := DepirT.storageExponent r jStar
      refine ⟨α, DepirT.commCoefficient r jStar, (t + 1 : ℕ) * ((2 : ℝ) ^ α), 2,
        Cclient, Kserver, Kprep, KclientAddr, KstoredAddr, Kdirect, Kaddr, degree, rQ, rR, rS, rP,
        rL, rD, pQ, pR, pS, pP, pL, pD, max n₀ nD, hn₀.trans (le_max_left _ _), fun n hn => ?_⟩
      obtain ⟨hn₂, hJ, hC, hCanonical, hLeaf, hq, hr, hs, hp, hl⟩ := h n (le_of_max_le_left hn)
      let P := TREE n t jStar hn₂ ht₂ (TreeBuild.leastStage_pos t ε hε) hJ
      exact ⟨P, hC, fun ht₁ => (hOne ht₁).elim, fun _ => ⟨_, hCanonical, hLeaf⟩,
        hq, hr, hs, hp, hl, hD n (le_of_max_le_right hn) hn₂ hJ⟩

end DesignPIR.Lib.RMain
