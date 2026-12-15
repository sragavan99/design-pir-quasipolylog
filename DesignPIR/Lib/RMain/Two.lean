import DesignPIR.Lib.RMain.Common
import DesignPIR.Lib.RProbes.Two
import DesignPIR.Lib.TwoClient.Budget
import DesignPIR.Lib.TwoClient.Programs

/-! Assemble the timed claims on the fixed two-server tabulation. -/

namespace DesignPIR.Lib.RMain

open Cslib.WordRAM DesignPIR.WordRAM RTimingFacts

/-- The two client roles have one address coefficient and degree for all cutoffs. -/
def TwoClientBounds : Prop :=
  ∃ KclientAddr : ℝ, ∃ degree : ℕ, ∀ (jStar : ℕ) (hjStar : 1 ≤ jStar) n, 2 ≤ n →
    let P := commonTwoScheme n jStar hjStar
    let B := clientAddressBound P.toPIRScheme.comm KclientAddr degree
    let T := TwoClient.clientBudget (firstTreeStage n) P.toPIRScheme.comm
    ClientQueryWithinAddressBound TwoClient.queryProgram P B T ∧
      ClientReconstructWithinAddressBound TwoClient.reconstructProgram P B T

/-- The preprocessing program computes the common stored string. -/
def TwoPrepBounds (jStar : ℕ) (hjStar : 1 ≤ jStar) : Prop :=
  ∃ (Kprep Kaddr : ℝ) (rP : ℕ) (pP : Program Basis.standard rP), ∀ n ≥ 2,
    let P := commonTwoScheme n jStar hjStar
    PrepWithinAddressBound pP P (storedAddressBound n P.dlen Kaddr)
      ⌊Kprep * (P.dlen : ℝ) * Real.logb 2 n⌋₊

/-- Both servers use one stored length and a uniform execution bound. -/
def TwoOnlineBounds (ε : ℝ) (jStar : ℕ) (hjStar : 1 ≤ jStar) : Prop :=
  ∃ (Kserver Kaddr : ℝ) (rS : ℕ) (pS : Program Basis.standard rS), ∀ n ≥ 2,
    let P := commonTwoScheme n jStar hjStar
    ServerWithinAddressBound pS P (storedAddressBound n P.dlen Kaddr) ⌊Kserver * (n : ℝ) ^ ε⌋₊

/-- Computing the two-server scheme lengths uses the server's scale of addresses. -/
def TwoLengthsBounds (jStar : ℕ) (hjStar : 1 ≤ jStar) : Prop :=
  ∃ (Kaddr : ℝ) (rL : ℕ) (pL : Program Basis.standard rL), ∀ n ≥ 2,
    let P := commonTwoScheme n jStar hjStar
    LengthsWithinAddressBound pL P (storedAddressBound n P.dlen Kaddr)
      ⌊100 * (P.toPIRScheme.comm : ℝ) * lagrangeQueryCap (firstTreeStage n)⌋₊

set_option maxHeartbeats 1200000 in
/-- The paper's client and lengths budgets follow from the same communication estimate.
The storage and execution bounds apply to the same canonical cutoff and scheme. -/
theorem thm_depir_two_of_party_bounds
    (hCanonical : ∀ {n jStar : ℕ} {ε : ℝ} (hLeast : IsLeast (twoTimingStages ε) jStar),
      (commonTwoScheme n jStar hLeast.1.1).FollowsCanonicalTwo ε)
    (hClient : TwoClientBounds)
    (hPrep : ∀ jStar hjStar, TwoPrepBounds jStar hjStar)
    (hOnline : ∀ (ε : ℝ), 0 < ε → ε ≤ 1 → ∀ jStar hjStar,
      IsLeast (twoTimingStages ε) jStar → TwoOnlineBounds ε jStar hjStar)
    (hLengths : ∀ jStar hjStar, TwoLengthsBounds jStar hjStar) :
    Statements.thm_depir_two := by
  obtain ⟨Cα, Ccomm, hProbe⟩ := RProbes.twoScheme_probe_bounds
  obtain ⟨Kaddr, degree, hClient⟩ := hClient
  obtain ⟨Cclient, hTime⟩ :=
    TwoMain.exists_client_time_exponent (Ccomm + 1) TwoClient.clientTimeConstant
  refine ⟨Cα, Ccomm, Cclient, Kaddr, degree, fun ε hε hε₁ => ?_⟩
  let jStar := TwoBuild.leastStage ε hε hε₁
  have hLeast : IsLeast (twoTimingStages ε) jStar := leastTwoStage_spec ε hε hε₁
  have hjStar : 1 ≤ jStar := hLeast.1.1
  let α := DepirTwo.storageExponent ε jStar
  obtain ⟨hα, n₀, hn₀, hProbe⟩ := hProbe ε hε hε₁
  obtain ⟨Kprep, KpAddr, rP, pP, hPrep⟩ := hPrep jStar hjStar
  obtain ⟨Kserver, KsAddr, rS, pS, hOnline⟩ := hOnline ε hε hε₁ jStar hjStar hLeast
  obtain ⟨KlAddr, rL, pL, hLengths⟩ := hLengths jStar hjStar
  let KstoredAddr := max KpAddr (max KsAddr KlAddr)
  refine ⟨α, (2 : ℝ) ^ α, (2 : ℝ) ^ ε, Kserver, Kprep, KstoredAddr, 48, 48, rS, rP, rL,
    TwoClient.queryProgram, TwoClient.reconstructProgram, pS, pP, pL, max n₀ 4,
    hα, hn₀.trans (le_max_left _ _), fun n hn => ?_⟩
  have hn₄ : 4 ≤ n := le_of_max_le_right hn
  have hn₂ : 2 ≤ n := by omega
  let P := commonTwoScheme n jStar hjStar
  have hc : P.DepirTwoConclusion α ε Ccomm ((2 : ℝ) ^ α) ((2 : ℝ) ^ ε) :=
    hProbe n (le_of_max_le_left hn)
  have hComm := DepirTwo.comm_le_of_per_server (P := P.toPIRScheme) hn₄
    (fun b => (hc.2.2.2 b).1)
  have hBudget := hTime n hn₄ P.toPIRScheme.comm hComm
  have hLengthBudget :
      ⌊100 * (P.toPIRScheme.comm : ℝ) * lagrangeQueryCap (firstTreeStage n)⌋₊ ≤
        ⌊(2 : ℝ) ^ (Cclient * loglog n ^ 3)⌋₊ :=
    (Nat.floor_le_floor (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show (100 : ℝ) ≤ TwoClient.clientTimeConstant by norm_num [TwoClient.clientTimeConstant])
      (by positivity)) (by positivity))).trans hBudget
  obtain ⟨hq, hr⟩ := hClient jStar hjStar n hn₂
  exact ⟨P, hc, hCanonical hLeast,
    RAddr.runsWithinAddressBound_mono hq le_rfl hBudget,
    RAddr.runsWithinAddressBound_mono hr le_rfl hBudget,
    fun b => RAddr.runsWithinAddressBound_mono (hOnline n hn₂ b)
      (storedAddressBound_mono n P.dlen ((le_max_left KsAddr KlAddr).trans (le_max_right _ _))) le_rfl,
    RAddr.runsWithinAddressBound_mono (hPrep n hn₂)
      (storedAddressBound_mono n P.dlen (le_max_left _ _)) le_rfl,
    RAddr.runsWithinAddressBound_mono (hLengths n hn₂)
      (storedAddressBound_mono n P.dlen ((le_max_right KsAddr KlAddr).trans (le_max_right _ _)))
      hLengthBudget⟩

end DesignPIR.Lib.RMain
