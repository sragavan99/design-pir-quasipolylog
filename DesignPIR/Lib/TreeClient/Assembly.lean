import DesignPIR.Lib.TreeServers.Contracts
import DesignPIR.Statements.ClientTime
import DesignPIR.Lib.Legacy.Statements.ClientTime

namespace DesignPIR.Lib.TreeClient

open Cslib.WordRAM DesignPIR.WordRAM Filter TreeBuild TreeServers

/-- An absolute multiplier for the client's minimum word width. -/
def clientWidth : ℕ := 3

/-- The client allowance uses the actual query and answer lengths of the scheme. -/
noncomputable def clientTime (K : ℝ) {n t : ℕ} (jStar : ℕ)
    (P : PreprocessedPIRScheme n (t + 1)) : ℕ :=
  ⌊K * (t : ℝ) * 2 ^ jStar * (firstTreeStage n : ℝ) ^ 2 * P.toPIRScheme.comm⌋₊

/-- A uniform query program for the fixed tree and cutoff. -/
def QueryFor (K : ℝ) {t jStar : ℕ} (cfg : Configuration jStar) (ht : 2 ≤ t) : Prop :=
  ∃ (rQ : ℕ) (pQ : Program Basis.standard rQ) (n₀ : ℕ),
    ∀ n ≥ n₀, ∀ (hn : 2 ≤ n) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n),
      let P := scheme cfg n t hn ht hJ
      ClientQueryWithin pQ clientWidth P (clientTime K jStar P)

/-- A uniform reconstruction program for the fixed tree and cutoff. -/
def ReconstructFor (K : ℝ) {t jStar : ℕ} (cfg : Configuration jStar) (ht : 2 ≤ t) : Prop :=
  ∃ (rR : ℕ) (pR : Program Basis.standard rR) (n₀ : ℕ),
    ∀ n ≥ n₀, ∀ (hn : 2 ≤ n) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n),
      let P := scheme cfg n t hn ht hJ
      ClientReconstructWithin pR clientWidth P (clientTime K jStar P)

theorem clientTime_mono {n t jStar : ℕ} (P : PreprocessedPIRScheme n (t + 1)) {K L : ℝ}
    (h : K ≤ L) : clientTime K jStar P ≤ clientTime L jStar P := by
  apply Nat.floor_le_floor
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity))
      (by positivity)) (by positivity)

private theorem runsWithin_mono {A : Type} {r n k k' T T' : ℕ} {p : Program Basis.standard r}
    {enc f : ℕ → A → List ℕ} (h : RunsWithin p k n enc f T) (hk : k ≤ k') (hT : T ≤ T') :
    RunsWithin p k' n enc f T' := by
  intro W hW
  obtain ⟨hfit, hrun⟩ := h W ((logWidth_mono hk le_rfl).trans hW)
  exact ⟨hfit, hrun.mono (fun _ _ => hT) (fun _ _ hw => hw)⟩

/-- Assemble the timed routines and the structural conclusions for the same tree scheme
at any positive cutoff. -/
theorem lem_client_time_2_of_programs (hMask : Statements.lem_joint_mask)
    (hTree : Legacy.Statements.lem_depir_tree) (KQ KR KL : ℝ)
    (cfg : ∀ {jStar : ℕ}, 1 ≤ jStar → Configuration jStar)
    (hquery : ∀ {t jStar : ℕ} (ht : 2 ≤ t) (hj : 1 ≤ jStar), QueryFor KQ (cfg hj) ht)
    (hreconstruct : ∀ {t jStar : ℕ} (ht : 2 ≤ t) (hj : 1 ≤ jStar), ReconstructFor KR (cfg hj) ht)
    (hprep : ∀ {t jStar : ℕ} (ht : 2 ≤ t) (hj : 1 ≤ jStar), PrepFor (cfg hj) ht)
    (hlengths : ∀ {t jStar : ℕ} (ht : 2 ≤ t) (hj : 1 ≤ jStar), LengthsFor KL (cfg hj) ht) :
    Legacy.Statements.lem_client_time_2 := by
  let K := max KQ (max KR KL)
  refine ⟨K, ?_⟩
  intro t jStar ht hj
  let data := cfg hj
  obtain ⟨rQ, pQ, nq, hQ⟩ := hquery ht hj
  obtain ⟨rR, pR, nr, hR⟩ := hreconstruct ht hj
  obtain ⟨Kprep, rP, pP, kp, np, hP⟩ := hprep ht hj
  obtain ⟨rL, pL, kl, nl, hL⟩ := hlengths ht hj
  obtain ⟨ns, hs⟩ := eventually_atTop.1 (eventually_large_stage t jStar)
  let k := max clientWidth (max kp kl)
  let n₀ := max (max 2 ns) (max (max nq nr) (max np nl))
  refine ⟨tree t, tree_numLeaves t, Kprep, rQ, rR, rP, rL, pQ, pR, pP, pL, k, n₀,
    tree_height_le t, by dsimp [n₀]; omega, ?_⟩
  intro n hn
  dsimp only [n₀] at hn
  have hn₂ : 2 ≤ n := by omega
  have hJ := hs n (by omega)
  let P := scheme data n t hn₂ ht hJ
  have hq := hQ n (by omega) hn₂ hJ
  have hr := hR n (by omega) hn₂ hJ
  have hp := hP n (by omega) hn₂ hJ
  have hl := hL n (by omega) hn₂ hJ
  refine ⟨hJ, P, scheme_correct data hn₂ ht hJ hMask, scheme_tPrivate data hn₂ ht hJ,
    scheme_followsMaskedTree data hn₂ ht hJ, ?_, ?_, ?_, ?_, ?_⟩
  · exact runsWithin_mono hq (le_max_left ..) (clientTime_mono P (le_max_left ..))
  · exact runsWithin_mono hr (le_max_left ..)
      (clientTime_mono P ((le_max_left ..).trans (le_max_right ..)))
  · exact fun b => runsWithin_mono (hp b) ((le_max_left ..).trans (le_max_right ..)) le_rfl
  · exact runsWithin_mono hl ((le_max_right ..).trans (le_max_right ..))
      (clientTime_mono P ((le_max_right ..).trans (le_max_right ..)))
  · exact scheme_leaf_bounds data hn₂ ht hJ hTree

end DesignPIR.Lib.TreeClient
