import DesignPIR.Lib.RAddr.Core
import DesignPIR.Lib.RTreeTime.Contracts
import DesignPIR.Lib.RTreeTime.Shape
import DesignPIR.Statements.ClientTime
import DesignPIR.Statements.ServerTime

/-! Assemble the fixed programs on the common timed tree. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM TreeBuild RTimingFacts Filter

theorem storedAddressBound_mono {n d : ℕ} {K K' : ℝ} (h : K ≤ K') :
    storedAddressBound n d K ≤ storedAddressBound n d K' :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right h (by positivity))

theorem tree_client_time_mono {n t jStar comm : ℕ} {K K' : ℝ} (h : K ≤ K') :
    ⌊K * (t : ℝ) * (2 : ℝ) ^ jStar * (firstTreeStage n : ℝ) ^ 2 * comm⌋₊ ≤
      ⌊K' * (t : ℝ) * (2 : ℝ) ^ jStar * (firstTreeStage n : ℝ) ^ 2 * comm⌋₊ := by
  apply Nat.floor_mono
  gcongr

theorem client_time_of_programs (hMask : Statements.lem_joint_mask) (hCanonical : TreeCanonical)
    (hClient : ∃ (Kclient KclientAddr : ℝ) (degree : ℕ),
      ∀ {t jStar : ℕ} (ht : 2 ≤ t) (hStar : 1 ≤ jStar),
        TreeClientPrograms Kclient KclientAddr degree ht hStar)
    (hPrep : ∀ {t jStar : ℕ} (ht : 2 ≤ t) (hStar : 1 ≤ jStar), TreePrepPrograms ht hStar)
    (hLengths : ∃ Klengths : ℝ, ∀ {t jStar : ℕ} (ht : 2 ≤ t) (hStar : 1 ≤ jStar),
      TreeLengthsPrograms Klengths ht hStar) :
    Statements.lem_client_time_2 := by
  obtain ⟨Kclient, KclientAddr, degree, hClient⟩ := hClient
  obtain ⟨Klengths, hLengths⟩ := hLengths
  refine ⟨max Kclient Klengths, KclientAddr, degree, fun t jStar ht hStar => ?_⟩
  dsimp only
  obtain ⟨rQ, rR, pQ, pR, hQR⟩ := hClient ht hStar
  obtain ⟨Kprep, KpAddr, rP, pP, hP⟩ := hPrep ht hStar
  obtain ⟨KlAddr, rL, pL, hL⟩ := hLengths ht hStar
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_large_stage t jStar)
  let n₀ := max 2 N
  refine ⟨timing_tree_numLeaves t, Kprep, max KpAddr KlAddr, rQ, rR, rP, rL, n₀, pQ, pR, pP, pL,
    timing_tree_height t, le_max_left .., ?_⟩
  intro n hn
  refine ⟨fun h => hN n ((le_max_right 2 N).trans h), fun hJ => ?_⟩
  let P := TREE n t jStar hn ht hStar hJ
  let L := treeLayout n t jStar hn ht hStar hJ
  obtain ⟨hQ, hR⟩ := hQR hn hJ
  refine ⟨P, L, rfl, tree_correct hn ht hStar hJ hMask, tree_private hn ht hStar hJ,
    hCanonical hn ht hStar hJ, ?_, ?_, ?_, ?_, ?_⟩
  · exact RAddr.runsWithinAddressBound_mono hQ le_rfl (tree_client_time_mono (le_max_left ..))
  · exact RAddr.runsWithinAddressBound_mono hR le_rfl (tree_client_time_mono (le_max_left ..))
  · exact RAddr.runsWithinAddressBound_mono (hP hn hJ)
      (storedAddressBound_mono (le_max_left ..)) le_rfl
  · exact RAddr.runsWithinAddressBound_mono (hL hn hJ)
      (storedAddressBound_mono (le_max_right ..)) (tree_client_time_mono (le_max_right ..))
  · intro b
    obtain ⟨ℓ, hDepth, hBound⟩ := tree_leaf_bounds hn ht hStar hJ b
    exact ⟨ℓ, (timing_leaf_depth _ b).trans hDepth, hBound⟩

theorem online_time_of_programs (hMask : Statements.lem_joint_mask) (hCanonical : TreeCanonical)
    (hPrep : ∀ {t jStar : ℕ} (ht : 2 ≤ t) (hStar : 1 ≤ jStar), TreePrepPrograms ht hStar)
    (hLengths : ∃ Klengths : ℝ, ∀ {t jStar : ℕ} (ht : 2 ≤ t) (hStar : 1 ≤ jStar),
      TreeLengthsPrograms Klengths ht hStar)
    (hOnline : ∀ {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε), TreeOnlinePrograms ht hε) :
    Statements.lem_depir_t_time := by
  obtain ⟨Klengths, hLengths⟩ := hLengths
  refine ⟨Klengths, fun t ht ε hε => ?_⟩
  dsimp only
  let jStar := leastStage t ε hε
  have hStar : 1 ≤ jStar := leastStage_pos t ε hε
  obtain ⟨Kprep, KpAddr, rP, pP, hP⟩ := hPrep ht hStar
  obtain ⟨KlAddr, rL, pL, hL⟩ := hLengths ht hStar
  obtain ⟨Cserver, KsAddr, rS, pS, hS⟩ := hOnline ht hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_tree_range ht hε)
  let n₀ := max 2 N
  refine ⟨jStar, timing_tree_numLeaves t, Cserver, Kprep, max KsAddr (max KpAddr KlAddr), rS, rP, rL,
    n₀, pS, pP, pL, least_timing_stage t ε hε, timing_tree_height t, le_max_left .., ?_⟩
  intro n hn
  refine ⟨fun h => (hN n ((le_max_right 2 N).trans h)).2, fun hRange => ?_⟩
  have hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n := hRange.1
  let P := TREE n t jStar hn ht hStar hJ
  let L := treeLayout n t jStar hn ht hStar hJ
  refine ⟨P, L, rfl, tree_correct hn ht hStar hJ hMask, tree_private hn ht hStar hJ,
    ⟨jStar, least_timing_stage t ε hε, hRange, hCanonical hn ht hStar hJ⟩, ?_, ?_, ?_⟩
  · exact RAddr.runsWithinAddressBound_mono (hP hn hJ)
      (storedAddressBound_mono ((le_max_left ..).trans (le_max_right ..))) le_rfl
  · exact RAddr.runsWithinAddressBound_mono (hL hn hJ)
      (storedAddressBound_mono ((le_max_right ..).trans (le_max_right ..))) le_rfl
  · intro b
    obtain ⟨ℓ, hDepth, hBound⟩ := tree_leaf_bounds hn ht hStar hJ b
    refine ⟨ℓ, (timing_leaf_depth _ b).trans hDepth, hBound, ?_⟩
    exact RAddr.runsWithinAddressBound_mono (hS hn hRange b ℓ hDepth)
      (storedAddressBound_mono (le_max_left ..)) le_rfl

end DesignPIR.Lib.RTreeTime
