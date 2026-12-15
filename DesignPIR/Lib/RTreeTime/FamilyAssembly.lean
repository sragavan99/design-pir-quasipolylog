import DesignPIR.Lib.RTreeTime.TimedFamily

/-! The preprocessing and direct-server theorem statements for the prescribed tree family. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM TreeBuild RTimingFacts Filter

theorem preprocess_time_of_programs (hTwo : Statements.lem_depir_two_time)
    (hMask : Statements.lem_joint_mask) (hcounts : Statements.lem_depir_counts)
    (hCanonical : TreeCanonical) (small : SmallTreeConstructor)
    (hPrep : ∃ Klengths : ℝ, ∀ {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε),
      TimedTreePrepPrograms small Klengths ht hε) : Statements.lem_preprocess_time := by
  constructor
  · obtain ⟨Cα, Ccomm, Cclient, hTwo⟩ := hTwo
    refine ⟨Cα, Ccomm, Cclient, fun ε hε hε₁ => ?_⟩
    obtain ⟨α, Kstorage, Kanswer, _, Kprep, Kaddr, Klengths, _, rP, rL, n₀, _, pP, pL,
      hα, hn₀, hData⟩ := hTwo ε hε hε₁
    refine ⟨α, Kstorage, Kanswer, Kprep, Kaddr, Klengths, rP, rL, n₀, pP, pL, hα, hn₀,
      fun n hn => ?_⟩
    obtain ⟨P, hCanon, hc, hp, hConclusion, _, hP, hL⟩ := hData n hn
    exact ⟨P, hCanon, hc, hp, hConclusion, hP, hL⟩
  · obtain ⟨Klengths, hPrep⟩ := hPrep
    refine ⟨Klengths, fun t ht ε hε => ?_⟩
    let r := Nat.clog 2 (t + 1)
    let jStar := leastStage t ε hε
    let α := DepirT.storageExponent r jStar
    obtain ⟨Kprep, Kaddr, KsmallLengths, hPrep⟩ := hPrep ht hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_tree_range ht hε)
    let n₀ := max 2 N
    have hTail n (hn : n₀ ≤ n) := hN n ((le_max_right 2 N).trans hn)
    refine ⟨α, DepirT.commCoefficient r jStar, (t + 1 : ℕ) * (2 : ℝ) ^ α, 2,
      Kprep, Kaddr, KsmallLengths, jStar, n₀, least_timing_stage t ε hε, le_max_left ..,
      fun n hn => (hTail n hn).2, ?_⟩
    intro fallback hFallback
    obtain ⟨rP, rL, pP, pL, hPL⟩ := hPrep fallback hFallback
    refine ⟨rP, rL, pP, pL, fun n hn => ?_⟩
    let S := timedTreeFamily small ht hε fallback hFallback hn
    obtain ⟨hFollows, hCorrect, hPrivate⟩ :=
      timedTreeFamily_spec hMask hCanonical small ht hε fallback hFallback hn
    obtain ⟨hP, hL⟩ := hPL n hn
    exact ⟨S.1, S.2, hFollows, hCorrect, hPrivate,
      fun h => timedTreeFamily_conclusion hcounts small ht hε fallback hFallback hn
        (hTail n h).1 (hTail n h).2, hP, hL⟩

theorem direct_time_of_programs (hTwo : Statements.lem_depir_no_prep_time)
    (hMask : Statements.lem_joint_mask) (hcounts : Statements.lem_depir_counts)
    (hCanonical : TreeCanonical) (small : SmallTreeConstructor)
    (hPrep : ∃ Klengths : ℝ, ∀ {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε),
      TimedTreePrepPrograms small Klengths ht hε)
    (hDirect : ∀ {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε),
      TimedTreeDirectPrograms small ht hε) : Statements.lem_depir_no_prep_t_time := by
  refine ⟨hTwo, ?_⟩
  obtain ⟨Klengths, hPrep⟩ := hPrep
  refine ⟨Klengths, fun t ht ε hε => ?_⟩
  let r := Nat.clog 2 (t + 1)
  let jStar := leastStage t ε hε
  let α := DepirT.storageExponent r jStar
  obtain ⟨Kprep, Kaddr, KsmallLengths, hPrep⟩ := hPrep ht hε
  obtain ⟨Kserver, KdirectAddr, hDirect⟩ := hDirect ht hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_tree_range ht hε)
  let n₀ := max 2 N
  have hTail n (hn : n₀ ≤ n) := hN n ((le_max_right 2 N).trans hn)
  refine ⟨α, DepirT.commCoefficient r jStar, (t + 1 : ℕ) * (2 : ℝ) ^ α, 2,
    Kserver, KdirectAddr, Kprep, Kaddr, KsmallLengths, jStar, n₀, least_timing_stage t ε hε,
    le_max_left .., fun n hn => (hTail n hn).2, ?_⟩
  intro fallback hFallback
  obtain ⟨rS, pS, hS⟩ := hDirect fallback hFallback
  obtain ⟨rP, rL, pP, pL, hPL⟩ := hPrep fallback hFallback
  refine ⟨rS, rP, rL, pS, pP, pL, fun n hn => ?_⟩
  let S := timedTreeFamily small ht hε fallback hFallback hn
  obtain ⟨hFollows, hCorrect, hPrivate⟩ :=
    timedTreeFamily_spec hMask hCanonical small ht hε fallback hFallback hn
  obtain ⟨hP, hL⟩ := hPL n hn
  exact ⟨S.1, S.2, hFollows, hCorrect, hPrivate,
    fun h => timedTreeFamily_conclusion hcounts small ht hε fallback hFallback hn
      (hTail n h).1 (hTail n h).2, hS n hn, hP, hL⟩

end DesignPIR.Lib.RTreeTime
