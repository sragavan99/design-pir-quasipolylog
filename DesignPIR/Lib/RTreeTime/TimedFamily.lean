import DesignPIR.Lib.RTreeTime.Assembly

/-! Use one scheme per database size, with the paper's exact large-branch test. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM TreeBuild RTimingFacts Filter Classical

/-- The chosen dense scheme for a valid small-input design tuple. -/
structure SmallTreeConstructor where
  scheme : ∀ {n t : ℕ} (_ : 2 ≤ n) (_ : 2 ≤ t) (G : TimingSmallTreeDesigns n t),
    G.Admissible → CommonPreprocessedPIRScheme n (t + 1)
  layout : ∀ {n t : ℕ} (_ : 2 ≤ n) (_ : 2 ≤ t) (G : TimingSmallTreeDesigns n t),
    G.Admissible → LeafTableLayout n (t + 1)
  follows : ∀ {n t : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ t) (G : TimingSmallTreeDesigns n t)
    (hG : G.Admissible), (scheme hn ht G hG).FollowsTimingSmallTree (layout hn ht G hG) G
  correct : ∀ {n t : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ t) (G : TimingSmallTreeDesigns n t)
    (hG : G.Admissible), (scheme hn ht G hG).toPIRScheme.Correct (pirTask n)
  privateAgainst : ∀ {n t : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ t) (G : TimingSmallTreeDesigns n t)
    (hG : G.Admissible), (scheme hn ht G hG).toPIRScheme.TPrivate t
  stored_pos : ∀ {n t : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ t) (G : TimingSmallTreeDesigns n t)
    (hG : G.Admissible), 0 < (scheme hn ht G hG).dlen

/-- Use the prescribed masked tree when its three conditions hold and the supplied design
family's dense scheme at the other lengths. -/
noncomputable def timedTreeFamily (small : SmallTreeConstructor) {t : ℕ} (ht : 2 ≤ t)
    {ε : ℝ} (hε : 0 < ε) (fallback : TimingFallbackFamily t)
    (hFallback : fallback.Admissible ε) {n : ℕ} (hn : 2 ≤ n) :
    CommonPreprocessedPIRScheme n (t + 1) × LeafTableLayout n (t + 1) := by
  classical
  let jStar := leastStage t ε hε
  exact if hR : depirTreeRange t ε (firstTreeStage n) jStar then
    (TREE n t jStar hn ht (leastStage_pos t ε hε) hR.1,
      treeLayout n t jStar hn ht (leastStage_pos t ε hε) hR.1)
  else
    let hG := hFallback jStar (least_timing_stage t ε hε) n hn hR
    (small.scheme hn ht (fallback n) hG, small.layout hn ht (fallback n) hG)

theorem timedTreeFamily_large (small : SmallTreeConstructor) {t : ℕ} (ht : 2 ≤ t)
    {ε : ℝ} (hε : 0 < ε) (fallback : TimingFallbackFamily t)
    (hFallback : fallback.Admissible ε) {n : ℕ} (hn : 2 ≤ n)
    (hR : depirTreeRange t ε (firstTreeStage n) (leastStage t ε hε)) :
    timedTreeFamily small ht hε fallback hFallback hn =
      (TREE n t (leastStage t ε hε) hn ht (leastStage_pos t ε hε) hR.1,
        treeLayout n t (leastStage t ε hε) hn ht (leastStage_pos t ε hε) hR.1) := by
  unfold timedTreeFamily
  exact dite_eq_left hR

theorem timedTreeFamily_small (small : SmallTreeConstructor) {t : ℕ} (ht : 2 ≤ t)
    {ε : ℝ} (hε : 0 < ε) (fallback : TimingFallbackFamily t)
    (hFallback : fallback.Admissible ε) {n : ℕ} (hn : 2 ≤ n)
    (hR : ¬ depirTreeRange t ε (firstTreeStage n) (leastStage t ε hε)) :
    let hG := hFallback (leastStage t ε hε) (least_timing_stage t ε hε) n hn hR
    timedTreeFamily small ht hε fallback hFallback hn =
      (small.scheme hn ht (fallback n) hG, small.layout hn ht (fallback n) hG) := by
  unfold timedTreeFamily
  exact dite_eq_right hR

theorem timedTreeFamily_spec (hMask : Statements.lem_joint_mask) (hCanonical : TreeCanonical)
    (small : SmallTreeConstructor) {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε)
    (fallback : TimingFallbackFamily t) (hFallback : fallback.Admissible ε) {n : ℕ} (hn : 2 ≤ n) :
    let S := timedTreeFamily small ht hε fallback hFallback hn
    S.1.FollowsTimedDepirTree S.2 ε (fallback n) ∧ S.1.toPIRScheme.Correct (pirTask n) ∧
      S.1.toPIRScheme.TPrivate t := by
  classical
  dsimp only
  let jStar := leastStage t ε hε
  have hStar := leastStage_pos t ε hε
  have hLeast := least_timing_stage t ε hε
  by_cases hR : depirTreeRange t ε (firstTreeStage n) jStar
  · rw [timedTreeFamily_large small ht hε fallback hFallback hn hR]
    exact ⟨⟨jStar, hLeast, (ite_eq_left hR).symm ▸ hCanonical hn ht hStar hR.1⟩,
      tree_correct hn ht hStar hR.1 hMask, tree_private hn ht hStar hR.1⟩
  · rw [timedTreeFamily_small small ht hε fallback hFallback hn hR]
    let hG := hFallback jStar hLeast n hn hR
    exact ⟨⟨jStar, hLeast, (ite_eq_right hR).symm ▸ small.follows hn ht (fallback n) hG⟩,
      small.correct hn ht (fallback n) hG, small.privateAgainst hn ht (fallback n) hG⟩

theorem timedTreeFamily_conclusion (hcounts : Statements.lem_depir_counts)
    (small : SmallTreeConstructor) {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε)
    (fallback : TimingFallbackFamily t) (hFallback : fallback.Admissible ε) {n : ℕ}
    (hn : 2 ≤ n) (hn₄ : 4 ≤ n)
    (hR : depirTreeRange t ε (firstTreeStage n) (leastStage t ε hε)) :
    let r := Nat.clog 2 (t + 1)
    let jStar := leastStage t ε hε
    let α := DepirT.storageExponent r jStar
    (timedTreeFamily small ht hε fallback hFallback hn).1.DepirTConclusion α ε
      (DepirT.commCoefficient r jStar) ((t + 1 : ℕ) * (2 : ℝ) ^ α) 2 := by
  dsimp only
  rw [timedTreeFamily_large small ht hε fallback hFallback hn hR]
  exact tree_conclusion hn ht (leastStage_pos t ε hε) hR.1 hcounts hn₄ hε
    (least_timing_stage t ε hε).1 hR

/-- The preprocessing and lengths programs at the fixed construction, with the finite
branch's own lengths allowance. The allowances are uniform in the supplied design family. -/
def TimedTreePrepPrograms (small : SmallTreeConstructor) (Klengths : ℝ)
    {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε) : Prop :=
  ∃ (Kprep Kaddr KsmallLengths : ℝ),
    ∀ (fallback : TimingFallbackFamily t) (hFallback : fallback.Admissible ε),
      ∃ (rP rL : ℕ) (pP : Program Basis.standard rP) (pL : Program Basis.standard rL),
        ∀ n (hn : 2 ≤ n),
          let P := (timedTreeFamily small ht hε fallback hFallback hn).1
          let J := firstTreeStage n
          let jStar := leastStage t ε hε
          let B := storedAddressBound n P.dlen Kaddr
          let lengthsTime := if depirTreeRange t ε J jStar then
            Klengths * t * (2 : ℝ) ^ jStar * (J : ℝ) ^ 2 * P.toPIRScheme.comm
          else KsmallLengths
          PrepWithinAddressBound pP P B ⌊Kprep * (P.dlen : ℝ) * Real.logb 2 n⌋₊ ∧
          LengthsWithinAddressBound pL P B ⌊lengthsTime⌋₊

/-- Preprocessing with the finite branch, independently of the lengths routine. -/
def TimedTreePrepOnlyPrograms (small : SmallTreeConstructor)
    {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε) : Prop :=
  ∃ (Kprep Kaddr : ℝ),
    ∀ (fallback : TimingFallbackFamily t) (hFallback : fallback.Admissible ε),
      ∃ (rP : ℕ) (pP : Program Basis.standard rP), ∀ n (hn : 2 ≤ n),
        let P := (timedTreeFamily small ht hε fallback hFallback hn).1
        PrepWithinAddressBound pP P (storedAddressBound n P.dlen Kaddr)
          ⌊Kprep * (P.dlen : ℝ) * Real.logb 2 n⌋₊

/-- The dimensions program with the finite branch, independently of preprocessing. -/
def TimedTreeLengthsOnlyPrograms (small : SmallTreeConstructor) (Klengths : ℝ)
    {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε) : Prop :=
  ∃ (Kaddr KsmallLengths : ℝ),
    ∀ (fallback : TimingFallbackFamily t) (hFallback : fallback.Admissible ε),
      ∃ (rL : ℕ) (pL : Program Basis.standard rL), ∀ n (hn : 2 ≤ n),
        let P := (timedTreeFamily small ht hε fallback hFallback hn).1
        let jStar := leastStage t ε hε
        let J := firstTreeStage n
        LengthsWithinAddressBound pL P (storedAddressBound n P.dlen Kaddr)
          ⌊(if depirTreeRange t ε J jStar then
            Klengths * t * (2 : ℝ) ^ jStar * (J : ℝ) ^ 2 * P.toPIRScheme.comm
          else KsmallLengths)⌋₊

theorem timed_prep_programs_of_parts {small : SmallTreeConstructor}
    {Klengths : ℝ} {t : ℕ} {ht : 2 ≤ t} {ε : ℝ} {hε : 0 < ε}
    (hPrep : TimedTreePrepOnlyPrograms small ht hε)
    (hLengths : TimedTreeLengthsOnlyPrograms small Klengths ht hε) :
    TimedTreePrepPrograms small Klengths ht hε := by
  obtain ⟨Kprep, KpAddr, hP⟩ := hPrep
  obtain ⟨KlAddr, KsmallLengths, hL⟩ := hLengths
  refine ⟨Kprep, max KpAddr KlAddr, KsmallLengths, fun fallback hFallback => ?_⟩
  obtain ⟨rP, pP, hP⟩ := hP fallback hFallback
  obtain ⟨rL, pL, hL⟩ := hL fallback hFallback
  exact ⟨rP, rL, pP, pL, fun n hn =>
    ⟨RAddr.runsWithinAddressBound_mono (hP n hn)
        (storedAddressBound_mono (le_max_left ..)) le_rfl,
      RAddr.runsWithinAddressBound_mono (hL n hn)
        (storedAddressBound_mono (le_max_right ..)) le_rfl⟩⟩

/-- The direct server program with finite branches attached to its linear-memory tree routine. -/
def TimedTreeDirectPrograms (small : SmallTreeConstructor)
    {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε) : Prop :=
  ∃ (Kserver Kaddr : ℝ),
    ∀ (fallback : TimingFallbackFamily t) (hFallback : fallback.Admissible ε),
      ∃ (rS : ℕ) (pS : Program Basis.standard rS), ∀ n (hn : 2 ≤ n),
        let P := (timedTreeFamily small ht hε fallback hFallback hn).1
        ServerFromDBWithinAddressBound pS P ⌊Kaddr * (n : ℝ)⌋₊
          ⌊Kserver * (n : ℝ) ^ (1 + ε)⌋₊

end DesignPIR.Lib.RTreeTime
