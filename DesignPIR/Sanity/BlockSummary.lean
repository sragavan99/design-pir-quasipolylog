import DesignPIR.Defs.BlockSummary
import DesignPIR.Lib.BooleanCube.Coefficients
import DesignPIR.Lib.LoglogServers.CubeDegree
import DesignPIR.Proofs.lem_seed_design

/-! # Examples for block summaries and tabulated answers -/

namespace DesignPIR.Sanity

open Finset

/-- At stage two, the summary length uses the square of the alphabet size. -/
example : summaryLength 2 3 = 6912 ∧ summaryLength 2 2 = 3072 := by decide

/-- At stages two and one there are two blocks and the word count uses the full alphabet
size raised to ten. -/
example : tabulationPairBound 2 1 3 = 2 ^ 880 * 3 ^ 10 ∧
    tabulationPairBound 2 1 2 = 2 ^ 880 * 2 ^ 10 := by
  have hLabels : truncationConstant 1 * truncationBlocks 2 1 = 880 := by decide
  have hWords : (2 * 1 + 3) * truncationBlocks 2 1 = 10 := by decide
  simp only [tabulationPairBound, hLabels, hWords, and_self]

/-- The block is ordered as positions `2, 0`. The shared word fixes positions `1, 2`,
so only the first block letter is constrained. -/
example :
    let φ : Fin 2 → Fin 3 := fun p => if p = 0 then 2 else 0
    let γ : ({1, 2} : Finset (Fin 3)) → Bool := fun p => decide (p.val = 2)
    wordConsistent φ γ ![true, false] ∧ wordConsistent φ γ ![true, true] ∧
      ¬ wordConsistent φ γ ![false, true] := by
  dsimp only
  constructor
  · intro p hp
    fin_cases p
    · rfl
    · exact False.elim ((by decide : ¬ (0 : Fin 3) ∈ ({1, 2} : Finset (Fin 3))) hp)
  constructor
  · intro p hp
    fin_cases p
    · rfl
    · exact False.elim ((by decide : ¬ (0 : Fin 3) ∈ ({1, 2} : Finset (Fin 3))) hp)
  · intro h
    have he : false = true := h 0 (by decide)
    cases he

private def summaryDictionary : Finset (Finset (Fin 2)) := {{1}}

private def summaryTableCoordinate (γ : Bool) : TableCoordinate Bool summaryDictionary :=
  ⟨⟨{1}, by decide⟩, fun _ => γ⟩

private def productSummary : BlockSummary Bool (Fin 1) summaryDictionary 2 where
  summarize := LinearMap.pi fun i => LinearMap.proj (summaryTableCoordinate (decide (i = 1)))
  evaluate h σ := if σ 0 then h 0 * h 1 else 0

private def productFactor (Y : TableFamily Bool summaryDictionary) (_z : Fin 2 → Bool) : F2 :=
  Y (summaryTableCoordinate false) * Y (summaryTableCoordinate true)

/-- A valid summary copies two table bits and, on the consistent word, multiplies them.
The product has degree two, so decreasing the cap to one makes it invalid. -/
example :
    let φ : Fin 1 → Fin 2 := fun _ => 1
    let γ : ({1} : Finset (Fin 2)) → Bool := fun _ => true
    productSummary.Valid φ γ productFactor 2 ∧ ¬ productSummary.Valid φ γ productFactor 1 := by
  dsimp only
  have hCard : Fintype.card (TableCoordinate Bool summaryDictionary) = 2 := by decide
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro Y z hz
      have hLetter : z 1 = true := congrFun hz ⟨1, by decide⟩
      simp [productSummary, productFactor, Function.comp_def, hLetter]
    · intro h σ hσ
      cases hLetter : σ 0
      · simp [productSummary, hLetter]
      · exfalso
        exact hσ (fun p _ => by simpa [Subsingleton.elim p (0 : Fin 1)] using hLetter)
    · intro σ
      rw [cubeDeg, Finset.sup_le_iff]
      intro R _
      have hSize : R.card ≤ 2 := by simpa [hCard] using R.card_le_univ
      exact_mod_cast hSize
  · intro h
    let g : TableFamily Bool summaryDictionary → F2 :=
      fun Y => productSummary.evaluate (productSummary.summarize Y) (fun _ => true)
    let c₀ := summaryTableCoordinate false
    let c₁ := summaryTableCoordinate true
    have hDistinct : c₀ ≠ c₁ := by decide
    have hDomain : (univ : Finset (TableCoordinate Bool summaryDictionary)) = {c₀, c₁} := by
      symm
      apply Finset.eq_univ_of_card
      simp [hCard, hDistinct]
    have hg : g = cubeMono univ := by
      funext Y
      rw [hDomain]
      simp [g, c₀, c₁, productSummary, cubeMono, Finset.prod_insert, hDistinct]
    have hCoeff : cubeCoeff g univ = 1 := by
      simp [hg, Lib.BooleanCube.cubeCoeff_cubeMono]
    have hMem : (univ : Finset (TableCoordinate Bool summaryDictionary)) ∈
        univ.filter (fun R => cubeCoeff g R ≠ 0) := by simp [hCoeff]
    have hLower : ((2 : ℕ) : WithBot ℕ) ≤ cubeDeg g := by
      unfold cubeDeg
      simpa [hCard] using Finset.le_sup (f := fun R => (R.card : WithBot ℕ)) hMem
    have hImpossible : ((2 : ℕ) : WithBot ℕ) ≤ (1 : WithBot ℕ) :=
      le_trans hLower (h.2.2 (fun _ => true))
    exact (by decide : ¬ ((2 : ℕ) : WithBot ℕ) ≤ (1 : WithBot ℕ)) hImpossible

/-- Vanishing on inconsistent words must hold even at a string outside the range of the
summary map. The all-zero map never produces the one-bit string used here. -/
example :
    let S : BlockSummary Bool (Fin 1) summaryDictionary 1 :=
      ⟨0, fun h σ => if σ 0 then 0 else h 0⟩
    ¬ S.Valid (fun _ => 1) (shared := {1}) (fun _ => true) (fun _ _ => 0) 0 := by
  dsimp only
  intro h
  have hZero := h.2.1 1 (fun _ => false) (by
    intro hc
    have he : false = true := hc 0 (by decide)
    cases he)
  exact one_ne_zero hZero

private def tabulationTestPath : TruncationPath 1 0 where
  answerSet := ({0} : Finset (Fin 3))
  sharedPositions := ({0, 1} : Finset (Fin 3))
  terminalEmbedding ν :=
    ⟨fun _ => if ν.val = 0 then (1 : Fin 3) else (2 : Fin 3),
      fun (a b : Fin 1) _ => Subsingleton.elim a b⟩
  terminalAnswerSet := fun _ => ∅

private def tabulationTestLabels : TruncationLabels 1 0 := ⟨1, fun _ => tabulationTestPath⟩

private theorem tabulationTestPath_valid : tabulationTestPath.Valid := by
  refine ⟨by decide, by decide, by decide, ?_, by decide⟩
  change ∀ (ν ν' : Fin 2), ν ≠ ν' →
    Disjoint (tabulationTestPath.terminalBlock ν) (tabulationTestPath.terminalBlock ν')
  intro ν ν' hne
  fin_cases ν <;> fin_cases ν'
  · exact (hne rfl).elim
  · rw [Finset.disjoint_iff_inter_eq_empty]
    decide
  · rw [Finset.disjoint_iff_inter_eq_empty]
    decide
  · exact (hne rfl).elim

private theorem tabulationTestLabels_valid : tabulationTestLabels.Valid :=
  ⟨Nat.one_le_two_pow, fun _ => tabulationTestPath_valid⟩

private def tabulationTestPair (a b : Bool) : TabulationPair Bool tabulationTestLabels :=
  ⟨(0 : Fin 1), fun i => if i.val.val = 0 then a else b⟩

/-- One path with two shared positions has four pairs. The answer receives just the first
letter, so two pairs whose second letters differ go to the same coordinate. -/
example : Fintype.card (TabulationPair Bool tabulationTestLabels) = 4 ∧
    tabulationCoordinate tabulationTestLabels_valid (tabulationTestPair true true) =
      tabulationCoordinate tabulationTestLabels_valid (tabulationTestPair true false) ∧
    tabulationCoordinate tabulationTestLabels_valid (tabulationTestPair true true) ≠
      tabulationCoordinate tabulationTestLabels_valid (tabulationTestPair false true) := by
  refine ⟨by decide, Sigma.ext rfl (heq_of_eq ?_), ?_⟩
  · funext i
    have hi : (i.val : Fin 3) ∈ ({0} : Finset (Fin 3)) := i.property
    have hi0 := Finset.mem_singleton.mp hi
    change (if i.val.val = 0 then true else true) = (if i.val.val = 0 then true else false)
    simp [hi0]
  · intro h
    have hLetters := (Sigma.ext_iff.mp h).2
    let i : ({0} : Finset (Fin 3)) := ⟨0, by simp⟩
    have hFalse : true = false := congrFun (eq_of_heq hLetters) i
    cases hFalse

private def tabulationTestQueryCoordinate (γ : Bool) :
    TableCoordinate Bool (lagrangeQueryDictionary 1) :=
  ⟨⟨({0} : Finset (Fin 3)), by
    change ({0} : Finset (Fin 3)) ∈ univ.filter (fun u : Finset (Fin 3) => u.card ≤ lagrangeQueryCap 1)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩, fun _ => γ⟩

private def tabulationTestSummaries : BlockSummaryFamily Bool tabulationTestLabels :=
  fun _ ν =>
    { summarize := LinearMap.pi fun _ =>
        LinearMap.proj (tabulationTestQueryCoordinate (decide (ν.val = 0)))
      evaluate := fun h σ => if σ (0 : Fin 1) then h (0 : Fin 16) else 0 }

/-- The read keeps its pair and follows both block summaries. A query with only the
`true` table bit set has different summaries for its two blocks. -/
example :
    let p := tabulationTestPair true true
    let Y : TableFamily Bool (lagrangeQueryDictionary 1) :=
      fun c => if c = tabulationTestQueryCoordinate true then 1 else 0
    (tabulationReadAddress tabulationTestSummaries Y p).1 = p ∧
    (tabulationReadAddress tabulationTestSummaries Y p).2 (0 : Fin 2) (0 : Fin 16) = 1 ∧
    (tabulationReadAddress tabulationTestSummaries Y p).2 (1 : Fin 2) (0 : Fin 16) = 0 ∧
    (tabulationReadAddress tabulationTestSummaries 0 p).2 (0 : Fin 2) (0 : Fin 16) = 0 := by
  decide

/-- The stored bit for the two all-ones summaries selects the record whose terminal
positions are both `true`. Changing either the shared word or the second summary kills it. -/
example :
    let ξ : (Fin 3 → Bool) → F2 := fun z => if z 0 then 1 else 0
    tabulatedDatabase tabulationTestSummaries ξ (tabulationTestPair true true, fun _ _ => 1) = 1 ∧
    tabulatedDatabase tabulationTestSummaries ξ (tabulationTestPair true false, fun _ _ => 1) = 0 ∧
    tabulatedDatabase tabulationTestSummaries ξ
      (tabulationTestPair true true, fun ν _ => if ν.val = 0 then 1 else 0) = 0 := by
  decide

/-- The shared word still fixes position zero, which lies outside both terminal blocks.
The only nonzero record has a false letter at that position. -/
example :
    let ξ : (Fin 3 → Bool) → F2 :=
      fun z => if z 0 = false ∧ z 1 = true ∧ z 2 = true then 1 else 0
    tabulatedDatabase tabulationTestSummaries ξ (tabulationTestPair true true, fun _ _ => 1) = 0 ∧
    tabulatedDatabase tabulationTestSummaries ξ (tabulationTestPair false true, fun _ _ => 1) = 1 := by
  decide

/-- The first evaluator requires a true terminal letter and the second a false one.
The only nonzero record contributes when the evaluators receive their designated words. -/
example :
    let S : BlockSummaryFamily Bool tabulationTestLabels := fun p ν =>
      { tabulationTestSummaries p ν with
        evaluate := fun h σ =>
          if σ (0 : Fin 1) = decide (ν.val = 0) then h (0 : Fin 16) else 0 }
    let ξ : (Fin 3 → Bool) → F2 :=
      fun z => if z 0 = true ∧ z 1 = true ∧ z 2 = false then 1 else 0
    tabulatedDatabase S ξ (tabulationTestPair true true, fun _ _ => 1) = 1 := by
  decide

/-- Both records in the shared-word fiber contribute one when all entries and evaluations
are one. The contributions cancel in the stored bit. -/
example :
    let S : BlockSummaryFamily Bool tabulationTestLabels := fun _ _ => ⟨0, fun _ _ => 1⟩
    tabulatedDatabase S (fun _ => 1) (tabulationTestPair true true, fun _ _ => 1) = 0 := by
  decide

private noncomputable def zeroTruncationData : TruncationData tabulationTestLabels :=
  ⟨fun _ _ => 0, fun _ _ => 0⟩

private noncomputable def guardedSummaries (value : F2) : BlockSummaryFamily Bool tabulationTestLabels := by
  classical
  exact fun p ν => ⟨0, fun _ σ =>
    if wordConsistent ((tabulationTestLabels.path p.1).terminalEmbedding ν) p.2 σ then value else 0⟩

/-- Zero evaluations are valid for zero terminal functionals. An evaluation that is one
on consistent words fails the factor identity despite vanishing on inconsistent words. -/
example : (guardedSummaries 0).Valid zeroTruncationData ∧
    ¬ (guardedSummaries 1).Valid zeroTruncationData := by
  constructor
  · intro p ν
    simp [BlockSummary.Valid, guardedSummaries, zeroTruncationData, cubeDeg, cubeCoeff]
  · intro h
    have hFactor := (h (tabulationTestPair true true) (0 : Fin 2)).1 0 (fun _ => true) (by
      funext p
      simp [tabulationTestPair])
    simp [guardedSummaries, zeroTruncationData, wordConsistent, tabulationTestPair] at hFactor

private noncomputable def testSummaryLayout (jStar : ℕ)
    (h : Fintype.card (TableCoordinate Bool (lagrangeQueryDictionary jStar) × Fin (stageFieldDegree jStar)) ≤
      summaryLength jStar (Fintype.card Bool)) : BlockSummaryLayout Bool jStar :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb h)

private noncomputable def basisTestLayout : BlockSummaryLayout Bool 1 :=
  testSummaryLayout 1 (by decide)

private def basisTestIndex : Fin (stageFieldDegree 1) := (1 : Fin 8)

private noncomputable def basisTestBits : Bits (summaryLength 1 (Fintype.card Bool)) :=
  fun i => if i = basisTestLayout (tabulationTestQueryCoordinate true, basisTestIndex) then 1 else 0

private def basisTestPosition (i : Fin 3) : Fin (lagrangeWidth 1) := Fin.cast rfl i

/-- One set-and-word slot carries a nonconstant basis vector. Changing the word reads zero.
An off-cap set reads zero even from a string whose slots are all one. -/
example :
    basisTestLayout.entries basisTestBits (fun _ => true) {basisTestPosition 0} =
      stageFieldBasis 1 basisTestIndex ∧
    basisTestLayout.entries basisTestBits (fun _ => false) {basisTestPosition 0} = 0 ∧
    basisTestLayout.entries 1 (fun _ => true) {basisTestPosition 0, basisTestPosition 1} = 0 := by
  have hTrue : basisTestLayout.read basisTestBits (tabulationTestQueryCoordinate true) =
      stageFieldBasis 1 basisTestIndex := by
    apply (stageFieldBasis 1).equivFun.injective
    rw [BlockSummaryLayout.read, LinearEquiv.apply_symm_apply]
    funext i
    rw [Module.Basis.equivFun_self, basisTestBits]
    by_cases hi : i = basisTestIndex
    · subst i
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · have hSlot : basisTestLayout (tabulationTestQueryCoordinate true, i) ≠
          basisTestLayout (tabulationTestQueryCoordinate true, basisTestIndex) :=
        fun h => hi (congrArg Prod.snd (basisTestLayout.injective h))
      rw [ite_eq_right hSlot, ite_eq_right (Ne.symm hi)]
  have hFalse : basisTestLayout.read basisTestBits (tabulationTestQueryCoordinate false) = 0 := by
    have hDistinct : tabulationTestQueryCoordinate false ≠ tabulationTestQueryCoordinate true := by decide
    apply (stageFieldBasis 1).equivFun.injective
    rw [BlockSummaryLayout.read, LinearEquiv.apply_symm_apply, map_zero]
    funext i
    have hSlot : basisTestLayout (tabulationTestQueryCoordinate false, i) ≠
        basisTestLayout (tabulationTestQueryCoordinate true, basisTestIndex) :=
      fun h => hDistinct (congrArg Prod.fst (basisTestLayout.injective h))
    rw [basisTestBits, ite_eq_right hSlot]
    rfl
  have hSingle : {basisTestPosition 0} ∈ lagrangeQueryDictionary 1 :=
    (tabulationTestQueryCoordinate true).1.property
  have hPair : {basisTestPosition 0, basisTestPosition 1} ∉ lagrangeQueryDictionary 1 := by
    change ({0, 1} : Finset (Fin 3)) ∉ univ.filter (fun u : Finset (Fin 3) => u.card ≤ lagrangeQueryCap 1)
    decide
  refine ⟨?_, ?_, ?_⟩
  · simp only [BlockSummaryLayout.entries]
    rw [dite_eq_left hSingle]
    exact hTrue
  · simp only [BlockSummaryLayout.entries]
    rw [dite_eq_left hSingle]
    exact hFalse
  · simp only [BlockSummaryLayout.entries]
    rw [dite_eq_right hPair]

/-- The zero truncation maps and functionals admit the padded layout with zero summaries
and zero evaluations. -/
example : (guardedSummaries 0).HasEntryLayout zeroTruncationData := by
  refine ⟨testSummaryLayout 0 (by decide), ?_⟩
  intro p ν
  refine ⟨?_, fun _ _ _ _ => rfl, fun _ _ _ => rfl, ?_⟩
  · intro c i Y z _ _
    change 0 = (stageFieldBasis 0).coord i 0
    rw [map_zero]
  · simp [guardedSummaries, zeroTruncationData]

private noncomputable def offImageSummaries : BlockSummaryFamily Bool tabulationTestLabels := by
  classical
  exact fun p ν => ⟨0, fun h σ =>
    if wordConsistent ((tabulationTestLabels.path p.1).terminalEmbedding ν) p.2 σ then
      h (0 : Fin 16)
    else 0⟩

/-- These summaries satisfy all three extensional conditions. At a consistent block word
they give an incorrect evaluation on an all-one string, which the zero summary map never yields. -/
example : offImageSummaries.Valid zeroTruncationData ∧
    ¬ offImageSummaries.HasEntryLayout zeroTruncationData := by
  constructor
  · intro p ν
    have hSummary (Y : TableFamily Bool (lagrangeQueryDictionary 1)) :
        (offImageSummaries p ν).summarize Y = 0 := rfl
    refine ⟨?_, ?_, ?_⟩
    · intro Y z _
      rw [hSummary]
      simp only [offImageSummaries, zeroTruncationData, LinearMap.zero_apply]
      split <;> rfl
    · intro h σ hs
      simp [offImageSummaries, hs]
    · intro σ
      have hZero : (fun Y => (offImageSummaries p ν).evaluate ((offImageSummaries p ν).summarize Y) σ) =
          fun _ => 0 := by
        funext Y
        rw [hSummary]
        simp only [offImageSummaries]
        split <;> rfl
      rw [hZero]
      simp [cubeDeg, cubeCoeff]
  · rintro ⟨layout, h⟩
    have hOne := (h (tabulationTestPair true true) (0 : Fin 2)).2.2.2 1 (fun _ => true)
    simp [offImageSummaries, zeroTruncationData, wordConsistent, tabulationTestPair] at hOne
    exact one_ne_zero hOne

private noncomputable def summaryWithBitAt (atIndex : Fin (summaryLength 0 (Fintype.card Bool))) :
    BlockSummaryFamily Bool tabulationTestLabels := by
  classical
  exact fun p ν => ⟨LinearMap.pi fun i =>
    if p = tabulationTestPair false false ∧ ν.val = 0 ∧ i = atIndex then
      LinearMap.proj (tabulationTestQueryCoordinate true)
    else 0, fun _ _ => 0⟩

private theorem summary_with_bit_at_invalid (atIndex : Fin (summaryLength 0 (Fintype.card Bool))) :
    ¬ (summaryWithBitAt atIndex).HasEntryLayout zeroTruncationData := by
  rintro ⟨layout, h⟩
  let p := tabulationTestPair false false
  let ν : Fin (truncationBlocks 1 0) := (0 : Fin 2)
  let φ := (tabulationTestLabels.path p.1).terminalEmbedding ν
  have hBit : (summaryWithBitAt atIndex p ν).summarize 1 atIndex = 1 := by
    have hEnabled : p = tabulationTestPair false false ∧ ν.val = 0 ∧ atIndex = atIndex :=
      ⟨rfl, rfl, rfl⟩
    simp only [summaryWithBitAt]
    rw [LinearMap.pi_apply, ite_eq_left hEnabled]
    rfl
  have hBlock := h p ν
  apply one_ne_zero (hBit.symm.trans ?_)
  by_cases hRange : atIndex ∈ Set.range layout
  · rcases hRange with ⟨⟨c, i⟩, rfl⟩
    by_cases hc : wordConsistent (fun r : (c.1 : Finset (Fin (lagrangeWidth 0))) => φ r) p.2 c.2
    · have hShared : (fun _ : (tabulationTestLabels.path p.1).sharedPositions => false) = p.2 := by
        funext r
        simp [p, tabulationTestPair]
      have hPartial : (fun _ : (c.1 : Finset (Fin (lagrangeWidth 0))) => false) = c.2 := by
        funext r
        have hm : φ r ∈ (tabulationTestLabels.path p.1).sharedPositions := by
          change (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))
          decide
        simpa [p, tabulationTestPair] using (hc r hm).symm
      have hSlot := hBlock.1 c i 1 (fun _ => false) hShared hPartial
      change _ = (stageFieldBasis 0).coord i 0 at hSlot
      rwa [map_zero] at hSlot
    · exact hBlock.2.1 c i 1 hc
  · exact hBlock.2.2.1 1 atIndex hRange

/-- In the twelve-slot layout followed by four padding bits, these errors write one into
padding, a slot for the empty word, and a slot for a `true` letter on a shared `false` position. -/
example :
    let layout := testSummaryLayout 0 (by decide)
    let empty : TableCoordinate Bool (lagrangeQueryDictionary 0) :=
      ⟨⟨∅, by
        change (∅ : Finset (Fin 1)) ∈ univ.filter (fun u : Finset (Fin 1) => u.card ≤ lagrangeQueryCap 0)
        decide⟩, fun _ => false⟩
    let inconsistent : TableCoordinate Bool (lagrangeQueryDictionary 0) :=
      ⟨⟨({0} : Finset (Fin 1)), by
        change ({0} : Finset (Fin 1)) ∈ univ.filter (fun u : Finset (Fin 1) => u.card ≤ lagrangeQueryCap 0)
        decide⟩, fun _ => true⟩
    ¬ (summaryWithBitAt (15 : Fin 16)).HasEntryLayout zeroTruncationData ∧
    ¬ (summaryWithBitAt (layout (empty, (0 : Fin 4)))).HasEntryLayout zeroTruncationData ∧
    ¬ (summaryWithBitAt (layout (inconsistent, (0 : Fin 4)))).HasEntryLayout zeroTruncationData := by
  exact ⟨summary_with_bit_at_invalid _, summary_with_bit_at_invalid _, summary_with_bit_at_invalid _⟩

/-! ## Non-zero data, a three-letter capacity, an in-range path

A block-summary family with non-zero truncation data is valid and has the entry layout, and fails
both when two blocks swap their maps or their functionals; the three-letter alphabet at `jStar = 1`
has room for its summaries; a path at `(j, jStar) = (2, 1)` has valid labels and at most
`tabulationPairBound` pairs. -/

/-! ### Family-level checks with non-zero truncation data -/

/-- The seed coefficient at the empty answer set reads the entry at the full position set. -/
private theorem nz_seed_eval {R : Type} [CommSemiring R]
    (y : EntryVector R (Fin (lagrangeWidth 0))) :
    (lagrangeTower 0).evalAnswerCoefficient ∅ y = y univ := by
  have h : (lagrangeTower 0).terms = {(∅, {univ})} :=
    (lem_seed_design (Fin (lagrangeWidth 0)) (by decide)).2.2.2.2
  simp [MLPoly.evalAnswerCoefficient, h, Finset.filter_singleton]

/-- The projection `π₁` returns the bit embedded in the first stage field. -/
private theorem nz_projection_bit (b : F2) :
    stageProjection 1 (algebraMap F2 (StageField 1) b) = b := by
  have hbase : stageFieldBasis 1 ⟨0, by decide⟩ = 1 := by
    simp [stageFieldBasis, galoisBasis]
  have hone : stageProjection 1 (1 : StageField 1) = 1 := by
    rw [← hbase]
    simp [stageProjection]
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hone, smul_eq_mul, mul_one]

/-- Every position set of the seed stage is in its capped query dictionary. -/
private theorem nzQuery_mem : ∀ u : Finset (Fin (lagrangeWidth 0)), u ∈ lagrangeQueryDictionary 0 := by
  decide

/-- The seed stage has a single position. -/
private theorem nz_seed_pos_eq : ∀ a b : Fin (lagrangeWidth 0), a = b := by
  decide

/-- One path with answer set `{0}`, shared positions `{0, 1}` and terminal blocks `{1}`, `{2}`. -/
private def nzPath : TruncationPath 1 0 where
  answerSet := ({0} : Finset (Fin 3))
  sharedPositions := ({0, 1} : Finset (Fin 3))
  terminalEmbedding ν :=
    ⟨fun _ => if ν.val = 0 then (1 : Fin 3) else (2 : Fin 3),
      fun (a b : Fin 1) _ => Subsingleton.elim a b⟩
  terminalAnswerSet := fun _ => ∅

/-- The fixture has one path label. -/
private def nzLabels : TruncationLabels 1 0 := ⟨1, fun _ => nzPath⟩

/-- The seed coefficient at a terminal answer set of the fixture reads the full position set. -/
private theorem nz_terminal_eval {R : Type} [CommSemiring R] (η : Fin nzLabels.count)
    (ν : Fin (truncationBlocks 1 0)) (y : EntryVector R (Fin (lagrangeWidth 0))) :
    (lagrangeTower 0).evalAnswerCoefficient ((nzLabels.path η).terminalAnswerSet ν) y = y univ :=
  nz_seed_eval y

/-- Block `ν` writes its field entry along the basis vector with index `ν`. -/
private def nzIndex (ν : Fin (truncationBlocks 1 0)) : Fin (stageFieldDegree 0) :=
  Fin.castLE (by decide) ν

/-- The map of block `ν` reads the entry at the image of `u` and places its `π₁` bit
on the basis vector `nzIndex ν`. -/
private noncomputable def nzEntryMap (ν : Fin (truncationBlocks 1 0)) :
    EntryVector (StageField 1) (Fin (lagrangeWidth 1)) →ₗ[F2]
      EntryVector (StageField 0) (Fin (lagrangeWidth 0)) :=
  LinearMap.pi fun u => ((stageProjection 1).comp
    (LinearMap.proj (u.image (nzPath.terminalEmbedding ν)))).smulRight
      (stageFieldBasis 0 (nzIndex ν))

/-- On a binary entry vector, block `ν` places the bit at the image of `u` on its basis vector. -/
private theorem nzEntryMap_ofBinary (ν : Fin (truncationBlocks 1 0))
    (y : EntryVector F2 (Fin (lagrangeWidth 1))) (u : Finset (Fin (lagrangeWidth 0))) :
    nzEntryMap ν (EntryVector.ofBinary y) u =
      y (u.image (nzPath.terminalEmbedding ν)) • stageFieldBasis 0 (nzIndex ν) := by
  simp [nzEntryMap, EntryVector.ofBinary, nz_projection_bit]

/-- Truncation data whose block `ν` uses the map of block `m ν` and the functional of
block `f ν`. The intended data are `nzData id id`. -/
private noncomputable def nzData (m f : Fin (truncationBlocks 1 0) → Fin (truncationBlocks 1 0)) :
    TruncationData nzLabels :=
  ⟨fun _ ν => (stageFieldBasis 0).coord (nzIndex (f ν)), fun _ ν => nzEntryMap (m ν)⟩

/-- The factor of `lem:block-summary` for truncation data on the fixture. -/
private noncomputable def nzFactor (d : TruncationData nzLabels) (η : Fin nzLabels.count)
    (ν : Fin (truncationBlocks 1 0)) (Y : TableFamily Bool (lagrangeQueryDictionary 1))
    (z : Fin (lagrangeWidth 1) → Bool) : F2 :=
  d.functional η ν ((lagrangeTower 0).evalAnswerCoefficient ((nzLabels.path η).terminalAnswerSet ν)
    (d.entryMap η ν (EntryVector.ofBinary (tableRead Y z))))

/-- The factor of block `ν` is the table bit at the image of the block, or zero when the
map and the functional come from different blocks. -/
private theorem nzData_factor (m f : Fin (truncationBlocks 1 0) → Fin (truncationBlocks 1 0))
    (η : Fin nzLabels.count) (ν : Fin (truncationBlocks 1 0))
    (Y : TableFamily Bool (lagrangeQueryDictionary 1)) (z : Fin (lagrangeWidth 1) → Bool) :
    nzFactor (nzData m f) η ν Y z =
      tableRead Y z (univ.image (nzPath.terminalEmbedding (m ν))) *
        (if nzIndex (m ν) = nzIndex (f ν) then 1 else 0) := by
  change (stageFieldBasis 0).coord (nzIndex (f ν)) ((lagrangeTower 0).evalAnswerCoefficient
    ((nzLabels.path η).terminalAnswerSet ν) (nzEntryMap (m ν) (EntryVector.ofBinary (tableRead Y z)))) = _
  rw [nz_terminal_eval, nzEntryMap_ofBinary, map_smul, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]

/-- Two records that agree on a set read the same table entry there. -/
private theorem nz_tableRead_congr {U : Finset (Finset (Fin (lagrangeWidth 1)))}
    (Y : TableFamily Bool U) (z z' : Fin (lagrangeWidth 1) → Bool) (u : Finset (Fin (lagrangeWidth 1)))
    (h : ∀ x ∈ u, z x = z' x) : tableRead Y z u = tableRead Y z' u := by
  unfold tableRead
  split_ifs with hu
  · have hw : (fun p : (u : Finset (Fin (lagrangeWidth 1))) => z p) =
        fun p : (u : Finset (Fin (lagrangeWidth 1))) => z' p :=
      funext fun q => h q q.property
    rw [hw]
  · rfl

/-- The slots of the seed stage: a capped table coordinate and a basis index. -/
private abbrev NzSlot := TableCoordinate Bool (lagrangeQueryDictionary 0) × Fin (stageFieldDegree 0)

/-- The twelve field-coordinate slots in the first twelve of the sixteen summary bits. -/
private noncomputable def nzLayout : BlockSummaryLayout Bool 0 :=
  (Fintype.equivFin NzSlot).toEmbedding.trans (Fin.castLEEmb (by decide))

/-- At the seed stage every layout reads the entry at `u` from the slots of `u` and `σ|_u`. -/
private theorem nz_entries (layout : BlockSummaryLayout Bool 0)
    (h : Bits (summaryLength 0 (Fintype.card Bool))) (σ : Fin (lagrangeWidth 0) → Bool)
    (u : Finset (Fin (lagrangeWidth 0))) :
    layout.entries h σ u = (stageFieldBasis 0).equivFun.symm
      fun i => h (layout (⟨⟨u, nzQuery_mem u⟩, fun r => σ r⟩, i)) := by
  rw [BlockSummaryLayout.entries, dite_eq_left (nzQuery_mem u), BlockSummaryLayout.read]

/-- A partial word on a block is consistent with the shared word. -/
private def nzConsistent (γ : nzPath.sharedPositions → Bool) (ν : Fin (truncationBlocks 1 0))
    (c : TableCoordinate Bool (lagrangeQueryDictionary 0)) : Prop :=
  wordConsistent (fun r : (c.1 : Finset (Fin (lagrangeWidth 0))) => nzPath.terminalEmbedding ν r)
    γ c.2

/-- A record extending the shared word and, off the shared positions, the partial word. -/
private noncomputable def nzCompletion (γ : nzPath.sharedPositions → Bool)
    (c : TableCoordinate Bool (lagrangeQueryDictionary 0)) : Fin (lagrangeWidth 1) → Bool := by
  classical
  exact fun x => if hx : x ∈ nzPath.sharedPositions then γ ⟨x, hx⟩
    else if h0 : ∃ r, r ∈ (c.1 : Finset (Fin (lagrangeWidth 0))) then c.2 ⟨h0.choose, h0.choose_spec⟩
    else false

/-- For a consistent partial word, the completed record agrees with the word on the block. -/
private theorem nzCompletion_block (γ : nzPath.sharedPositions → Bool) (ν : Fin (truncationBlocks 1 0))
    (c : TableCoordinate Bool (lagrangeQueryDictionary 0)) (hc : nzConsistent γ ν c)
    (r : (c.1 : Finset (Fin (lagrangeWidth 0)))) :
    nzCompletion γ c (nzPath.terminalEmbedding ν r) = c.2 r := by
  classical
  unfold nzCompletion
  by_cases hx : nzPath.terminalEmbedding ν r ∈ nzPath.sharedPositions
  · rw [dite_eq_left hx]
    exact (hc r hx).symm
  · have h0 : ∃ r', r' ∈ (c.1 : Finset (Fin (lagrangeWidth 0))) := ⟨r, r.property⟩
    rw [dite_eq_right hx, dite_eq_left h0]
    exact congrArg c.2 (Subtype.ext (nz_seed_pos_eq _ _))

open Classical in
/-- The value of one field-coordinate slot, computed at the completed record. -/
private noncomputable def nzSlotMap (γ : nzPath.sharedPositions → Bool)
    (ν : Fin (truncationBlocks 1 0)) (x : NzSlot) :
    TableFamily Bool (lagrangeQueryDictionary 1) →ₗ[F2] F2 :=
  if nzConsistent γ ν x.1 then
    { toFun := fun Y => (stageFieldBasis 0).coord x.2
        (nzEntryMap ν (EntryVector.ofBinary (tableRead Y (nzCompletion γ x.1))) x.1.1)
      map_add' := fun Y Y' => by
        rw [nzEntryMap_ofBinary, nzEntryMap_ofBinary, nzEntryMap_ofBinary, ← map_add, ← add_smul]
        congr 2
        unfold tableRead
        split_ifs <;> simp
      map_smul' := fun a Y => by
        simp only [nzEntryMap_ofBinary, map_smul, smul_eq_mul, RingHom.id_apply]
        rw [← mul_assoc]
        congr 1
        unfold tableRead
        split_ifs <;> simp }
  else 0

/-- A consistent slot reads the coordinate of the mapped entry at the completed record. -/
private theorem nzSlotMap_pos (γ : nzPath.sharedPositions → Bool) (ν : Fin (truncationBlocks 1 0))
    (x : NzSlot) (hx : nzConsistent γ ν x.1) (Y : TableFamily Bool (lagrangeQueryDictionary 1)) :
    nzSlotMap γ ν x Y = (stageFieldBasis 0).coord x.2
      (nzEntryMap ν (EntryVector.ofBinary (tableRead Y (nzCompletion γ x.1))) x.1.1) := by
  classical
  unfold nzSlotMap
  rw [ite_eq_left hx]
  rfl

/-- An inconsistent slot is zero. -/
private theorem nzSlotMap_neg (γ : nzPath.sharedPositions → Bool) (ν : Fin (truncationBlocks 1 0))
    (x : NzSlot) (hx : ¬ nzConsistent γ ν x.1) (Y : TableFamily Bool (lagrangeQueryDictionary 1)) :
    nzSlotMap γ ν x Y = 0 := by
  classical
  unfold nzSlotMap
  rw [ite_eq_right hx]
  rfl

/-- The summary writes each slot value at its layout position and zero in the padding. -/
private noncomputable def nzSummarize (γ : nzPath.sharedPositions → Bool)
    (ν : Fin (truncationBlocks 1 0)) :
    TableFamily Bool (lagrangeQueryDictionary 1) →ₗ[F2] Bits (summaryLength 0 (Fintype.card Bool)) :=
  LinearMap.pi fun s => ∑ x, if nzLayout x = s then nzSlotMap γ ν x else 0

/-- The summary bit at the slot of `x` is the value of `x`. -/
private theorem nzSummarize_layout (γ : nzPath.sharedPositions → Bool)
    (ν : Fin (truncationBlocks 1 0)) (Y : TableFamily Bool (lagrangeQueryDictionary 1))
    (x : NzSlot) : nzSummarize γ ν Y (nzLayout x) = nzSlotMap γ ν x Y := by
  rw [nzSummarize, LinearMap.pi_apply, LinearMap.sum_apply, Finset.sum_eq_single x]
  · rw [ite_eq_left rfl]
  · intro b _ hb
    rw [ite_eq_right (nzLayout.injective.ne hb)]
    rfl
  · intro hx
    exact (hx (Finset.mem_univ x)).elim

/-- The summary bits outside the layout are zero. -/
private theorem nzSummarize_padding (γ : nzPath.sharedPositions → Bool)
    (ν : Fin (truncationBlocks 1 0)) (Y : TableFamily Bool (lagrangeQueryDictionary 1))
    (s : Fin (summaryLength 0 (Fintype.card Bool))) (hs : s ∉ Set.range nzLayout) :
    nzSummarize γ ν Y s = 0 := by
  rw [nzSummarize, LinearMap.pi_apply, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [ite_eq_right (fun h => hs ⟨x, h⟩)]
  rfl

/-- A consistent slot of the summary holds the stage-zero coordinate of the mapped entry. -/
private theorem nzSummarize_consistent (γ : nzPath.sharedPositions → Bool)
    (ν : Fin (truncationBlocks 1 0)) (c : TableCoordinate Bool (lagrangeQueryDictionary 0))
    (i : Fin (stageFieldDegree 0)) (Y : TableFamily Bool (lagrangeQueryDictionary 1))
    (z : Fin (lagrangeWidth 1) → Bool) (hz : (fun r : nzPath.sharedPositions => z r) = γ)
    (hc : (fun r : (c.1 : Finset (Fin (lagrangeWidth 0))) => z (nzPath.terminalEmbedding ν r)) = c.2) :
    nzSummarize γ ν Y (nzLayout (c, i)) =
      (stageFieldBasis 0).coord i (nzEntryMap ν (EntryVector.ofBinary (tableRead Y z)) c.1) := by
  have hcons : nzConsistent γ ν c := fun r hr => by
    rw [← hc, ← hz]
  rw [nzSummarize_layout, nzSlotMap_pos γ ν (c, i) hcons, nzEntryMap_ofBinary, nzEntryMap_ofBinary]
  congr 2
  refine nz_tableRead_congr Y _ _ _ fun x hx => ?_
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
  rw [nzCompletion_block γ ν c hcons ⟨r, hr⟩]
  exact (congrFun hc ⟨r, hr⟩).symm

/-- An inconsistent slot of the summary is zero. -/
private theorem nzSummarize_inconsistent (γ : nzPath.sharedPositions → Bool)
    (ν : Fin (truncationBlocks 1 0)) (c : TableCoordinate Bool (lagrangeQueryDictionary 0))
    (i : Fin (stageFieldDegree 0)) (Y : TableFamily Bool (lagrangeQueryDictionary 1))
    (hc : ¬ nzConsistent γ ν c) : nzSummarize γ ν Y (nzLayout (c, i)) = 0 := by
  rw [nzSummarize_layout, nzSlotMap_neg γ ν (c, i) hc]

open Classical in
/-- The evaluation reads the field entries of a consistent block word from the layout. -/
private noncomputable def nzEvaluate (η : Fin nzLabels.count)
    (γ : (nzLabels.path η).sharedPositions → Bool) (ν : Fin (truncationBlocks 1 0))
    (h : Bits (summaryLength 0 (Fintype.card Bool))) (σ : Fin (lagrangeWidth 0) → Bool) : F2 :=
  if wordConsistent ((nzLabels.path η).terminalEmbedding ν) γ σ then
    (nzData id id).functional η ν ((lagrangeTower 0).evalAnswerCoefficient
      ((nzLabels.path η).terminalAnswerSet ν) (nzLayout.entries h σ))
  else 0

/-- The summaries of the proof of `lem:block-summary` for the non-zero data. -/
private noncomputable def nzSummaries : BlockSummaryFamily Bool nzLabels :=
  fun p ν => ⟨nzSummarize p.2 ν, nzEvaluate p.1 p.2 ν⟩

/-- The non-zero summaries have the common field-coordinate layout. -/
private theorem nzSummaries_layout : nzSummaries.HasEntryLayout (nzData id id) := by
  refine ⟨nzLayout, fun p ν => ?_⟩
  dsimp only
  refine ⟨fun c i Y z hz hc => ?_, fun c i Y hc => ?_, fun Y s hs => ?_, fun h σ => rfl⟩
  · exact nzSummarize_consistent p.2 ν c i Y z hz hc
  · exact nzSummarize_inconsistent p.2 ν c i Y hc
  · exact nzSummarize_padding p.2 ν Y s hs

/-- At stage zero every partial word is capped, so any summary family with the layout
evaluates each fibre record to the factor of its truncation data. -/
private theorem nz_layout_factor (d : TruncationData nzLabels) (S : BlockSummaryFamily Bool nzLabels)
    (hS : S.HasEntryLayout d) (p : TabulationPair Bool nzLabels) (ν : Fin (truncationBlocks 1 0))
    (Y : TableFamily Bool (lagrangeQueryDictionary 1)) (z : Fin (lagrangeWidth 1) → Bool)
    (hz : (fun i : (nzLabels.path p.1).sharedPositions => z i) = p.2) :
    (S p ν).evaluate ((S p ν).summarize Y) (z ∘ (nzLabels.path p.1).terminalEmbedding ν) =
      nzFactor d p.1 ν Y z := by
  classical
  obtain ⟨layout, h⟩ := hS
  obtain ⟨h1, -, -, h4⟩ := h p ν
  have hcons : wordConsistent ((nzLabels.path p.1).terminalEmbedding ν) p.2
      (z ∘ (nzLabels.path p.1).terminalEmbedding ν) :=
    fun r hr => congrFun hz ⟨_, hr⟩
  rw [h4, ite_eq_left hcons, nzFactor]
  congr 2
  funext u
  rw [nz_entries]
  have hslot : (fun i => (S p ν).summarize Y
      (layout (⟨⟨u, nzQuery_mem u⟩, fun r => (z ∘ (nzLabels.path p.1).terminalEmbedding ν) r⟩, i))) =
      (stageFieldBasis 0).equivFun (d.entryMap p.1 ν (EntryVector.ofBinary (tableRead Y z)) u) :=
    funext fun i => h1 _ i Y z hz rfl
  rw [hslot, LinearEquiv.symm_apply_apply]

/-- A linear function on the Boolean cube has degree at most one. -/
private theorem nz_cubeDeg_linear_le {S : Type} [Fintype S] [DecidableEq S]
    (ℓ : (S → F2) →ₗ[F2] F2) : cubeDeg ⇑ℓ ≤ ((1 : ℕ) : WithBot ℕ) := by
  have h : ⇑ℓ = fun x => ∑ s ∈ univ, ℓ (fun j => if s = j then 1 else 0) * cubeMono {s} x := by
    funext x
    rw [LinearMap.pi_apply_eq_sum_univ ℓ x]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [cubeMono, smul_eq_mul, mul_comm]
  rw [h]
  exact Lib.LoglogServers.cubeDeg_sum_mul_le _
    (fun s _ => by simpa using Lib.LoglogServers.cubeDeg_cubeMono_le (S := S) {s})

/-- The non-zero summaries satisfy the extensional conditions of `lem:block-summary`. -/
private theorem nzSummaries_valid : nzSummaries.Valid (nzData id id) := by
  classical
  intro p ν
  refine ⟨fun Y z hz => (nz_layout_factor _ _ nzSummaries_layout p ν Y z hz).symm, ?_, ?_⟩
  · intro h σ hσ
    change nzEvaluate p.1 p.2 ν h σ = 0
    rw [nzEvaluate, ite_eq_right hσ]
  · intro σ
    by_cases hσ : wordConsistent ((nzLabels.path p.1).terminalEmbedding ν) p.2 σ
    · let c : TableCoordinate Bool (lagrangeQueryDictionary 0) :=
        ⟨⟨univ, nzQuery_mem univ⟩, fun r => σ r⟩
      let ℓ : TableFamily Bool (lagrangeQueryDictionary 1) →ₗ[F2] F2 :=
        ((stageFieldBasis 0).coord (nzIndex ν)).comp
          ((stageFieldBasis 0).equivFun.symm.toLinearMap.comp
            ((LinearMap.pi fun i => LinearMap.proj (nzLayout (c, i))).comp (nzSummarize p.2 ν)))
      have hℓ : (fun Y => (nzSummaries p ν).evaluate ((nzSummaries p ν).summarize Y) σ) = ⇑ℓ := by
        funext Y
        change nzEvaluate p.1 p.2 ν (nzSummarize p.2 ν Y) σ = _
        rw [nzEvaluate, ite_eq_left hσ, nz_terminal_eval, nz_entries]
        rfl
      rw [hℓ]
      exact (nz_cubeDeg_linear_le ℓ).trans (by norm_num)
    · have h0 : (fun Y => (nzSummaries p ν).evaluate ((nzSummaries p ν).summarize Y) σ) =
          fun _ => 0 := by
        funext Y
        change nzEvaluate p.1 p.2 ν (nzSummarize p.2 ν Y) σ = 0
        rw [nzEvaluate, ite_eq_right hσ]
      rw [h0]
      exact (Lib.LoglogServers.cubeDeg_const_le 0).trans (by exact_mod_cast Nat.zero_le _)

/-- The pair of the one label and the all-`true` shared word. -/
private def nzPairTrue : TabulationPair Bool nzLabels := ⟨⟨0, by decide⟩, fun _ => true⟩

/-- The first terminal block. -/
private def nzBlock0 : Fin (truncationBlocks 1 0) := ⟨0, by decide⟩

/-- The all-one query table family. -/
private def nzTableOne : TableFamily Bool (lagrangeQueryDictionary 1) := fun _ => 1

/-- The data are non-zero: the first block's factor is one on the all-one table and record. -/
example : nzFactor (nzData id id) nzPairTrue.1 nzBlock0 nzTableOne (fun _ => true) = 1 := by
  rw [nzData_factor]
  decide

/-- With non-zero data, the summaries are valid and have the entry layout. -/
example : nzSummaries.Valid (nzData id id) ∧ nzSummaries.HasEntryLayout (nzData id id) :=
  ⟨nzSummaries_valid, nzSummaries_layout⟩

/-- These summaries are not valid for data in which each block reads the other block's map. -/
example : ¬ nzSummaries.Valid (nzData Fin.rev id) := by
  intro h
  have key : nzFactor (nzData Fin.rev id) nzPairTrue.1 nzBlock0 nzTableOne (fun _ => true) =
      nzFactor (nzData id id) nzPairTrue.1 nzBlock0 nzTableOne (fun _ => true) :=
    ((h nzPairTrue nzBlock0).1 nzTableOne (fun _ => true) rfl).trans
      (nz_layout_factor _ _ nzSummaries_layout nzPairTrue nzBlock0 nzTableOne _ rfl)
  rw [nzData_factor, nzData_factor] at key
  revert key
  decide

/-- These summaries are not valid for data in which each block uses the other block's functional. -/
example : ¬ nzSummaries.Valid (nzData id Fin.rev) := by
  intro h
  have key : nzFactor (nzData id Fin.rev) nzPairTrue.1 nzBlock0 nzTableOne (fun _ => true) =
      nzFactor (nzData id id) nzPairTrue.1 nzBlock0 nzTableOne (fun _ => true) :=
    ((h nzPairTrue nzBlock0).1 nzTableOne (fun _ => true) rfl).trans
      (nz_layout_factor _ _ nzSummaries_layout nzPairTrue nzBlock0 nzTableOne _ rfl)
  rw [nzData_factor, nzData_factor] at key
  revert key
  decide

/-- No layout fits these summaries to data in which each block reads the other block's map. -/
example : ¬ nzSummaries.HasEntryLayout (nzData Fin.rev id) := by
  intro h
  have key := (nz_layout_factor _ _ h nzPairTrue nzBlock0 nzTableOne (fun _ => true) rfl).symm.trans
    (nz_layout_factor _ _ nzSummaries_layout nzPairTrue nzBlock0 nzTableOne (fun _ => true) rfl)
  rw [nzData_factor, nzData_factor] at key
  revert key
  decide

/-- No layout fits these summaries to data in which each block uses the other block's functional. -/
example : ¬ nzSummaries.HasEntryLayout (nzData id Fin.rev) := by
  intro h
  have key := (nz_layout_factor _ _ h nzPairTrue nzBlock0 nzTableOne (fun _ => true) rfl).symm.trans
    (nz_layout_factor _ _ nzSummaries_layout nzPairTrue nzBlock0 nzTableOne (fun _ => true) rfl)
  rw [nzData_factor, nzData_factor] at key
  revert key
  decide

/-! ### Slot capacity for a three-letter alphabet -/

/-- A three-letter alphabet at stage one needs 80 field-coordinate slots out of 96 summary bits. -/
example : Fintype.card (TableCoordinate (Fin 3) (lagrangeQueryDictionary 1) ×
      Fin (stageFieldDegree 1)) = 80 ∧
    summaryLength 1 (Fintype.card (Fin 3)) = 96 := by
  decide

/-- So a slot layout exists for the three-letter alphabet at stage one. -/
example : Nonempty (BlockSummaryLayout (Fin 3) 1) :=
  ⟨(Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by decide))⟩

/-- A summary length with one fewer power of the alphabet size would leave too few slots. -/
example : stageFieldDegree 1 * (lagrangeWidth 1 + 1) ^ lagrangeQueryCap 1 *
      3 ^ (lagrangeQueryCap 1 - 1) <
    Fintype.card (TableCoordinate (Fin 3) (lagrangeQueryDictionary 1) × Fin (stageFieldDegree 1)) := by
  decide

/-! ### Position data inside the lemmas' range -/

/-- One path at stages two and one: answer set `{0}`, shared positions `{0, 1, 4}`, and
terminal blocks `{1, 2, 3}` and `{4, 5, 6}`. -/
private def rangePath : TruncationPath 2 1 where
  answerSet := ({0} : Finset (Fin 7))
  sharedPositions := ({0, 1, 4} : Finset (Fin 7))
  terminalEmbedding ν :=
    ⟨fun i => ⟨i.val + 1 + 3 * ν.val, by
        have hi : i.val < 3 := i.isLt
        have hν : ν.val < 2 := ν.isLt
        show _ < 7
        omega⟩,
      fun a b hab => Fin.ext (by
        have h' := congrArg Fin.val hab
        dsimp only at h'
        omega)⟩
  terminalAnswerSet := fun _ => ∅

/-- The in-range fixture has one path label. -/
private def rangeLabels : TruncationLabels 2 1 := ⟨1, fun _ => rangePath⟩

/-- The in-range path satisfies the position conditions of `prop:truncation`. -/
private theorem rangePath_valid : rangePath.Valid := by
  refine ⟨by decide, by decide, by decide, ?_, by decide⟩
  change ∀ (ν ν' : Fin 2), ν ≠ ν' →
    Disjoint (rangePath.terminalBlock ν) (rangePath.terminalBlock ν')
  intro ν ν' hne
  fin_cases ν <;> fin_cases ν'
  · exact (hne rfl).elim
  · rw [Finset.disjoint_iff_inter_eq_empty]; decide
  · rw [Finset.disjoint_iff_inter_eq_empty]; decide
  · exact (hne rfl).elim

/-- At `jStar = 1 < j = 2` the position data are valid, with 8 pairs under the bound. -/
example : rangeLabels.Valid ∧ Fintype.card (TabulationPair Bool rangeLabels) = 8 ∧
    Fintype.card (TabulationPair Bool rangeLabels) ≤ tabulationPairBound 2 1 2 := by
  have hcard : Fintype.card (TabulationPair Bool rangeLabels) = 8 := by decide
  refine ⟨⟨Nat.one_le_two_pow, fun _ => rangePath_valid⟩, hcard, ?_⟩
  rw [hcard]
  have hpos : 1 ≤ 2 ^ (truncationConstant 1 * truncationBlocks 2 1) := Nat.one_le_two_pow
  have hw : (2 * 1 + 3) * truncationBlocks 2 1 = 10 := by decide
  unfold tabulationPairBound
  rw [hw]
  calc 8 ≤ 1 * 2 ^ 10 := by norm_num
    _ ≤ _ := Nat.mul_le_mul_right _ hpos

end DesignPIR.Sanity
