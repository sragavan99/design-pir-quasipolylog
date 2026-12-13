import DesignPIR.Defs.DepirTree

/-! # Sanity checks for the fixed-arity and masked server answers -/

namespace DesignPIR.Sanity

open Finset

/-- Padding two distinct entries to arity three places the first entry in the last slot. -/
example : (∀ i, repeatEntries (id : Fin 2 → Fin 2) (by decide) (by decide) i = ![0, 1, 0] i) ∧
    repeatEntries (id : Fin 2 → Fin 2) (d := 3) (by decide) (by decide) 2 ≠ 1 := by
  decide

private def twoEntryMonomial : MLPoly (Fin 1) :=
  monomial univ {∅, univ}

private theorem twoEntryMonomial_terms :
    twoEntryMonomial.terms = {(univ, {∅, univ})} := by
  decide

private theorem twoEntryMonomial_nonempty : ∀ m ∈ twoEntryMonomial.terms, m.2.Nonempty := by
  rw [twoEntryMonomial_terms]
  simp

private theorem twoEntryMonomial_degree : twoEntryMonomial.HasTableDegree 3 := by
  rw [MLPoly.HasTableDegree, twoEntryMonomial_terms]
  decide

/-- The sole term contributes at its own answer set and at the colex tuple
`(∅, {0}, ∅)`. It contributes neither at the other answer set nor at the tuple
with the last entry repeated. -/
example :
    let U : Finset (Finset (Fin 1)) := univ
    let u₀ : U := ⟨∅, mem_univ _⟩
    let u₁ : U := ⟨univ, mem_univ _⟩
    let coeff := repeatedEntryCoefficient twoEntryMonomial U (subset_univ _)
      twoEntryMonomial_nonempty twoEntryMonomial_degree
    coeff univ ![u₀, u₁, u₀] = 1 ∧ coeff ∅ ![u₀, u₁, u₀] = 0 ∧
      coeff univ ![u₀, u₁, u₁] = 0 := by
  let m : twoEntryMonomial.terms := ⟨(univ, {∅, univ}), by simp [twoEntryMonomial_terms]⟩
  have hm : (univ : Finset twoEntryMonomial.terms) = {m} := by
    ext x
    simp only [mem_univ, mem_singleton, true_iff]
    apply Subtype.ext
    simpa [m, twoEntryMonomial_terms] using x.property
  have hsort :
      (({∅, univ} : Finset (Finset (Fin 1))).map (@toColex (Finset (Fin 1))).toEmbedding).sort =
        [toColex ∅, toColex univ] := by
    rw [Finset.map_insert, Finset.map_singleton, Finset.sort_insert]
    · simp
    · intro b hb
      obtain rfl := mem_singleton.mp hb
      exact Finset.Colex.toColex_mono (empty_subset _)
    · rw [mem_singleton]
      exact fun h => (by decide : (∅ : Finset (Fin 1)) ≠ univ) (toColex.injective h)
  simp only [repeatedEntryCoefficient, hm, sum_singleton, Finset.orderEmbOfFin_apply, m, hsort]
  simp [repeatEntries, funext_iff, Fin.forall_fin_succ]
  refine ⟨⟨rfl, rfl, rfl⟩, fun _ _ h => ?_⟩
  exact (by decide : (∅ : Finset (Fin 1)) ≠ {0}) (congrArg Subtype.val h)

/-- Both target bits give a monomial at cap `2*1`; the coordinate is absent at cap `1*1`. -/
example : (∃ s : MaskCoordinate (Fin 2) 2 1, s.val = univ) ∧
    ¬ ∃ s : MaskCoordinate (Fin 2) 1 1, s.val = univ := by
  refine ⟨⟨⟨univ, by decide⟩, rfl⟩, ?_⟩
  rintro ⟨⟨s, hs⟩, rfl⟩
  exact (by decide : ¬ (univ : Finset (Fin 2)).card ≤ 1) hs

private def maskedTaskExample : PolynomialSelectorTask F2 Bool (Fin 2) (Fin 2) (Fin 2) 1 where
  arityPositive := by decide
  arrays db κ z := if z 0 = (κ == 1) then db else 0
  selectors x κ _ γ :=
    if κ = 0 then (if γ then x 0 else x 0 * x 1) else (if γ then 1 + x 1 else x 1)
  coefficients o κ := if o = 0 ∨ κ = 1 then 1 else 0

/-- The second output omits the first component. The first component contributes on
`(1,1)`, and the second on `(1,0)`. -/
example : maskedTaskExample.value 1 ![1, 1] 0 = 1 ∧
    maskedTaskExample.value 1 ![1, 1] 1 = 0 ∧ maskedTaskExample.value 1 ![1, 0] 1 = 1 := by
  decide

/-- The first component's selector at the letter `false` has degree exactly two. -/
example : maskedTaskExample.hasSelectorDegree 2 ∧ ¬ maskedTaskExample.hasSelectorDegree 1 := by
  constructor
  · intro κ p γ
    rw [cubeDeg, Finset.sup_le_iff]
    intro s _
    have hsize : s.card ≤ 2 := by simpa using s.card_le_univ
    exact_mod_cast hsize
  · intro h
    let g : Bits 2 → F2 := fun x => maskedTaskExample.selectors x 0 0 false
    have hc : cubeCoeff g univ = 1 := by decide
    have hmem : (univ : Finset (Fin 2)) ∈ univ.filter (fun s => cubeCoeff g s ≠ 0) := by
      simp [hc]
    have hdegree : (2 : WithBot ℕ) ≤ cubeDeg g := by
      unfold cubeDeg
      simpa using Finset.le_sup (f := fun s => (s.card : WithBot ℕ)) hmem
    exact (by decide : ¬ (2 : WithBot ℕ) ≤ 1) (hdegree.trans (h 0 0 false))

private def quadraticMask : MaskCoordinate (Fin 2) 2 1 :=
  ⟨univ, by decide⟩

private def constantMask : MaskCoordinate (Fin 2) 2 1 :=
  ⟨∅, by decide⟩

private def secondBitMask : MaskCoordinate (Fin 2) 2 1 :=
  ⟨{1}, by decide⟩

private def onePositionCoordinate (γ : Bool) :
    TableCoordinate Bool (cappedDictionary (X := Fin 1) 1) :=
  ⟨⟨univ, by decide⟩, fun _ => γ⟩

/-- The query with only its quadratic coordinate set selects the quadratic part of the
shift table. The other letter of this component has only a linear term. -/
example :
    let query : MaskCoordinate (Fin 2) 2 1 → F2 := fun s => if s = quadraticMask then 1 else 0
    let table := maskedTaskExample.maskedTable le_rfl false (cappedDictionary 1) 0 query
    table (onePositionCoordinate false) = 1 ∧ table (onePositionCoordinate true) = 0 := by
  decide

/-- The quadratic decoding coefficient for the first component is present in the first
output at the letter `false`. It vanishes at the linear letter and in the output
where the component's weight is zero. -/
example :
    maskedTaskExample.decodingCoefficient le_rfl false 0 0
      (onePositionCoordinate false) univ = 1 ∧
    maskedTaskExample.decodingCoefficient le_rfl false 1 0
      (onePositionCoordinate false) univ = 0 ∧
    maskedTaskExample.decodingCoefficient le_rfl false 0 0
      (onePositionCoordinate true) univ = 0 := by
  decide

private def onePositionDesign : MLPoly (Fin 1) :=
  fun _ y => y univ

/-- The seed satisfies the design and cap hypotheses of the masked-scheme statement. -/
example : IsDesign onePositionDesign ∧ onePositionDesign.HasQueryCap 1 ∧
    onePositionDesign.HasAnswerCap 0 := by
  unfold IsDesign MLPoly.HasQueryCap MLPoly.HasAnswerCap
  decide

private def maskedAnswerExample
    (db : F2) (query : MaskCoordinate (Fin 2) 2 1 → F2)
    (output : Fin 2 × MaskCoordinate (Fin 2) 2 0) : F2 :=
  db * ((if output.1 = 0 then query quadraticMask else 0) + query constantMask + query secondBitMask)

set_option maxRecDepth 100000 in
/-- The seed design returns a sum of the two selected table entries for the first output,
and just the second one for the second output. -/
private theorem maskedAnswerExample_valid :
    maskedTaskExample.isMaskedAnswer onePositionDesign le_rfl false
      (cappedDictionary 1) (cappedDictionary 0) maskedAnswerExample := by
  unfold PolynomialSelectorTask.isMaskedAnswer
  decide

/-- Returning zero always fails on the quadratic query, where the first output is one. -/
example : ¬ maskedTaskExample.isMaskedAnswer onePositionDesign le_rfl false
    (cappedDictionary 1) (cappedDictionary 0)
    (fun (_ : F2) (_ : MaskCoordinate (Fin 2) 2 1 → F2)
      (_ : Fin 2 × MaskCoordinate (Fin 2) 2 0) => 0) := by
  intro h
  let query : MaskCoordinate (Fin 2) 2 1 → F2 := fun s => if s = quadraticMask then 1 else 0
  let output : MaskCoordinate (Fin 2) 2 0 := ⟨∅, by decide⟩
  have hOne : maskedAnswerExample 1 query (0, output) = 1 := by decide
  have hZero := (maskedAnswerExample_valid 1 query 0 output).trans (h 1 query 0 output).symm
  exact (by decide : (1 : F2) ≠ 0) (hOne.symm.trans hZero)

private def emptyLabels : TruncationLabels 1 0 :=
  ⟨0, fun i => Fin.elim0 i⟩

private theorem emptyLabels_valid : emptyLabels.Valid :=
  ⟨by simp [emptyLabels], fun i => Fin.elim0 i⟩

local instance : IsEmpty (TabulationPair Bool emptyLabels) :=
  ⟨fun p => Fin.elim0 p.1⟩

private def emptySummaries : BlockSummaryFamily Bool emptyLabels :=
  fun p => isEmptyElim p

private abbrev ExampleQuery := MaskCoordinate (Fin 2) 2 (lagrangeQueryCap 1)
private abbrev ExampleOutput := Fin 2 × MaskCoordinate (Fin 2) 2 1

private def emptyChild :
    PolynomialSelectorTask F2 (Fin (lagrangeWidth 0) → Bool) ExampleQuery
      (Fin 2 × TabulationPair Bool emptyLabels) ExampleOutput (truncationBlocks 1 0) where
  arityPositive := by decide
  arrays _ component := isEmptyElim component
  selectors _ component := isEmptyElim component
  coefficients _ component := isEmptyElim component

/-- Empty tabulation gives a child with zero value at every query. The same child cannot
stand for a parent answer that is constantly one. -/
example :
    let childOf := maskedTaskExample.isMaskedChild (e := 2) (by decide)
      false emptyLabels_valid emptySummaries
    childOf (fun _ _ _ => 0) emptyChild ∧ ¬ childOf (fun _ _ _ => 1) emptyChild := by
  constructor
  · refine ⟨fun κ => isEmptyElim κ, ⟨0, ?_, ?_⟩, ?_, ?_, ?_⟩
    · funext db κ
      exact isEmptyElim κ
    · intro ξ κ p
      exact isEmptyElim p
    · intro x κ p
      exact isEmptyElim p
    · intro o s κ p
      exact isEmptyElim p
    · intro db x
      funext o
      simp [PolynomialSelectorTask.value]
  · intro h
    have hvalue := congrFun (h.2.2.2.2 1 (fun _ => 0)) ((0 : Fin 2), ⟨∅, by decide⟩)
    simp [PolynomialSelectorTask.value] at hvalue

private def onePath : TruncationPath 0 0 where
  answerSet := ∅
  sharedPositions := ∅
  terminalEmbedding _ := Function.Embedding.refl _
  terminalAnswerSet _ := ∅

private def onePathLabels : TruncationLabels 0 0 :=
  ⟨1, fun _ => onePath⟩

private theorem onePathLabels_valid : onePathLabels.Valid := by
  refine ⟨by decide, fun _ => ⟨by simp [onePathLabels, onePath], by simp [onePathLabels, onePath],
    by simp [onePathLabels, onePath], ?_, ?_⟩⟩
  · intro ν ν' hne
    exact (hne (@Subsingleton.elim (Fin 1) inferInstance ν ν')).elim
  · ext i
    simp [TruncationPath.terminalBlock, onePathLabels, onePath]
    exact ⟨⟨0, by decide⟩⟩

private def onePathPair : TabulationPair Unit onePathLabels :=
  ⟨⟨0, by decide⟩, fun _ => ()⟩

local instance : Unique (TabulationPair Unit onePathLabels) where
  default := onePathPair
  uniq := by
    rintro ⟨η, γ⟩
    have hη : η = (⟨0, by decide⟩ : Fin onePathLabels.count) :=
      @Subsingleton.elim (Fin 1) inferInstance η 0
    subst η
    exact congrArg (fun word => (⟨⟨0, by decide⟩, word⟩ : TabulationPair Unit onePathLabels))
      (funext fun _ => Subsingleton.elim _ _)

private def onePathSummaries : BlockSummaryFamily Unit onePathLabels :=
  fun _ _ => ⟨0, fun _ _ => 1⟩

private def onePathTask : PolynomialSelectorTask F2 Unit (Fin 1) Unit Unit 1 where
  arityPositive := le_rfl
  arrays _ _ _ := 0
  selectors _ _ _ _ := 1
  coefficients _ _ := 1

private abbrev OnePathQuery := MaskCoordinate (Fin 1) 0 (lagrangeQueryCap 0)
private abbrev OnePathReply := Unit × MaskCoordinate (Fin 1) 0 0
private abbrev OnePathStorage := Unit × TabulationAddress Unit onePathLabels

private def onePathAddress : OnePathStorage :=
  ((), onePathPair, fun _ _ => 0)

private noncomputable def onePathStorageCoord : OnePathStorage ↪ Fin (Fintype.card OnePathStorage + 1) :=
  (Fintype.equivFin OnePathStorage).toEmbedding.trans (Fin.castAddEmb 1)

example (n : ℕ) : Fin.last n ∉ Set.range (Fin.castAddEmb 1 : Fin n ↪ Fin (n + 1)) := by
  rintro ⟨a, h⟩
  exact (Nat.ne_of_lt a.isLt) (congrArg Fin.val h)

private noncomputable def onePathServer (read : Bool) : DepirStoredServer F2 where
  storedLength := Fintype.card OnePathStorage + 1
  queryLength := Fintype.card OnePathQuery
  answerLength := Fintype.card OnePathReply
  prep _ := 0
  answer stored _ _ := if read then stored (onePathStorageCoord onePathAddress) else 0

private theorem onePathWeight (s : MaskCoordinate (Fin 1) 0 0) :
    onePathTask.decodingCoefficient (w := lagrangeWidth 0) le_rfl () () ()
      (tabulationCoordinate onePathLabels_valid onePathPair) s.val = 1 := by
  have hs : s.val = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp s.property)
  rw [hs]
  simp [PolynomialSelectorTask.decodingCoefficient, cubeCoeff, selectorVector, onePathTask,
    tabulationCoordinate, onePathLabels, onePath]

set_option maxRecDepth 10000 in
/-- This single-component tabulated leaf has one unused stored bit. It reads its input
even on strings the preprocessor never emits. A constant-zero replacement agrees on every
preprocessed database and fails on the all-ones stored string. -/
example :
    let tabulates (read : Bool) :=
      onePathTask.tabulatesMaskedAnswer (e := 0) le_rfl () onePathLabels_valid onePathSummaries
        (fun _ _ _ => 0) (onePathServer read) 0
        (Fintype.equivFin OnePathQuery) (Fintype.equivFin OnePathReply)
    tabulates true ∧ ¬ tabulates false := by
  constructor
  · let inputCoord := Fintype.equivFin (Unit × TabulationPair Unit onePathLabels)
    refine ⟨by simp, onePathStorageCoord, inputCoord,
      ⟨fun i => Fin.elim0 i, fun _ => some (.inl (inputCoord ((), onePathPair)))⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro db κ a
      simp [onePathServer, tabulatedDatabase, onePathTask, padArray]
    · intros
      rfl
    · intro stored query
      funext i
      simp [onePathServer, XorCircuit.eval, inputCoord, tabulationReadAddress, onePathSummaries,
        onePathAddress]
      rfl
    · intro input o s
      change input (inputCoord ((), onePathPair)) = _
      rw [Fintype.sum_unique, Fintype.sum_unique]
      change input (inputCoord ((), onePathPair)) =
        onePathTask.decodingCoefficient (w := lagrangeWidth 0) le_rfl () o ()
          (tabulationCoordinate onePathLabels_valid onePathPair) s.val * input (inputCoord ((), onePathPair))
      rw [Subsingleton.elim o (), onePathWeight, one_mul]
    · intro db q a
      rfl
  · rintro ⟨_, _, inputCoord, C, _, _, hAnswer, hWeights, _⟩
    let s : MaskCoordinate (Fin 1) 0 0 := ⟨∅, by decide⟩
    let o := Fintype.equivFin OnePathReply ((), s)
    have hZero : C.eval (fun _ => 1) o = 0 := by
      have h := congrFun (hAnswer (fun _ => 1) (fun _ => 0)) o
      exact h.symm
    have hOne : C.eval (fun _ => 1) o = 1 := by
      refine (hWeights (fun _ => 1) () s).trans ?_
      rw [Fintype.sum_unique, Fintype.sum_unique]
      change onePathTask.decodingCoefficient (w := lagrangeWidth 0) le_rfl () () ()
        (tabulationCoordinate onePathLabels_valid onePathPair) s.val * 1 = 1
      rw [onePathWeight, one_mul]
    exact (by decide : (0 : F2) ≠ 1) (hZero.symm.trans hOne)

private def leafRun (seedLength : ℕ) :
    DepirSubtreeExecution (fun _ : Fin 1 =>
      (⟨0, 0, 0, fun _ i => Fin.elim0 i, fun _ _ i => Fin.elim0 i⟩ : DepirStoredServer F2))
      (Fin 2) (Fin 2) where
  seedLength := seedLength
  query _ _ _ i := Fin.elim0 i
  reconstruct _ _ _ _ := 0

/-- A leaf follows the specified terminal interface. An interface drawing a bit fails
 the zero-seed terminal clause. -/
example :
    let terminal (S : Fin 1 → DepirStoredServer F2) (run : DepirSubtreeExecution S (Fin 2) (Fin 2)) :=
      run.seedLength = 0
    followsMaskedTree 1 (fun _ => none) .nil 2 2 maskedTaskExample false terminal (leafRun 0) ∧
      ¬ followsMaskedTree 1 (fun _ => none) .nil 2 2 maskedTaskExample false terminal (leafRun 1) := by
  change 0 = 0 ∧ ¬ 1 = 0
  decide

private def oneRecordRoot :
    PolynomialSelectorTask (Bits 1) F2 (Fin (lagrangeWidth 2)) Unit Unit (lagrangeWidth 2) where
  arityPositive := by decide
  arrays db _ z := if z = 0 then db 0 else 0
  selectors x _ := pointSelectors x
  coefficients _ _ := 1

/-- The shared stage keeps the labels and maps of the same valid recursive expansion. -/
example {j jStar : ℕ} (labels : TruncationLabels j jStar) (data : TruncationData labels)
    (hValid : data.Valid (stageProjection j)) (hTrace : data.HasConstruction (stageProjection j)) :
    ∃ stage : DepirStageData j jStar, stage.labels = labels ∧ HEq stage.data data :=
  ⟨⟨labels, data, hValid, hTrace⟩, rfl, HEq.rfl⟩

example {j jStar : ℕ} :
    ¬ ∃ stage : DepirStageData j jStar,
      2 ^ (truncationConstant jStar * truncationBlocks j jStar) < stage.labels.count := by
  rintro ⟨stage, h⟩
  exact (not_lt_of_ge stage.valid.labels_valid.count_le) h

/-- Given an execution of the root task, the PIR interface uses the same leaf servers,
queries, seed and reconstruction. -/
example {T : ServerTree} (servers : Fin T.numLeaves → DepirStoredServer (Bits 1))
    (run : DepirSubtreeExecution servers (Fin (lagrangeWidth 2)) Unit)
    (stages : (j : ℕ) → Option (DepirStageData j 1))
    (hRun : followsMaskedTree 1 stages T 2 1 oneRecordRoot 0 (fun _ _ => False) run) :
    ∃ P : PreprocessedPIRScheme 1 T.numLeaves, P.followsMaskedTree T (Equiv.refl _) 2 1 := by
  let P : PreprocessedPIRScheme 1 T.numLeaves :=
    ⟨run.seedLength, fun b => (servers b).storedLength, fun b => (servers b).queryLength,
      fun b => (servers b).answerLength, fun b => (servers b).prep,
      fun _ ω => run.query 0 ω, fun b => (servers b).answer,
      fun _ ω answers => run.reconstruct 0 ω answers ()⟩
  let record : Fin 1 ↪ Bits (lagrangeWidth 2) := ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩
  refine ⟨P, record, oneRecordRoot, run, Equiv.refl _, stages, ?_, ?_, rfl, ?_, ?_, hRun⟩
  · intro db z
    change (if z = 0 then db 0 else 0) = ∑ i : Fin 1, if 0 = z then db i else 0
    simp [eq_comm]
  · intros
    rfl
  · intros
    rfl
  · intros
    rfl

private def seedlessPIR : PreprocessedPIRScheme 1 2 where
  slen := 0
  dlen _ := 1
  qlen _ := 0
  alen _ := 1
  prep _ db := db
  query _ _ _ i := Fin.elim0 i
  answer _ stored _ := stored
  reconstruct i _ answers := answers 0 i

/-- Sending the database with no random bits fails to realize a masked root: its seed
space cannot supply both values of the mask bit for the empty monomial. -/
example : ¬ seedlessPIR.followsMaskedTree (.node () .nil .nil) (Equiv.refl _) 2 1 := by
  rintro ⟨_, _, _, rootSeed, _, _, _, _, _, _, hRun⟩
  rw [followsMaskedTree] at hRun
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, left, right, split, _⟩ := hRun
  let Query := MaskCoordinate (Fin (lagrangeWidth 2)) 1 (lagrangeQueryCap 2)
  let q₀ : (Query → F2) × Bits left.seedLength × Bits right.seedLength := ⟨0, 0, 0⟩
  let q₁ : (Query → F2) × Bits left.seedLength × Bits right.seedLength := ⟨fun _ => 1, 0, 0⟩
  have hEq : split.symm q₀ = split.symm q₁ := rootSeed.symm.injective (by
    funext i
    exact Fin.elim0 i)
  let c : Query := ⟨∅, by decide⟩
  exact (by decide : (0 : F2) ≠ 1) (congrArg (fun q => q.1 c) (split.symm.injective hEq))

/-- The root uses the binary alphabet, has target length `w₄ = 31`, and has one
output and one component. -/
example : depirLevelBounds 4 1 0 = ⟨1, 31, 1, 1⟩ := rfl

set_option exponentiation.threshold 10000 in
set_option maxRecDepth 100000 in
/-- At depth two the alphabet logarithm is nine. The query and answer exponents continue
to use the root caps, while the component multiplier uses the parent stage three, with
four terminal blocks and the alphabet of eight letters at depth one. -/
example :
    let prev := depirLevelBounds 4 1 1
    let next := depirLevelBounds 4 1 2
    next.alphabetLog = 9 ∧ next.targetLength = (1 + prev.targetLength) ^ 14 ∧
    next.outputCount = prev.outputCount * (1 + prev.targetLength) ^ 8 ∧
    next.componentCount = prev.componentCount * (2 ^ (440 * 4) * 8 ^ (5 * 4)) :=
  ⟨rfl, rfl, rfl, rfl⟩

set_option exponentiation.threshold 10000 in
set_option maxRecDepth 100000 in
/-- Keeping the root stage at the second step gives the wrong number of components. -/
example :
    let prev := depirLevelBounds 4 1 1
    let next := depirLevelBounds 4 1 2
    next.componentCount ≠ prev.componentCount * tabulationPairBound 4 1 8 := by
  decide

/-- The non-leaf-root case has admissible parameters already on a three-leaf tree. -/
example :
    let T : ServerTree := .node () .nil (.node () .nil .nil)
    T.numLeaves = 3 ∧ T.height ≤ Nat.clog 2 3 ∧ Nat.clog 2 3 * 1 < firstTreeStage 65536 := by
  decide

/-- A bit that depends on one coordinate of the cube has degree at most one. -/
private theorem cubeDeg_le_one_of_coord {S : Type} [Fintype S] [DecidableEq S]
    {g : (S → F2) → F2} (p : S) (hg : ∀ x y : S → F2, x p = y p → g x = g y) :
    cubeDeg g ≤ ((1 : ℕ) : WithBot ℕ) := by
  classical
  unfold cubeDeg
  simp only [Finset.sup_le_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  intro a hne
  by_contra hlt
  have h2 : 1 < a.card := by
    by_contra h
    exact hlt (by exact_mod_cast (not_lt.mp h))
  obtain ⟨j, hj, hjp⟩ : ∃ j ∈ a, j ≠ p := by
    by_contra h
    push Not at h
    have hsub : a ⊆ {p} := fun j hj => Finset.mem_singleton.mpr (h j hj)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hcard
    omega
  apply hne
  rw [← Finset.insert_erase hj, cubeCoeff, Finset.sum_powerset_insert (Finset.notMem_erase j a)]
  have heq (b : Finset S) : g (ind (insert j b)) = g (ind b) :=
    hg _ _ (by simp [ind, Finset.mem_insert, hjp.symm])
  simp only [heq, ZModModule.add_self]

/-- The point selectors of the one-record root have degree at most one. -/
private theorem oneRecordRoot_degree : oneRecordRoot.hasSelectorDegree 1 := by
  intro κ p γ
  exact cubeDeg_le_one_of_coord p fun x y h => by
    change pointSelectors x p γ = pointSelectors y p γ
    simp [pointSelectors, h]

open Classical in
/-- The common answer of a masked scheme, defined by its formula. -/
private noncomputable def maskedAnswerOf {DB Alphabet X I O : Type} [Fintype Alphabet]
    [Fintype X] [DecidableEq X] [Fintype I] {D w : ℕ} (e k T : ℕ)
    (task : PolynomialSelectorTask DB Alphabet X I O D) (H : MLPoly (Fin w)) (hD : D ≤ w)
    (diamond : Alphabet) (U A : Finset (Finset (Fin w))) :
    DB → (MaskCoordinate X e k → F2) → (O × MaskCoordinate X e T → F2) :=
  fun db query os => ∑ κ, ∑ a : TableCoordinate Alphabet A,
    task.decodingCoefficient hD diamond os.1 κ a os.2.val *
      designAnswer H (padArray hD diamond (task.arrays db κ))
        (task.maskedTable hD diamond U κ query) a

open Classical in
/-- The formula satisfies the masked-answer predicate. -/
private theorem maskedAnswerOf_isMaskedAnswer {DB Alphabet X I O : Type} [Fintype Alphabet]
    [Fintype X] [DecidableEq X] [Fintype I] {D w : ℕ} (e k T : ℕ)
    (task : PolynomialSelectorTask DB Alphabet X I O D) (H : MLPoly (Fin w)) (hD : D ≤ w)
    (diamond : Alphabet) (U A : Finset (Finset (Fin w))) :
    task.isMaskedAnswer H hD diamond U A (maskedAnswerOf e k T task H hD diamond U A) :=
  fun _ _ _ _ => rfl

private abbrev RootQuery := MaskCoordinate (Fin (lagrangeWidth 2)) 1 (lagrangeQueryCap 2)
private abbrev RootOutput := Unit × MaskCoordinate (Fin (lagrangeWidth 2)) 1 2

/-- The masked answer of the one-record root at stage two. -/
private noncomputable def rootAnswer : Bits 1 → (RootQuery → F2) → (RootOutput → F2) :=
  maskedAnswerOf 1 (lagrangeQueryCap 2) 2 oneRecordRoot (lagrangeTower 2) le_rfl 0
    (lagrangeQueryDictionary 2) (lagrangeAnswerDictionary 2)

/-- Given the component lemmas' outputs, a root with two leaf children meets the node clause. -/
example (stage : DepirStageData 2 1) (summaries : BlockSummaryFamily F2 stage.labels)
    (hValid : summaries.Valid stage.data) (hLayout : summaries.HasEntryLayout stage.data)
    (child : PolynomialSelectorTask (Bits 1) (Fin (lagrangeWidth 1) → F2) RootQuery
      (Unit × TabulationPair F2 stage.labels) RootOutput (truncationBlocks 2 1))
    (hChild : oneRecordRoot.isMaskedChild le_rfl 0 stage.valid.labels_valid summaries
      rootAnswer child)
    (server : DepirStoredServer (Bits 1)) (gates : ℕ)
    (queryCoord : RootQuery ≃ Fin server.queryLength)
    (answerCoord : RootOutput ≃ Fin server.answerLength)
    (hLeaf : oneRecordRoot.tabulatesMaskedAnswer le_rfl 0 stage.valid.labels_valid summaries
      rootAnswer server gates queryCoord answerCoord) :
    ∃ P : PreprocessedPIRScheme 1 2,
      P.followsMaskedTree (.node () .nil .nil) (Equiv.refl _) 2 1 := by
  let stages : (j : ℕ) → Option (DepirStageData j 1) := fun j =>
    if h : j = 2 then some (h ▸ stage) else none
  let leafRun : DepirSubtreeExecution (fun _ : Fin 1 => server) RootQuery RootOutput :=
    ⟨0, fun q _ _ i => q (queryCoord.symm i), fun _ _ answers a => answers 0 (answerCoord a)⟩
  let split : (RootQuery → F2) ≃ (RootQuery → F2) × Bits 0 × Bits 0 :=
    ⟨fun q => (q, 0, 0), fun p => p.1, fun _ => rfl,
      fun p => Prod.ext rfl
        (Prod.ext (funext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i))⟩
  let seed : Bits (Fintype.card RootQuery) ≃ (RootQuery → F2) × Bits 0 × Bits 0 :=
    (Equiv.arrowCongr (Fintype.equivFin RootQuery) (Equiv.refl F2)).symm.trans split
  let rightQuery := fun (x : Fin (lagrangeWidth 2) → F2) (ω : Bits (Fintype.card RootQuery))
    (s : RootQuery) => (seed ω).1 s + cubeMono s.val x
  let run : DepirSubtreeExecution
      (fun _ : Fin (BinaryTree.node () .nil .nil : ServerTree).numLeaves => server)
      (Fin (lagrangeWidth 2)) Unit :=
    ⟨Fintype.card RootQuery,
      fun x ω => Fin.addCases (m := 1) (n := 1) (motive := fun _ => Bits server.queryLength)
        (leafRun.query (seed ω).1 (seed ω).2.1) (leafRun.query (rightQuery x ω) (seed ω).2.2),
      fun x ω answers o => ∑ s : MaskCoordinate (Fin (lagrangeWidth 2)) 1 2, cubeMono s.val x *
        (leafRun.reconstruct (seed ω).1 (seed ω).2.1 (fun b => answers (Fin.castAdd 1 b)) (o, s) +
          leafRun.reconstruct (rightQuery x ω) (seed ω).2.2
            (fun b => answers (Fin.natAdd 1 b)) (o, s))⟩
  have hRun : followsMaskedTree 1 stages (.node () .nil .nil) 2 1 oneRecordRoot 0
      (fun _ _ => False) run := by
    rw [followsMaskedTree]
    refine ⟨le_rfl, by decide, by decide, by decide, le_rfl, by decide, oneRecordRoot_degree,
      le_rfl, stage, summaries, rootAnswer, child, leafRun, leafRun, seed, ?_⟩
    -- `followsMaskedTree` uses the classical `DecidableEq` on the alphabet; `convert` bridges it.
    refine ⟨rfl, by convert hValid, hLayout,
      maskedAnswerOf_isMaskedAnswer _ _ _ _ _ _ _ _ _, hChild,
      fun _ _ => rfl, fun _ _ _ _ => rfl, ?_, ?_⟩
    · exact And.intro rfl ⟨gates, queryCoord, answerCoord, hLeaf, fun _ _ _ => rfl,
        fun _ _ _ _ => rfl⟩
    · exact And.intro rfl ⟨gates, queryCoord, answerCoord, hLeaf, fun _ _ _ => rfl,
        fun _ _ _ _ => rfl⟩
  -- The rest is the adapter of the sanity file, at this tree.
  let P : PreprocessedPIRScheme 1 2 :=
    ⟨run.seedLength, fun _ => server.storedLength, fun _ => server.queryLength,
      fun _ => server.answerLength, fun _ => server.prep,
      fun _ ω => run.query 0 ω, fun _ => server.answer,
      fun _ ω answers => run.reconstruct 0 ω answers ()⟩
  let record : Fin 1 ↪ Bits (lagrangeWidth 2) :=
    ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩
  refine ⟨P, record, oneRecordRoot, run, Equiv.refl _, stages, ?_, ?_, rfl, ?_, ?_, hRun⟩
  · intro db z
    change (if z = 0 then db 0 else 0) = ∑ i : Fin 1, if 0 = z then db i else 0
    simp [eq_comm]
  · intros
    rfl
  · intros
    rfl
  · intros
    rfl

/-- At `J = 0`, which `r * jStar < J` excludes, the first `lem:depir-counts` bound fails. -/
example : ¬ (Real.logb 2 (1 + ((depirLevelBounds 0 1 0).targetLength : ℝ)) ≤
    (2 : ℝ) ^ ((1 + 1) * 0 + 1) * ((0 : ℕ) : ℝ) ^ (2 * 0 + 1)) := by
  have h : (depirLevelBounds 0 1 0).targetLength = 1 := rfl
  rw [h]
  norm_num

private def emptyLeafTask : PolynomialSelectorTask F2 Bool (Fin 1) Unit Unit 1 where
  arityPositive := le_rfl
  arrays _ _ _ := 0
  selectors _ _ _ _ := 1
  coefficients _ _ := 1

private abbrev EmptyLeafQuery := MaskCoordinate (Fin 1) 1 (lagrangeQueryCap 1)
private abbrev EmptyLeafOutput := Unit × MaskCoordinate (Fin 1) 1 1

private def emptyLeafServer : DepirStoredServer F2 where
  storedLength := 0
  queryLength := Fintype.card EmptyLeafQuery
  answerLength := Fintype.card EmptyLeafOutput
  prep _ i := Fin.elim0 i
  answer _ _ _ := 0

local instance : IsEmpty (Unit × TabulationAddress Bool emptyLabels) :=
  ⟨fun x => isEmptyElim x.2.1⟩

local instance : IsEmpty (Unit × TabulationPair Bool emptyLabels) :=
  ⟨fun x => isEmptyElim x.2⟩

/-- With no child components, a leaf tabulates the zero answer with zero gates. -/
example : emptyLeafTask.tabulatesMaskedAnswer (e := 1) (by decide) false emptyLabels_valid
    emptySummaries (fun _ _ _ => 0) emptyLeafServer 0
    (Fintype.equivFin EmptyLeafQuery) (Fintype.equivFin EmptyLeafOutput) := by
  refine ⟨Nat.zero_le _, ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩,
    Fintype.equivFin _, ⟨fun i => Fin.elim0 i, fun _ => none⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro db κ a
    exact isEmptyElim (κ, a)
  · intro db i
    exact Fin.elim0 i
  · intro stored query
    funext i
    rfl
  · intro input o s
    simp [XorCircuit.eval]
  · intro db q a
    rfl

/-! ## Privacy of a two-leaf masked tree

Every scheme that follows a two-leaf masked tree is `1`-private, whatever the record, the stage data
and the bijection of servers to leaves: `followsMaskedTree` fixes the distribution of the mask. -/

/-- The tree with one internal node and two leaves. -/
abbrev r2bTwoLeaves : ServerTree := .node () .nil .nil

/-- Every scheme that follows a two-leaf masked tree is `1`-private, whatever `J`, `jStar`, the
record, the stage data and the bijection of servers to leaves. Only the seed bijection, the
masked-query formula and the leaf query clause are used: the predicate fixes the distribution of
the mask. A variant of `followsMaskedTree` whose seed split is a function, not a bijection,
breaks this proof. -/
theorem r2b_depth_one_private {n : ℕ} (P : PreprocessedPIRScheme n 2)
    (leaves : Fin 2 ≃ Fin r2bTwoLeaves.numLeaves) (J jStar : ℕ)
    (h : P.followsMaskedTree r2bTwoLeaves leaves J jStar) :
    P.toPIRScheme.TPrivate 1 := by
  classical
  obtain ⟨record, task, run, seed, stages, -, -, -, hq, -, hRun⟩ := h
  rw [followsMaskedTree] at hRun
  obtain ⟨-, -, -, -, -, -, -, hD, stage, summaries, answer, child, leftRun, rightRun, split,
    -, -, -, -, -, hRunQuery, -, hLeft, hRight⟩ := hRun
  rw [followsMaskedTree] at hLeft hRight
  obtain ⟨-, gL, qcL, acL, -, hqL, -⟩ := hLeft
  obtain ⟨-, gR, qcR, acR, -, hqR, -⟩ := hRight
  intro K hK i i' v
  let rightLeaf : Fin r2bTwoLeaves.numLeaves := Fin.natAdd 1 (0 : Fin 1)
  let leftLeaf : Fin r2bTwoLeaves.numLeaves := Fin.castAdd 1 (0 : Fin 1)
  let d : MaskCoordinate (Fin (lagrangeWidth J)) 1 (lagrangeQueryCap J) → F2 :=
    fun s => if leaves.symm rightLeaf ∈ K then cubeMono s.val (record i) + cubeMono s.val (record i')
      else 0
  let g : Bits P.slen ≃ Bits P.slen :=
    (seed.trans (split.trans ((Equiv.addRight d).prodCongr (Equiv.refl _)))).trans
      (seed.trans split).symm
  have hg : ∀ ω, split (seed (g ω)) = ((split (seed ω)).1 + d, (split (seed ω)).2) := by
    intro ω
    simp [g]
    rfl
  have hLR : leaves.symm leftLeaf ≠ leaves.symm rightLeaf :=
    leaves.symm.injective.ne fun h => by
      have := congrArg Fin.val h
      simp [leftLeaf, rightLeaf] at this
  have key : ∀ c : Fin r2bTwoLeaves.numLeaves, leaves.symm c ∈ K → ∀ ω,
      P.query i' (g ω) (leaves.symm c) = P.query i ω (leaves.symm c) := by
    intro c hc ω
    rw [hq, hq, hRunQuery, hRunQuery, hg]
    induction c using Fin.addCases with
    | left c0 =>
      obtain ⟨c0v, hc0v⟩ := c0
      obtain rfl : c0v = 0 := by simp [BinaryTree.numLeaves] at hc0v; omega
      have hc' : leaves.symm leftLeaf ∈ K := hc
      have h1 : leaves.symm rightLeaf ∉ K := by
        intro h1
        have : ({leaves.symm leftLeaf, leaves.symm rightLeaf} : Finset (Fin 2)) ⊆ K := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hc'
          · exact h1
        have := card_le_card this
        rw [card_pair hLR] at this
        omega
      rw [Fin.addCases_left, Fin.addCases_left]
      funext k
      show leftRun.query _ _ (0 : Fin 1) k = leftRun.query _ _ (0 : Fin 1) k
      rw [hqL, hqL]
      have hd : d = 0 := by
        funext s
        simp only [d]
        rw [ite_eq_right_iff.mpr (fun h => absurd h h1)]
        rfl
      rw [hd, add_zero]
    | right c1 =>
      obtain ⟨c1v, hc1v⟩ := c1
      obtain rfl : c1v = 0 := by simp [BinaryTree.numLeaves] at hc1v; omega
      have hc' : leaves.symm rightLeaf ∈ K := hc
      rw [Fin.addCases_right, Fin.addCases_right]
      funext k
      show rightRun.query _ _ (0 : Fin 1) k = rightRun.query _ _ (0 : Fin 1) k
      rw [hqR, hqR]
      simp only [hg, d, hc', ite_true, Pi.add_apply]
      have : ∀ a b c : F2, a + (b + c) + c = a + b := by decide
      exact this _ _ _
  have hview : ∀ ω, P.toPIRScheme.coalitionQuery K i' (g ω) =
      P.toPIRScheme.coalitionQuery K i ω := by
    intro ω
    funext ⟨b, hb⟩
    obtain ⟨c, rfl⟩ := leaves.symm.surjective b
    exact key c hb ω
  refine Finset.card_equiv (g : P.toPIRScheme.Seed ≃ P.toPIRScheme.Seed) fun ω => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => (hview ω).trans h, fun h => (hview ω).symm.trans h⟩

end DesignPIR.Sanity
