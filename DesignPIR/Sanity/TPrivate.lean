import DesignPIR.Defs.TPrivate

/-!
# Sanity checks for server trees, level data and answer algorithms

From “Privacy against t servers” in the paper.
-/

namespace DesignPIR.Sanity

open Finset

/-- The left leaf has depth one and the two right leaves have depth two. -/
private abbrev threeLeafTree : ServerTree := .node () .nil (.node () .nil .nil)

example : threeLeafTree.numLeaves = 3 ∧ threeLeafTree.height = 2 := by decide

example : (threeLeafTree.leafDepth ⟨0, by decide⟩, threeLeafTree.leafDepth ⟨1, by decide⟩,
    threeLeafTree.leafDepth ⟨2, by decide⟩) =
    (1, 2, 2) := by decide

example : threeLeafTree.leafDepth ⟨0, by decide⟩ ≠ threeLeafTree.leafDepth ⟨2, by decide⟩ := by
  decide

example : ServerTree.leafDepth .nil ⟨0, by decide⟩ = 0 := by decide

/-- Designs on one position can be checked by evaluating the two sides of the design identity. -/
local instance (F : MLPoly (Fin 1)) : Decidable (IsDesign F) :=
  inferInstanceAs (Decidable (diff F = _))

/-- A binary root alphabet, one term, one query set and two answer sets. -/
private abbrev sampleLevel : LevelData 1 where
  RootAlphabet := F2
  width _ := 1
  design _ _ y := y univ
  queryDictionary _ := {univ}
  answerDictionary _ := {∅, univ}
  degree _ := 1

example : sampleLevel.Valid := by
  refine ⟨by decide, by decide, ?_⟩
  intro ℓ
  refine ⟨?_, ?_, ?_, le_rfl, ?_, ?_, ?_⟩
  · change IsDesign (fun _ y => y univ : MLPoly (Fin 1))
    decide
  · change (sampleLevel.design 0).querySets ⊆ sampleLevel.queryDictionary 0
    decide
  · change (sampleLevel.design 0).answerSets ⊆ sampleLevel.answerDictionary 0
    decide
  · change ∀ m ∈ (sampleLevel.design 0).terms, m.2.Nonempty
    decide
  · change ∀ m ∈ (sampleLevel.design 0).terms, m.2.card ≤ 1
    decide
  · intro h
    omega

example : ¬ ({ sampleLevel with queryDictionary := fun _ => ∅ } : LevelData 1).Valid := by
  intro h
  have hm : (univ : Finset (Fin 1)) ∈ (sampleLevel.design 0).querySets := by decide
  simpa using (h.2.2 0).2.1 hm

example : sampleLevel.alphabetSize 0 (by decide) = 2 := by decide

example : sampleLevel.alphabetSize 1 le_rfl = 2 := by decide

example : sampleLevel.alphabetSize 1 le_rfl ≠ 1 := by decide

example : sampleLevel.queryCount 0 = 2 ∧ sampleLevel.answerCount 0 = 3 := by decide

example : sampleLevel.queryCount 0 ≠ 1 ∧ sampleLevel.answerCount 0 ≠ 2 := by decide

example : sampleLevel.componentCount 0 (by decide) = 1 ∧ sampleLevel.componentCount 1 le_rfl = 3 := by
  decide

example : sampleLevel.componentCount 0 (by decide) ≠ 0 := by decide

/-- The successor alphabet has one letter for each query-table coordinate. -/
theorem queryCount_eq_successor_alphabetSize {r : ℕ} (L : LevelData r) (ℓ : Fin r) :
    L.queryCount ℓ = L.alphabetSize (ℓ.val + 1) ℓ.isLt := by
  unfold LevelData.queryCount LevelData.alphabetSize cost
  change _ = Fintype.card (TableCoordinate (L.Alphabet ℓ _) (L.queryDictionary ℓ))
  simp only [Fintype.card_sigma, Fintype.card_pi, prod_const, card_univ, Fintype.card_coe]
  exact (sum_attach _ _).symm

/-- A table on the one-position query set stores the letter of the word in its entry. -/
private def sampleTable (c : TableCoordinate F2 ({univ} : Finset (Finset (Fin 1)))) : F2 :=
  ∏ p : (c.1 : Finset (Fin 1)), c.2 p

example : tableSelector sampleTable ⟨⟨univ, by simp⟩, fun _ => 1⟩ = 1 := by
  simp [tableSelector, sampleTable]

example : tableSelector sampleTable ⟨⟨univ, by simp⟩, fun _ => 0⟩ ≠ 1 := by
  let _ : Nonempty (↑(univ : Finset (Fin 1))) := ⟨⟨0, by simp⟩⟩
  simp [tableSelector, sampleTable]

/-- The starting stage satisfies the least-width condition of “Privacy against t servers”. -/
theorem firstTreeStage_isLeast {n : ℕ} (hn : 2 ≤ n) :
    IsLeast {J : ℕ | Real.logb 2 n ≤ ((2 ^ (J + 1) - 1 : ℕ) : ℝ)} (firstTreeStage n) := by
  have hlog (j : ℕ) : Real.logb 2 n ≤ ((2 ^ (j + 1) - 1 : ℕ) : ℝ) ↔
      Nat.clog 2 n + 1 ≤ 2 ^ (j + 1) := by
    have hceil : ⌈Real.logb 2 n⌉₊ = Nat.clog 2 n := by
      simpa only [Nat.cast_ofNat] using Real.natCeil_logb_natCast 2 n
    rw [← Nat.ceil_le, hceil]
    have hp : 0 < (2 : ℕ) ^ (j + 1) := by positivity
    omega
  have hinner : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) hn
  have houter : 0 < Nat.clog 2 (Nat.clog 2 n + 1) := Nat.clog_pos (by decide) (by omega)
  have hstage (j : ℕ) : Real.logb 2 n ≤ ((2 ^ (j + 1) - 1 : ℕ) : ℝ) ↔ firstTreeStage n ≤ j := by
    rw [hlog, ← Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    unfold firstTreeStage
    omega
  exact ⟨(hstage _).2 le_rfl, fun _ h => (hstage _).1 h⟩

example : firstTreeStage 2 = 0 ∧ firstTreeStage 3 = 1 := by decide

example : firstTreeStage 9 ≠ 1 := by decide

example : IsStageDesign 0 (fun _ y => y univ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change IsDesign (fun _ y => y univ : MLPoly (Fin 1))
    decide
  · unfold MLPoly.HasQueryCap
    decide
  · unfold MLPoly.HasAnswerCap
    decide
  · unfold MLPoly.HasTableDegree
    decide

example : ¬ IsStageDesign 0 (fun _ _ => 0) := by
  intro h
  exact (by decide : ¬ IsDesign (fun _ _ => 0 : MLPoly (Fin 1))) h.1

/-- A one-position design with an entry-free constant term. -/
private abbrev sampleStage (ℓ : Fin 1) : MLPoly (Fin (2 ^ (0 + 10 * ℓ.val + 1) - 1)) :=
  fun _ y => y univ + 1

/-- Removing the constant leaves the term with one entry. -/
private theorem sampleStage_pruned :
    (stageLevelData 0 1 sampleStage).design 0 = (fun _ y => y univ) := by
  funext l y
  change Fin 1 → F2 at l
  change Finset (Fin 1) → F2 at y
  have ht : (sampleStage 0).terms = {(∅, ∅), (∅, {univ})} := by decide
  change ((sampleStage 0).sumTerms fun m => m.2.Nonempty) l y = y univ
  simp only [MLPoly.sumTerms, ht, filter_insert, filter_singleton,
    Finset.not_nonempty_empty, singleton_nonempty, ite_false, ite_true, sum_singleton, monomial,
    prod_empty, prod_singleton, one_mul]

example : (stageLevelData 0 1 sampleStage).design 0 (fun _ => 0) (fun _ => 0) ≠ 1 := by
  rw [sampleStage_pruned]
  decide

example : (stageLevelData 0 1 sampleStage).queryDictionary 0 = {∅, univ} ∧
    (stageLevelData 0 1 sampleStage).answerDictionary 0 = {∅, univ} := by
  decide

/-- The stage constructor at depth two with `J = 0`, for every family of stage polynomials: level
`ℓ` uses stage `10ℓ`, so the widths `2^(10ℓ+1) - 1` are `(1, 2047)` and the degree bounds are
`(d₀, d₁₀) = (1, 1043456)`, from `d_(j+1) = 2 d_j + 512 (j + 1)`. Only the width and degree
fields are read, so the dictionaries are not enumerated. Catches `degree ℓ := stageTableDegree J`
in place of `stageTableDegree (J + 10ℓ)`: it gives degrees `(1, 1)` here but agrees with every
depth-one check. The widths also pin the stride `10ℓ` at a nonzero level. -/
example (G : (ℓ : Fin 2) → MLPoly (Fin (2 ^ (0 + 10 * ℓ.val + 1) - 1))) :
    ((stageLevelData 0 2 G).width 0, (stageLevelData 0 2 G).width 1) = (1, 2047) ∧
    ((stageLevelData 0 2 G).degree 0, (stageLevelData 0 2 G).degree 1) = (1, 1043456) :=
  ⟨rfl, rfl⟩

/-- A server returns the product of the query bit and the database bit. -/
private abbrev bitServer : Scheme (Bits 1) Unit F2 1 where
  Seed := Unit
  State := Unit
  qlen _ := 1
  alen _ := 1
  query _ _ := ((), fun _ _ => 1)
  answer _ db q _ := db 0 * q 0
  reconstruct _ ans := ans 0 0

example : bitServer.InheritsAnswers bitServer (Function.Embedding.refl (Fin 1)) := by
  intro b
  exact ⟨rfl, rfl, fun _ _ _ => rfl⟩

example : ¬ ({ bitServer with answer := fun _ _ _ _ => 0 } : Scheme (Bits 1) Unit F2 1).InheritsAnswers
    bitServer (Function.Embedding.refl (Fin 1)) := by
  intro h
  obtain ⟨_, _, heq⟩ := h 0
  have h01 : (0 : F2) = 1 := by simpa using heq (fun _ => 1) (fun _ => 1) 0
  exact zero_ne_one h01

private abbrev LeafArray := (Fin 1 → F2) → F2

private abbrev LeafQuery := TableCoordinate F2 ({univ} : Finset (Finset (Fin 1)))

private abbrev LeafAnswer := TableCoordinate F2 ({∅, univ} : Finset (Finset (Fin 1)))

private noncomputable def leafQueryCoord : (Fin 1 × LeafQuery) ≃ Fin 2 :=
  Fintype.equivFinOfCardEq (by decide)

private noncomputable def leafAnswerCoord : (Fin 1 × LeafAnswer) ≃ Fin 3 :=
  Fintype.equivFinOfCardEq (by decide)

/-- A leaf serving the sample design with its input array as its one component. -/
private noncomputable def designLeaf : Scheme LeafArray Unit F2 1 where
  Seed := Unit
  State := Unit
  qlen _ := 2
  alen _ := 3
  query _ _ := ((), fun _ _ => 0)
  answer _ db q j :=
    letI : DecidableEq F2 := Classical.decEq F2
    let (κ, a) := leafAnswerCoord.symm j
    designAnswer (sampleLevel.design 0) db (fun u => q (leafQueryCoord (κ, u))) a
  reconstruct _ _ := 0

example : sampleLevel.LeafAnswers id designLeaf 0 0 := by
  refine ⟨by decide, by decide, leafQueryCoord, leafAnswerCoord,
    LinearMap.pi (fun _ => LinearMap.id), ?_⟩
  intro db q κ a
  change LeafArray at db
  change Bits 2 at q
  change Fin 1 at κ
  change LeafAnswer at a
  let _ : DecidableEq F2 := Classical.decEq F2
  change designAnswer (sampleLevel.design 0) db
      (fun u => q (leafQueryCoord ((leafAnswerCoord.symm (leafAnswerCoord (κ, a))).1, u)))
      (leafAnswerCoord.symm (leafAnswerCoord (κ, a))).2 =
    designAnswer (sampleLevel.design 0) db (fun u => q (leafQueryCoord (κ, u))) a
  rw [leafAnswerCoord.symm_apply_apply (κ, a)]

example : ¬ sampleLevel.LeafAnswers id
    ({ designLeaf with answer := fun _ _ _ _ => 1 } : Scheme LeafArray Unit F2 1) 0 0 := by
  intro h
  obtain ⟨_, _, queryCoord, _, L, hL⟩ := h
  let a : LeafAnswer := ⟨⟨∅, by simp⟩, fun _ => 0⟩
  have hzero := hL (0 : LeafArray) (0 : Bits 2) (0 : Fin 1) a
  change (Fin 1 × LeafQuery) ≃ Fin 2 at queryCoord
  change LeafArray →ₗ[F2] (Fin 1 → LeafArray) at L
  let _ : DecidableEq F2 := Classical.decEq F2
  change (1 : F2) = designAnswer (sampleLevel.design 0) (L 0 0)
    (fun u => (0 : Bits 2) (queryCoord (0, u))) a at hzero
  have harray : (L 0 0 : LeafArray) = 0 := by
    rw [map_zero]
    rfl
  rw [harray] at hzero
  have h10 : (1 : F2) = 0 := by
    simpa only [designAnswer, Pi.zero_apply, zero_mul, sum_const_zero] using hzero
  exact one_ne_zero h10

/-- Designs on two positions can be checked by evaluating the two sides of the design identity. -/
local instance (F : MLPoly (Fin 2)) : Decidable (IsDesign F) :=
  inferInstanceAs (Decidable (diff F = _))

private def levelZeroDesign : MLPoly (Fin 2) := fun _ y => y univ

private def levelOneDesign : MLPoly (Fin 2) := fun l y => l 0 * l 1 * y ∅

/-- Level data of depth two, both levels on two positions. Level one has the design
`λ^[2] y_∅`, whose only query set is `∅`. -/
private abbrev depthTwoLevel : LevelData 2 where
  RootAlphabet := F2
  width _ := 2
  design ℓ := if ℓ = 0 then levelZeroDesign else levelOneDesign
  queryDictionary ℓ := if ℓ = 0 then {univ} else {∅}
  answerDictionary ℓ := if ℓ = 0 then {∅} else {univ}
  degree _ := 1

/-- Both levels are checked, including the cross-level condition `d_(0) ≤ w_(1)`. -/
example : depthTwoLevel.Valid := by
  refine ⟨by decide, by decide, ?_⟩
  intro ℓ
  fin_cases ℓ
  · refine ⟨?_, ?_, ?_, le_rfl, ?_, ?_, ?_⟩
    · change IsDesign levelZeroDesign; unfold levelZeroDesign; decide
    · change levelZeroDesign.querySets ⊆ {univ}; unfold levelZeroDesign; decide
    · change levelZeroDesign.answerSets ⊆ {∅}; unfold levelZeroDesign; decide
    · change ∀ m ∈ levelZeroDesign.terms, m.2.Nonempty; unfold levelZeroDesign; decide
    · change ∀ m ∈ levelZeroDesign.terms, m.2.card ≤ 1; unfold levelZeroDesign; decide
    · intro _; change 1 ≤ 2; decide
  · refine ⟨?_, ?_, ?_, le_rfl, ?_, ?_, ?_⟩
    · change IsDesign levelOneDesign; unfold levelOneDesign; decide
    · change levelOneDesign.querySets ⊆ {∅}; unfold levelOneDesign; decide
    · change levelOneDesign.answerSets ⊆ {univ}; unfold levelOneDesign; decide
    · change ∀ m ∈ levelOneDesign.terms, m.2.Nonempty; unfold levelOneDesign; decide
    · change ∀ m ∈ levelOneDesign.terms, m.2.card ≤ 1; unfold levelOneDesign; decide
    · intro h; simp at h

/-- The counts of `eq:tree-counts`: `U₀ = 4`, `V₀ = 1`, `q₁ = U₀ = 4`, `U₁ = 1`,
`M₁ = V₀ = 1`, `V₁ = 16`. -/
example : depthTwoLevel.queryCount 0 = 4 ∧ depthTwoLevel.answerCount 0 = 1 ∧
    depthTwoLevel.alphabetSize 1 (by decide) = 4 ∧ depthTwoLevel.queryCount 1 = 1 ∧
    depthTwoLevel.componentCount 1 (by decide) = 1 ∧ depthTwoLevel.answerCount 1 = 16 := by
  decide

/-- On the three-leaf tree the seed has `U₀ + M₁U₁ = 5` bits: the root's table family and the
right child's. The leaves receive `U₀ + 2M₁U₁ = 6` bits, so the seed is no longer than the
total query length, as `thm:t-private` states for `t = 2`. -/
example : depthTwoLevel.treeSeedBits threeLeafTree 0 = 5 := by decide

/-- On the balanced tree with four leaves the seed has `U₀ + 2M₁U₁ = 6` bits, more than the
`4M₁U₁ = 4` bits the leaves receive. So the general seed clause cannot be "at most the total
query length". -/
example : depthTwoLevel.treeSeedBits (.node () (.node () .nil .nil) (.node () .nil .nil)) 0 = 6 := by
  decide

/-- A single leaf draws no seed. -/
example : depthTwoLevel.treeSeedBits .nil 0 = 0 := rfl

end DesignPIR.Sanity
