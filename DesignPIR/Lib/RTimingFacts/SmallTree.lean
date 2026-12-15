import DesignPIR.Lib.RTimingFacts.SmallTreeBranch
import DesignPIR.Lib.RTimingFacts.SmallTreeCorrect
import DesignPIR.Lib.RTimingFacts.TreeFollows
import DesignPIR.Lib.RTimingFacts.SmallTreePrivate

open private branchScheme followsLeavesOn from DesignPIR.Lib.RTimingFacts.TreeFollows

/-! The finite fallback uses the balanced numbered tree and one common dense stored string. -/

namespace DesignPIR.Lib.RTimingFacts

open Finset

private theorem smallTreeBalanced_height (t : ℕ) :
    (timingBalancedTree (t + 1)).height ≤ Nat.clog 2 (t + 1) :=
  tree_eq_timingBalancedTree t ▸ TreeBuild.tree_height_le t

private theorem smallTreeBalanced_ne_nil {t : ℕ} (ht : 2 ≤ t) :
    timingBalancedTree (t + 1) ≠ .nil := by
  intro h
  have hc := timingBalancedTree_numLeaves (s := t + 1) (by omega)
  rw [h] at hc
  change 1 = t + 1 at hc
  omega

private theorem smallTreeQueryEmpty (n t : ℕ) (G : TimingSmallTreeDesigns n t)
    (ℓ : Fin (Nat.clog 2 (t + 1))) :
    ∅ ∈ (stageLevelData (firstTreeStage n) (Nat.clog 2 (t + 1)) G).queryDictionary ℓ := by
  change ∅ ∈ Finset.univ.filter (fun s : Finset (Fin (2 ^ (firstTreeStage n + 10 * ℓ.val + 1) - 1)) =>
    s.card ≤ 1 + 64 * (firstTreeStage n + 10 * ℓ.val))
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩

private theorem smallTreeAnswerEmpty (n t : ℕ) (G : TimingSmallTreeDesigns n t)
    (ℓ : Fin (Nat.clog 2 (t + 1))) :
    ∅ ∈ (stageLevelData (firstTreeStage n) (Nat.clog 2 (t + 1)) G).answerDictionary ℓ := by
  change ∅ ∈ Finset.univ.filter (fun s : Finset (Fin (2 ^ (firstTreeStage n + 10 * ℓ.val + 1) - 1)) =>
    s.card ≤ 64 * (firstTreeStage n + 10 * ℓ.val + 1))
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩

private noncomputable def smallTreeRootTask (n t : ℕ) (G : TimingSmallTreeDesigns n t) :
    SmallTreeTask n (stageLevelData (firstTreeStage n) (Nat.clog 2 (t + 1)) G) 0 (Nat.zero_le _) where
  X := Fin (lagrangeWidth (firstTreeStage n))
  I := Unit
  arity := lagrangeWidth (firstTreeStage n)
  data :=
    { arrays := fun db _ => timingDatabaseArray (firstTreeStage n) db
      selectors := fun x _ => pointSelectors (Alphabet := F2) x
      diamond := (0 : F2)
      letter := (ZMod.val : F2 → ℕ)
      componentCount := 1
      component := Equiv.ofUnique _ _ }
  letterCoord := TwoBuild.binaryLetter
  letter_eq := rfl
  arity_le h := by
    change 2 ^ (firstTreeStage n + 1) - 1 ≤ 2 ^ (firstTreeStage n + 10 * 0 + 1) - 1
    rw [Nat.mul_zero, Nat.add_zero]

private noncomputable def smallTreeRoot (n t : ℕ) (ht : 2 ≤ t)
    (G : TimingSmallTreeDesigns n t) (hG : G.Admissible) :
    TreeBuild.Branch n (timingBalancedTree (t + 1)) (Fin (lagrangeWidth (firstTreeStage n))) Unit :=
  smallTreeExecution _ hG.2 (smallTreeQueryEmpty n t G) _ (smallTreeRootTask n t G)
    (by simpa only [Nat.zero_add] using smallTreeBalanced_height t)
    (fun h => (smallTreeBalanced_ne_nil ht h).elim)

/-- The per-leaf fallback uses the supplied admissible stage designs and the fixed
numbering of the balanced tree. -/
noncomputable def smallTreeLocal (n t : ℕ) (_hn : 2 ≤ n) (ht : 2 ≤ t)
    (G : TimingSmallTreeDesigns n t) (hG : G.Admissible) : PreprocessedPIRScheme n (t + 1) :=
  (timingBalancedTree_numLeaves (s := t + 1) (by omega)) ▸
    branchScheme (smallTreeRoot n t ht G hG) (fun i => timingRecord (lagrangeWidth (firstTreeStage n)) i.val)

/-- The dense leaf tables in numbered server order. -/
noncomputable def smallTreeLayout (n t : ℕ) (hn : 2 ≤ n) (ht : 2 ≤ t)
    (G : TimingSmallTreeDesigns n t) (hG : G.Admissible) : LeafTableLayout n (t + 1) :=
  leafLayoutOf (smallTreeLocal n t hn ht G hG)

/-- The dense finite fallback with one concatenated stored string. -/
noncomputable def smallTreeScheme (n t : ℕ) (hn : 2 ≤ n) (ht : 2 ≤ t)
    (G : TimingSmallTreeDesigns n t) (hG : G.Admissible) : CommonPreprocessedPIRScheme n (t + 1) :=
  withCommonLeafStorage (smallTreeLocal n t hn ht G hG)

private theorem smallTreeBranch_followsLeaves {n s J : ℕ} {T : ServerTree} (hCount : T.numLeaves = s)
    (B : TreeBuild.Branch n T (Fin (lagrangeWidth J)) Unit)
    (construction : ∀ (S : Fin T.numLeaves → DepirStoredServer (Bits n)),
      DepirSubtreeExecution S (Fin (lagrangeWidth J)) Unit → Prop)
    (hRun : construction _ B.run) :
    let Q : PreprocessedPIRScheme n s := hCount ▸ branchScheme B (fun i => timingRecord (lagrangeWidth J) i.val)
    followsLeavesOn (J := J) (withCommonLeafStorage Q) (leafLayoutOf Q) T construction := by
  subst s
  dsimp only [followsLeavesOn]
  refine ⟨rfl, rfl, fun b => (B.servers b).answer, fun _ => rfl, fun _ _ _ => rfl,
    B.run, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, hRun⟩

/-- This same fallback scheme follows the exact timed construction on the supplied designs. -/
theorem smallTreeScheme_follows (n t : ℕ) (hn : 2 ≤ n) (ht : 2 ≤ t)
    (G : TimingSmallTreeDesigns n t) (hG : G.Admissible) :
    (smallTreeScheme n t hn ht G hG).FollowsTimingSmallTree (smallTreeLayout n t hn ht G hG) G := by
  refine ⟨hG, ?_⟩
  let J := firstTreeStage n
  let T := timingBalancedTree (t + 1)
  let L := stageLevelData J (Nat.clog 2 (t + 1)) G
  let B := smallTreeRoot n t ht G hG
  let task := smallTreeRootTask n t G
  let construction := fun (S : Fin T.numLeaves → DepirStoredServer (Bits n))
      (run : DepirSubtreeExecution S (Fin (lagrangeWidth J)) Unit) =>
    followsTimingDesignTree L T 0 (Nat.zero_le _) task.data (fun _ _ => False) run
  have hRun : construction _ B.run :=
    smallTreeExecution_follows L hG.2 (smallTreeQueryEmpty n t G) T task
      (by simpa only [Nat.zero_add] using smallTreeBalanced_height t)
      (fun h => (smallTreeBalanced_ne_nil ht h).elim) (fun _ _ => False)
      (fun h => (smallTreeBalanced_ne_nil ht h).elim)
  change followsLeavesOn (J := J) _ _ T construction
  exact smallTreeBranch_followsLeaves (timingBalancedTree_numLeaves (by omega)) B construction hRun

private theorem smallTreeExecution_storage_pos {n r : ℕ} (L : LevelData r) (hL : L.Valid)
    (hEmpty : ∀ ℓ, ∅ ∈ L.queryDictionary ℓ) (hEmptyA : ∀ ℓ, ∅ ∈ L.answerDictionary ℓ)
    (T : ServerTree) :
    ∀ {level : ℕ} {hLevel : level ≤ r} (u : SmallTreeTask n L level hLevel)
    (hHeight : level + T.height ≤ r) (base : T = .nil → TreeBuild.Branch n .nil u.X u.I),
    0 < u.data.componentCount →
    (∀ e b, 0 < ((base e).servers b).storedLength) →
    ∀ b, 0 < ((smallTreeExecution L hL hEmpty T u hHeight base).servers b).storedLength := by
  induction T with
  | nil =>
    intro level hLevel u hHeight base _ hBase b
    exact hBase rfl b
  | node a left right ih₁ ih₂ =>
    cases a
    intro level hLevel u hHeight base hCount _ b
    have hHeight₁ : level + 1 + left.height ≤ r := by
      have := Nat.le_max_left left.height right.height
      rw [BinaryTree.height] at hHeight
      omega
    have hHeight₂ : level + 1 + right.height ≤ r := by
      have := Nat.le_max_right left.height right.height
      rw [BinaryTree.height] at hHeight
      omega
    let hNext : level + 1 ≤ r := le_trans (Nat.le_add_right _ _) hHeight₁
    let ℓ : Fin r := ⟨level, hNext⟩
    let next := u.child hNext hL (hEmpty ℓ)
    let nextBase := u.leaf hNext
    have hAnswerCount : 0 < L.answerCount ℓ := by
      change 0 < ∑ s ∈ L.answerDictionary ℓ, (L.alphabetSize level hLevel) ^ s.card
      have hs := Finset.single_le_sum (f := fun a : Finset (Fin (L.width ℓ)) =>
        (L.alphabetSize level hLevel) ^ a.card) (fun _ _ => Nat.zero_le _) (hEmptyA ℓ)
      rw [Finset.card_empty, pow_zero] at hs
      exact hs
    have ha : 0 < u.answerLength hNext := Nat.mul_pos hCount hAnswerCount
    have hBase (b : Fin 1) : 0 < (nextBase.servers b).storedLength :=
      Nat.mul_pos (Nat.pow_pos (by decide)) ha
    let B₁ := smallTreeExecution L hL hEmpty left next hHeight₁ (fun _ => nextBase)
    let B₂ := smallTreeExecution L hL hEmpty right next hHeight₂ (fun _ => nextBase)
    change 0 < (TreeBuild.Branch.forkServers B₁ B₂ b).storedLength
    induction b using Fin.addCases with
    | left b =>
      rw [TreeBuild.Branch.forkServers_left]
      exact ih₁ next hHeight₁ (fun _ => nextBase) ha (fun _ => hBase) b
    | right b =>
      rw [TreeBuild.Branch.forkServers_right]
      exact ih₂ next hHeight₂ (fun _ => nextBase) ha (fun _ => hBase) b

private theorem smallTreeBranch_storage_pos {n s J : ℕ} {T : ServerTree} (hCount : T.numLeaves = s)
    (B : TreeBuild.Branch n T (Fin (lagrangeWidth J)) Unit)
    (hPositive : ∀ b, 0 < (B.servers b).storedLength) :
    let Q : PreprocessedPIRScheme n s := hCount ▸ branchScheme B (fun i => timingRecord (lagrangeWidth J) i.val)
    0 < (withCommonLeafStorage Q).dlen := by
  subst s
  change 0 < ∑ b, (B.servers b).storedLength
  let b : Fin T.numLeaves := ⟨0, T.numLeaves_pos⟩
  exact (hPositive b).trans_le
    (Finset.single_le_sum (f := fun b => (B.servers b).storedLength) (fun _ _ => Nat.zero_le _) (mem_univ b))

/-- The common dense stored string has positive length. -/
theorem smallTreeScheme_storage_pos (n t : ℕ) (hn : 2 ≤ n) (ht : 2 ≤ t)
    (G : TimingSmallTreeDesigns n t) (hG : G.Admissible) : 0 < (smallTreeScheme n t hn ht G hG).dlen := by
  apply smallTreeBranch_storage_pos (timingBalancedTree_numLeaves (by omega)) (smallTreeRoot n t ht G hG)
  exact smallTreeExecution_storage_pos _ hG.2 (smallTreeQueryEmpty n t G)
    (smallTreeAnswerEmpty n t G) _ (smallTreeRootTask n t G)
    (by simpa only [Nat.zero_add] using smallTreeBalanced_height t)
    (fun h => (smallTreeBalanced_ne_nil ht h).elim) Nat.one_pos
    (fun h => (smallTreeBalanced_ne_nil ht h).elim)

/-- The finite fallback is private against any coalition of at most `t` servers. -/
theorem smallTreeScheme_tPrivate (n t : ℕ) (hn : 2 ≤ n) (ht : 2 ≤ t)
    (G : TimingSmallTreeDesigns n t) (hG : G.Admissible) :
    (smallTreeScheme n t hn ht G hG).toPIRScheme.TPrivate t :=
  followsTimingSmallTree_tPrivate (smallTreeScheme_follows n t hn ht G hG)

/-- The finite fallback recovers the requested database bit on every seed. -/
theorem smallTreeScheme_correct (n t : ℕ) (hn : 2 ≤ n) (ht : 2 ≤ t)
    (G : TimingSmallTreeDesigns n t) (hG : G.Admissible) :
    (smallTreeScheme n t hn ht G hG).toPIRScheme.Correct (pirTask n) :=
  followsTimingSmallTree_correct (smallTreeScheme_follows n t hn ht G hG)

end DesignPIR.Lib.RTimingFacts
