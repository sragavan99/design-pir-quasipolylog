import DesignPIR.Defs.TimingSmallTree
import DesignPIR.Lib.RTimingFacts.TreeOrder
import DesignPIR.Lib.TreeBuild.Fork

/-! Dense fallback leaves, numbered design tasks and their exact tree execution. -/

namespace DesignPIR.Lib.RTimingFacts

open Finset
open TreeBuild (Branch)

private theorem smallTreeCardCoordinate {Alphabet : Type} [Fintype Alphabet] {w : ℕ}
    (U : Finset (Finset (Fin w))) :
    Fintype.card (TableCoordinate Alphabet U) = cost (Fintype.card Alphabet) U := by
  classical
  rw [Fintype.card_sigma, cost]
  simp only [Fintype.card_fun, Fintype.card_coe]
  exact U.sum_attach (fun u => Fintype.card Alphabet ^ u.card)

private def smallTreeDenseAddress (q a : ℕ) : Bits q × Fin a ≃ Fin (2 ^ q * a) :=
  (TwoBuild.bitCode.prodCongr (Equiv.refl _)).trans finProdFinEquiv

/-- Store every answer as a consecutive block, in numerical query order. -/
def smallTreeDenseServer {DB : Type} {q a : ℕ} (answer : DB → Bits q → Bits a) :
    DepirStoredServer DB :=
  ⟨2 ^ q * a, q, a, fun db h =>
    answer db ((smallTreeDenseAddress q a).symm h).1 ((smallTreeDenseAddress q a).symm h).2,
    fun stored v i => stored (smallTreeDenseAddress q a (v, i))⟩

theorem smallTreeDenseServer_stores {DB : Type} {q a : ℕ} (answer : DB → Bits q → Bits a) :
    (smallTreeDenseServer answer).StoresAllAnswers answer := by
  refine ⟨rfl, smallTreeDenseAddress q a, ?_, ?_, fun _ _ _ => rfl⟩
  · intro v i
    change i.val + a * (TwoBuild.bitCode v).val = timingBitValue v * a + i.val
    rw [timingBitValue_eq_bitCode]
    ac_rfl
  · intro db v i
    change answer db ((smallTreeDenseAddress q a).symm (smallTreeDenseAddress q a (v, i))).1
      ((smallTreeDenseAddress q a).symm (smallTreeDenseAddress q a (v, i))).2 = answer db v i
    rw [Equiv.symm_apply_apply]

/-- A numbered product task at a fixed level, with the capacity to run its design. -/
structure SmallTreeTask (n : ℕ) {r : ℕ} (L : LevelData r) (level : ℕ) (hLevel : level ≤ r) where
  X : Type
  I : Type
  [componentFintype : Fintype I]
  arity : ℕ
  data : TimingDesignTask (Bits n) (L.Alphabet level hLevel) X I arity
  letterCoord : L.Alphabet level hLevel ≃ Fin (L.alphabetSize level hLevel)
  letter_eq : data.letter = fun a => (letterCoord a).val
  arity_le : ∀ h : level < r, arity ≤ L.width ⟨level, h⟩

attribute [instance] SmallTreeTask.componentFintype

namespace SmallTreeTask

variable {n r level : ℕ} {L : LevelData r} {hLevel : level ≤ r}
variable (u : SmallTreeTask n L level hLevel) (hNext : level + 1 ≤ r)

abbrev Query := u.I × TableCoordinate (L.Alphabet level hLevel) (L.queryDictionary ⟨level, hNext⟩)
abbrev Answer := u.I × TableCoordinate (L.Alphabet level hLevel) (L.answerDictionary ⟨level, hNext⟩)
abbrev queryLength := u.data.componentCount * L.queryCount ⟨level, hNext⟩
abbrev answerLength := u.data.componentCount * L.answerCount ⟨level, hNext⟩

noncomputable def queryCoord : u.Query hNext ≃ Fin (u.queryLength hNext) :=
  (u.data.component.prodCongr ((TwoBuild.tableCoord _ u.letterCoord).trans
    (finCongr (smallTreeCardCoordinate _)))).trans finProdFinEquiv

noncomputable def answerCoord : u.Answer hNext ≃ Fin (u.answerLength hNext) :=
  (u.data.component.prodCongr ((TwoBuild.tableCoord _ u.letterCoord).trans
    (finCongr (smallTreeCardCoordinate _)))).trans finProdFinEquiv

theorem queryCoord_val (κ : u.I)
    (c : TableCoordinate (L.Alphabet level hLevel) (L.queryDictionary ⟨level, hNext⟩)) :
    (u.queryCoord hNext (κ, c)).val = (u.data.component κ).val *
      cost (L.alphabetSize level hLevel) (L.queryDictionary ⟨level, hNext⟩) +
      timingTableRank (L.alphabetSize level hLevel) u.data.letter c := by
  have hRank : timingTableRank (L.alphabetSize level hLevel) u.data.letter c =
      (TwoBuild.tableCoord _ u.letterCoord c).val := by
    rw [u.letter_eq]
    exact timingTableRank_eq_tableCoord u.letterCoord c
  rw [hRank]
  change (TwoBuild.tableCoord _ u.letterCoord c).val + _ * (u.data.component κ).val =
    (u.data.component κ).val * _ + (TwoBuild.tableCoord _ u.letterCoord c).val
  ac_rfl

theorem answerCoord_val (κ : u.I)
    (c : TableCoordinate (L.Alphabet level hLevel) (L.answerDictionary ⟨level, hNext⟩)) :
    (u.answerCoord hNext (κ, c)).val = (u.data.component κ).val *
      cost (L.alphabetSize level hLevel) (L.answerDictionary ⟨level, hNext⟩) +
      timingTableRank (L.alphabetSize level hLevel) u.data.letter c := by
  have hRank : timingTableRank (L.alphabetSize level hLevel) u.data.letter c =
      (TwoBuild.tableCoord _ u.letterCoord c).val := by
    rw [u.letter_eq]
    exact timingTableRank_eq_tableCoord u.letterCoord c
  rw [hRank]
  change (TwoBuild.tableCoord _ u.letterCoord c).val + _ * (u.data.component κ).val =
    (u.data.component κ).val * _ + (TwoBuild.tableCoord _ u.letterCoord c).val
  ac_rfl

open Classical in
noncomputable def selectors (x : u.X → F2) (κ : u.I) :
    Fin (L.width ⟨level, hNext⟩) → L.Alphabet level hLevel → F2 :=
  padSelectors (u.arity_le hNext) u.data.diamond (u.data.selectors x κ)

noncomputable def queryShift (x : u.X → F2) (c : u.Query hNext) : F2 :=
  selectorVector (u.selectors hNext x c.1) c.2

noncomputable def answerWeight (x : u.X → F2) (κ : u.I)
    (c : TableCoordinate (L.Alphabet level hLevel) (L.answerDictionary ⟨level, hNext⟩)) : F2 :=
  selectorVector (u.selectors hNext x κ) c

open Classical in
noncomputable def answer (db : Bits n) (y : u.Query hNext → F2) (c : u.Answer hNext) : F2 :=
  designAnswer (L.design ⟨level, hNext⟩)
    (padArray (u.arity_le hNext) u.data.diamond (u.data.arrays db c.1))
    (fun a => y (c.1, a)) c.2

/-- Number the next task by the current answer coordinates and query-table ranks. -/
noncomputable def child (hL : L.Valid) (hEmpty : ∅ ∈ L.queryDictionary ⟨level, hNext⟩) :
    SmallTreeTask n L (level + 1) hNext where
  X := u.Query hNext
  I := u.Answer hNext
  arity := L.degree ⟨level, hNext⟩
  data :=
    { arrays := fun db c g => u.data.childArray (L.design ⟨level, hNext⟩)
        (u.arity_le hNext) db c.1 c.2 g
      selectors := fun y c _ v => y (c.1, v)
      diamond := ⟨⟨∅, hEmpty⟩, fun _ => u.data.diamond⟩
      letter := timingTableRank (L.alphabetSize level hLevel) u.data.letter
      componentCount := u.answerLength hNext
      component := u.answerCoord hNext }
  letterCoord := TwoBuild.tableCoord _ u.letterCoord
  letter_eq := by
    funext c
    change TableCoordinate (L.Alphabet level hLevel) (L.queryDictionary ⟨level, hNext⟩) at c
    change timingTableRank _ u.data.letter c = (TwoBuild.tableCoord _ u.letterCoord c).val
    rw [u.letter_eq]
    exact timingTableRank_eq_tableCoord u.letterCoord c
  arity_le h := (hL.2.2 ⟨level, hNext⟩).2.2.2.2.2.2 h

noncomputable def packedAnswer (db : Bits n) (query : Bits (u.queryLength hNext)) :
    Bits (u.answerLength hNext) :=
  fun i => u.answer hNext db (fun c => query (u.queryCoord hNext c)) ((u.answerCoord hNext).symm i)

noncomputable def leaf : Branch n .nil (u.Query hNext) (u.Answer hNext) :=
  ⟨fun _ => smallTreeDenseServer (u.packedAnswer hNext),
    ⟨0, fun y _ _ i => y ((u.queryCoord hNext).symm i),
      fun _ _ answers c => answers (0 : Fin 1) (u.answerCoord hNext c)⟩⟩

open Classical in
def leafMatches (S : Fin 1 → DepirStoredServer (Bits n))
    (run : DepirSubtreeExecution S (u.Query hNext) (u.Answer hNext)) : Prop :=
  run.seedLength = 0 ∧
  ∃ (hq : (S 0).queryLength = u.queryLength hNext) (ha : (S 0).answerLength = u.answerLength hNext),
    (S 0).StoresAllAnswers (fun db query i =>
      u.answer hNext db (fun c => query (Fin.cast hq.symm (u.queryCoord hNext c)))
        ((u.answerCoord hNext).symm (Fin.cast ha i))) ∧
    (∀ y ω i, run.query y ω 0 i = y ((u.queryCoord hNext).symm (Fin.cast hq i))) ∧
    ∀ y ω answers c, run.reconstruct y ω answers c = answers 0 (Fin.cast ha.symm (u.answerCoord hNext c))

theorem leaf_matches :
    u.leafMatches hNext (u.leaf hNext).servers (u.leaf hNext).run :=
  ⟨rfl, rfl, rfl, smallTreeDenseServer_stores (u.packedAnswer hNext), fun _ _ _ => rfl,
    fun _ _ _ _ => rfl⟩

variable {left right : ServerTree}
variable (leftBranch : Branch n left (u.Query hNext) (u.Answer hNext))
variable (rightBranch : Branch n right (u.Query hNext) (u.Answer hNext))

/-- Join the two children using an independent mask and their two consecutive seeds. -/
noncomputable def fork : Branch n (.node () left right) u.X u.I :=
  let servers := Branch.forkServers leftBranch rightBranch
  let runL := Branch.forkLeft leftBranch rightBranch
  let runR := Branch.forkRight leftBranch rightBranch
  let seed := timingSplitSeed (u.queryCoord hNext) (l := runL.seedLength) (r := runR.seedLength)
  let rightQuery x ω := fun c => (seed ω).1 c + u.queryShift hNext x c
  ⟨servers, ⟨u.queryLength hNext + (runL.seedLength + runR.seedLength),
    fun x ω => Fin.addCases (motive := fun b => Bits (servers b).queryLength)
      (runL.query (seed ω).1 (seed ω).2.1) (runR.query (rightQuery x ω) (seed ω).2.2),
    fun x ω answers κ => ∑ c, u.answerWeight hNext x κ c *
      (runL.reconstruct (seed ω).1 (seed ω).2.1
        (fun b => answers (Fin.castAdd right.numLeaves b)) (κ, c) +
       runR.reconstruct (rightQuery x ω) (seed ω).2.2
        (fun b => answers (Fin.natAdd left.numLeaves b)) (κ, c))⟩⟩

end SmallTreeTask

open private forkServers_eq_left forkServers_eq_right from DesignPIR.Lib.TreeBuild.Fork

open Classical in
theorem SmallTreeTask.fork_follows {n r level : ℕ} {L : LevelData r} {hLevel : level ≤ r}
    (u : SmallTreeTask n L level hLevel) (hNext : level + 1 ≤ r)
    (hL : L.Valid) (hEmpty : ∅ ∈ L.queryDictionary ⟨level, hNext⟩)
    {left right : ServerTree}
    (B₁ : Branch n left (u.Query hNext) (u.Answer hNext))
    (B₂ : Branch n right (u.Query hNext) (u.Answer hNext))
    (leaf : (S : Fin 1 → DepirStoredServer (Bits n)) → DepirSubtreeExecution S u.X u.I → Prop)
    (h₁ : followsTimingDesignTree L left (level + 1) hNext
      (u.child hNext hL hEmpty).data (u.leafMatches hNext) B₁.run)
    (h₂ : followsTimingDesignTree L right (level + 1) hNext
      (u.child hNext hL hEmpty).data (u.leafMatches hNext) B₂.run) :
    followsTimingDesignTree L (.node () left right) level hLevel u.data leaf
      (u.fork hNext B₁ B₂).run := by
  have transport {T : ServerTree}
      {S S' : Fin T.numLeaves → DepirStoredServer (Bits n)}
      {run : DepirSubtreeExecution S (u.Query hNext) (u.Answer hNext)} (h : S = S')
      (hrun : followsTimingDesignTree L T (level + 1) hNext
        (u.child hNext hL hEmpty).data (u.leafMatches hNext) run) :
      followsTimingDesignTree L T (level + 1) hNext
        (u.child hNext hL hEmpty).data (u.leafMatches hNext)
        (h ▸ run : DepirSubtreeExecution S' (u.Query hNext) (u.Answer hNext)) := by
    subst S'
    exact hrun
  rw [followsTimingDesignTree]
  refine ⟨hNext, u.arity_le hNext, hEmpty, _, _, u.queryCoord hNext, u.answerCoord hNext,
    Branch.forkLeft B₁ B₂, Branch.forkRight B₁ B₂, rfl, u.queryCoord_val hNext, u.answerCoord_val hNext,
    fun _ _ => rfl, fun _ _ _ _ => rfl, ?_, ?_⟩
  · exact transport (forkServers_eq_left B₁ B₂) h₁
  · exact transport (forkServers_eq_right B₁ B₂) h₂

private theorem smallTreeLeftHeight {left right : ServerTree} {level r : ℕ}
    (h : level + (BinaryTree.node () left right).height ≤ r) : level + 1 + left.height ≤ r := by
  have hleft := le_max_left left.height right.height
  rw [BinaryTree.height] at h
  omega

private theorem smallTreeRightHeight {left right : ServerTree} {level r : ℕ}
    (h : level + (BinaryTree.node () left right).height ≤ r) : level + 1 + right.height ≤ r := by
  have hright := le_max_right left.height right.height
  rw [BinaryTree.height] at h
  omega

private theorem smallTreeNextLevel {left right : ServerTree} {level r : ℕ}
    (h : level + (BinaryTree.node () left right).height ≤ r) : level + 1 ≤ r :=
  le_trans (Nat.le_add_right _ _) (smallTreeLeftHeight h)

/-- Recursion on the fixed tree with the supplied designs and exact numbered leaf tables. -/
noncomputable def smallTreeExecution {n r : ℕ} (L : LevelData r) (hL : L.Valid)
    (hEmpty : ∀ ℓ, ∅ ∈ L.queryDictionary ℓ) :
    (T : ServerTree) → {level : ℕ} → {hLevel : level ≤ r} →
    (u : SmallTreeTask n L level hLevel) → level + T.height ≤ r →
    (T = .nil → Branch n .nil u.X u.I) → Branch n T u.X u.I
  | .nil, _, _, _, _, base => base rfl
  | .node () left right, level, _, u, hHeight, _ =>
    let hNext := smallTreeNextLevel hHeight
    let next := u.child hNext hL (hEmpty ⟨level, hNext⟩)
    let base := u.leaf hNext
    u.fork hNext
      (smallTreeExecution L hL hEmpty left next (smallTreeLeftHeight hHeight) (fun _ => base))
      (smallTreeExecution L hL hEmpty right next (smallTreeRightHeight hHeight) (fun _ => base))
termination_by structural T => T

open Classical in
theorem smallTreeExecution_follows {n r : ℕ} (L : LevelData r) (hL : L.Valid)
    (hEmpty : ∀ ℓ, ∅ ∈ L.queryDictionary ℓ) (T : ServerTree) :
    ∀ {level : ℕ} {hLevel : level ≤ r} (u : SmallTreeTask n L level hLevel)
    (hHeight : level + T.height ≤ r) (base : T = .nil → Branch n .nil u.X u.I)
    (leaf : (S : Fin 1 → DepirStoredServer (Bits n)) → DepirSubtreeExecution S u.X u.I → Prop),
    (∀ e, leaf (base e).servers (base e).run) →
    followsTimingDesignTree L T level hLevel u.data leaf
      (smallTreeExecution L hL hEmpty T u hHeight base).run := by
  induction T with
  | nil =>
    intro level hLevel u hHeight base leaf hLeaf
    exact hLeaf rfl
  | node a left right ih₁ ih₂ =>
    cases a
    intro level hLevel u hHeight base leaf _
    let hNext := smallTreeNextLevel hHeight
    let next := u.child hNext hL (hEmpty ⟨level, hNext⟩)
    let nextBase := u.leaf hNext
    have h₁ := ih₁ next (smallTreeLeftHeight hHeight) (fun _ => nextBase)
      (u.leafMatches hNext) (fun _ => u.leaf_matches hNext)
    have h₂ := ih₂ next (smallTreeRightHeight hHeight) (fun _ => nextBase)
      (u.leafMatches hNext) (fun _ => u.leaf_matches hNext)
    exact u.fork_follows hNext hL (hEmpty ⟨level, hNext⟩) _ _ leaf h₁ h₂

end DesignPIR.Lib.RTimingFacts
