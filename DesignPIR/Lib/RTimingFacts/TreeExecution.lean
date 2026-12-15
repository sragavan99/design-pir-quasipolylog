import DesignPIR.Lib.RTimingFacts.TreeLeaf

/-! The canonical client recursion on branches whose leaf tables use the timing order. -/

namespace DesignPIR.Lib.RTimingFacts

/-- A branch's client maps have the same types after permuting its leaf storage. -/
def reorderSubtreeExecution {DB X O : Type} {s : ℕ} {S : Fin s → DepirStoredServer DB}
    (run : DepirSubtreeExecution S X O) (coords : ∀ b, Equiv.Perm (Fin (S b).storedLength)) :
    DepirSubtreeExecution (fun b => reorderLeafServer (S b) (coords b)) X O :=
  ⟨run.seedLength, run.query, run.reconstruct⟩

/-- The permutation within a leaf's padded regions at the given parent level. -/
def reversesTreeRegions {DB : Type} (J jStar level : ℕ) (S : DepirStoredServer DB)
    (coord : Equiv.Perm (Fin S.storedLength)) : Prop :=
  ∃ h : S.storedLength = timingTreeLeafStorage J jStar level,
    coord = (finCongr h).trans
      ((reverseRegionOffsets (depirLevelBounds J jStar (level + 1)).componentCount
        (truncationBlocks (J - level * jStar) jStar)
        (summaryLength jStar (2 ^ (depirLevelBounds J jStar level).alphabetLog))).trans (finCongr h.symm))

private theorem leafPermutation_of_reversesTreeRegions {n J jStar level j : ℕ}
    (u : TreeBuild.TaskAt n J jStar level j) (hStar : 1 ≤ jStar) (hj : jStar < j)
    (coord : Equiv.Perm (Fin (u.leaf (treeConfiguration hStar) hj).storedLength))
    (hc : reversesTreeRegions J jStar level (u.leaf (treeConfiguration hStar) hj) coord) :
    coord = taskLeafPermutation u hStar hj := by
  obtain ⟨hLen, hc⟩ := hc
  rw [hc]
  have eq {N c d μ c' d' μ' : ℕ} (hc : c = c') (hd : d = d') (hμ : μ = μ')
      (h : N = c * 2 ^ (d * μ)) (h' : N = c' * 2 ^ (d' * μ')) :
      (finCongr h).trans ((reverseRegionOffsets c d μ).trans (finCongr h.symm)) =
        (finCongr h').trans ((reverseRegionOffsets c' d' μ').trans (finCongr h'.symm)) := by
    subst c d μ
    rfl
  exact eq rfl (congrArg (fun j => truncationBlocks j jStar) u.stage_eq.symm)
    (congrArg (summaryLength jStar) u.alphabet_card.symm) hLen rfl

/-- The leaf clause of the timing recursion, specialized to the concrete parent coordinates. -/
def timingLeafPredicate {n J jStar level j : ℕ} (u : TreeBuild.TaskAt n J jStar level j)
    (hStar : 1 ≤ jStar) (hj : jStar < j) (S : Fin 1 → DepirStoredServer (Bits n))
    (run : DepirSubtreeExecution S u.Query u.Output) : Prop :=
  run.seedLength = 0 ∧
  ∃ (hq : (S 0).queryLength = TreeBuild.targetLength J jStar (level + 1))
      (ha : (S 0).answerLength = TreeBuild.outputCount J jStar (level + 1)),
    (taskOrder u).TabulatesLeaf (timingTruncation hStar hj) u.task u.arity_le u.diamond
      (u.summaries (treeConfiguration hStar) hj) u.queryCoord u.answerCoord (S 0) hq ha ∧
    (∀ x ω i, run.query x ω 0 i = x (u.queryCoord.symm (Fin.cast hq i))) ∧
    ∀ x ω answers c, run.reconstruct x ω answers c = answers 0 (Fin.cast ha.symm (u.answerCoord c))

private theorem timingLeafBranch_matches {n J jStar level j : ℕ} (u : TreeBuild.TaskAt n J jStar level j)
    (hStar : 1 ≤ jStar) (hj : jStar < j)
    (coords : ∀ b, Equiv.Perm (Fin ((u.leafBranch (treeConfiguration hStar) hj).servers b).storedLength))
    (hCoords : ∀ b, reversesTreeRegions J jStar level
      ((u.leafBranch (treeConfiguration hStar) hj).servers b) (coords b)) :
    timingLeafPredicate u hStar hj _ (reorderSubtreeExecution
      (u.leafBranch (treeConfiguration hStar) hj).run coords) := by
  have hc := leafPermutation_of_reversesTreeRegions u hStar hj (coords (0 : Fin 1)) (hCoords (0 : Fin 1))
  refine ⟨rfl, rfl, rfl, ?_, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  change (taskOrder u).TabulatesLeaf (timingTruncation hStar hj) u.task u.arity_le u.diamond
    (u.summaries (treeConfiguration hStar) hj) u.queryCoord u.answerCoord
    (reorderLeafServer (u.leaf (treeConfiguration hStar) hj) (coords (0 : Fin 1))) rfl rfl
  simp only [hc]
  exact taskLeaf_tabulation u hStar hj

private theorem reversesTreeRegions_transport {DB : Type} {s J jStar : ℕ}
    {S S' : Fin s → DepirStoredServer DB} (h : S = S') (levels : Fin s → ℕ)
    (p' : ∀ b, Equiv.Perm (Fin (S' b).storedLength))
    (hp : ∀ b, reversesTreeRegions J jStar (levels b) (S' b) (p' b)) :
    ∀ b, reversesTreeRegions J jStar (levels b) (S b) ((h.symm ▸ p') b) := by
  subst S'
  exact hp

private theorem timingExecution_transport {DB : Type} [Finite DB] {T : ServerTree}
    {j jStar e D : ℕ} {Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
    [Fintype I] [Fintype O] {S S' : Fin T.numLeaves → DepirStoredServer DB}
    (h : S = S') (run : DepirSubtreeExecution S X O)
    (p' : ∀ b, Equiv.Perm (Fin (S' b).storedLength))
    {stages : (k : ℕ) → Option (TimingTruncation k jStar)}
    {ord : TimingMaskedOrder Alphabet X I O} {task : PolynomialSelectorTask DB Alphabet X I O D}
    {diamond : Alphabet} {leaf : (S : Fin 1 → DepirStoredServer DB) → DepirSubtreeExecution S X O → Prop}
    (hf : followsTimingMaskedTree jStar stages T j e ord task diamond leaf
      (reorderSubtreeExecution run (h.symm ▸ p'))) :
    followsTimingMaskedTree jStar stages T j e ord task diamond leaf
      (reorderSubtreeExecution (h ▸ run : DepirSubtreeExecution S' X O) p') := by
  subst S'
  exact hf

open private left_height right_height active_stage from DesignPIR.Lib.TreeBuild.Execution in
open private forkServers_eq_left forkServers_eq_right from DesignPIR.Lib.TreeBuild.Fork in
open Classical in
/-- The legacy client with every leaf's storage coordinates transported satisfies the timing
recursion. The only condition on a transported leaf's permutation is its parent-level layout. -/
theorem execution_followsTiming {n J jStar r : ℕ} (hStar : 1 ≤ jStar) (hJ : r * jStar < J)
    (T : ServerTree) :
    let cfg := treeConfiguration hStar
    ∀ {level j : ℕ} (u : TreeBuild.TaskAt n J jStar level j) (hHeight : level + T.height ≤ r)
    (base : T = .nil → TreeBuild.Branch n .nil u.X u.O)
    (leaf : (S : Fin 1 → DepirStoredServer (Bits n)) → DepirSubtreeExecution S u.X u.O → Prop),
    (∀ ht (coords : ∀ b, Equiv.Perm (Fin ((base ht).servers b).storedLength)),
      (∀ b, reversesTreeRegions J jStar (level - 1) ((base ht).servers b) (coords b)) →
      leaf _ (reorderSubtreeExecution (base ht).run coords)) →
    ∀ (coords : ∀ b, Equiv.Perm
      (Fin ((TreeBuild.execution cfg hJ T u hHeight base).servers b).storedLength)),
      (∀ b, reversesTreeRegions J jStar (level + T.leafDepth b - 1)
        ((TreeBuild.execution cfg hJ T u hHeight base).servers b) (coords b)) →
      followsTimingMaskedTree jStar (timingStages hStar) T j (TreeBuild.selectorDegree jStar level)
        (taskOrder u) u.task u.diamond leaf
        (reorderSubtreeExecution (TreeBuild.execution cfg hJ T u hHeight base).run coords) := by
  dsimp only
  induction T with
  | nil =>
    intro level j u hHeight base leaf hLeaf coords hCoords
    exact hLeaf rfl coords hCoords
  | node a left right ihLeft ihRight =>
    cases a
    intro level j u hHeight base leaf hLeaf coords hCoords
    let cfg := treeConfiguration hStar
    let hj := active_stage u hJ hHeight
    let child := u.child cfg hj
    let nextBase := u.leafBranch cfg hj
    let L := TreeBuild.execution cfg hJ left child (left_height hHeight) (fun _ => nextBase)
    let R := TreeBuild.execution cfg hJ right child (right_height hHeight) (fun _ => nextBase)
    let S := TreeBuild.Branch.forkServers L R
    let pL : ∀ b, Equiv.Perm (Fin (S (Fin.castAdd right.numLeaves b)).storedLength) :=
      fun b => coords (Fin.castAdd right.numLeaves b)
    let pR : ∀ b, Equiv.Perm (Fin (S (Fin.natAdd left.numLeaves b)).storedLength) :=
      fun b => coords (Fin.natAdd left.numLeaves b)
    have hL (b : Fin left.numLeaves) : reversesTreeRegions J jStar (level + 1 + ServerTree.leafDepth left b - 1)
        (S (Fin.castAdd right.numLeaves b)) (pL b) := by
      have hd : ServerTree.leafDepth (.node () left right) (Fin.castAdd right.numLeaves b) =
          ServerTree.leafDepth left b + 1 := Fin.addCases_left b
      have h := hCoords (Fin.castAdd right.numLeaves b)
      rwa [hd, show level + (ServerTree.leafDepth left b + 1) = level + 1 + ServerTree.leafDepth left b by omega] at h
    have hR (b : Fin right.numLeaves) : reversesTreeRegions J jStar (level + 1 + ServerTree.leafDepth right b - 1)
        (S (Fin.natAdd left.numLeaves b)) (pR b) := by
      have hd : ServerTree.leafDepth (.node () left right) (Fin.natAdd left.numLeaves b) =
          ServerTree.leafDepth right b + 1 := Fin.addCases_right b
      have h := hCoords (Fin.natAdd left.numLeaves b)
      rwa [hd, show level + (ServerTree.leafDepth right b + 1) = level + 1 + ServerTree.leafDepth right b by omega] at h
    let eqL := forkServers_eq_left L R
    let eqR := forkServers_eq_right L R
    let nextLeaf := timingLeafPredicate u hStar hj
    have htL := ihLeft child (left_height hHeight) (fun _ => nextBase) nextLeaf
      (fun _ p hp => timingLeafBranch_matches u hStar hj p (by simpa using hp))
      (eqL.symm ▸ pL) (reversesTreeRegions_transport eqL _ pL hL)
    have htR := ihRight child (right_height hHeight) (fun _ => nextBase) nextLeaf
      (fun _ p hp => timingLeafBranch_matches u hStar hj p (by simpa using hp))
      (eqR.symm ▸ pR) (reversesTreeRegions_transport eqR _ pR hR)
    rw [followsTimingMaskedTree]
    refine ⟨hStar, hj, u.degree_le, u.arity_le, timingTruncation hStar hj, u.summaries cfg hj,
      u.maskedAnswer, u.childTask cfg hj, _, _, u.queryCoord, u.answerCoord,
      reorderSubtreeExecution (TreeBuild.Branch.forkLeft L R) pL,
      reorderSubtreeExecution (TreeBuild.Branch.forkRight L R) pR, rfl,
      timingStages_of_lt hStar hj, u.summaries_valid cfg hj,
      taskSummaries_usesTimingLayout u hStar hj, taskOrder_ordersCoordinates u, u.maskedAnswer_spec,
      u.childTask_spec cfg hj, fun _ _ => rfl, fun _ _ _ _ => rfl, ?_, ?_⟩
    · have hf := timingExecution_transport eqL L.run pL htL
      rw [← child_taskOrder u hStar hj]
      exact hf
    · have hf := timingExecution_transport eqR R.run pR htR
      rw [← child_taskOrder u hStar hj]
      exact hf

end DesignPIR.Lib.RTimingFacts
