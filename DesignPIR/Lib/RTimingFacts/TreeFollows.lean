import DesignPIR.Lib.RTimingFacts.TreeExecution

/-! Connect the canonical balanced branch to its common stored string and public timing predicate. -/

namespace DesignPIR.Lib.RTimingFacts

private def branchScheme {n : ℕ} {T : ServerTree} {X : Type}
    (B : TreeBuild.Branch n T X Unit) (record : Fin n → X → F2) :
    PreprocessedPIRScheme n T.numLeaves :=
  ⟨B.run.seedLength, fun b => (B.servers b).storedLength, fun b => (B.servers b).queryLength,
    fun b => (B.servers b).answerLength, fun b => (B.servers b).prep,
    fun i ω => B.run.query (record i) ω, fun b => (B.servers b).answer,
    fun i ω answers => B.run.reconstruct (record i) ω answers ()⟩

private def reorderScheme {n s : ℕ} (P : PreprocessedPIRScheme n s)
    (coords : ∀ b, Equiv.Perm (Fin (P.dlen b))) : PreprocessedPIRScheme n s :=
  { P with
    prep := fun b db => P.prep b db ∘ coords b
    answer := fun b stored => P.answer b (stored ∘ (coords b).symm) }

private def branchCoordinates {n s : ℕ} {X : Type} {T : ServerTree}
    (B : TreeBuild.Branch n T X Unit) (record : Fin n → X → F2)
    (hCount : T.numLeaves = s)
    (coords : ∀ b, Equiv.Perm (Fin ((hCount ▸ branchScheme B record : PreprocessedPIRScheme n s).dlen b))) :
    ∀ b, Equiv.Perm (Fin (B.servers b).storedLength) := by
  subst s
  exact coords

private theorem branchCoordinates_reversesTreeRegions {n s : ℕ} {X : Type} {T : ServerTree}
    (B : TreeBuild.Branch n T X Unit) (record : Fin n → X → F2) (hCount : T.numLeaves = s)
    (coords : ∀ b, Equiv.Perm (Fin ((hCount ▸ branchScheme B record : PreprocessedPIRScheme n s).dlen b)))
    (J jStar : ℕ)
    (hCoords : ∀ b : Fin s, reversesTreeRegions J jStar
      (T.leafDepth (finCongr hCount.symm b) - 1)
      (TreeBuild.serverAt (hCount ▸ branchScheme B record : PreprocessedPIRScheme n s) b) (coords b)) :
    ∀ b, reversesTreeRegions J jStar (T.leafDepth b - 1) (B.servers b)
      (branchCoordinates B record hCount coords b) := by
  subst s
  simpa only [finCongr_refl, Equiv.refl_apply, branchCoordinates, TreeBuild.serverAt, branchScheme]
    using hCoords

private def followsLeavesOn {n s J : ℕ} (P : CommonPreprocessedPIRScheme n s)
    (L : LeafTableLayout n s) (T : ServerTree)
    (construction : ∀ (S : Fin T.numLeaves → DepirStoredServer (Bits n)),
      DepirSubtreeExecution S (Fin (lagrangeWidth J)) Unit → Prop) : Prop :=
    ∃ (hLeaves : T.numLeaves = s) (hStored : P.dlen = L.storageLength)
      (localAnswer : (b : Fin s) → Bits (L.length b) → Bits (P.qlen b) → Bits (P.alen b)),
      (∀ db, P.prep db = L.concatenate db ∘ Fin.cast hStored) ∧
      (∀ b stored query, P.answer b stored query =
        localAnswer b (fun i => stored (Fin.cast hStored.symm (L.address b i))) query) ∧
      let leaves := finCongr hLeaves.symm
      let servers := fun b : Fin T.numLeaves =>
        let i := leaves.symm b
        (⟨L.length i, P.qlen i, P.alen i, L.table i, localAnswer i⟩ : DepirStoredServer (Bits n))
      ∃ (run : DepirSubtreeExecution servers (Fin (lagrangeWidth J)) Unit)
        (hSeed : P.slen = run.seedLength),
        (∀ i ω b, P.query i ω (leaves.symm b) =
          run.query (timingRecord (lagrangeWidth J) i.val) (ω ∘ Fin.cast hSeed.symm) b) ∧
        (∀ i ω answers, P.reconstruct i ω answers =
          run.reconstruct (timingRecord (lagrangeWidth J) i.val) (ω ∘ Fin.cast hSeed.symm)
            (fun b => answers (leaves.symm b)) ()) ∧
        construction servers run

private theorem branch_followsLeaves {n s J : ℕ} {T : ServerTree} (hCount : T.numLeaves = s)
    (B : TreeBuild.Branch n T (Fin (lagrangeWidth J)) Unit)
    (coords : ∀ b, Equiv.Perm (Fin ((hCount ▸ branchScheme B
      (fun i => timingRecord (lagrangeWidth J) i.val) : PreprocessedPIRScheme n s).dlen b)))
    (construction : ∀ (S : Fin T.numLeaves → DepirStoredServer (Bits n)),
      DepirSubtreeExecution S (Fin (lagrangeWidth J)) Unit → Prop)
    (hRun : construction _ (reorderSubtreeExecution B.run
      (branchCoordinates B (fun i => timingRecord (lagrangeWidth J) i.val) hCount coords))) :
    let Q := reorderScheme (hCount ▸ branchScheme B (fun i => timingRecord (lagrangeWidth J) i.val) :
      PreprocessedPIRScheme n s) coords
    let P := withCommonLeafStorage Q
    let L := leafLayoutOf Q
    followsLeavesOn (J := J) P L T construction := by
  subst s
  dsimp only [followsLeavesOn]
  let localAnswer := fun b => (reorderLeafServer (B.servers b) (coords b)).answer
  refine ⟨rfl, rfl, localAnswer, fun _ => rfl, fun _ _ _ => rfl,
    reorderSubtreeExecution B.run coords, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, hRun⟩

/-- The high-first common tree implements the exact canonical predicate at any admissible cutoff. -/
theorem TREE_followsCanonicalTreeAt (n t jStar : ℕ) (hn : 2 ≤ n) (ht : 2 ≤ t)
    (hStar : 1 ≤ jStar) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) :
    (TREE n t jStar hn ht hStar hJ).FollowsCanonicalTreeAt (treeLayout n t jStar hn ht hStar hJ) jStar := by
  let J := firstTreeStage n
  let T := TreeBuild.tree t
  let hCount : T.numLeaves = t + 1 := TreeBuild.tree_numLeaves t
  let cfg := treeConfiguration hStar
  let hT : T ≠ .nil := TreeBuild.tree_ne_nil (by omega)
  let B := TreeBuild.rootBranch cfg T hT (TreeBuild.tree_height_le t) hJ
  let record := fun i : Fin n => timingRecord (lagrangeWidth J) i.val
  let coords : ∀ b, Equiv.Perm (Fin ((hCount ▸ branchScheme B record :
      PreprocessedPIRScheme n (t + 1)).dlen b)) :=
    treeLeafAddress n t jStar hn ht hStar hJ
  have hCoords (b : Fin (t + 1)) :
      reversesTreeRegions J jStar (T.leafDepth (finCongr hCount.symm b) - 1)
        (TreeBuild.serverAt (hCount ▸ branchScheme B record : PreprocessedPIRScheme n (t + 1)) b)
        (coords b) :=
    ⟨treeLegacy_storageLength n t jStar hn ht hStar hJ b, rfl⟩
  let construction := fun (S : Fin T.numLeaves → DepirStoredServer (Bits n))
      (run : DepirSubtreeExecution S (Fin (lagrangeWidth J)) Unit) =>
    ∃ stages : (j : ℕ) → Option (TimingTruncation j jStar),
      followsTimingMaskedTree jStar stages T J 1 (timingRootOrder J)
        (timingRootTask n J) 0 (fun _ _ => False) run
  have hRun : construction _ (reorderSubtreeExecution B.run (branchCoordinates B record hCount coords)) := by
    have hPerm := branchCoordinates_reversesTreeRegions B record hCount coords J jStar hCoords
    have hExec := execution_followsTiming hStar hJ T (TreeBuild.root n jStar)
      (by simpa only [Nat.zero_add] using TreeBuild.tree_height_le t) (fun h => (hT h).elim)
      (fun _ _ => False) (fun h => (hT h).elim) (branchCoordinates B record hCount coords)
      (fun b => by rw [Nat.zero_add]; exact hPerm b)
    change followsTimingMaskedTree jStar (timingStages hStar) T J 1
      (taskOrder (TreeBuild.root n jStar)) (TreeBuild.rootTask n) (0 : F2) (fun _ _ => False) _ at hExec
    rw [root_taskOrder, rootTask_eq_timingRootTask] at hExec
    exact ⟨timingStages hStar, hExec⟩
  refine ⟨ht, hStar, hJ, ?_⟩
  change followsLeavesOn (J := J) _ _ (timingBalancedTree (t + 1))
    (fun _ run => ∃ stages : (j : ℕ) → Option (TimingTruncation j jStar),
      followsTimingMaskedTree jStar stages (timingBalancedTree (t + 1)) J 1
        (timingRootOrder J) (timingRootTask n J) 0 (fun _ _ => False) run)
  rw [← tree_eq_timingBalancedTree t]
  exact branch_followsLeaves hCount B coords construction hRun

/-- At the least admissible cutoff, the standing range gives the timed large-tree branch. -/
theorem TREE_followsCanonicalTree {n t : ℕ} {ε : ℝ} (hn : 2 ≤ n) (ht : 2 ≤ t) (hε : 0 < ε)
    (hRange : depirTreeRange t ε (firstTreeStage n) (TreeBuild.leastStage t ε hε)) :
    let jStar := TreeBuild.leastStage t ε hε
    let hStar := TreeBuild.leastStage_pos t ε hε
    (TREE n t jStar hn ht hStar hRange.1).FollowsCanonicalTree
      (treeLayout n t jStar hn ht hStar hRange.1) ε :=
  ⟨_, TreeBuild.leastStage_spec t ε hε, hRange, TREE_followsCanonicalTreeAt n t _ hn ht _ hRange.1⟩

end DesignPIR.Lib.RTimingFacts
