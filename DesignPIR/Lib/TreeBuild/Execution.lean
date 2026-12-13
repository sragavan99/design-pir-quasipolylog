import DesignPIR.Lib.TreeBuild.Tasks
import DesignPIR.Lib.TreeBuild.Fork

/-! The recursive execution on the ordered selector tasks. -/

namespace DesignPIR.Lib.TreeBuild

/-- The full seed length is the sum of the masks of the internal nodes, in preorder. -/
def seedLength (J jStar : ℕ) : ServerTree → ℕ → ℕ
  | .nil, _ => 0
  | .node _ left right, level =>
    targetLength J jStar (level + 1) +
      (seedLength J jStar left (level + 1) + seedLength J jStar right (level + 1))

namespace TaskAt

variable {n J jStar level j : ℕ} (u : TaskAt n J jStar level j) (cfg : Configuration jStar)
variable (h : jStar < j)

/-- A leaf forwards its received mask and returns its packed answer. -/
noncomputable def leafBranch : Branch n .nil u.Query u.Output :=
  ⟨fun _ => u.leaf cfg h,
    ⟨0, fun query _ _ i => query (u.queryCoord.symm i),
      fun _ _ answers x => answers (0 : Fin 1) (u.answerCoord x)⟩⟩

open Classical in
/-- The leaf condition at the next level of the frozen masked-tree relation. -/
def leafPredicate (S : Fin 1 → DepirStoredServer (Bits n))
    (run : DepirSubtreeExecution S u.Query u.Output) : Prop :=
  run.seedLength = 0 ∧
  ∃ (g : ℕ) (qc : u.Query ≃ Fin (S 0).queryLength) (ac : u.Output ≃ Fin (S 0).answerLength),
    u.task.tabulatesMaskedAnswer u.arity_le u.diamond (cfg.stage j h).valid.labels_valid
      (u.summaries cfg h) u.maskedAnswer (S 0) g qc ac ∧
    (∀ q ω i, run.query q ω 0 i = q (qc.symm i)) ∧
    ∀ q ω answers a, run.reconstruct q ω answers a = answers 0 (ac a)

theorem leafBranch_matches :
    u.leafPredicate cfg h (u.leafBranch cfg h).servers (u.leafBranch cfg h).run :=
  ⟨rfl, _, u.queryCoord, u.answerCoord, u.leaf_tabulates cfg h, fun _ _ _ => rfl,
    fun _ _ _ _ => rfl⟩

end TaskAt

private theorem left_height {left right : ServerTree} {level r : ℕ}
    (h : level + (BinaryTree.node () left right).height ≤ r) :
    level + 1 + left.height ≤ r := by
  have hleft := le_max_left left.height right.height
  rw [BinaryTree.height] at h
  omega

private theorem right_height {left right : ServerTree} {level r : ℕ}
    (h : level + (BinaryTree.node () left right).height ≤ r) :
    level + 1 + right.height ≤ r := by
  have hright := le_max_right left.height right.height
  rw [BinaryTree.height] at h
  omega

private theorem active_stage {n J jStar level j r : ℕ} {left right : ServerTree}
    (u : TaskAt n J jStar level j) (hJ : r * jStar < J)
    (hHeight : level + (BinaryTree.node () left right).height ≤ r) : jStar < j := by
  have hlevel : level + 1 ≤ r := by have := left_height hHeight; omega
  have hmult := Nat.mul_le_mul_right jStar hlevel
  rw [Nat.add_mul, Nat.one_mul] at hmult
  have he := u.stage_eq
  omega

/-- Construct the subtree's programs as pure maps with their explicit leaf tables. -/
noncomputable def execution {n J jStar r : ℕ} (cfg : Configuration jStar) (hJ : r * jStar < J) :
    (T : ServerTree) → {level j : ℕ} → (u : TaskAt n J jStar level j) →
      level + T.height ≤ r →
      (T = .nil → Branch n .nil u.X u.O) → Branch n T u.X u.O
  | .nil, _, _, _, _, base => base rfl
  | .node () left right, _, _, u, hHeight, _ =>
    let hj := active_stage u hJ hHeight
    let child := u.child cfg hj
    let base := u.leafBranch cfg hj
    Branch.fork u.queryCoord
      (execution cfg hJ left child (left_height hHeight) (fun _ => base))
      (execution cfg hJ right child (right_height hHeight) (fun _ => base))
termination_by structural T => T

open Classical in
/-- At each internal node the operation is the frozen masked execution, and at each leaf
it is the chosen padded tabulation of the parent task. -/
theorem execution_follows {n J jStar r : ℕ} (cfg : Configuration jStar) (hJ : r * jStar < J)
    (T : ServerTree) :
    ∀ {level j : ℕ} (u : TaskAt n J jStar level j) (hHeight : level + T.height ≤ r)
    (base : T = .nil → Branch n .nil u.X u.O)
    (leaf : (S : Fin 1 → DepirStoredServer (Bits n)) → DepirSubtreeExecution S u.X u.O → Prop),
      (∀ ht, leaf (base ht).servers (base ht).run) →
      followsMaskedTree jStar cfg.stages T j (selectorDegree jStar level) u.task u.diamond leaf
        (execution cfg hJ T u hHeight base).run := by
  induction T with
  | nil =>
    intro level j u hHeight base leaf hLeaf
    exact hLeaf rfl
  | node a left right ihLeft ihRight =>
    cases a
    intro level j u hHeight base leaf hLeaf
    let h := active_stage u hJ hHeight
    let child := u.child cfg h
    let nextBase := u.leafBranch cfg h
    let L : Branch n left u.Query u.Output := execution cfg hJ left child (left_height hHeight) (fun _ => nextBase)
    let R : Branch n right u.Query u.Output := execution cfg hJ right child (right_height hHeight) (fun _ => nextBase)
    have hL := ihLeft child (left_height hHeight) (fun _ => nextBase) (u.leafPredicate cfg h)
      (fun _ => u.leafBranch_matches cfg h)
    have hR := ihRight child (right_height hHeight) (fun _ => nextBase) (u.leafPredicate cfg h)
      (fun _ => u.leafBranch_matches cfg h)
    exact Branch.fork_follows cfg.cutoff_pos h u.alphabet_card_ge_two u.target_card_pos
      (selectorDegree_pos jStar level) u.output_card_pos u.degree_le u.arity_le
      (cfg.stage j h) (cfg.stages_of_lt h) (u.summaries cfg h) (u.summaries_valid cfg h)
      (u.summaries_hasEntryLayout cfg h) u.maskedAnswer u.maskedAnswer_spec
      (u.childTask cfg h) (u.childTask_spec cfg h) u.queryCoord L R leaf hL hR

/-- Every leaf is exactly the table of one task on the path to it. -/
def HasLeafParent {n J jStar : ℕ} (cfg : Configuration jStar) (depth : ℕ)
    (server : DepirStoredServer (Bits n)) : Prop :=
  ∃ (level j : ℕ) (u : TaskAt n J jStar level j) (h : jStar < j),
    depth = level + 1 ∧ server = u.leaf cfg h

/-- Identify a leaf server with the tabulation of its concrete parent task. -/
theorem execution_leaf_parent {n J jStar r : ℕ} (cfg : Configuration jStar) (hJ : r * jStar < J)
    (T : ServerTree) :
    ∀ {level j : ℕ} (u : TaskAt n J jStar level j) (hHeight : level + T.height ≤ r)
    (base : T = .nil → Branch n .nil u.X u.O),
      (∀ ht, @HasLeafParent n J jStar cfg level ((base ht).servers (0 : Fin 1))) →
      ∀ b : Fin T.numLeaves, HasLeafParent (J := J) cfg (level + T.leafDepth b)
        ((execution cfg hJ T u hHeight base).servers b) := by
  induction T with
  | nil =>
    intro level j u hHeight base hBase b
    have hb : b = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst b
    simpa only [execution, ServerTree.leafDepth, Nat.add_zero] using hBase rfl
  | node a left right ihLeft ihRight =>
    cases a
    intro level j u hHeight base _ b
    let h := active_stage u hJ hHeight
    let child := u.child cfg h
    let nextBase := u.leafBranch cfg h
    let L : Branch n left u.Query u.Output := execution cfg hJ left child (left_height hHeight) (fun _ => nextBase)
    let R : Branch n right u.Query u.Output := execution cfg hJ right child (right_height hHeight) (fun _ => nextBase)
    have hBase : HasLeafParent (J := J) cfg (level + 1) (nextBase.servers (0 : Fin 1)) :=
      ⟨level, j, u, h, rfl, rfl⟩
    induction b using Fin.addCases with
    | left b =>
      have hDepth : ServerTree.leafDepth (BinaryTree.node () left right) (Fin.castAdd right.numLeaves b) =
          ServerTree.leafDepth left b + 1 := Fin.addCases_left b
      change HasLeafParent (J := J) cfg (level + ServerTree.leafDepth (BinaryTree.node () left right)
        (Fin.castAdd right.numLeaves b)) (Branch.forkServers L R (Fin.castAdd right.numLeaves b))
      rw [Branch.forkServers_left, hDepth, show level + (ServerTree.leafDepth left b + 1) =
        level + 1 + ServerTree.leafDepth left b by omega]
      exact ihLeft child (left_height hHeight) (fun _ => nextBase) (fun _ => hBase) b
    | right b =>
      have hDepth : ServerTree.leafDepth (BinaryTree.node () left right) (Fin.natAdd left.numLeaves b) =
          ServerTree.leafDepth right b + 1 := Fin.addCases_right b
      change HasLeafParent (J := J) cfg (level + ServerTree.leafDepth (BinaryTree.node () left right)
        (Fin.natAdd left.numLeaves b)) (Branch.forkServers L R (Fin.natAdd left.numLeaves b))
      rw [Branch.forkServers_right, hDepth, show level + (ServerTree.leafDepth right b + 1) =
        level + 1 + ServerTree.leafDepth right b by omega]
      exact ihRight child (right_height hHeight) (fun _ => nextBase) (fun _ => hBase) b

theorem execution_seedLength {n J jStar r : ℕ} (cfg : Configuration jStar) (hJ : r * jStar < J)
    (T : ServerTree) :
    ∀ {level j : ℕ} (u : TaskAt n J jStar level j) (hHeight : level + T.height ≤ r)
    (base : T = .nil → Branch n .nil u.X u.O),
      (∀ ht, (base ht).run.seedLength = 0) →
      (execution cfg hJ T u hHeight base).run.seedLength = seedLength J jStar T level := by
  induction T with
  | nil =>
    intro level j u hHeight base hBase
    exact hBase rfl
  | node a left right ihLeft ihRight =>
    cases a
    intro level j u hHeight base _
    let h := active_stage u hJ hHeight
    let child := u.child cfg h
    let nextBase := u.leafBranch cfg h
    let L : Branch n left u.Query u.Output := execution cfg hJ left child (left_height hHeight) (fun _ => nextBase)
    let R : Branch n right u.Query u.Output := execution cfg hJ right child (right_height hHeight) (fun _ => nextBase)
    have hL := ihLeft child (left_height hHeight) (fun _ => nextBase) (fun _ => rfl)
    have hR := ihRight child (right_height hHeight) (fun _ => nextBase) (fun _ => rfl)
    change (Branch.fork u.queryCoord L R).run.seedLength = _
    refine (Branch.fork_seedLength u.queryCoord L R).trans ?_
    change L.run.seedLength = _ at hL
    change R.run.seedLength = _ at hR
    change targetLength J jStar (level + 1) + (L.run.seedLength + R.run.seedLength) = _
    rw [hL, hR, seedLength]

end DesignPIR.Lib.TreeBuild
