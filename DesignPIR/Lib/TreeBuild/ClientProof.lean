import DesignPIR.Lib.TreeBuild.Client

/-! Agreement of the client lists with the query and reconstruction of the same scheme. -/

namespace DesignPIR.Lib.TreeBuild

private noncomputable def weightCoord {n J jStar level j : ℕ} (u : TaskAt n J jStar level j) :
    MaskCoordinate u.X (selectorDegree jStar level) j ≃
      Fin (TreeClient.maskLength (targetLength J jStar level)
        (selectorDegree jStar level * (J - level * jStar))) :=
  (maskCoord u.targetCoord (selectorDegree jStar level) j).trans
    (finCongr (by rw [u.stage_eq]))

private theorem answerCoord_val {n J jStar level j : ℕ} (u : TaskAt n J jStar level j)
    (o : u.O) (s : MaskCoordinate u.X (selectorDegree jStar level) j) :
    (u.answerCoord (o, s)).val = (finProdFinEquiv (u.outputCoord o, weightCoord u s)).val := by
  change (maskCoord u.targetCoord (selectorDegree jStar level) j s).val +
      TreeClient.maskLength (targetLength J jStar level) (selectorDegree jStar level * j) *
        (u.outputCoord o).val =
    (maskCoord u.targetCoord (selectorDegree jStar level) j s).val +
      TreeClient.maskLength (targetLength J jStar level)
        (selectorDegree jStar level * (J - level * jStar)) * (u.outputCoord o).val
  exact congrArg (fun count => (maskCoord u.targetCoord (selectorDegree jStar level) j s).val +
    count * (u.outputCoord o).val) (congrArg (fun k => TreeClient.maskLength (targetLength J jStar level)
      (selectorDegree jStar level * k)) u.stage_eq)

/-- The client sum uses the product order specified by the answer coordinates. -/
theorem encodedContract_matches {n J jStar level j : ℕ} (u : TaskAt n J jStar level j)
    (x : u.X → F2) (L R : u.Output → F2) :
    vectorList u.outputCoord (fun o => ∑ s : MaskCoordinate u.X (selectorDegree jStar level) j,
      cubeMono s.val x * (L (o,s) + R (o,s))) =
    encodedContract J jStar level (vectorList u.targetCoord x)
      (vectorList u.answerCoord L) (vectorList u.answerCoord R) := by
  have hw : monomialList (targetLength J jStar level) (selectorDegree jStar level)
      (J - level * jStar) (vectorList u.targetCoord x) =
        vectorList (weightCoord u) (fun s => cubeMono s.val x) := by
    rw [weightCoord, vectorList_cast, ← u.stage_eq]
    exact (vectorList_monomials u.targetCoord x).symm
  dsimp only [encodedContract]
  rw [hw]
  unfold vectorList
  congr 1
  funext i
  let o := u.outputCoord.symm i
  apply Fintype.sum_equiv (weightCoord u)
  intro s
  have hi : u.outputCoord o = i := Equiv.apply_symm_apply _ _
  have hidx := answerCoord_val u o s
  rw [hi] at hidx
  change cubeMono s.val x * (L (o,s) + R (o,s)) =
    (vectorList (weightCoord u) (fun a => cubeMono a.val x))[(weightCoord u s).val]?.getD 0 *
      ((vectorList u.answerCoord L)[(finProdFinEquiv (i, weightCoord u s)).val]?.getD 0 +
      (vectorList u.answerCoord R)[(finProdFinEquiv (i, weightCoord u s)).val]?.getD 0)
  rw [← hidx, vectorList_get, vectorList_get, vectorList_get]

/-- The query and reconstruction of an execution implement the corresponding coordinate lists. -/
structure ClientSpec {n J jStar : ℕ} (T : ServerTree) (level : ℕ) {X O : Type}
    {S : Fin T.numLeaves → DepirStoredServer (Bits n)}
    (target : X ≃ Fin (targetLength J jStar level)) (outputs : O ≃ Fin (outputCount J jStar level))
    (run : DepirSubtreeExecution S X O) : Prop where
  seed_length : run.seedLength = seedLength J jStar T level
  query_eq : ∀ x ω b, List.ofFn (run.query x ω b) =
    encodedQuery J jStar T level (vectorList target x) (List.ofFn ω) b
  reconstruct_eq : ∀ x ω answers, vectorList outputs (run.reconstruct x ω answers) =
    encodedReconstruct J jStar T level (vectorList target x) (List.ofFn ω)
      (fun b => List.ofFn (answers b))

private theorem ClientSpec.transport {n J jStar : ℕ} {T : ServerTree} {level : ℕ} {X O : Type}
    {S S' : Fin T.numLeaves → DepirStoredServer (Bits n)}
    {target : X ≃ Fin (targetLength J jStar level)} {outputs : O ≃ Fin (outputCount J jStar level)}
    {run : DepirSubtreeExecution S X O} (h : S = S') (hs : ClientSpec T level target outputs run) :
    ClientSpec T level target outputs (h ▸ run : DepirSubtreeExecution S' X O) := by
  subst S'
  exact hs

namespace TaskAt

variable {n J jStar level j : ℕ} (u : TaskAt n J jStar level j) (cfg : Configuration jStar)
variable (h : jStar < j)

theorem leafBranch_client :
    ClientSpec .nil (level + 1) u.queryCoord u.answerCoord (u.leafBranch cfg h).run := by
  refine ⟨rfl, fun _ _ _ => rfl, ?_⟩
  intro x ω answers
  apply congrArg List.ofFn
  funext i
  change answers (0 : Fin 1) (u.answerCoord (u.answerCoord.symm i)) = _
  rw [Equiv.apply_symm_apply]

end TaskAt

theorem fork_client {n J jStar level j : ℕ} (u : TaskAt n J jStar level j)
    {left right : ServerTree} (L : Branch n left u.Query u.Output)
    (R : Branch n right u.Query u.Output)
    (hL : ClientSpec left (level + 1) u.queryCoord u.answerCoord L.run)
    (hR : ClientSpec right (level + 1) u.queryCoord u.answerCoord R.run) :
    ClientSpec (.node () left right) level u.targetCoord u.outputCoord
      (Branch.fork u.queryCoord L R).run := by
  let runL := Branch.forkLeft L R
  let runR := Branch.forkRight L R
  have hl : ClientSpec left (level + 1) u.queryCoord u.answerCoord runL := by
    exact ClientSpec.transport _ hL
  have hr : ClientSpec right (level + 1) u.queryCoord u.answerCoord runR := by
    exact ClientSpec.transport _ hR
  let split (ω : Bits (Branch.fork u.queryCoord L R).run.seedLength) :=
    splitSeed u.queryCoord runL.seedLength runR.seedLength ω
  refine ⟨?_, ?_, ?_⟩
  · exact (Branch.fork_seedLength u.queryCoord L R).trans
      (congrArg₂ (fun l r => targetLength J jStar (level + 1) + (l + r))
        hL.seed_length hR.seed_length)
  · intro x ω b
    let inputs := childInputs J jStar level left (vectorList u.targetCoord x) (List.ofFn ω)
    obtain ⟨hml, hmr, hsl, hsr⟩ := childInputs_matches u left hl.seed_length x ω
    induction b using Fin.addCases with
    | left b =>
      have hCode : encodedQuery J jStar (.node () left right) level
          (vectorList u.targetCoord x) (List.ofFn ω) (Fin.castAdd right.numLeaves b) =
          encodedQuery J jStar left (level + 1) inputs.leftTarget inputs.leftSeed b := by
        change Fin.addCases (motive := fun _ => List F2)
          (encodedQuery J jStar left (level + 1) inputs.leftTarget inputs.leftSeed)
          (encodedQuery J jStar right (level + 1) inputs.rightTarget inputs.rightSeed)
          (Fin.castAdd right.numLeaves b) = _
        exact Fin.addCases_left b
      change List.ofFn (Fin.addCases (motive := fun b => Bits ((Branch.forkServers L R) b).queryLength)
        (runL.query (split ω).1 (split ω).2.1)
        (runR.query (Branch.rightQuery (split ω).1 x) (split ω).2.2)
        (Fin.castAdd right.numLeaves b)) = _
      rw [Fin.addCases_left, hCode]
      change inputs.leftTarget = _ at hml
      change inputs.leftSeed = _ at hsl
      rw [hml, hsl]
      exact hl.query_eq _ _ _
    | right b =>
      have hCode : encodedQuery J jStar (.node () left right) level
          (vectorList u.targetCoord x) (List.ofFn ω) (Fin.natAdd left.numLeaves b) =
          encodedQuery J jStar right (level + 1) inputs.rightTarget inputs.rightSeed b := by
        change Fin.addCases (motive := fun _ => List F2)
          (encodedQuery J jStar left (level + 1) inputs.leftTarget inputs.leftSeed)
          (encodedQuery J jStar right (level + 1) inputs.rightTarget inputs.rightSeed)
          (Fin.natAdd left.numLeaves b) = _
        exact Fin.addCases_right b
      change List.ofFn (Fin.addCases (motive := fun b => Bits ((Branch.forkServers L R) b).queryLength)
        (runL.query (split ω).1 (split ω).2.1)
        (runR.query (Branch.rightQuery (split ω).1 x) (split ω).2.2)
        (Fin.natAdd left.numLeaves b)) = _
      rw [Fin.addCases_right, hCode]
      change inputs.rightTarget = _ at hmr
      change inputs.rightSeed = _ at hsr
      rw [hmr, hsr]
      exact hr.query_eq _ _ _
  · intro x ω answers
    let inputs := childInputs J jStar level left (vectorList u.targetCoord x) (List.ofFn ω)
    obtain ⟨hml, hmr, hsl, hsr⟩ := childInputs_matches u left hl.seed_length x ω
    let aL (b : Fin left.numLeaves) :=
      answers (Fin.castAdd right.numLeaves b)
    let aR (b : Fin right.numLeaves) :=
      answers (Fin.natAdd left.numLeaves b)
    have hLeft := hl.reconstruct_eq (split ω).1 (split ω).2.1 aL
    have hRight := hr.reconstruct_eq (Branch.rightQuery (split ω).1 x) (split ω).2.2 aR
    change inputs.leftTarget = _ at hml
    change inputs.rightTarget = _ at hmr
    change inputs.leftSeed = _ at hsl
    change inputs.rightSeed = _ at hsr
    calc
      _ = encodedContract J jStar level (vectorList u.targetCoord x)
          (vectorList u.answerCoord (runL.reconstruct (split ω).1 (split ω).2.1 aL))
          (vectorList u.answerCoord (runR.reconstruct
            (Branch.rightQuery (split ω).1 x) (split ω).2.2 aR)) :=
        encodedContract_matches u x _ _
      _ = encodedContract J jStar level (vectorList u.targetCoord x)
          (encodedReconstruct J jStar left (level + 1) inputs.leftTarget inputs.leftSeed
            (fun b => List.ofFn (aL b)))
          (encodedReconstruct J jStar right (level + 1) inputs.rightTarget inputs.rightSeed
            (fun b => List.ofFn (aR b))) := by
        rw [hLeft, hRight, hml, hmr, hsl, hsr]
        rfl
      _ = _ := rfl

/-- The ordered client agrees with the pure list recurrence at every depth. -/
theorem execution_client {n J jStar r : ℕ} (cfg : Configuration jStar) (hJ : r * jStar < J)
    (T : ServerTree) :
    ∀ {level j : ℕ} (u : TaskAt n J jStar level j) (hHeight : level + T.height ≤ r)
    (base : T = .nil → Branch n .nil u.X u.O),
      (∀ ht, ClientSpec .nil level u.targetCoord u.outputCoord (base ht).run) →
      ClientSpec T level u.targetCoord u.outputCoord (execution cfg hJ T u hHeight base).run := by
  induction T with
  | nil => intro level j u hHeight base hBase; exact hBase rfl
  | node a left right ihLeft ihRight =>
    cases a
    intro level j u hHeight base _
    have hleft : level + 1 + left.height ≤ r := by
      have hMax := le_max_left left.height right.height
      rw [BinaryTree.height] at hHeight
      omega
    have hright : level + 1 + right.height ≤ r := by
      have hMax := le_max_right left.height right.height
      rw [BinaryTree.height] at hHeight
      omega
    have hj : jStar < j := by
      have hLevel : level + 1 ≤ r := by omega
      have h := Nat.mul_le_mul_right jStar hLevel
      rw [Nat.add_mul, Nat.one_mul] at h
      have hEq := u.stage_eq
      omega
    let child := u.child cfg hj
    let nextBase := u.leafBranch cfg hj
    let L : Branch n left u.Query u.Output := execution cfg hJ left child hleft (fun _ => nextBase)
    let R : Branch n right u.Query u.Output := execution cfg hJ right child hright (fun _ => nextBase)
    have hl := ihLeft child hleft (fun _ => nextBase) (fun _ => u.leafBranch_client cfg hj)
    have hr := ihRight child hright (fun _ => nextBase) (fun _ => u.leafBranch_client cfg hj)
    exact fork_client u L R hl hr

private theorem rootBranch_client {jStar n r : ℕ} (cfg : Configuration jStar) (T : ServerTree)
    (hT : T ≠ .nil) (hHeight : T.height ≤ r) (hJ : r * jStar < firstTreeStage n) :
    ClientSpec T 0 (root n jStar).targetCoord (root n jStar).outputCoord
      (rootBranch cfg T hT hHeight hJ).run :=
  execution_client cfg hJ T (root n jStar) (by simpa only [Nat.zero_add] using hHeight)
    (fun h => (hT h).elim) (fun h => (hT h).elim)

private theorem rootScheme_query {jStar n r : ℕ} (cfg : Configuration jStar) (T : ServerTree)
    (hT : T ≠ .nil) (hHeight : T.height ≤ r) (hJ : r * jStar < firstTreeStage n) (i : Fin n)
    (ω : Bits (rootScheme cfg T hT hHeight hJ).slen) (b : Fin T.numLeaves) :
    List.ofFn ((rootScheme cfg T hT hHeight hJ).query i ω b) =
      encodedQuery (firstTreeStage n) jStar T 0 (List.ofFn (record n i)) (List.ofFn ω) b :=
  (rootBranch_client cfg T hT hHeight hJ).query_eq _ _ _

private theorem rootScheme_reconstruct {jStar n r : ℕ} (cfg : Configuration jStar) (T : ServerTree)
    (hT : T ≠ .nil) (hHeight : T.height ≤ r) (hJ : r * jStar < firstTreeStage n) (i : Fin n)
    (ω : Bits (rootScheme cfg T hT hHeight hJ).slen)
    (answer : (b : Fin T.numLeaves) → Bits ((rootScheme cfg T hT hHeight hJ).alen b)) :
    (rootScheme cfg T hT hHeight hJ).reconstruct i ω answer =
      (encodedReconstruct (firstTreeStage n) jStar T 0 (List.ofFn (record n i)) (List.ofFn ω)
        (fun b => List.ofFn (answer b)))[0]?.getD 0 := by
  have h := (rootBranch_client cfg T hT hHeight hJ).reconstruct_eq (record n i) ω answer
  have hget := congrArg (fun l : List F2 => l[0]?.getD 0) h
  change (List.ofFn (fun k : Fin 1 => (rootBranch cfg T hT hHeight hJ).run.reconstruct
    (record n i) ω answer ((root n jStar).outputCoord.symm k)))[0]?.getD 0 =
      (encodedReconstruct (firstTreeStage n) jStar T 0 (List.ofFn (record n i)) (List.ofFn ω)
        (fun b => List.ofFn (answer b)))[0]?.getD 0 at hget
  rw [List.getElem?_ofFn, dite_eq_left (show 0 < (1 : ℕ) by decide)] at hget
  exact hget

private theorem transport_query {n s J jStar : ℕ} {T : ServerTree}
    (P : PreprocessedPIRScheme n T.numLeaves) (hCount : T.numLeaves = s) (i : Fin n)
    (h : ∀ ω b, List.ofFn (P.query i ω b) =
      encodedQuery J jStar T 0 (List.ofFn (record n i)) (List.ofFn ω) b) :
    let Q : PreprocessedPIRScheme n s := hCount ▸ P
    ∀ ω b, List.ofFn (Q.query i ω b) =
      encodedQuery J jStar T 0 (List.ofFn (record n i)) (List.ofFn ω) (finCongr hCount.symm b) := by
  subst s
  exact h

private theorem transport_reconstruct {n s J jStar : ℕ} {T : ServerTree}
    (P : PreprocessedPIRScheme n T.numLeaves) (hCount : T.numLeaves = s) (i : Fin n)
    (h : ∀ ω a, P.reconstruct i ω a =
      (encodedReconstruct J jStar T 0 (List.ofFn (record n i)) (List.ofFn ω)
        (fun b => List.ofFn (a b)))[0]?.getD 0) :
    let Q : PreprocessedPIRScheme n s := hCount ▸ P
    ∀ ω a, Q.reconstruct i ω a =
      (encodedReconstruct J jStar T 0 (List.ofFn (record n i)) (List.ofFn ω)
        (fun b => List.ofFn (a ((finCongr hCount.symm).symm b))))[0]?.getD 0 := by
  subst s
  exact h

/-- Querying the concrete TREE scheme needs only the record, seed and ordered coordinates. -/
theorem scheme_query {n t jStar : ℕ} (cfg : Configuration jStar) (hn : 2 ≤ n) (ht : 2 ≤ t)
    (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) (i : Fin n) :
    let P := scheme cfg n t hn ht hJ
    ∀ ω b, List.ofFn (P.query i ω b) =
      encodedQuery (firstTreeStage n) jStar (tree t) 0 (List.ofFn (record n i)) (List.ofFn ω)
        (leaves t b) :=
  transport_query _ (tree_numLeaves t) i
    (rootScheme_query cfg _ _ (tree_height_le t) hJ i)

/-- Reconstruction for every answer vector uses the list-based contraction on this same scheme. -/
theorem scheme_reconstruct {n t jStar : ℕ} (cfg : Configuration jStar) (hn : 2 ≤ n) (ht : 2 ≤ t)
    (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) (i : Fin n) :
    let P := scheme cfg n t hn ht hJ
    ∀ ω a, P.reconstruct i ω a =
      (encodedReconstruct (firstTreeStage n) jStar (tree t) 0 (List.ofFn (record n i)) (List.ofFn ω)
        (fun b => List.ofFn (a ((leaves t).symm b))))[0]?.getD 0 :=
  transport_reconstruct _ (tree_numLeaves t) i
    (rootScheme_reconstruct cfg _ _ (tree_height_le t) hJ i)

end DesignPIR.Lib.TreeBuild
