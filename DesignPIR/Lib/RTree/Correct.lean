import DesignPIR.Statements.Tower
import DesignPIR.Lib.MaskedTreeAlt.Correct
import DesignPIR.Lib.RTree.Storage

/-! Correctness of the masked tree with chosen generators, per-node letters and common storage.

The induction follows `Lib/MaskedTreeAlt/Correct.lean`, using the chosen stage designs and
each child's own padding.
-/

namespace DesignPIR.Lib.RTree

open Finset
open Classical
open DesignPIR.Lib.MaskedTreeAlt (executionScheme root_value)

/-- The masked answer is uniquely determined, so the reconstruction identity of the
two-server witness holds for any common answer of the specified form. -/
private theorem masked_decode (hMask : Statements.lem_joint_mask) (hTower : Statements.lem_tower)
    (choices : LagrangeFieldChoices)
    {DB Alphabet X I O : Type} [Finite DB] [Fintype Alphabet] [Fintype X] [DecidableEq X]
    [Fintype I] [Fintype O] {D j e : ℕ} (task : PolynomialSelectorTask DB Alphabet X I O D)
    (diamond : Alphabet) (hD : D ≤ lagrangeWidth j)
    (hAlphabet : 2 ≤ Fintype.card Alphabet) (hX : 1 ≤ Fintype.card X) (he : 1 ≤ e)
    (hO : 1 ≤ Fintype.card O) (hDegree : task.hasSelectorDegree e)
    (answer : DB → (MaskCoordinate X e (lagrangeQueryCap j) → F2) →
      (O × MaskCoordinate X e j → F2))
    (hAnswer : task.isMaskedAnswer (lagrangeTowerWith choices j) hD diamond
      (lagrangeQueryDictionary j) (lagrangeAnswerDictionary j) answer)
    (db : DB) (x : X → F2) (q : MaskCoordinate X e (lagrangeQueryCap j) → F2) (o : O) :
    (∑ s : MaskCoordinate X e j, cubeMono s.val x *
      (answer db q (o, s) + answer db (fun a => q a + cubeMono a.val x) (o, s))) =
      task.value db x o := by
  obtain ⟨hDesign, hQuery, hCap, -⟩ := hTower choices j
  obtain ⟨P, seed, qc, ac, common, hCorrect, _, _, _, _, hq, hCommon, ha, hr⟩ :=
    hMask DB Alphabet X I O hAlphabet e hX he hO D (lagrangeWidth j)
      (lagrangeQueryCap j) j hD diamond (lagrangeTowerWith choices j) hDesign hQuery hCap task hDegree
  have hEq : common = answer := by
    funext db q a
    obtain ⟨o, s⟩ := a
    exact (hCommon db q o s).trans (hAnswer db q o s).symm
  subst common
  let ω := seed.symm q
  have hSeed : seed ω = q := seed.apply_symm_apply q
  let answers := fun b => P.answer b db ((P.query x ω).2 b)
  have h0 (s : MaskCoordinate X e j) : answers 0 (ac 0 (o, s)) = answer db q (o, s) := by
    have hquery : (P.query x ω).2 0 = fun i => q ((qc 0).symm i) := by
      funext i
      obtain ⟨a, rfl⟩ := (qc 0).surjective i
      rw [Equiv.symm_apply_apply, (hq x ω a).1, hSeed]
    exact (congrArg (fun u => P.answer 0 db u (ac 0 (o, s))) hquery).trans (ha db 0 q (o, s))
  have h1 (s : MaskCoordinate X e j) :
      answers 1 (ac 1 (o, s)) = answer db (fun a => q a + cubeMono a.val x) (o, s) := by
    let q' : MaskCoordinate X e (lagrangeQueryCap j) → F2 := fun a => q a + cubeMono a.val x
    have hquery : (P.query x ω).2 1 = fun i => q' ((qc 1).symm i) := by
      funext i
      obtain ⟨a, rfl⟩ := (qc 1).surjective i
      rw [Equiv.symm_apply_apply, (hq x ω a).2, hSeed]
    exact (congrArg (fun u => P.answer 1 db u (ac 1 (o, s))) hquery).trans (ha db 1 q' (o, s))
  have h := congrFun (hCorrect db x ω) o
  change P.reconstruct (P.query x ω).1 answers o = _ at h
  rw [hr] at h
  simpa only [h0, h1] using h

/-- Recursion on the tree proves correctness from the local correctness of each masked
node and a leaf's direct return of its tabulated answer. -/
private theorem execution_correct (hMask : Statements.lem_joint_mask) (hTower : Statements.lem_tower)
    {DB : Type} [Finite DB] {jStar : ℕ} (choices : LagrangeFieldChoices) (nodes : ℕ → NodeChoice)
    (order : (j : ℕ) → TruncationBlockOrder j jStar)
    (basis : Module.Basis (Fin (stageFieldDegree jStar)) F2 (StageField jStar))
    (stages : (j : ℕ) → Option (DepirStageDataWith choices (nodes j) j jStar (order j)))
    (T : ServerTree) :
    ∀ {j e : ℕ} {Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
      [Fintype I] [Fintype O] {D : ℕ} {servers : Fin T.numLeaves → DepirStoredServer DB}
      (task : PolynomialSelectorTask DB Alphabet X I O D)
      (letters : MaskedTreeLetters jStar T Alphabet)
      (leaf : (S : Fin 1 → DepirStoredServer DB) → DepirSubtreeExecution S X O → Prop)
      (run : DepirSubtreeExecution servers X O),
      (∀ S leafRun, leaf S leafRun → (executionScheme leafRun).Correct task.value) →
      followsMaskedTreeWithLetters choices nodes jStar order basis stages T j e task letters leaf run →
      (executionScheme run).Correct task.value := by
  induction T with
  | nil =>
    intro j e Alphabet X I O _ _ _ _ _ D servers task letters leaf run hLeaf hRun
    exact hLeaf servers run hRun
  | node a left right ihLeft ihRight =>
    intro j e Alphabet X I O _ _ _ _ _ D servers task letters leaf run hLeaf hRun
    rw [followsMaskedTreeWithLetters] at hRun
    obtain ⟨-, -, hAlphabet, hX, he, hO, hDegree, hD, stage, summaries, answer, child,
      leftRun, rightRun, split, -, -, -, hAnswer, hChild, hQuery, hRecon, hLeft, hRight⟩ := hRun
    have leafCorrect (S : Fin 1 → DepirStoredServer DB)
        (leafRun : DepirSubtreeExecution S (MaskCoordinate X e (lagrangeQueryCap j))
          (O × MaskCoordinate X e j))
        (h : leafRun.seedLength = 0 ∧
          ∃ (gates : ℕ) (qc : MaskCoordinate X e (lagrangeQueryCap j) ≃ Fin (S 0).queryLength)
          (ac : (O × MaskCoordinate X e j) ≃ Fin (S 0).answerLength),
          task.tabulatesMaskedAnswer hD letters.1 stage.valid.labels_valid summaries answer
            (S 0) gates qc ac ∧
          (∀ q ω i, leafRun.query q ω 0 i = q (qc.symm i)) ∧
          ∀ q ω answers a, leafRun.reconstruct q ω answers a = answers 0 (ac a)) :
        (executionScheme leafRun).Correct child.value := by
      obtain ⟨-, gates, qc, ac, hTab, hq, hr⟩ := h
      obtain ⟨-, stored, input, C, -, -, -, -, hTabValue⟩ := hTab
      obtain ⟨-, -, -, -, hc⟩ := hChild
      intro db q ω
      change Bits leafRun.seedLength at ω
      funext a
      change leafRun.reconstruct q ω
        (fun b => (S b).answer ((S b).prep db) (leafRun.query q ω b)) a = _
      rw [hr, show leafRun.query q ω 0 = (fun i => q (qc.symm i)) from funext (hq q ω),
        hTabValue, hc]
    have hl := ihLeft child letters.2.1 _ leftRun leafCorrect hLeft
    have hr := ihRight child letters.2.2 _ rightRun leafCorrect hRight
    intro db x ω
    change Bits run.seedLength at ω
    funext o
    change run.reconstruct x ω
      (fun b => (servers b).answer ((servers b).prep db) (run.query x ω b)) o = _
    rw [hRecon]
    let q := (split ω).1
    let q' : MaskCoordinate X e (lagrangeQueryCap j) → F2 := fun s => q s + cubeMono s.val x
    have hL (b : Fin left.numLeaves) :
        run.query x ω (Fin.castAdd right.numLeaves b) = leftRun.query q (split ω).2.1 b := by
      rw [hQuery, Fin.addCases_left]
    have hR (b : Fin right.numLeaves) :
        run.query x ω (Fin.natAdd left.numLeaves b) = rightRun.query q' (split ω).2.2 b := by
      rw [hQuery, Fin.addCases_right]
    simp only [hL, hR]
    change (∑ s : MaskCoordinate X e j, cubeMono s.val x *
      (((executionScheme leftRun).reconstruct ((executionScheme leftRun).query q (split ω).2.1).1
        (fun b => (executionScheme leftRun).answer b db (((executionScheme leftRun).query q (split ω).2.1).2 b))) (o, s) +
        ((executionScheme rightRun).reconstruct ((executionScheme rightRun).query q' (split ω).2.2).1
        (fun b => (executionScheme rightRun).answer b db (((executionScheme rightRun).query q' (split ω).2.2).2 b))) (o, s))) = _
    obtain ⟨-, -, -, -, hChildValue⟩ := hChild
    simp only [hl db q (split ω).2.1, hr db q' (split ω).2.2, hChildValue]
    exact masked_decode hMask hTower choices task letters.1 hD hAlphabet hX he hO hDegree answer hAnswer db x q o

/-- Every prescribed masked tree computes PIR on the embedded records, with each leaf
reading its own block of the common stored string. -/
theorem follows_correct (hMask : Statements.lem_joint_mask) (hTower : Statements.lem_tower)
    {n s J jStar : ℕ} {P : CommonPreprocessedPIRScheme n s}
    {choices : LagrangeFieldChoices} {nodes : ℕ → NodeChoice} {T : ServerTree}
    {leaves : Fin s ≃ Fin T.numLeaves} {order : (j : ℕ) → TruncationBlockOrder j jStar}
    {basis : Module.Basis (Fin (stageFieldDegree jStar)) F2 (StageField jStar)}
    {padding : MaskedTreeLetters.Below jStar T F2}
    {L : LeafTableLayout n s} {hLen : P.dlen = L.storageLength}
    (h : P.FollowsMaskedTreeWithLetters choices nodes T leaves J jStar order basis padding L hLen) :
    P.toPIRScheme.Correct (pirTask n) := by
  obtain ⟨hStored, leafAnswer, hAnswer, record, task, run, seed, stages,
    hArrays, hSelectors, hCoefficient, hq, hr, hRun⟩ := h
  have hCorrect := execution_correct hMask hTower choices nodes order basis stages T task _ _ run
    (fun _ _ h => False.elim h) hRun
  intro db i ω
  change Bits P.slen at ω
  change P.reconstruct i ω (fun b => P.answer b (P.prep db) (P.query i ω b)) = _
  rw [hr]
  have hLeaf (b : Fin T.numLeaves) :
      P.answer (leaves.symm b) (P.prep db) (P.query i ω (leaves.symm b)) =
        leafAnswer (leaves.symm b) (L.table (leaves.symm b) db)
          (run.query (record i) (seed ω) b) := by
    have hBlock : (fun k => P.prep db (Fin.cast hLen.symm (L.address (leaves.symm b) k))) =
        L.table (leaves.symm b) db :=
      funext (readLeafAddress hStored (leaves.symm b) db)
    rw [hAnswer, hq, hBlock]
  simp only [hLeaf]
  exact (congrFun (hCorrect db (record i) (seed ω)) ()).trans
    (root_value record task hArrays hSelectors hCoefficient db i)

end DesignPIR.Lib.RTree
