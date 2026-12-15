import DesignPIR.Statements.DepirTree
import DesignPIR.Lib.Legacy.Statements.DepirTree
import DesignPIR.Statements.Tower
import DesignPIR.Lib.Legacy.Statements.Tower
import DesignPIR.Lib.TPrivate.PIR

/-! Correctness of an execution following the masked tree. -/

namespace DesignPIR.Lib.MaskedTreeAlt

open Finset
open Classical
open DesignPIR.Lib.TPrivate (extendDatabase product_task_extendDatabase)

/-- The masked answer is uniquely determined, so the reconstruction identity of the
two-server witness holds for any common answer of the specified form. -/
theorem masked_decode (hMask : Statements.lem_joint_mask) (hTower : Legacy.Statements.lem_tower)
    {DB Alphabet X I O : Type} [Finite DB] [Fintype Alphabet] [Fintype X] [DecidableEq X]
    [Fintype I] [Fintype O] {D j e : ℕ} (task : PolynomialSelectorTask DB Alphabet X I O D)
    (diamond : Alphabet) (hD : D ≤ lagrangeWidth j)
    (hAlphabet : 2 ≤ Fintype.card Alphabet) (hX : 1 ≤ Fintype.card X) (he : 1 ≤ e)
    (hO : 1 ≤ Fintype.card O) (hDegree : task.hasSelectorDegree e)
    (answer : DB → (MaskCoordinate X e (lagrangeQueryCap j) → F2) →
      (O × MaskCoordinate X e j → F2))
    (hAnswer : task.isMaskedAnswer (lagrangeTower j) hD diamond
      (lagrangeQueryDictionary j) (lagrangeAnswerDictionary j) answer)
    (db : DB) (x : X → F2) (q : MaskCoordinate X e (lagrangeQueryCap j) → F2) (o : O) :
    (∑ s : MaskCoordinate X e j, cubeMono s.val x *
      (answer db q (o, s) + answer db (fun a => q a + cubeMono a.val x) (o, s))) =
      task.value db x o := by
  obtain ⟨hDesign, hQuery, hCap, -⟩ := hTower j
  obtain ⟨P, seed, qc, ac, common, hCorrect, _, _, _, _, hq, hCommon, ha, hr⟩ :=
    hMask DB Alphabet X I O hAlphabet e hX he hO D (lagrangeWidth j)
      (lagrangeQueryCap j) j hD diamond (lagrangeTower j) hDesign hQuery hCap task hDegree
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

/-- View a subtree execution and its stored leaf servers as a scheme on the original database. -/
def executionScheme {DB X O : Type} {s : ℕ} {servers : Fin s → DepirStoredServer DB}
    (run : DepirSubtreeExecution servers X O) : Scheme DB (X → F2) (O → F2) s where
  Seed := Bits run.seedLength
  State := (X → F2) × Bits run.seedLength
  qlen b := (servers b).queryLength
  alen b := (servers b).answerLength
  query x ω := ((x, ω), run.query x ω)
  answer b db := (servers b).answer ((servers b).prep db)
  reconstruct st := run.reconstruct st.1 st.2

/-- Recursion on the tree proves correctness from the local correctness of each masked
node and a leaf's direct return of its tabulated answer. -/
theorem execution_correct (hMask : Statements.lem_joint_mask) (hTower : Legacy.Statements.lem_tower)
    {DB : Type} [Finite DB] {jStar : ℕ} (stages : (j : ℕ) → Option (DepirStageData j jStar))
    (T : ServerTree) :
    ∀ {j e : ℕ} {Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
      [Fintype I] [Fintype O] {D : ℕ} {servers : Fin T.numLeaves → DepirStoredServer DB}
      (task : PolynomialSelectorTask DB Alphabet X I O D) (diamond : Alphabet)
      (leaf : (S : Fin 1 → DepirStoredServer DB) → DepirSubtreeExecution S X O → Prop)
      (run : DepirSubtreeExecution servers X O),
      (∀ S leafRun, leaf S leafRun → (executionScheme leafRun).Correct task.value) →
      followsMaskedTree jStar stages T j e task diamond leaf run →
      (executionScheme run).Correct task.value := by
  induction T with
  | nil =>
    intro j e Alphabet X I O _ _ _ _ _ D servers task diamond leaf run hLeaf hRun
    exact hLeaf servers run hRun
  | node a left right ihLeft ihRight =>
    intro j e Alphabet X I O _ _ _ _ _ D servers task diamond leaf run hLeaf hRun
    rw [followsMaskedTree] at hRun
    obtain ⟨-, -, hAlphabet, hX, he, hO, hDegree, hD, stage, summaries, answer, child,
      leftRun, rightRun, split, -, -, -, hAnswer, hChild, hQuery, hRecon, hLeft, hRight⟩ := hRun
    have leafCorrect (S : Fin 1 → DepirStoredServer DB)
        (leafRun : DepirSubtreeExecution S (MaskCoordinate X e (lagrangeQueryCap j))
          (O × MaskCoordinate X e j))
        (h : leafRun.seedLength = 0 ∧
          ∃ (gates : ℕ) (qc : MaskCoordinate X e (lagrangeQueryCap j) ≃ Fin (S 0).queryLength)
          (ac : (O × MaskCoordinate X e j) ≃ Fin (S 0).answerLength),
          task.tabulatesMaskedAnswer hD diamond stage.valid.labels_valid summaries answer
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
    have hl := ihLeft child (fun _ => diamond) _ leftRun leafCorrect hLeft
    have hr := ihRight child (fun _ => diamond) _ rightRun leafCorrect hRight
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
    exact masked_decode hMask hTower task diamond hD hAlphabet hX he hO hDegree answer hAnswer db x q o

/-- At the root, the zero-extended arrays and point selectors recover the requested record. -/
theorem root_value {n w : ℕ} (record : Fin n ↪ Bits w)
    (task : PolynomialSelectorTask (Bits n) F2 (Fin w) Unit Unit w)
    (hArrays : ∀ db z, task.arrays db () z = ∑ i, if record i = z then db i else 0)
    (hSelectors : ∀ x p γ, task.selectors x () p γ = pointSelectors x p γ)
    (hCoefficient : task.coefficients () () = 1) (db : Bits n) (i : Fin n) :
    task.value db (record i) () = pirTask n db i := by
  have hA : (fun _ : Unit => task.arrays db ()) = fun _ => extendDatabase record db := by
    funext κ z
    exact hArrays db z
  have hS : task.selectors (record i) = fun _ => pointSelectors (record i) := by
    funext κ p γ
    exact hSelectors (record i) p γ
  simp only [PolynomialSelectorTask.value, Fintype.sum_unique, show (default : Unit) = () from rfl, hCoefficient,
    one_mul, hS]
  exact (congrArg (fun A => productTask F2 w Unit task.arityPositive (fun κ _ => A κ)
      db (fun _ => pointSelectors (record i)) ()) hA).trans
    (product_task_extendDatabase task.arityPositive record db i)

/-- Every prescribed masked tree computes PIR on the embedded records. -/
theorem follows_correct (hMask : Statements.lem_joint_mask) (hTower : Legacy.Statements.lem_tower)
    {n s J jStar : ℕ} {P : PreprocessedPIRScheme n s} {T : ServerTree}
    {leaves : Fin s ≃ Fin T.numLeaves} (h : P.followsMaskedTree T leaves J jStar) :
    P.toPIRScheme.Correct (pirTask n) := by
  obtain ⟨record, task, run, seed, stages, hArrays, hSelectors, hCoefficient, hq, hr, hRun⟩ := h
  have hCorrect := execution_correct hMask hTower stages T task 0 _ run
    (fun _ _ h => False.elim h) hRun
  intro db i ω
  change Bits P.slen at ω
  change P.reconstruct i ω (fun b => P.answer b (P.prep b db) (P.query i ω b)) = _
  rw [hr]
  simp only [hq]
  exact (congrFun (hCorrect db (record i) (seed ω)) ()).trans
    (root_value record task hArrays hSelectors hCoefficient db i)

end DesignPIR.Lib.MaskedTreeAlt
