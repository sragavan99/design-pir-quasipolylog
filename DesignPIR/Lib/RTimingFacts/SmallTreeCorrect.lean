import DesignPIR.Lib.RTimingFacts.SmallTreeOrdering
import DesignPIR.Lib.RTimingFacts.Tree
import DesignPIR.Lib.MaskedTreeAlt.Correct
import DesignPIR.Lib.Tasks.Shift
import DesignPIR.Lib.Tasks.Padding

/-! Correctness of the exact dense fallback execution. -/

namespace DesignPIR.Lib.RTimingFacts

open Finset Classical
open MaskedTreeAlt (executionScheme)

/-- Evaluate the database array of a timed design task against its given selectors. -/
def timingDesignTaskValue {DB Alphabet X I : Type} [Fintype Alphabet] {D : ℕ}
    (task : TimingDesignTask DB Alphabet X I D) (db : DB) (x : X → F2) (κ : I) : F2 :=
  ∑ z : Fin D → Alphabet, task.arrays db κ z * ∏ p, task.selectors x κ p (z p)

private theorem timingDesignNode_decode {Alphabet : Type} [Fintype Alphabet] {D w : ℕ}
    {U A : Finset (Finset (Fin w))} (F : MLPoly (Fin w)) (hF : IsDesign F)
    (hU : F.querySets ⊆ U) (hA : F.answerSets ⊆ A) (hD : D ≤ w) (diamond : Alphabet)
    (ξ : (Fin D → Alphabet) → F2) (τ : Fin D → Alphabet → F2)
    (Y : TableCoordinate Alphabet U → F2) :
    let τ' := padSelectors hD diamond τ
    let ξ' := padArray hD diamond ξ
    (∑ c : TableCoordinate Alphabet A, selectorVector τ' c *
      (designAnswer F ξ' Y c + designAnswer F ξ' (Y + selectorVector τ') c)) =
      ∑ z : Fin D → Alphabet, ξ z * ∏ p, τ p (z p) := by
  let τ' := padSelectors hD diamond τ
  let ξ' := padArray hD diamond ξ
  change (∑ c : TableCoordinate Alphabet A, selectorVector τ' c *
      (designAnswer F ξ' Y c + designAnswer F ξ' (Y + selectorVector τ') c)) = _
  calc
    _ = dotProduct (designAnswer (A := A) F ξ' (Y + selectorVector τ') +
        designAnswer (A := A) F ξ' Y) (selectorVector (S := A) τ') := by
      simp only [dotProduct, Pi.add_apply]
      apply sum_congr rfl
      intro c _
      ac_rfl
    _ = ∑ z : Fin w → Alphabet, ξ' z * ∏ p, τ' p (z p) := by
      simpa only [one_smul, one_mul] using Tasks.shift_identity F hF hU hA ξ' Y 1 τ'
    _ = _ := Tasks.sum_padArray_mul_prod_padSelectors hD diamond ξ τ

/-- At each internal node, the child task computes the parent's design answer.
The design shift identity then recovers the parent task's value. -/
theorem smallTreeExecution_correct {DB : Type} {r : ℕ} (L : LevelData r) (hL : L.Valid)
    (T : ServerTree) :
    ∀ {level : ℕ} {hLevel : level ≤ r} {X I : Type} [Fintype I] {D : ℕ}
      {servers : Fin T.numLeaves → DepirStoredServer DB}
      (task : TimingDesignTask DB (L.Alphabet level hLevel) X I D)
      (leaf : (S : Fin 1 → DepirStoredServer DB) → DepirSubtreeExecution S X I → Prop)
      (run : DepirSubtreeExecution servers X I),
      (∀ S leafRun, leaf S leafRun → (executionScheme leafRun).Correct (timingDesignTaskValue task)) →
      followsTimingDesignTree L T level hLevel task leaf run →
      (executionScheme run).Correct (timingDesignTaskValue task) := by
  induction T with
  | nil =>
    intro level hLevel X I _ D servers task leaf run hLeaf hRun
    exact hLeaf servers run hRun
  | node a left right ih₁ ih₂ =>
    intro level hLevel X I _ D servers task leaf run _ hRun
    rw [followsTimingDesignTree] at hRun
    obtain ⟨hNext, hD, hEmpty, qLen, aLen, qc, ac, leftRun, rightRun, hSeed, _, _, hq, hr, hl, hu⟩ := hRun
    let ℓ : Fin r := ⟨level, hNext⟩
    let Alphabet := L.Alphabet level hLevel
    let Query := TableCoordinate Alphabet (L.queryDictionary ℓ)
    let Answer := TableCoordinate Alphabet (L.answerDictionary ℓ)
    let seed := fun ω : Bits run.seedLength => timingSplitSeed qc (ω ∘ Fin.cast hSeed.symm)
    let selectors := fun x κ => padSelectors hD task.diamond (task.selectors x κ)
    let answer (db : DB) (y : I × Query → F2) (c : I × Answer) :=
      designAnswer (L.design ℓ) (padArray hD task.diamond (task.arrays db c.1))
        (fun u => y (c.1, u)) c.2
    let child : TimingDesignTask DB (L.Alphabet (level + 1) hNext)
        (I × Query) (I × Answer) (L.degree ℓ) :=
      { arrays := fun db c g => task.childArray (L.design ℓ) hD db c.1 c.2 g
        selectors := fun y c _ u => y (c.1, u)
        diamond := ⟨⟨∅, hEmpty⟩, fun _ => task.diamond⟩
        letter := timingTableRank (L.alphabetSize level hLevel) task.letter
        componentCount := aLen
        component := ac }
    let nextLeaf (S : Fin 1 → DepirStoredServer DB)
        (leafRun : DepirSubtreeExecution S (I × Query) (I × Answer)) :=
      leafRun.seedLength = 0 ∧
        ∃ (hq : (S 0).queryLength = qLen) (ha : (S 0).answerLength = aLen),
          (S 0).StoresAllAnswers (fun db query i =>
            answer db (fun c => query (Fin.cast hq.symm (qc c))) (ac.symm (Fin.cast ha i))) ∧
          (∀ y ω i, leafRun.query y ω 0 i = y (qc.symm (Fin.cast hq i))) ∧
          ∀ y ω answers c, leafRun.reconstruct y ω answers c = answers 0 (Fin.cast ha.symm (ac c))
    obtain ⟨hF, hU, hA, _, hne, hdeg, _⟩ := hL.2.2 ℓ
    have hChildValue (db : DB) (y : I × Query → F2) (c : I × Answer) :
        timingDesignTaskValue child db y c = answer db y c :=
      timingChildArray_answer task (L.design ℓ) hD hU hne hdeg db c.1 c.2 (fun u => y (c.1, u))
    have hLeafCorrect (S : Fin 1 → DepirStoredServer DB)
        (leafRun : DepirSubtreeExecution S (I × Query) (I × Answer)) (h : nextLeaf S leafRun) :
        (executionScheme leafRun).Correct (timingDesignTaskValue child) := by
      obtain ⟨_, hq, ha, hStores, hqRun, hrRun⟩ := h
      obtain ⟨_, addr, _, hPrep, hAnswer⟩ := hStores
      intro db y ω
      change Bits leafRun.seedLength at ω
      funext c
      change leafRun.reconstruct y ω (fun b => (S b).answer ((S b).prep db)
        (leafRun.query y ω b)) c = _
      rw [hrRun, hAnswer, hPrep, hChildValue]
      simp only [hqRun, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
    have hLeftCorrect := ih₁ child nextLeaf leftRun hLeafCorrect hl
    have hRightCorrect := ih₂ child nextLeaf rightRun hLeafCorrect hu
    intro db x ω
    change Bits run.seedLength at ω
    funext κ
    change run.reconstruct x ω
      (fun b => (servers b).answer ((servers b).prep db) (run.query x ω b)) κ = _
    rw [hr]
    let y := (seed ω).1
    let y' (c : I × Query) := y c + selectorVector (selectors x c.1) c.2
    have hLeftQuery (b : Fin left.numLeaves) :
        run.query x ω (Fin.castAdd right.numLeaves b) = leftRun.query y (seed ω).2.1 b := by
      rw [hq, Fin.addCases_left]
    have hRightQuery (b : Fin right.numLeaves) :
        run.query x ω (Fin.natAdd left.numLeaves b) = rightRun.query y' (seed ω).2.2 b := by
      rw [hq, Fin.addCases_right]
    simp only [hLeftQuery, hRightQuery]
    change (∑ c : Answer, selectorVector (selectors x κ) c *
      (((executionScheme leftRun).reconstruct ((executionScheme leftRun).query y (seed ω).2.1).1
        (fun b => (executionScheme leftRun).answer b db (((executionScheme leftRun).query y (seed ω).2.1).2 b))) (κ, c) +
        ((executionScheme rightRun).reconstruct ((executionScheme rightRun).query y' (seed ω).2.2).1
        (fun b => (executionScheme rightRun).answer b db (((executionScheme rightRun).query y' (seed ω).2.2).2 b))) (κ, c))) = _
    simp only [hLeftCorrect db y (seed ω).2.1, hRightCorrect db y' (seed ω).2.2, hChildValue]
    exact timingDesignNode_decode (L.design ℓ) hF hU hA hD task.diamond
      (task.arrays db κ) (task.selectors x κ) (fun u => y (κ, u))

/-- The numbered fallback execution recovers the desired bit of the original database. -/
theorem followsTimingSmallTree_correct {n t : ℕ} {P : CommonPreprocessedPIRScheme n (t + 1)}
    {layout : LeafTableLayout n (t + 1)} {G : TimingSmallTreeDesigns n t}
    (h : P.FollowsTimingSmallTree layout G) : P.toPIRScheme.Correct (pirTask n) := by
  obtain ⟨hG, hLeaves, hStored, localAnswer, hPrep, hAnswer, run, hSeed, hq, hr, hRun⟩ := h
  let J := firstTreeStage n
  let width := lagrangeWidth J
  let servers := fun b : Fin (timingBalancedTree (t + 1)).numLeaves =>
    let i := (timingLeafNumber hLeaves).symm b
    (⟨layout.length i, P.qlen i, P.alen i, layout.table i, localAnswer i⟩ : DepirStoredServer (Bits n))
  have hCorrect := smallTreeExecution_correct _ hG.2 _ _ _ run (fun _ _ e => False.elim e) hRun
  intro db i ω
  change Bits P.slen at ω
  change P.reconstruct i ω (fun b => P.answer b (P.prep db) (P.query i ω b)) = _
  rw [hr]
  have hServer (b : Fin (timingBalancedTree (t + 1)).numLeaves) :
      P.answer ((timingLeafNumber hLeaves).symm b) (P.prep db) (P.query i ω ((timingLeafNumber hLeaves).symm b)) =
        (servers b).answer ((servers b).prep db)
          (run.query (timingRecord width i.val) (ω ∘ Fin.cast hSeed.symm) b) := by
    simp only [hAnswer, hPrep, hq, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self,
      concatenate_at_address]
    rfl
  simp only [hServer]
  refine (congrFun (hCorrect db (timingRecord width i.val) (ω ∘ Fin.cast hSeed.symm)) ()).trans ?_
  have hRecord : ∀ j : Fin n, timingRecord width j.val = TreeBuild.record n j :=
    fun _ => rfl
  change (∑ z : Bits width, timingDatabaseArray J db z * ∏ p, pointSelectors (timingRecord width i.val) p (z p)) = db i
  have hDb : timingDatabaseArray J db = TPrivate.extendDatabase (TreeBuild.record n) db := by
    funext z
    change (∑ j : Fin n, if timingRecord width j.val = z then db j else 0) =
      ∑ j : Fin n, if TreeBuild.record n j = z then db j else 0
    simp only [hRecord]
  rw [hDb, hRecord]
  have hp : 1 ≤ width := by
    change 1 ≤ 2 ^ (J + 1) - 1
    have := Nat.one_lt_two_pow' J
    omega
  exact TPrivate.product_task_extendDatabase hp (TreeBuild.record n) db i

end DesignPIR.Lib.RTimingFacts
