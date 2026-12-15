import DesignPIR.Defs.TimingConstruction

/-! # The small-input branch of the timed tree scheme -/

namespace DesignPIR

open Finset Classical

/-- The designs chosen for `thm:t-private` at a database length in the finite fallback
range of `thm:depir-t`. The designs are parameters of this construction. -/
abbrev TimingSmallTreeDesigns (n t : ℕ) :=
  (ℓ : Fin (Nat.clog 2 (t + 1))) → MLPoly (Fin (2 ^ (firstTreeStage n + 10 * ℓ.val + 1) - 1))

/-- The stage designs and valid level data required by `thm:t-private`. -/
def TimingSmallTreeDesigns.Admissible {n t : ℕ} (G : TimingSmallTreeDesigns n t) : Prop :=
  (∀ ℓ, IsStageDesign (firstTreeStage n + 10 * ℓ.val) (G ℓ)) ∧
    (stageLevelData (firstTreeStage n) (Nat.clog 2 (t + 1)) G).Valid

/-- A single choice of fallback stage designs indexed by database length. -/
abbrev TimingFallbackFamily (t : ℕ) := (n : ℕ) → TimingSmallTreeDesigns n t

/-- The family supplies admissible designs at the lengths where the least cutoff
selects the finite fallback. -/
def TimingFallbackFamily.Admissible {t : ℕ} (fallback : TimingFallbackFamily t)
    (ε : ℝ) : Prop :=
  ∀ jStar, IsLeast (treeTimingStages t ε) jStar →
    ∀ n ≥ 2, ¬ depirTreeRange t ε (firstTreeStage n) jStar → (fallback n).Admissible

/-- A product task at a node of the fallback. Its alphabet and components have the
numberings inherited from the parent. -/
structure TimingDesignTask (DB Alphabet X I : Type) (D : ℕ) where
  arrays : DB → ProductArrays Alphabet D I
  selectors : (X → F2) → ProductSelectors Alphabet D I
  diamond : Alphabet
  letter : Alphabet → ℕ
  componentCount : ℕ
  component : I ≃ Fin componentCount

/-- List a term's query sets in the order of “Running times” and repeat the first
entry to fill the arity of the child task. -/
noncomputable def timingRepeatedSet {w : ℕ} (sets : Finset (Finset (Fin w))) (p : ℕ) : Finset (Fin w) :=
  let ordered := sets.toList.mergeSort fun u v => decide (¬ timingSetBefore v u)
  ordered[p]?.getD (ordered[0]?.getD ∅)

/-- The child arrays of `lem:rep-ordering`, with each term contributing to the row
obtained by listing and repeating the entries in order. -/
noncomputable def TimingDesignTask.childArray {DB Alphabet X I : Type} [Fintype Alphabet]
    {D w d : ℕ} {U A : Finset (Finset (Fin w))} (task : TimingDesignTask DB Alphabet X I D)
    (H : MLPoly (Fin w)) (hD : D ≤ w) (db : DB) (κ : I) (a : TableCoordinate Alphabet A)
    (g : Fin d → TableCoordinate Alphabet U) : F2 :=
  ∑ z ∈ univ.filter (fun z : Fin w → Alphabet => (fun p : a.1.val => z p) = a.2),
    padArray hD task.diamond (task.arrays db κ) z *
      ∑ m ∈ H.terms.filter (fun m => m.1 = a.1.val),
        if ∀ p : Fin d, (g p).1.val = timingRepeatedSet m.2 p.val ∧
          (g p).2 = (fun u : (g p).1.val => z u) then 1 else 0

/-- The recursion of `lem:subtree-scheme` on the chosen stage level data. A node's
seed is the ordered family of tables. The two queries are those tables and their
selector shift, and its reconstruction evaluates the componentwise design decoding.
At a leaf the dense answer table is in query order. -/
def followsTimingDesignTree {DB : Type} {r : ℕ} (L : LevelData r) :
    (T : ServerTree) → (level : ℕ) → (hLevel : level ≤ r) →
    ∀ {X I : Type} [Fintype I] {D : ℕ} {servers : Fin T.numLeaves → DepirStoredServer DB},
      TimingDesignTask DB (L.Alphabet level hLevel) X I D →
      ((S : Fin 1 → DepirStoredServer DB) → DepirSubtreeExecution S X I → Prop) →
      DepirSubtreeExecution servers X I → Prop
  | .nil, _, _, _, _, _, _, servers, _, leaf, run => leaf servers run
  | .node _ left right, level, hLevel, X, I, _, D, servers, task, _, run =>
    let Alphabet := L.Alphabet level hLevel
    let leftServers := fun b : Fin left.numLeaves => servers (Fin.castAdd right.numLeaves b)
    let rightServers := fun b : Fin right.numLeaves => servers (Fin.natAdd left.numLeaves b)
    ∃ (hNext : level + 1 ≤ r),
      let ℓ : Fin r := ⟨level, hNext⟩
      let q := L.alphabetSize level hLevel
      let U := L.queryDictionary ℓ
      let A := L.answerDictionary ℓ
      let Query := TableCoordinate Alphabet U
      let Answer := TableCoordinate Alphabet A
      ∃ (hD : D ≤ L.width ℓ) (hEmpty : ∅ ∈ U) (queryLength answerLength : ℕ)
        (queryCoord : I × Query ≃ Fin queryLength) (answerCoord : I × Answer ≃ Fin answerLength)
        (leftRun : DepirSubtreeExecution leftServers (I × Query) (I × Answer))
        (rightRun : DepirSubtreeExecution rightServers (I × Query) (I × Answer))
        (hSeed : run.seedLength = queryLength + (leftRun.seedLength + rightRun.seedLength)),
        let selectors := fun x κ => padSelectors hD task.diamond (task.selectors x κ)
        let seed := fun ω : Bits run.seedLength =>
          timingSplitSeed queryCoord (ω ∘ Fin.cast hSeed.symm)
        let rightQuery := fun (x : X → F2) ω (c : I × Query) =>
          (seed ω).1 c + selectorVector (selectors x c.1) c.2
        let answer := fun db (y : I × Query → F2) (c : I × Answer) =>
          designAnswer (L.design ℓ) (padArray hD task.diamond (task.arrays db c.1))
            (fun u => y (c.1, u)) c.2
        let child : TimingDesignTask DB (L.Alphabet (level + 1) hNext)
            (I × Query) (I × Answer) (L.degree ℓ) :=
          { arrays := fun db c g => task.childArray (L.design ℓ) hD db c.1 c.2 g
            selectors := fun y c _ u => y (c.1, u)
            diamond := ⟨⟨∅, hEmpty⟩, fun _ => task.diamond⟩
            letter := timingTableRank q task.letter
            componentCount := answerLength
            component := answerCoord }
        let leaf := fun (S : Fin 1 → DepirStoredServer DB)
            (leafRun : DepirSubtreeExecution S (I × Query) (I × Answer)) =>
          leafRun.seedLength = 0 ∧
          ∃ (hq : (S 0).queryLength = queryLength) (ha : (S 0).answerLength = answerLength),
            (S 0).StoresAllAnswers (fun db query i =>
              answer db (fun c => query (Fin.cast hq.symm (queryCoord c)))
                (answerCoord.symm (Fin.cast ha i))) ∧
            (∀ y ω i, leafRun.query y ω 0 i = y (queryCoord.symm (Fin.cast hq i))) ∧
            ∀ y ω answers c,
              leafRun.reconstruct y ω answers c = answers 0 (Fin.cast ha.symm (answerCoord c))
        (∀ κ c, (queryCoord (κ, c)).val =
          (task.component κ).val * cost q U + timingTableRank q task.letter c) ∧
        (∀ κ c, (answerCoord (κ, c)).val =
          (task.component κ).val * cost q A + timingTableRank q task.letter c) ∧
        (∀ x ω, run.query x ω =
          Fin.addCases (motive := fun b => Bits (servers b).queryLength)
            (leftRun.query (seed ω).1 (seed ω).2.1)
            (rightRun.query (rightQuery x ω) (seed ω).2.2)) ∧
        (∀ x ω answers κ, run.reconstruct x ω answers κ =
          ∑ c : Answer, selectorVector (selectors x κ) c *
            (leftRun.reconstruct (seed ω).1 (seed ω).2.1
              (fun b => answers (Fin.castAdd right.numLeaves b)) (κ, c) +
            rightRun.reconstruct (rightQuery x ω) (seed ω).2.2
              (fun b => answers (Fin.natAdd left.numLeaves b)) (κ, c))) ∧
        followsTimingDesignTree L left (level + 1) hNext child leaf leftRun ∧
        followsTimingDesignTree L right (level + 1) hNext child leaf rightRun
termination_by structural T => T

/-- The fallback scheme of `thm:t-private` on the same numbered balanced tree.
Each leaf stores all of its answers in query order inside the common string. -/
def CommonPreprocessedPIRScheme.FollowsTimingSmallTree {n t : ℕ}
    (P : CommonPreprocessedPIRScheme n (t + 1)) (layout : LeafTableLayout n (t + 1))
    (G : TimingSmallTreeDesigns n t) : Prop :=
  let J := firstTreeStage n
  let r := Nat.clog 2 (t + 1)
  let L := stageLevelData J r G
  G.Admissible ∧
  P.FollowsTimingLeaves layout J (fun _ run =>
    let root : TimingDesignTask (Bits n) F2 (Fin (lagrangeWidth J)) Unit (lagrangeWidth J) :=
      { arrays := fun db _ => timingDatabaseArray J db
        selectors := fun x _ => pointSelectors x
        diamond := 0
        letter := ZMod.val
        componentCount := 1
        component := Equiv.ofUnique _ _ }
    followsTimingDesignTree L (timingBalancedTree (t + 1)) 0 (Nat.zero_le r) root (fun _ _ => False) run)

/-- Choose the timed large or small branch using the standing conditions of
`thm:depir-t`. The small-case designs are fixed by the supplied family. -/
def CommonPreprocessedPIRScheme.FollowsTimedDepirTree {n t : ℕ}
    (P : CommonPreprocessedPIRScheme n (t + 1)) (L : LeafTableLayout n (t + 1))
    (ε : ℝ) (G : TimingSmallTreeDesigns n t) : Prop :=
  ∃ jStar, IsLeast (treeTimingStages t ε) jStar ∧
    if depirTreeRange t ε (firstTreeStage n) jStar then P.FollowsCanonicalTreeAt L jStar
    else P.FollowsTimingSmallTree L G

end DesignPIR
