import DesignPIR.Defs.TimingTwoServer

/-! # The ordered masked tree in “Running times” -/

namespace DesignPIR

open Finset Classical

/-- The part of a node's representation inherited from its ancestors. The component
count includes the unused codes reserved by the padded layout. -/
structure TimingMaskedOrder (Alphabet X I O : Type) where
  alphabetBits : ℕ
  letter : Alphabet → ℕ
  regionCount : ℕ
  component : I → ℕ
  targetLength : ℕ
  target : X ≃ Fin targetLength
  outputCount : ℕ
  output : O ≃ Fin outputCount

/-- The root has binary letters, one component with the empty code and one output.
Its target is the binary record. -/
def timingRootOrder (J : ℕ) : TimingMaskedOrder F2 (Fin (lagrangeWidth J)) Unit Unit where
  alphabetBits := 1
  letter := ZMod.val
  regionCount := 1
  component _ := 0
  targetLength := lagrangeWidth J
  target := Equiv.refl _
  outputCount := 1
  output := Equiv.ofUnique _ _

/-- The task at the root of the timed masked tree. -/
def timingRootTask (n J : ℕ) :
    PolynomialSelectorTask (Bits n) F2 (Fin (lagrangeWidth J)) Unit Unit (lagrangeWidth J) where
  arityPositive := by
    have h : 1 < 2 ^ (J + 1) := Nat.one_lt_two_pow (by omega)
    unfold lagrangeWidth
    omega
  arrays db _ := timingDatabaseArray J db
  selectors x _ := pointSelectors x
  coefficients _ _ := 1

/-- The child alphabet codes concatenate the letters of a terminal word. Child
component codes append a padded path and shared word after the parent code. -/
noncomputable def TimingMaskedOrder.child {Alphabet X I O : Type} {j jStar e q a : ℕ}
    (order : TimingMaskedOrder Alphabet X I O) (stage : TimingTruncation j jStar)
    (query : MaskCoordinate X e (lagrangeQueryCap j) ≃ Fin q)
    (answer : O × MaskCoordinate X e j ≃ Fin a) :
    TimingMaskedOrder (Fin (lagrangeWidth jStar) → Alphabet)
      (MaskCoordinate X e (lagrangeQueryCap j)) (I × TabulationPair Alphabet stage.truncation.labels)
      (O × MaskCoordinate X e j) where
  alphabetBits := order.alphabetBits * lagrangeWidth jStar
  letter σ := ∑ i : Fin (lagrangeWidth jStar), order.letter (σ i) * (2 ^ order.alphabetBits) ^ i.val
  regionCount := order.regionCount * tabulationPairBound j jStar (2 ^ order.alphabetBits)
  component c :=
    timingChildRegion (tabulationPairBound j jStar (2 ^ order.alphabetBits)) (order.component c.1)
      (timingPairValue stage (2 ^ order.alphabetBits) order.letter c.2)
  targetLength := q
  target := query
  outputCount := a
  output := answer

/-- The mask query is ordered by its set ranks. The answer is ordered first by
the parent's output number and then by the ranks of the answer mask sets. -/
def TimingMaskedOrder.OrdersCoordinates {Alphabet X I O : Type} [Fintype X]
    {e j q a : ℕ} (order : TimingMaskedOrder Alphabet X I O)
    (query : MaskCoordinate X e (lagrangeQueryCap j) ≃ Fin q)
    (answer : O × MaskCoordinate X e j ≃ Fin a) : Prop :=
  (∀ s, (query s).val = timingMaskRank order.target s) ∧
  ∀ o s, (answer (o, s)).val =
    (order.output o).val * Fintype.card (MaskCoordinate X e j) + timingMaskRank order.target s

/-- The node reads its mask and then the seeds of the left and right subtrees as
consecutive parts of its bit seed. -/
def timingSplitSeed {Q : Type} {q l r : ℕ} (coords : Q ≃ Fin q) (ω : Bits (q + (l + r))) :
    (Q → F2) × Bits l × Bits r :=
  (fun s => ω (Fin.castAdd (l + r) (coords s)),
    fun i => ω (Fin.natAdd q (Fin.castAdd r i)),
    fun i => ω (Fin.natAdd q (Fin.natAdd l i)))

/-- A leaf consists of the padded component regions of its parent, with the actual
tabulated bits in their numbered positions and zero fill elsewhere. Its answer maps
these probes to the ordered output coordinates with the fixed decoding weights. -/
def TimingMaskedOrder.TabulatesLeaf {DB Alphabet X I O : Type} [Fintype Alphabet] [Fintype X]
    [DecidableEq X] [Fintype I] {D j jStar e q a : ℕ}
    (order : TimingMaskedOrder Alphabet X I O) (stage : TimingTruncation j jStar)
    (task : PolynomialSelectorTask DB Alphabet X I O D) (hD : D ≤ lagrangeWidth j) (diamond : Alphabet)
    (S : BlockSummaryFamily Alphabet stage.truncation.labels)
    (query : MaskCoordinate X e (lagrangeQueryCap j) ≃ Fin q)
    (answer : O × MaskCoordinate X e j ≃ Fin a) (server : DepirStoredServer DB)
    (hq : server.queryLength = q) (ha : server.answerLength = a) : Prop :=
  let childOrder := order.child stage query answer
  let d := truncationBlocks j jStar
  let μ := summaryLength jStar (Fintype.card Alphabet)
  server.storedLength = childOrder.regionCount * 2 ^ (d * μ) ∧
  ∃ address : (I × TabulationAddress Alphabet stage.truncation.labels) ↪ Fin server.storedLength,
    (∀ κ A, (address (κ, A)).val = timingTabulationIndex (childOrder.component (κ, A.1)) A.2) ∧
    (∀ db κ A, server.prep db (address (κ, A)) =
      tabulatedDatabase S (padArray hD diamond (task.arrays db κ)) A) ∧
    (∀ db i, i ∉ Set.range address → server.prep db i = 0) ∧
    ∀ stored received o s, server.answer stored received (Fin.cast ha.symm (answer (o, s))) =
      ∑ κ, ∑ p : TabulationPair Alphabet stage.truncation.labels,
        let Y := task.maskedTable hD diamond (lagrangeQueryDictionary j) κ
          (fun u => received (Fin.cast hq.symm (query u)))
        task.decodingCoefficient hD diamond o κ
          (tabulationCoordinate stage.truncation.valid.labels_valid p) s.val *
          stored (address (κ, tabulationReadAddress S Y p))

/-- The masked-tree recursion with the timed field, message and storage conventions.
The left child receives the mask and the right child the selector-shifted mask. Both
children compute the masked answer task and reconstruction evaluates the answer
polynomial on the node's target. -/
def followsTimingMaskedTree {DB : Type} [Finite DB] (jStar : ℕ)
    (stages : (j : ℕ) → Option (TimingTruncation j jStar)) :
    (T : ServerTree) → (j e : ℕ) →
    ∀ {Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
      [Fintype I] [Fintype O] {D : ℕ} {servers : Fin T.numLeaves → DepirStoredServer DB},
      TimingMaskedOrder Alphabet X I O → PolynomialSelectorTask DB Alphabet X I O D → Alphabet →
      ((S : Fin 1 → DepirStoredServer DB) → DepirSubtreeExecution S X O → Prop) →
      DepirSubtreeExecution servers X O → Prop
  | .nil, _, _, _, _, _, _, _, _, _, _, _, _, servers, _, _, _, leaf, run => leaf servers run
  | .node _ left right, j, e, Alphabet, X, I, O, _, _, _, _, _, D, servers, order, task, diamond, _, run =>
    let Query := MaskCoordinate X e (lagrangeQueryCap j)
    let Output := O × MaskCoordinate X e j
    let leftServers := fun b : Fin left.numLeaves => servers (Fin.castAdd right.numLeaves b)
    let rightServers := fun b : Fin right.numLeaves => servers (Fin.natAdd left.numLeaves b)
    1 ≤ jStar ∧ jStar < j ∧ task.hasSelectorDegree e ∧
    ∃ (hD : D ≤ lagrangeWidth j) (stage : TimingTruncation j jStar)
      (summaries : BlockSummaryFamily Alphabet stage.truncation.labels)
      (answer : DB → (Query → F2) → (Output → F2))
      (child : PolynomialSelectorTask DB (Fin (lagrangeWidth jStar) → Alphabet)
        Query (I × TabulationPair Alphabet stage.truncation.labels) Output (truncationBlocks j jStar))
      (q a : ℕ) (queryCoord : Query ≃ Fin q) (answerCoord : Output ≃ Fin a)
      (leftRun : DepirSubtreeExecution leftServers Query Output)
      (rightRun : DepirSubtreeExecution rightServers Query Output)
      (hSeed : run.seedLength = q + (leftRun.seedLength + rightRun.seedLength)),
      let seed := fun ω : Bits run.seedLength =>
        timingSplitSeed queryCoord (ω ∘ Fin.cast hSeed.symm)
      let rightQuery := fun (x : X → F2) ω s => (seed ω).1 s + cubeMono s.val x
      let leaf := fun (S : Fin 1 → DepirStoredServer DB) (leafRun : DepirSubtreeExecution S Query Output) =>
        leafRun.seedLength = 0 ∧
        ∃ (hq : (S 0).queryLength = q) (ha : (S 0).answerLength = a),
          order.TabulatesLeaf stage task hD diamond summaries queryCoord answerCoord (S 0) hq ha ∧
          (∀ x ω i, leafRun.query x ω 0 i = x (queryCoord.symm (Fin.cast hq i))) ∧
          ∀ x ω answers c, leafRun.reconstruct x ω answers c = answers 0 (Fin.cast ha.symm (answerCoord c))
      let childOrder := order.child stage queryCoord answerCoord
      stages j = some stage ∧ summaries.Valid stage.truncation.data ∧
      summaries.UsesTimingLayout stage.truncation.data order.letter ∧
      order.OrdersCoordinates queryCoord answerCoord ∧
      task.isMaskedAnswer (lagrangeTower j) hD diamond
        (lagrangeQueryDictionary j) (lagrangeAnswerDictionary j) answer ∧
      task.isMaskedChild hD diamond stage.truncation.valid.labels_valid summaries answer child ∧
      (∀ x ω, run.query x ω =
        Fin.addCases (motive := fun b => Bits (servers b).queryLength)
          (leftRun.query (seed ω).1 (seed ω).2.1)
          (rightRun.query (rightQuery x ω) (seed ω).2.2)) ∧
      (∀ x ω answers o, run.reconstruct x ω answers o =
        ∑ s : MaskCoordinate X e j, cubeMono s.val x *
          (leftRun.reconstruct (seed ω).1 (seed ω).2.1
            (fun b => answers (Fin.castAdd right.numLeaves b)) (o, s) +
          rightRun.reconstruct (rightQuery x ω) (seed ω).2.2
            (fun b => answers (Fin.natAdd left.numLeaves b)) (o, s))) ∧
      followsTimingMaskedTree jStar stages left (j - jStar) (2 ^ jStar) childOrder child
        (fun _ => diamond) leaf leftRun ∧
      followsTimingMaskedTree jStar stages right (j - jStar) (2 ^ jStar) childOrder child
        (fun _ => diamond) leaf rightRun
termination_by structural T => T

/-- Run the balanced left-to-right leaf execution on the numbered database records.
The common string concatenates the local tables. A server's entire answer map factors
through the block at its leaf offset, even on arbitrary stored strings. -/
def CommonPreprocessedPIRScheme.FollowsTimingLeaves {n s : ℕ}
    (P : CommonPreprocessedPIRScheme n s) (L : LeafTableLayout n s) (J : ℕ)
    (construction : ∀ (servers : Fin (timingBalancedTree s).numLeaves → DepirStoredServer (Bits n)),
      DepirSubtreeExecution servers (Fin (lagrangeWidth J)) Unit → Prop) : Prop :=
  ∃ (hLeaves : (timingBalancedTree s).numLeaves = s) (hStored : P.dlen = L.storageLength)
    (localAnswer : (b : Fin s) → Bits (L.length b) → Bits (P.qlen b) → Bits (P.alen b)),
    (∀ db, P.prep db = L.concatenate db ∘ Fin.cast hStored) ∧
    (∀ b stored query, P.answer b stored query =
      localAnswer b (fun i => stored (Fin.cast hStored.symm (L.address b i))) query) ∧
    let leaves := timingLeafNumber hLeaves
    let servers := fun b : Fin (timingBalancedTree s).numLeaves =>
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

/-- The ordered scheme of `lem:depir-tree` at a given truncation stage. -/
def CommonPreprocessedPIRScheme.FollowsCanonicalTreeAt {n t : ℕ}
    (P : CommonPreprocessedPIRScheme n (t + 1)) (L : LeafTableLayout n (t + 1)) (jStar : ℕ) : Prop :=
  let J := firstTreeStage n
  2 ≤ t ∧ 1 ≤ jStar ∧ Nat.clog 2 (t + 1) * jStar < J ∧
  P.FollowsTimingLeaves L J (fun _ run =>
    ∃ stages : (j : ℕ) → Option (TimingTruncation j jStar),
      followsTimingMaskedTree jStar stages (timingBalancedTree (t + 1)) J 1 (timingRootOrder J)
        (timingRootTask n J) 0 (fun _ _ => False) run)

/-- The masked-tree branch of `thm:depir-t` in “Running times”. The stage is the
least admissible stage and the tree must be in the range of conditions (i)–(iii). -/
def CommonPreprocessedPIRScheme.FollowsCanonicalTree {n t : ℕ}
    (P : CommonPreprocessedPIRScheme n (t + 1)) (L : LeafTableLayout n (t + 1)) (ε : ℝ) : Prop :=
  ∃ jStar, IsLeast (treeTimingStages t ε) jStar ∧ depirTreeRange t ε (firstTreeStage n) jStar ∧
    P.FollowsCanonicalTreeAt L jStar

/-- The precise length of the padded table at a leaf with parent depth `ℓ`. -/
def timingTreeLeafStorage (J jStar ℓ : ℕ) : ℕ :=
  let prev := depirLevelBounds J jStar ℓ
  let next := depirLevelBounds J jStar (ℓ + 1)
  let d := truncationBlocks (J - ℓ * jStar) jStar
  next.componentCount * 2 ^ (d * summaryLength jStar (2 ^ prev.alphabetLog))

/-- The message, table, probe and gate bounds from `lem:depir-tree` at a leaf
of parent depth `ℓ` in the timed layout. -/
def CommonPreprocessedPIRScheme.TimingLeafBounds {n t : ℕ}
    (P : CommonPreprocessedPIRScheme n (t + 1)) (L : LeafTableLayout n (t + 1))
    (h : P.dlen = L.storageLength) (b : Fin (t + 1)) (J jStar ℓ : ℕ) : Prop :=
  let next := depirLevelBounds J jStar (ℓ + 1)
  P.qlen b ≤ next.targetLength ∧ P.alen b ≤ next.outputCount ∧
  L.length b = timingTreeLeafStorage J jStar ℓ ∧
  ∃ p g : ℕ, p ≤ next.componentCount ∧ g ≤ next.outputCount * next.componentCount ∧
    P.ReadsLeafWithXor L h b p g

end DesignPIR
