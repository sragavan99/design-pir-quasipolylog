import DesignPIR.Defs.DepirTree
import DesignPIR.Defs.BlockSummaryWithGenerators
import DesignPIR.Defs.CommonPreprocessing

/-! # Masked trees with chosen fields and shared preprocessing -/

namespace DesignPIR

open Finset

/-- The common stage data of the internal nodes at one stage of `lem:depir-tree`.
This generalizes `DepirStageData` to chosen generators, nodes and terminal-block order. -/
structure DepirStageDataWith (choices : LagrangeFieldChoices) (nodes : NodeChoice)
    (j jStar : ℕ) (order : TruncationBlockOrder j jStar) where
  /-- The path labels and their terminal blocks. -/
  labels : TruncationLabels j jStar
  /-- The linear maps and functionals for those paths. -/
  data : TruncationData labels
  /-- The expansion and support conditions at the chosen stage projection. -/
  valid : data.ValidWith choices (choices.stageProjection j)
  /-- The recursive path traces for the same stage projection and chosen nodes. -/
  construction : ∃ trace : TruncationConstruction labels,
    trace.ValidWith choices order ∧ trace.UsesNodes nodes ∧
      trace.MatchesDataWith choices data (choices.stageProjection j) order

/-- One padding letter for both children of each internal node, in the child alphabet; the
two recursive choices are for the left and right subtrees. This is the case of
`MaskedTreeLetters` in which siblings share one letter. No statement uses it; it is kept for
comparison in `Sanity/SharedMaskedTree.lean`. -/
def MaskedTreePadding (jStar : ℕ) : ServerTree → Type → Type
  | .nil, _ => Unit
  | .node _ left right, Alphabet =>
      let ChildAlphabet := Fin (lagrangeWidth jStar) → Alphabet
      ChildAlphabet × MaskedTreePadding jStar left ChildAlphabet ×
        MaskedTreePadding jStar right ChildAlphabet

/-- Inherit a padding letter as a constant word at the next level of the tree.
Starting from zero gives the all-zero words of “Running times”. -/
def MaskedTreePadding.inherited (jStar : ℕ) :
    (T : ServerTree) → {Alphabet : Type} → Alphabet → MaskedTreePadding jStar T Alphabet
  | .nil, _, _ => ()
  | .node _ left right, _, diamond =>
      let childDiamond := fun _ : Fin (lagrangeWidth jStar) => diamond
      (childDiamond, inherited jStar left childDiamond, inherited jStar right childDiamond)

open Classical in
/-- The case of `followsMaskedTreeWithLetters` in which siblings share one letter and summaries
use the powers of the selected generator; no statement uses it, and it is kept for comparison in
`Sanity/SharedMaskedTree.lean`. At each internal node the common answer is the masked answer for
the current task. Its children use the task of that answer. The client splits the seed
into the node mask and the independent child seeds, sends the masked queries down to the
children, and decodes their outputs upwards. A leaf follows its parent's tabulation
and returns the packed answer directly. This generalizes `followsMaskedTree` to any chosen
field generators, node sets, terminal-block orders and padding letters. -/
def followsMaskedTreeWith {DB : Type} [Finite DB]
    (choices : LagrangeFieldChoices) (nodes : ℕ → NodeChoice) (jStar : ℕ)
    (order : (j : ℕ) → TruncationBlockOrder j jStar)
    (stages : (j : ℕ) → Option (DepirStageDataWith choices (nodes j) j jStar (order j))) :
    (T : ServerTree) → (j e : ℕ) →
    ∀ {Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
      [Fintype I] [Fintype O] {D : ℕ} {servers : Fin T.numLeaves → DepirStoredServer DB},
      PolynomialSelectorTask DB Alphabet X I O D → Alphabet → MaskedTreePadding jStar T Alphabet →
      ((S : Fin 1 → DepirStoredServer DB) → DepirSubtreeExecution S X O → Prop) →
      DepirSubtreeExecution servers X O → Prop
  | .nil, _, _, _, _, _, _, _, _, _, _, _, _, servers, _, _, _, leaf, run => leaf servers run
  | .node _ left right, j, e, Alphabet, X, I, O, _, _, _, _, _, D, servers, task, diamond, padding, _, run =>
      let Query := MaskCoordinate X e (lagrangeQueryCap j)
      let Output := O × MaskCoordinate X e j
      let leftServers := fun b : Fin left.numLeaves => servers (Fin.castAdd right.numLeaves b)
      let rightServers := fun b : Fin right.numLeaves => servers (Fin.natAdd left.numLeaves b)
      1 ≤ jStar ∧ jStar < j ∧ 2 ≤ Fintype.card Alphabet ∧
        1 ≤ Fintype.card X ∧ 1 ≤ e ∧ 1 ≤ Fintype.card O ∧ task.hasSelectorDegree e ∧
      ∃ (hD : D ≤ lagrangeWidth j) (stage : DepirStageDataWith choices (nodes j) j jStar (order j))
        (summaries : BlockSummaryFamily Alphabet stage.labels)
        (answer : DB → (Query → F2) → (Output → F2))
        (child : PolynomialSelectorTask DB (Fin (lagrangeWidth jStar) → Alphabet)
          Query (I × TabulationPair Alphabet stage.labels) Output (truncationBlocks j jStar))
        (leftRun : DepirSubtreeExecution leftServers Query Output)
        (rightRun : DepirSubtreeExecution rightServers Query Output)
        (seed : Bits run.seedLength ≃ (Query → F2) × Bits leftRun.seedLength × Bits rightRun.seedLength),
        let rightQuery := fun (x : X → F2) ω s => (seed ω).1 s + cubeMono s.val x
        let leaf := fun (S : Fin 1 → DepirStoredServer DB) (leafRun : DepirSubtreeExecution S Query Output) =>
          leafRun.seedLength = 0 ∧
          ∃ (gates : ℕ) (queryCoord : Query ≃ Fin (S 0).queryLength)
            (answerCoord : Output ≃ Fin (S 0).answerLength),
            task.tabulatesMaskedAnswer hD diamond stage.valid.labels_valid summaries answer
              (S 0) gates queryCoord answerCoord ∧
            (∀ q ω i, leafRun.query q ω 0 i = q (queryCoord.symm i)) ∧
            ∀ q ω answers a, leafRun.reconstruct q ω answers a = answers 0 (answerCoord a)
        stages j = some stage ∧ summaries.ValidWith choices stage.data ∧
        summaries.HasEntryLayoutWith choices stage.data ∧
        task.isMaskedAnswer (lagrangeTowerWith choices j) hD diamond
          (lagrangeQueryDictionary j) (lagrangeAnswerDictionary j) answer ∧
        task.isMaskedChild hD diamond stage.valid.labels_valid summaries answer child ∧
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
        followsMaskedTreeWith choices nodes jStar order stages left (j - jStar) (2 ^ jStar)
          child padding.1 padding.2.1 leaf leftRun ∧
        followsMaskedTreeWith choices nodes jStar order stages right (j - jStar) (2 ^ jStar)
          child padding.1 padding.2.2 leaf rightRun
termination_by structural T => T

open Classical in
/-- The shared-string scheme with one letter shared by siblings and root letter `diamond`: the
case of `FollowsMaskedTreeWithLetters` kept for comparison in `Sanity/SharedMaskedTree.lean`;
no statement uses it. The root uses the
zero-extended database and point selectors. The blocks of `DB'` are the actual leaf
tabulations, in server order. For every stored string and query, each server's answer
is its leaf algorithm on the contents of that block. Each top stage uses its specified
node sets and terminal-block order. The recursive tasks use the selected padding letters. -/
def CommonPreprocessedPIRScheme.FollowsMaskedTreeWith {n s : ℕ}
    (P : CommonPreprocessedPIRScheme n s) (choices : LagrangeFieldChoices)
    (nodes : ℕ → NodeChoice) (T : ServerTree) (leaves : Fin s ≃ Fin T.numLeaves)
    (J jStar : ℕ) (order : (j : ℕ) → TruncationBlockOrder j jStar)
    (diamond : F2) (padding : MaskedTreePadding jStar T F2)
    (L : LeafTableLayout n s) (h : P.dlen = L.storageLength) : Prop :=
  (∀ db, P.prep db = L.concatenate db ∘ Fin.cast h) ∧
  ∃ leafAnswer : (b : Fin s) → Bits (L.length b) → Bits (P.qlen b) → Bits (P.alen b),
    let servers := fun b : Fin T.numLeaves =>
      let i := leaves.symm b
      (⟨L.length i, P.qlen i, P.alen i, L.table i, leafAnswer i⟩ :
        DepirStoredServer (Bits n))
    (∀ b stored query, P.answer b stored query =
      leafAnswer b (fun i => stored (Fin.cast h.symm (L.address b i))) query) ∧
    ∃ (record : Fin n ↪ Bits (lagrangeWidth J))
      (task : PolynomialSelectorTask (Bits n) F2 (Fin (lagrangeWidth J)) Unit Unit (lagrangeWidth J))
      (run : DepirSubtreeExecution servers (Fin (lagrangeWidth J)) Unit)
      (seed : Bits P.slen ≃ Bits run.seedLength)
      (stages : (j : ℕ) → Option (DepirStageDataWith choices (nodes j) j jStar (order j))),
      (∀ db z, task.arrays db () z = ∑ i, if record i = z then db i else 0) ∧
      (∀ x p γ, task.selectors x () p γ = pointSelectors x p γ) ∧
      task.coefficients () () = 1 ∧
      (∀ i ω b, P.query i ω (leaves.symm b) = run.query (record i) (seed ω) b) ∧
      (∀ i ω answers, P.reconstruct i ω answers =
        run.reconstruct (record i) (seed ω) (fun b => answers (leaves.symm b)) ()) ∧
      followsMaskedTreeWith choices nodes jStar order stages T J 1 task diamond padding (fun _ _ => False) run

/-- The support bound of a leaf's block in `lem:depir-tree`. Its support set consists
of addresses of the common string within that block. The other addresses in the block
store zero for every database. -/
def CommonPreprocessedPIRScheme.LeafSupportBound {n s : ℕ} (P : CommonPreprocessedPIRScheme n s)
    (L : LeafTableLayout n s) (h : P.dlen = L.storageLength) (b : Fin s) (bound : ℕ) : Prop :=
  let address := fun i => Fin.cast h.symm (L.address b i)
  ∃ S : Finset (Fin P.dlen),
    S ⊆ univ.image address ∧ S.card ≤ bound ∧
    ∀ db i, address i ∉ S → P.prep db (address i) = 0

/-- One padding letter for each internal node of a masked tree, in the alphabet of that
node's task: the letter `⋄` of `thm:design-to-pir` with which the node pads its task to the
width of its stage. The two recursive choices are for the left and right subtrees, whose tasks
have the words of the terminal width as letters. -/
def MaskedTreeLetters (jStar : ℕ) : ServerTree → Type → Type
  | .nil, _ => Unit
  | .node _ left right, Alphabet =>
      let ChildAlphabet := Fin (lagrangeWidth jStar) → Alphabet
      Alphabet × MaskedTreeLetters jStar left ChildAlphabet ×
        MaskedTreeLetters jStar right ChildAlphabet

/-- The padding letters of the internal nodes strictly below the root of a masked tree. -/
def MaskedTreeLetters.Below (jStar : ℕ) : ServerTree → Type → Type
  | .nil, _ => Unit
  | .node _ left right, Alphabet =>
      let ChildAlphabet := Fin (lagrangeWidth jStar) → Alphabet
      MaskedTreeLetters jStar left ChildAlphabet × MaskedTreeLetters jStar right ChildAlphabet

/-- Give the root the letter `root` and its descendants the letters `below`. -/
def MaskedTreeLetters.withRoot (jStar : ℕ) {Alphabet : Type} (root : Alphabet) :
    (T : ServerTree) → MaskedTreeLetters.Below jStar T Alphabet →
      MaskedTreeLetters jStar T Alphabet
  | .nil, _ => ()
  | .node _ _ _, below => (root, below)

/-- Forget the root's letter and keep the letters of its descendants. -/
def MaskedTreeLetters.below (jStar : ℕ) {Alphabet : Type} :
    (T : ServerTree) → MaskedTreeLetters jStar T Alphabet →
      MaskedTreeLetters.Below jStar T Alphabet
  | .nil, _ => ()
  | .node _ _ _, letters => letters.2

/-- Give each internal node the constant word of its parent's letter. Starting from zero gives
the all-zero letters of “Running times”. -/
def MaskedTreeLetters.inherited (jStar : ℕ) :
    (T : ServerTree) → {Alphabet : Type} → Alphabet → MaskedTreeLetters jStar T Alphabet
  | .nil, _, _ => ()
  | .node _ left right, _, diamond =>
      let childDiamond := fun _ : Fin (lagrangeWidth jStar) => diamond
      (diamond, inherited jStar left childDiamond, inherited jStar right childDiamond)

open Classical in
/-- `lem:depir-tree`. At each internal node the common answer is the masked answer for
the current task, padded with that node's own letter. Its children use the task of that answer.
The client splits the seed into the node mask and the independent child seeds, sends the masked
queries down to the children, and decodes their outputs upwards. A leaf follows its parent's
tabulation and returns the packed answer directly. The block summaries list the coordinates of
their field entries in the chosen basis `basis` of `E_jStar` over `F₂`. This generalizes
`followsMaskedTree` to any chosen field generators, node sets, terminal-block orders, summary
bases and padding letters, one letter for each internal node. -/
def followsMaskedTreeWithLetters {DB : Type} [Finite DB]
    (choices : LagrangeFieldChoices) (nodes : ℕ → NodeChoice) (jStar : ℕ)
    (order : (j : ℕ) → TruncationBlockOrder j jStar)
    (basis : Module.Basis (Fin (stageFieldDegree jStar)) F2 (StageField jStar))
    (stages : (j : ℕ) → Option (DepirStageDataWith choices (nodes j) j jStar (order j))) :
    (T : ServerTree) → (j e : ℕ) →
    ∀ {Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
      [Fintype I] [Fintype O] {D : ℕ} {servers : Fin T.numLeaves → DepirStoredServer DB},
      PolynomialSelectorTask DB Alphabet X I O D → MaskedTreeLetters jStar T Alphabet →
      ((S : Fin 1 → DepirStoredServer DB) → DepirSubtreeExecution S X O → Prop) →
      DepirSubtreeExecution servers X O → Prop
  | .nil, _, _, _, _, _, _, _, _, _, _, _, _, servers, _, _, leaf, run => leaf servers run
  | .node _ left right, j, e, Alphabet, X, I, O, _, _, _, _, _, D, servers, task, letters, _, run =>
      let diamond : Alphabet := letters.1
      let Query := MaskCoordinate X e (lagrangeQueryCap j)
      let Output := O × MaskCoordinate X e j
      let leftServers := fun b : Fin left.numLeaves => servers (Fin.castAdd right.numLeaves b)
      let rightServers := fun b : Fin right.numLeaves => servers (Fin.natAdd left.numLeaves b)
      1 ≤ jStar ∧ jStar < j ∧ 2 ≤ Fintype.card Alphabet ∧
        1 ≤ Fintype.card X ∧ 1 ≤ e ∧ 1 ≤ Fintype.card O ∧ task.hasSelectorDegree e ∧
      ∃ (hD : D ≤ lagrangeWidth j)
        (stage : DepirStageDataWith choices (nodes j) j jStar (order j))
        (summaries : BlockSummaryFamily Alphabet stage.labels)
        (answer : DB → (Query → F2) → (Output → F2))
        (child : PolynomialSelectorTask DB (Fin (lagrangeWidth jStar) → Alphabet)
          Query (I × TabulationPair Alphabet stage.labels) Output (truncationBlocks j jStar))
        (leftRun : DepirSubtreeExecution leftServers Query Output)
        (rightRun : DepirSubtreeExecution rightServers Query Output)
        (seed : Bits run.seedLength ≃
          (Query → F2) × Bits leftRun.seedLength × Bits rightRun.seedLength),
        let rightQuery := fun (x : X → F2) ω s => (seed ω).1 s + cubeMono s.val x
        let leaf := fun (S : Fin 1 → DepirStoredServer DB)
            (leafRun : DepirSubtreeExecution S Query Output) =>
          leafRun.seedLength = 0 ∧
          ∃ (gates : ℕ) (queryCoord : Query ≃ Fin (S 0).queryLength)
            (answerCoord : Output ≃ Fin (S 0).answerLength),
            task.tabulatesMaskedAnswer hD diamond stage.valid.labels_valid summaries answer
              (S 0) gates queryCoord answerCoord ∧
            (∀ q ω i, leafRun.query q ω 0 i = q (queryCoord.symm i)) ∧
            ∀ q ω answers a, leafRun.reconstruct q ω answers a = answers 0 (answerCoord a)
        stages j = some stage ∧ summaries.ValidWith choices stage.data ∧
        summaries.HasEntryLayoutIn choices basis stage.data ∧
        task.isMaskedAnswer (lagrangeTowerWith choices j) hD diamond
          (lagrangeQueryDictionary j) (lagrangeAnswerDictionary j) answer ∧
        task.isMaskedChild hD diamond stage.valid.labels_valid summaries answer child ∧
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
        followsMaskedTreeWithLetters choices nodes jStar order basis stages left (j - jStar)
          (2 ^ jStar) child letters.2.1 leaf leftRun ∧
        followsMaskedTreeWithLetters choices nodes jStar order basis stages right (j - jStar)
          (2 ^ jStar) child letters.2.2 leaf rightRun
termination_by structural T => T

open Classical in
/-- The shared-string scheme of `lem:depir-tree`, with one padding letter for each internal
node below the root. This replaces `PreprocessedPIRScheme.followsMaskedTree` for a common
stored string. The root uses the zero-extended database and point selectors; its task already
has the full width, so its letter pads nothing and is taken to be zero. The blocks of `DB'` are
the actual leaf tabulations, in server order. For every stored string and query, each server's
answer is its leaf algorithm on the contents of that block. Each top stage uses its specified
node sets and terminal-block order, and the block summaries use the chosen basis of `E_jStar`. -/
def CommonPreprocessedPIRScheme.FollowsMaskedTreeWithLetters {n s : ℕ}
    (P : CommonPreprocessedPIRScheme n s) (choices : LagrangeFieldChoices)
    (nodes : ℕ → NodeChoice) (T : ServerTree) (leaves : Fin s ≃ Fin T.numLeaves)
    (J jStar : ℕ) (order : (j : ℕ) → TruncationBlockOrder j jStar)
    (basis : Module.Basis (Fin (stageFieldDegree jStar)) F2 (StageField jStar))
    (padding : MaskedTreeLetters.Below jStar T F2)
    (L : LeafTableLayout n s) (h : P.dlen = L.storageLength) : Prop :=
  (∀ db, P.prep db = L.concatenate db ∘ Fin.cast h) ∧
  ∃ leafAnswer : (b : Fin s) → Bits (L.length b) → Bits (P.qlen b) → Bits (P.alen b),
    let servers := fun b : Fin T.numLeaves =>
      let i := leaves.symm b
      (⟨L.length i, P.qlen i, P.alen i, L.table i, leafAnswer i⟩ :
        DepirStoredServer (Bits n))
    (∀ b stored query, P.answer b stored query =
      leafAnswer b (fun i => stored (Fin.cast h.symm (L.address b i))) query) ∧
    ∃ (record : Fin n ↪ Bits (lagrangeWidth J))
      (task : PolynomialSelectorTask (Bits n) F2 (Fin (lagrangeWidth J)) Unit Unit
        (lagrangeWidth J))
      (run : DepirSubtreeExecution servers (Fin (lagrangeWidth J)) Unit)
      (seed : Bits P.slen ≃ Bits run.seedLength)
      (stages : (j : ℕ) → Option (DepirStageDataWith choices (nodes j) j jStar (order j))),
      (∀ db z, task.arrays db () z = ∑ i, if record i = z then db i else 0) ∧
      (∀ x p γ, task.selectors x () p γ = pointSelectors x p γ) ∧
      task.coefficients () () = 1 ∧
      (∀ i ω b, P.query i ω (leaves.symm b) = run.query (record i) (seed ω) b) ∧
      (∀ i ω answers, P.reconstruct i ω answers =
        run.reconstruct (record i) (seed ω) (fun b => answers (leaves.symm b)) ()) ∧
      followsMaskedTreeWithLetters choices nodes jStar order basis stages T J 1 task
        (MaskedTreeLetters.withRoot jStar 0 T padding) (fun _ _ => False) run

end DesignPIR
