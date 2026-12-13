import DesignPIR.Defs.BlockSummary
import DesignPIR.Defs.Probes
import DesignPIR.Defs.TPrivate

/-! # Polynomial-selector tasks and server trees for doubly-efficient PIR -/

namespace DesignPIR

open Finset

/-- `lem:rep-ordering`. List the entries in their fixed order, then repeat the first entry
until the tuple has length `d`. -/
def repeatEntries {α : Type} {e d : ℕ} (entries : Fin e → α)
    (he : 0 < e) (hd : e ≤ d) (p : Fin d) : α :=
  Fin.addCases entries (fun _ => entries ⟨0, he⟩) (Fin.cast (Nat.add_sub_of_le hd).symm p)

/-- `lem:rep-ordering`. The coefficient of a padded query tuple at answer set `a` is the
parity of the terms with that answer set and tuple. The fixed order on query sets is
colexicographic. -/
def repeatedEntryCoefficient {w d : ℕ} (F : MLPoly (Fin w))
    (U : Finset (Finset (Fin w))) (hU : F.querySets ⊆ U)
    (hne : ∀ m ∈ F.terms, m.2.Nonempty) (hdeg : F.HasTableDegree d)
    (a : Finset (Fin w)) (W : Fin d → U) : F2 :=
  ∑ m : F.terms,
    let S := m.val.2
    let ordered := S.map (@toColex (Finset (Fin w))).toEmbedding
    let entries : Fin S.card → U := fun i =>
      let u := ordered.orderEmbOfFin (Finset.card_map _) i
      let hu := ordered.orderEmbOfFin_mem (Finset.card_map _) i
      ⟨ofColex u, hU (Finset.mem_biUnion.mpr ⟨m, m.property, Finset.mem_map_equiv.mp hu⟩)⟩
    if m.val.1 = a ∧
      repeatEntries entries (Finset.card_pos.mpr (hne m m.property)) (hdeg m m.property) = W
    then 1 else 0

/-- `lem:joint-mask`. A product task with polynomial selectors has a bit-vector target,
selectors at each component and position, and a fixed coefficient for each output and
component. The indices `X` and `O` name target bits and outputs. -/
structure PolynomialSelectorTask (DB Alphabet X I O : Type) (D : ℕ) where
  /-- The positive arity of the product task. -/
  arityPositive : 1 ≤ D
  /-- The component arrays derived from the database. -/
  arrays : DB → ProductArrays Alphabet D I
  /-- The component selectors derived from a target. -/
  selectors : (X → F2) → ProductSelectors Alphabet D I
  /-- The coefficient `c_{o,κ}` of component `κ` in output `o`. -/
  coefficients : O → I → F2

namespace PolynomialSelectorTask

variable {DB Alphabet X I O : Type} {D : ℕ}

/-- `lem:joint-mask`. Every selector bit, as a function of the target bits, has degree at
most `e` in its multilinear Boolean-cube representation. -/
def hasSelectorDegree [Fintype X] [DecidableEq X]
    (task : PolynomialSelectorTask DB Alphabet X I O D)
    (e : ℕ) : Prop :=
  ∀ κ p γ, cubeDeg (fun x => task.selectors x κ p γ) ≤ (e : WithBot ℕ)

/-- `lem:joint-mask`. Each output is the fixed linear combination of product-task values
specified by its coefficients. -/
def value [Finite DB] [Fintype Alphabet] [Fintype I]
    (task : PolynomialSelectorTask DB Alphabet X I O D) (db : DB) (x : X → F2) (o : O) : F2 :=
  ∑ κ, task.coefficients o κ *
    productTask Alphabet D I task.arityPositive (fun κ db => task.arrays db κ)
      db (task.selectors x) κ

end PolynomialSelectorTask

/-- `lem:joint-mask`. The monomial coordinates of a query or answer, of degree at most
`e * cap` in the target bits. -/
abbrev MaskCoordinate (X : Type) (e cap : ℕ) := {s : Finset X // s.card ≤ e * cap}

namespace PolynomialSelectorTask

variable {DB Alphabet X I O : Type} {D w e k T : ℕ}

/-- `lem:joint-mask`. The family `Y_κ(x')` is the linear combination of the coefficient
families of the padded shift table, with weights given by the query bits. -/
def maskedTable [Fintype X] [DecidableEq X] [DecidableEq Alphabet]
    (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ w) (diamond : Alphabet) (U : Finset (Finset (Fin w))) (κ : I)
    (query : MaskCoordinate X e k → F2) (u : TableCoordinate Alphabet U) : F2 :=
  ∑ s : MaskCoordinate X e k, query s *
    cubeCoeff (fun x => selectorVector (padSelectors hD diamond (task.selectors x κ)) u) s.val

/-- `lem:joint-mask`. The coefficient `V_{o,κ,a,γ,s}` of the target monomial `s` in the
decoding weight for output `o`, component `κ` and answer coordinate `(a,γ)`. -/
def decodingCoefficient [DecidableEq X] [DecidableEq Alphabet]
    (task : PolynomialSelectorTask DB Alphabet X I O D) (hD : D ≤ w) (diamond : Alphabet)
    (o : O) (κ : I) {A : Finset (Finset (Fin w))} (a : TableCoordinate Alphabet A)
    (s : Finset X) : F2 :=
  cubeCoeff (fun x => task.coefficients o κ *
    selectorVector (padSelectors hD diamond (task.selectors x κ)) a) s

/-- `lem:joint-mask`, `lem:child-task` and `lem:leaf-table`. Both servers of a masked
scheme use this answer formula. Output `(o,s)` is the sum of the padded design answers
weighted by the coefficients of the decoding weights. -/
def isMaskedAnswer [Fintype X] [DecidableEq X] [Fintype Alphabet] [DecidableEq Alphabet] [Fintype I]
    (task : PolynomialSelectorTask DB Alphabet X I O D) (H : MLPoly (Fin w))
    (hD : D ≤ w) (diamond : Alphabet) (U A : Finset (Finset (Fin w)))
    (answer : DB → (MaskCoordinate X e k → F2) → (O × MaskCoordinate X e T → F2)) : Prop :=
  ∀ db query o s, answer db query (o, s) =
    ∑ κ, ∑ a : TableCoordinate Alphabet A,
      task.decodingCoefficient hD diamond o κ a s.val *
        designAnswer H (padArray hD diamond (task.arrays db κ))
          (task.maskedTable hD diamond U κ query) a

end PolynomialSelectorTask

/-- `lem:leaf-table` and `lem:depir-tree`. A leaf's preprocessing, and its answer map
on the stored string and query, with the three bit lengths. -/
structure DepirStoredServer (DB : Type) where
  /-- Number of preprocessed bits. -/
  storedLength : ℕ
  /-- Number of received bits. -/
  queryLength : ℕ
  /-- Number of returned bits. -/
  answerLength : ℕ
  /-- The stored string computed from the database. -/
  prep : DB → Bits storedLength
  /-- The local answer algorithm on all stored strings and queries. -/
  answer : Bits storedLength → Bits queryLength → Bits answerLength

namespace PolynomialSelectorTask

variable {DB Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
  [Fintype I] {D e j jStar : ℕ} {labels : TruncationLabels j jStar}

open Classical in
/-- `lem:child-task`. Each child component is indexed by a parent component and a
tabulation pair. Its array groups padded records by their terminal words, its selectors
are the block evaluations, and its coefficients come from the parent decoding weights.
The child task evaluates to the masked answer. -/
def isMaskedChild [Finite DB] (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (hLabels : labels.Valid)
    (summaries : BlockSummaryFamily Alphabet labels)
    (answer : DB → (MaskCoordinate X e (lagrangeQueryCap j) → F2) →
      (O × MaskCoordinate X e j → F2))
    (child : PolynomialSelectorTask DB (Fin (lagrangeWidth jStar) → Alphabet)
      (MaskCoordinate X e (lagrangeQueryCap j)) (I × TabulationPair Alphabet labels)
      (O × MaskCoordinate X e j) (truncationBlocks j jStar)) : Prop :=
  child.hasSelectorDegree (2 ^ jStar) ∧
  (∃ arrays : ProductArrays Alphabet D I →ₗ[F2]
      ProductArrays (Fin (lagrangeWidth jStar) → Alphabet) (truncationBlocks j jStar)
        (I × TabulationPair Alphabet labels),
    child.arrays = arrays ∘ task.arrays ∧
    ∀ ξ κ p σ, arrays ξ (κ, p) σ =
      ∑ z ∈ univ.filter (fun z : Fin (lagrangeWidth j) → Alphabet =>
        (fun i : (labels.path p.1).sharedPositions => z i) = p.2 ∧
        ∀ ν, z ∘ (labels.path p.1).terminalEmbedding ν = σ ν),
        padArray hD diamond (ξ κ) z) ∧
  (∀ x κ p ν σ, child.selectors x (κ, p) ν σ =
    let summary := summaries p ν
    summary.evaluate
      (summary.summarize (task.maskedTable hD diamond (lagrangeQueryDictionary j) κ x)) σ) ∧
  (∀ o s κ p, child.coefficients (o, s) (κ, p) =
    task.decodingCoefficient hD diamond o κ (tabulationCoordinate hLabels p) s.val) ∧
  ∀ db x, child.value db x = answer db x

open Classical in
/-- `lem:leaf-table`. The leaf stores the tabulated bits at distinct positions, with zero
padding in the other positions. It reads one block-summary address per child component and
computes the fixed decoding-weight sums on all stored strings and query strings. On the
stored string of a database it returns the masked answer. -/
def tabulatesMaskedAnswer [Fintype O] (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (hLabels : labels.Valid)
    (summaries : BlockSummaryFamily Alphabet labels)
    (answer : DB → (MaskCoordinate X e (lagrangeQueryCap j) → F2) →
      (O × MaskCoordinate X e j → F2))
    (server : DepirStoredServer DB) (gates : ℕ)
    (queryCoord : MaskCoordinate X e (lagrangeQueryCap j) ≃ Fin server.queryLength)
    (answerCoord : (O × MaskCoordinate X e j) ≃ Fin server.answerLength) : Prop :=
  let components := Fintype.card (I × TabulationPair Alphabet labels)
  gates ≤ server.answerLength * components ∧
  ∃ (storedCoord : (I × TabulationAddress Alphabet labels) ↪ Fin server.storedLength)
    (inputCoord : (I × TabulationPair Alphabet labels) ≃ Fin components)
    (C : XorCircuit components gates server.answerLength),
    (∀ db κ a, server.prep db (storedCoord (κ, a)) =
      tabulatedDatabase summaries (padArray hD diamond (task.arrays db κ)) a) ∧
    (∀ db i, i ∉ Set.range storedCoord → server.prep db i = 0) ∧
    (∀ stored query, server.answer stored query = C.eval (fun i =>
      let (κ, p) := inputCoord.symm i
      let Y := task.maskedTable hD diamond (lagrangeQueryDictionary j) κ (fun s => query (queryCoord s))
      stored (storedCoord (κ, tabulationReadAddress summaries Y p)))) ∧
    (∀ input o s, C.eval input (answerCoord (o, s)) =
      ∑ κ, ∑ p : TabulationPair Alphabet labels,
        task.decodingCoefficient hD diamond o κ (tabulationCoordinate hLabels p) s.val *
          input (inputCoord (κ, p))) ∧
    ∀ db query a, server.answer (server.prep db) (fun i => query (queryCoord.symm i))
      (answerCoord a) = answer db query a

end PolynomialSelectorTask

/-- `lem:depir-tree`. The client interface of a subtree, with its chosen leaf servers.
Its target uses bits indexed by `X`, and its output uses bits indexed by `O`. -/
structure DepirSubtreeExecution {DB : Type} {s : ℕ}
    (servers : Fin s → DepirStoredServer DB) (X O : Type) where
  /-- The subtree's total uniform seed length. -/
  seedLength : ℕ
  /-- The queries sent to its leaves. -/
  query : (X → F2) → Bits seedLength → (b : Fin s) → Bits (servers b).queryLength
  /-- Its reconstruction from arbitrary leaf answers. -/
  reconstruct : (X → F2) → Bits seedLength →
    ((b : Fin s) → Bits (servers b).answerLength) → (O → F2)

/-- `lem:depir-tree`. All internal nodes at the same stage use the same truncation
of the tower at the terminal stage. -/
structure DepirStageData (j jStar : ℕ) where
  /-- The path labels and their terminal blocks. -/
  labels : TruncationLabels j jStar
  /-- The linear maps and functionals for those paths. -/
  data : TruncationData labels
  /-- The expansion and support conditions for the stage projection. -/
  valid : data.Valid (stageProjection j)
  /-- The recursive path traces and maps for the same stage projection. -/
  construction : data.HasConstruction (stageProjection j)

open Classical in
/-- `lem:depir-tree`. At each internal node the common answer is the masked answer for
the current task. Its children use the task of that answer. The client splits the seed
into the node mask and the independent child seeds, sends the masked queries down to the
children, and decodes their outputs upwards. A leaf follows its parent's tabulation
and returns the packed answer directly. -/
def followsMaskedTree {DB : Type} [Finite DB] (jStar : ℕ)
    (stages : (j : ℕ) → Option (DepirStageData j jStar)) :
    (T : ServerTree) → (j e : ℕ) →
    ∀ {Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
      [Fintype I] [Fintype O] {D : ℕ} {servers : Fin T.numLeaves → DepirStoredServer DB},
      PolynomialSelectorTask DB Alphabet X I O D → Alphabet →
      ((S : Fin 1 → DepirStoredServer DB) → DepirSubtreeExecution S X O → Prop) →
      DepirSubtreeExecution servers X O → Prop
  | .nil, _, _, _, _, _, _, _, _, _, _, _, _, servers, _, _, leaf, run => leaf servers run
  | .node _ left right, j, e, Alphabet, X, I, O, _, _, _, _, _, D, servers, task, diamond, _, run =>
      let Query := MaskCoordinate X e (lagrangeQueryCap j)
      let Output := O × MaskCoordinate X e j
      let leftServers := fun b : Fin left.numLeaves => servers (Fin.castAdd right.numLeaves b)
      let rightServers := fun b : Fin right.numLeaves => servers (Fin.natAdd left.numLeaves b)
      1 ≤ jStar ∧ jStar < j ∧ 2 ≤ Fintype.card Alphabet ∧
        1 ≤ Fintype.card X ∧ 1 ≤ e ∧ 1 ≤ Fintype.card O ∧ task.hasSelectorDegree e ∧
      ∃ (hD : D ≤ lagrangeWidth j) (stage : DepirStageData j jStar)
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
        stages j = some stage ∧ summaries.Valid stage.data ∧ summaries.HasEntryLayout stage.data ∧
        task.isMaskedAnswer (lagrangeTower j) hD diamond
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
        followsMaskedTree jStar stages left (j - jStar) (2 ^ jStar) child (fun _ => diamond) leaf leftRun ∧
        followsMaskedTree jStar stages right (j - jStar) (2 ^ jStar) child (fun _ => diamond) leaf rightRun
termination_by structural T => T

open Classical in
/-- `lem:depir-tree`. The PIR scheme's leaves have exactly its stored-string and answer
maps. Its root task uses the record embedding, the zero-extended database and point
selectors, and its client runs the masked tree on the embedded target. -/
def PreprocessedPIRScheme.followsMaskedTree {n s : ℕ} (P : PreprocessedPIRScheme n s)
    (T : ServerTree) (leaves : Fin s ≃ Fin T.numLeaves) (J jStar : ℕ) : Prop :=
  let servers := fun b : Fin T.numLeaves =>
    let i := leaves.symm b
    (⟨P.dlen i, P.qlen i, P.alen i, P.prep i, P.answer i⟩ : DepirStoredServer (Bits n))
  ∃ (record : Fin n ↪ Bits (lagrangeWidth J))
    (task : PolynomialSelectorTask (Bits n) F2 (Fin (lagrangeWidth J)) Unit Unit (lagrangeWidth J))
    (run : DepirSubtreeExecution servers (Fin (lagrangeWidth J)) Unit)
    (seed : Bits P.slen ≃ Bits run.seedLength)
    (stages : (j : ℕ) → Option (DepirStageData j jStar)),
    (∀ db z, task.arrays db () z = ∑ i, if record i = z then db i else 0) ∧
    (∀ x p γ, task.selectors x () p γ = pointSelectors x p γ) ∧
    task.coefficients () () = 1 ∧
    (∀ i ω b, P.query i ω (leaves.symm b) = run.query (record i) (seed ω) b) ∧
    (∀ i ω answers, P.reconstruct i ω answers =
      run.reconstruct (record i) (seed ω) (fun b => answers (leaves.symm b)) ()) ∧
    DesignPIR.followsMaskedTree jStar stages T J 1 task 0 (fun _ _ => False) run

/-- `lem:depir-tree` and `lem:depir-counts`. The alphabet has `2 ^ alphabetLog` letters.
The other fields bound the target length, the number of outputs and the number of components
at a level. -/
structure DepirLevelBounds where
  /-- The exact base-two logarithm of `q_ℓ`. -/
  alphabetLog : ℕ
  /-- The target-length bound `N_ℓ`. -/
  targetLength : ℕ
  /-- The output-count bound `R_ℓ`. -/
  outputCount : ℕ
  /-- The component-count bound `I_ℓ`. -/
  componentCount : ℕ

/-- `lem:depir-tree` and `lem:depir-counts`. At the root the alphabet is binary and the
task has target length `w_J`, one output and one component. The successor bounds use the
terminal-word alphabet, the masked query and output bounds with caps `k_J` and `J`, and
one component per tabulation pair of the current stage `J - ℓ * jStar`. -/
def depirLevelBounds (J jStar : ℕ) : ℕ → DepirLevelBounds
  | 0 => ⟨1, lagrangeWidth J, 1, 1⟩
  | ℓ + 1 =>
      let prev := depirLevelBounds J jStar ℓ
      ⟨prev.alphabetLog * lagrangeWidth jStar,
        (1 + prev.targetLength) ^ (2 ^ jStar * lagrangeQueryCap J),
        prev.outputCount * (1 + prev.targetLength) ^ (2 ^ jStar * J),
        prev.componentCount * tabulationPairBound (J - ℓ * jStar) jStar (2 ^ prev.alphabetLog)⟩

end DesignPIR
