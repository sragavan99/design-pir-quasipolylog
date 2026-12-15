import DesignPIR.Defs.DepirTree
import DesignPIR.Defs.MaskedTreeWithGenerators

/-! # Statements for server subtrees and doubly-efficient privacy against t servers -/

namespace DesignPIR.Statements

open Finset

open Classical in
/-- `lem:rep-ordering`. Repeating the first entry makes the query tuples have fixed arity
without changing their monomials on binary entries. The array obtained by grouping records
and padded tuples is linear in the original array and gives each design answer as a
one-component product task with the same selector in every slot. -/
def lem_rep_ordering : Prop :=
  ∀ (w : ℕ) (F : MLPoly (Fin w)) (U A : Finset (Finset (Fin w))) (d : ℕ),
    IsDesign F → 1 ≤ d →
    ∀ (hU : F.querySets ⊆ U), F.answerSets ⊆ A →
    ∀ (hne : ∀ m ∈ F.terms, m.2.Nonempty) (hdeg : F.HasTableDegree d),
      let φ := repeatedEntryCoefficient F U hU hne hdeg
      (∀ (a : A) (y : Finset (Fin w) → F2),
        (∑ W : Fin d → U, φ a W * ∏ p, y (W p)) = F.answerCoefficient a y) ∧
      ∀ (Alphabet : Type) [Fintype Alphabet] (c : TableCoordinate Alphabet A),
        ∃ ξ' : ((Fin w → Alphabet) → F2) →ₗ[F2]
            ((Fin d → TableCoordinate Alphabet U) → F2),
          (∀ ξ g, ξ' ξ g =
            ∑ z ∈ univ.filter (fun z : Fin w → Alphabet =>
                (fun p : (c.1 : Finset (Fin w)) => z p) = c.2),
              ξ z * ∑ W ∈ univ.filter (fun W : Fin d → U =>
                (fun p => (⟨W p, fun i => z i⟩ : TableCoordinate Alphabet U)) = g), φ c.1 W) ∧
          ∀ ξ (Y : TableCoordinate Alphabet U → F2),
            designAnswer F ξ Y c =
              ∑ g, ξ' ξ g * ∏ p, tableSelector Y (g p)

open Classical in
/-- `lem:subtree-scheme`. At level `ℓ`, a product task of arity at most the level width
has a correct scheme on the leaves of any nontrivial subtree fitting within the level data.
The scheme is private against every coalition missing a leaf and has linear reconstruction.
A leaf at level `ℓ'+1` uses `|I|(M_{ℓ'}/M_ℓ)` components, with lengths given by the
level dictionaries and design answers from linear images of the original arrays. The
seed length counts the independent table families at all internal nodes at those component counts. -/
def lem_subtree_scheme : Prop :=
  ∀ (r : ℕ) (L : LevelData r), L.Valid →
    ∀ (ℓ : Fin r) (T : ServerTree), T ≠ .nil → ℓ.val + T.height ≤ r →
    ∀ (DB I : Type) [Finite DB] [Fintype I] (D : ℕ) (hD : 1 ≤ D), D ≤ L.width ℓ →
      let Alphabet := L.Alphabet ℓ.val ℓ.isLt.le
      ∀ ξ : DB → ProductArrays Alphabet D I,
        ∃ P : Scheme DB (ProductSelectors Alphabet D I) (I → F2) T.numLeaves,
          P.Correct (productTask (L.Alphabet ℓ.val ℓ.isLt.le) D I hD (fun κ db => ξ db κ)) ∧
          P.TPrivate (T.numLeaves - 1) ∧ P.LinearReconstructionVector ∧
          Nonempty (P.Seed ≃ Bits (Fintype.card I *
            (L.treeSeedBits T ℓ.val / L.componentCount ℓ.val ℓ.isLt.le))) ∧
          ∀ b : Fin T.numLeaves, ∃ ℓ' : Fin r, ℓ.val + T.leafDepth b = ℓ'.val + 1 ∧
            let m := Fintype.card I *
              (L.componentCount ℓ'.val ℓ'.isLt.le / L.componentCount ℓ.val ℓ.isLt.le)
            let Alphabet' := L.Alphabet ℓ'.val ℓ'.isLt.le
            let Query := TableCoordinate Alphabet' (L.queryDictionary ℓ')
            let Answer := TableCoordinate Alphabet' (L.answerDictionary ℓ')
            P.qlen b = m * L.queryCount ℓ' ∧ P.alen b = m * L.answerCount ℓ' ∧
            ∃ (queryCoord : (Fin m × Query) ≃ Fin (P.qlen b))
              (answerCoord : (Fin m × Answer) ≃ Fin (P.alen b))
              (arrays : ProductArrays Alphabet D I →ₗ[F2]
                ProductArrays Alphabet' (L.width ℓ') (Fin m)),
              ∀ db q κ a, P.answer b db q (answerCoord (κ, a)) =
                designAnswer (L.design ℓ') (arrays (ξ db) κ) (fun u => q (queryCoord (κ, u))) a

open Classical in
/-- `lem:joint-mask`. A polynomial-selector task with target length `N`, selector degree
`e` and `R` outputs has a correct private two-server scheme, with uniform queries, the stated
length bounds and answers linear in its arrays. The two queries use one uniform mask, and the
common answer and reconstruction are the coefficient formulas of the masked scheme. -/
def lem_joint_mask : Prop :=
  ∀ (DB Alphabet X I O : Type) [Finite DB] [Fintype Alphabet]
    [Fintype X] [DecidableEq X] [Fintype I] [Fintype O],
    2 ≤ Fintype.card Alphabet →
    ∀ e : ℕ, 1 ≤ Fintype.card X → 1 ≤ e → 1 ≤ Fintype.card O →
    ∀ (D w k T : ℕ) (hD : D ≤ w) (diamond : Alphabet) (H : MLPoly (Fin w)),
      IsDesign H → H.HasQueryCap k → H.HasAnswerCap T →
      let N := Fintype.card X
      let R := Fintype.card O
      let U := cappedDictionary (X := Fin w) k
      let A := cappedDictionary (X := Fin w) T
      let Query := MaskCoordinate X e k
      let Answer := O × MaskCoordinate X e T
      ∀ task : PolynomialSelectorTask DB Alphabet X I O D,
        task.hasSelectorDegree e →
        ∃ (P : Scheme DB (X → F2) (O → F2) 2)
          (seedCoord : P.Seed ≃ (Query → F2))
          (queryCoord : (b : Fin 2) → Query ≃ Fin (P.qlen b))
          (answerCoord : (b : Fin 2) → Answer ≃ Fin (P.alen b))
          (answer : DB → (Query → F2) → (Answer → F2)),
          P.Correct task.value ∧ P.TPrivate 1 ∧ P.UniformQueries ∧
          P.AnswersLinearIn task.arrays ∧
          (∀ b, P.qlen b ≤ (1 + N) ^ (e * k) ∧ P.alen b ≤ R * (1 + N) ^ (e * T)) ∧
          (∀ x ω s, (P.query x ω).2 0 (queryCoord 0 s) = seedCoord ω s ∧
            (P.query x ω).2 1 (queryCoord 1 s) = seedCoord ω s + cubeMono s.val x) ∧
          task.isMaskedAnswer H hD diamond U A answer ∧
          (∀ db b query a, P.answer b db (fun i => query ((queryCoord b).symm i))
            (answerCoord b a) = answer db query a) ∧
          ∀ x ω answers o, P.reconstruct (P.query x ω).1 answers o =
            ∑ s : MaskCoordinate X e T, cubeMono s.val x *
              (answers 0 (answerCoord 0 (o, s)) + answers 1 (answerCoord 1 (o, s)))

open Classical in
/-- `lem:child-task`. For every choice of generators, the masked answer for `H_j` is a
task on words of the terminal width, with one component per parent component and tabulation pair. Its component arrays
are linear images of the parent arrays, its selectors have degree at most `2^jStar`,
and its coefficients select the decoding weights for the associated answer coordinates. -/
def lem_child_task : Prop :=
  ∀ (choices : LagrangeFieldChoices) (DB Alphabet X I O : Type) [Finite DB] [Fintype Alphabet]
    [Fintype X] [DecidableEq X] [Fintype I] [Fintype O],
    2 ≤ Fintype.card Alphabet →
    ∀ e : ℕ, 1 ≤ Fintype.card X → 1 ≤ e → 1 ≤ Fintype.card O →
    ∀ (j jStar : ℕ), 1 ≤ jStar → jStar < j →
    ∀ (D : ℕ) (hD : D ≤ lagrangeWidth j) (diamond : Alphabet)
      (task : PolynomialSelectorTask DB Alphabet X I O D),
      task.hasSelectorDegree e →
      let Query := MaskCoordinate X e (lagrangeQueryCap j)
      let Output := O × MaskCoordinate X e j
      let U := lagrangeQueryDictionary j
      let A := lagrangeAnswerDictionary j
      let d := truncationBlocks j jStar
      ∀ (answer : DB → (Query → F2) → (Output → F2)),
        task.isMaskedAnswer (lagrangeTowerWith choices j) hD diamond U A answer →
        ∀ (labels : TruncationLabels j jStar) (data : TruncationData labels)
          (hData : data.ValidWith choices (choices.stageProjection j))
          (summaries : BlockSummaryFamily Alphabet labels),
          summaries.ValidWith choices data →
          let ChildAlphabet := Fin (lagrangeWidth jStar) → Alphabet
          let ChildComponent := I × TabulationPair Alphabet labels
          Fintype.card ChildComponent ≤ Fintype.card I *
            tabulationPairBound j jStar (Fintype.card Alphabet) ∧
          ∃ child : PolynomialSelectorTask DB ChildAlphabet Query ChildComponent Output d,
            task.isMaskedChild hD diamond hData.labels_valid summaries answer child

open Classical in
/-- `lem:leaf-table`. For every choice of generators, the tabulated arrays realize the same
masked answer from a preprocessed string. Each child component needs one read, and a fixed XOR circuit
uses at most the number of outputs times the number of components in gates. The reads use the
block-summary addresses, and the circuit sums the input bits with the fixed decoding weights. -/
def lem_leaf_table : Prop :=
  ∀ (choices : LagrangeFieldChoices) (DB Alphabet X I O : Type) [Finite DB] [Fintype Alphabet]
    [Fintype X] [DecidableEq X] [Fintype I] [Fintype O],
    2 ≤ Fintype.card Alphabet →
    ∀ e : ℕ, 1 ≤ Fintype.card X → 1 ≤ e → 1 ≤ Fintype.card O →
    ∀ (j jStar : ℕ), 1 ≤ jStar → jStar < j →
    ∀ (D : ℕ) (hD : D ≤ lagrangeWidth j) (diamond : Alphabet)
      (task : PolynomialSelectorTask DB Alphabet X I O D),
      task.hasSelectorDegree e →
      let Query := MaskCoordinate X e (lagrangeQueryCap j)
      let Output := O × MaskCoordinate X e j
      let U := lagrangeQueryDictionary j
      let A := lagrangeAnswerDictionary j
      ∀ (answer : DB → (Query → F2) → (Output → F2)),
        task.isMaskedAnswer (lagrangeTowerWith choices j) hD diamond U A answer →
        ∀ (labels : TruncationLabels j jStar) (data : TruncationData labels)
          (hData : data.ValidWith choices (choices.stageProjection j))
          (summaries : BlockSummaryFamily Alphabet labels), summaries.ValidWith choices data →
            ∃ (server : DepirStoredServer DB) (gates : ℕ)
              (queryCoord : Query ≃ Fin server.queryLength)
              (answerCoord : Output ≃ Fin server.answerLength),
              server.storedLength ≤ Fintype.card (I × TabulationPair Alphabet labels) *
                2 ^ (truncationBlocks j jStar * summaryLength jStar (Fintype.card Alphabet)) ∧
              task.tabulatesMaskedAnswer hD diamond hData.labels_valid summaries answer
                server gates queryCoord answerCoord ∧
              ReadsWithXor server.prep (fun db => server.answer (server.prep db))
                (Fintype.card (I × TabulationPair Alphabet labels)) gates

/-- `lem:depir-tree`. A binary tree with `t+1` leaves and depth at most `r` gives a
correct, `t`-private PIR scheme for every choice of generators, interpolation nodes,
terminal-block orders, basis of `E_jStar` for the block summaries, numbering of the servers by
the leaves, and padding letters, one for each internal node below the root (the root's task
already has the full width and is not padded). The common stored string is the concatenation of
the leaf tables. Each leaf has its depth's query, answer, block
length, probe and XOR-gate bounds, and its probes are in that block. The numerical bounds apply
to every positive truncation stage with `J > r*jStar`. The scheme uses the root PIR task, the
masked tree's independent node seeds, and its child tasks and tabulated leaf algorithms.

The second part gives correctness, privacy and the same query, answer, probe and XOR-gate
bounds for every scheme following the masked tree. It also bounds the number of positions
in each block that can hold a nonzero bit by the depth's storage bound. All other positions
in the block are zero for every database. -/
def lem_depir_tree : Prop :=
  ∀ (choices : LagrangeFieldChoices) (nodes : ℕ → NodeChoice)
    (t n jStar : ℕ) (order : (j : ℕ) → TruncationBlockOrder j jStar)
    (basis : Module.Basis (Fin (stageFieldDegree jStar)) F2 (StageField jStar)),
    2 ≤ t → 2 ≤ n → 1 ≤ jStar →
    let r := Nat.clog 2 (t + 1)
    let J := firstTreeStage n
    r * jStar < J →
    ∀ T : ServerTree, T.numLeaves = t + 1 → T.height ≤ r →
      ∀ padding : MaskedTreeLetters.Below jStar T F2,
      ((∀ j, (nodes j).Valid) →
        ∀ leaves : Fin (t + 1) ≃ Fin T.numLeaves,
        ∃ (P : CommonPreprocessedPIRScheme n (t + 1))
          (L : LeafTableLayout n (t + 1)) (h : P.dlen = L.storageLength),
          P.toPIRScheme.Correct (pirTask n) ∧ P.toPIRScheme.TPrivate t ∧
          P.FollowsMaskedTreeWithLetters choices nodes T leaves J jStar order basis padding L h ∧
          ∀ b : Fin (t + 1), ∃ ℓ : Fin r, T.leafDepth (leaves b) = ℓ.val + 1 ∧
            let prev := depirLevelBounds J jStar ℓ.val
            let next := depirLevelBounds J jStar (ℓ.val + 1)
            let d := truncationBlocks (J - ℓ.val * jStar) jStar
            P.qlen b ≤ next.targetLength ∧ P.alen b ≤ next.outputCount ∧
            L.length b ≤ next.componentCount * 2 ^ (d * summaryLength jStar (2 ^ prev.alphabetLog)) ∧
            ∃ p g : ℕ, p ≤ next.componentCount ∧ g ≤ next.outputCount * next.componentCount ∧
              P.ReadsLeafWithXor L h b p g) ∧
      ∀ (leaves : Fin (t + 1) ≃ Fin T.numLeaves) (P : CommonPreprocessedPIRScheme n (t + 1))
        (L : LeafTableLayout n (t + 1)) (h : P.dlen = L.storageLength),
        P.FollowsMaskedTreeWithLetters choices nodes T leaves J jStar order basis padding L h →
        P.toPIRScheme.Correct (pirTask n) ∧ P.toPIRScheme.TPrivate t ∧
        ∀ b : Fin (t + 1), ∃ ℓ : Fin r, T.leafDepth (leaves b) = ℓ.val + 1 ∧
          let prev := depirLevelBounds J jStar ℓ.val
          let next := depirLevelBounds J jStar (ℓ.val + 1)
          let d := truncationBlocks (J - ℓ.val * jStar) jStar
          P.qlen b ≤ next.targetLength ∧ P.alen b ≤ next.outputCount ∧
          P.LeafSupportBound L h b
            (next.componentCount * 2 ^ (d * summaryLength jStar (2 ^ prev.alphabetLog))) ∧
          ∃ p g : ℕ, p ≤ next.componentCount ∧ g ≤ next.outputCount * next.componentCount ∧
            P.ReadsLeafWithXor L h b p g

/-- `lem:depir-counts`. In the range `J > r*jStar`, the base-two logarithms of
`1+N_ℓ` and `R_ℓ` have the stated bounds at all levels through `r`, and the logarithm of
`I_{ℓ+1}` has its bound for each `ℓ < r`. -/
def lem_depir_counts : Prop :=
  ∀ (J jStar r : ℕ), 1 ≤ jStar → r * jStar < J →
    (∀ ℓ ≤ r,
      let bounds := depirLevelBounds J jStar ℓ
      Real.logb 2 (1 + (bounds.targetLength : ℝ)) ≤
        (2 : ℝ) ^ ((jStar + 1) * ℓ + 1) * (J : ℝ) ^ (2 * ℓ + 1) ∧
      Real.logb 2 (bounds.outputCount : ℝ) ≤
        (ℓ : ℝ) * (2 : ℝ) ^ ((jStar + 1) * ℓ) * (J : ℝ) ^ (2 * ℓ)) ∧
    ∀ ℓ < r,
      Real.logb 2 ((depirLevelBounds J jStar (ℓ + 1)).componentCount : ℝ) ≤
        (r : ℝ) * (2 : ℝ) ^ (J - jStar) *
          ((truncationConstant jStar : ℝ) + (2 : ℝ) ^ r * (2 * (jStar : ℝ) + 3))

end DesignPIR.Statements
