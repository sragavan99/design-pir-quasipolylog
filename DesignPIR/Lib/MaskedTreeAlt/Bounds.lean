import DesignPIR.Statements.DepirTree
import DesignPIR.Lib.Legacy.Statements.DepirTree
import DesignPIR.Statements.Tower
import DesignPIR.Lib.Legacy.Statements.Tower
import DesignPIR.Lib.EveryChoice.DepirTree

/-! Propagation of the query, output, component, and storage bounds down the masked tree. -/

namespace DesignPIR.Lib.MaskedTreeAlt

open Finset
open Classical

/-- Monomial masks are counted by capped subsets of the set of target coordinates. -/
theorem mask_coordinate_card_le (hTower : Legacy.Statements.cor_lagrange_tower)
    (X : Type) [Fintype X] [DecidableEq X] (e k : ℕ) :
    Fintype.card (MaskCoordinate X e k) ≤ (1 + Fintype.card X) ^ (e * k) := by
  let g : MaskCoordinate X e k → cappedDictionary (X := Fin (Fintype.card X)) (e * k) :=
    fun s => ⟨s.val.map (Fintype.equivFin X).toEmbedding, by
      simpa only [cappedDictionary, mem_filter, mem_univ, true_and, card_map] using s.property⟩
  have hInjective : Function.Injective g := by
    intro a b h
    apply Subtype.ext
    exact Finset.map_injective _ (congrArg Subtype.val h)
  have hCard := Fintype.card_le_of_injective g hInjective
  rw [Fintype.card_coe] at hCard
  exact hCard.trans (by simpa only [Nat.add_comm] using hTower.1 (Fintype.card X) (e * k))

/-- The mask at the current stage meets the uniform next-level bounds. -/
theorem node_card_le (hTower : Legacy.Statements.cor_lagrange_tower)
    {J jStar depth j e : ℕ} {X O : Type} [Fintype X] [DecidableEq X] [Fintype O]
    (hj : j ≤ J) (he : e ≤ 2 ^ jStar)
    (hX : Fintype.card X ≤ (depirLevelBounds J jStar depth).targetLength)
    (hO : Fintype.card O ≤ (depirLevelBounds J jStar depth).outputCount) :
    Fintype.card (MaskCoordinate X e (lagrangeQueryCap j)) ≤
        (depirLevelBounds J jStar (depth + 1)).targetLength ∧
      Fintype.card (O × MaskCoordinate X e j) ≤
        (depirLevelBounds J jStar (depth + 1)).outputCount := by
  have hBase : 1 + Fintype.card X ≤ 1 + (depirLevelBounds J jStar depth).targetLength :=
    Nat.add_le_add_left hX 1
  have hCap : lagrangeQueryCap j ≤ lagrangeQueryCap J :=
    Nat.add_le_add_left (Nat.choose_le_choose 2 hj) 1
  have mask_bound (k K : ℕ) (h : k ≤ K) :
      Fintype.card (MaskCoordinate X e k) ≤
        (1 + (depirLevelBounds J jStar depth).targetLength) ^ (2 ^ jStar * K) :=
    (mask_coordinate_card_le hTower X e k).trans
      ((Nat.pow_le_pow_left hBase _).trans
        (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul he h)))
  refine ⟨mask_bound _ _ hCap, ?_⟩
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul hO (mask_bound _ _ hj)

/-- The tabulation witness also gives the probe algorithm for every prescribed leaf. -/
theorem leaf_reads {DB Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
    [Fintype I] [Fintype O] {D j jStar e : ℕ} {labels : TruncationLabels j jStar}
    (task : PolynomialSelectorTask DB Alphabet X I O D) (diamond : Alphabet)
    (hD : D ≤ lagrangeWidth j) (hLabels : labels.Valid)
    (summaries : BlockSummaryFamily Alphabet labels)
    (answer : DB → (MaskCoordinate X e (lagrangeQueryCap j) → F2) →
      (O × MaskCoordinate X e j → F2))
    (server : DepirStoredServer DB) (gates : ℕ)
    (qc : MaskCoordinate X e (lagrangeQueryCap j) ≃ Fin server.queryLength)
    (ac : (O × MaskCoordinate X e j) ≃ Fin server.answerLength)
    (h : task.tabulatesMaskedAnswer hD diamond hLabels summaries answer server gates qc ac) :
    ReadsWithXor server.prep (fun db => server.answer (server.prep db))
      (Fintype.card (I × TabulationPair Alphabet labels)) gates := by
  obtain ⟨-, stored, input, C, -, -, hAnswer, -, -⟩ := h
  refine ⟨fun q i =>
    let (κ, p) := input.symm i
    let Y := task.maskedTable hD diamond (lagrangeQueryDictionary j) κ (fun s => q (qc s))
    stored (κ, tabulationReadAddress summaries Y p), C, fun db q => hAnswer (server.prep db) q⟩

/-- Storage at depth `level + 1` is indexed by the parent type's pairs and summary strings. -/
def storageBound (J jStar level : ℕ) : ℕ :=
  (depirLevelBounds J jStar (level + 1)).componentCount *
    2 ^ (truncationBlocks (J - level * jStar) jStar *
      summaryLength jStar (2 ^ (depirLevelBounds J jStar level).alphabetLog))

/-- The depth-dependent leaf costs invariant for the recursive masked-tree proof. -/
structure LeafBudget {DB : Type} (J jStar level : ℕ) (server : DepirStoredServer DB) : Prop where
  query : server.queryLength ≤ (depirLevelBounds J jStar (level + 1)).targetLength
  answer : server.answerLength ≤ (depirLevelBounds J jStar (level + 1)).outputCount
  storage : ∃ S : Finset (Fin server.storedLength),
    S.card ≤ storageBound J jStar level ∧ ∀ db i, i ∉ S → server.prep db i = 0
  reads : ∃ p g : ℕ, p ≤ (depirLevelBounds J jStar (level + 1)).componentCount ∧
    g ≤ (depirLevelBounds J jStar (level + 1)).outputCount *
      (depirLevelBounds J jStar (level + 1)).componentCount ∧
    ReadsWithXor server.prep (fun db => server.answer (server.prep db)) p g

/-- Convert a tabulated leaf's local cost bounds to the level bounds. -/
theorem tabulated_leaf_budget {DB Alphabet X I O : Type} [Fintype Alphabet]
    [Fintype X] [DecidableEq X] [Fintype I] [Fintype O]
    {D J j jStar e level : ℕ} {labels : TruncationLabels j jStar}
    (task : PolynomialSelectorTask DB Alphabet X I O D) (diamond : Alphabet)
    (hD : D ≤ lagrangeWidth j) (hLabels : labels.Valid)
    (summaries : BlockSummaryFamily Alphabet labels)
    (answer : DB → (MaskCoordinate X e (lagrangeQueryCap j) → F2) →
      (O × MaskCoordinate X e j → F2))
    (server : DepirStoredServer DB) (gates : ℕ)
    (qc : MaskCoordinate X e (lagrangeQueryCap j) ≃ Fin server.queryLength)
    (ac : (O × MaskCoordinate X e j) ≃ Fin server.answerLength)
    (hj : j = J - level * jStar)
    (hAlphabet : Fintype.card Alphabet = 2 ^ (depirLevelBounds J jStar level).alphabetLog)
    (hQuery : Fintype.card (MaskCoordinate X e (lagrangeQueryCap j)) ≤
      (depirLevelBounds J jStar (level + 1)).targetLength)
    (hOutput : Fintype.card (O × MaskCoordinate X e j) ≤
      (depirLevelBounds J jStar (level + 1)).outputCount)
    (hComp : Fintype.card (I × TabulationPair Alphabet labels) ≤
      (depirLevelBounds J jStar (level + 1)).componentCount)
    (hTab : task.tabulatesMaskedAnswer hD diamond hLabels summaries answer server gates qc ac) :
    LeafBudget J jStar level server := by
  have hq := Fintype.card_congr qc
  have ha := Fintype.card_congr ac
  rw [Fintype.card_fin] at hq ha
  have hGate := hTab.1
  have hq' := hq ▸ hQuery
  have ha' := ha ▸ hOutput
  refine ⟨hq', ha', ?_, Fintype.card (I × TabulationPair Alphabet labels), gates,
    hComp, hGate.trans (Nat.mul_le_mul ha' hComp),
    leaf_reads task diamond hD hLabels summaries answer server gates qc ac hTab⟩
  obtain ⟨S, hCard, hZero⟩ := EveryChoice.leaf_storage_support
    task hD diamond hLabels summaries answer server gates qc ac hTab
  refine ⟨S, ?_, hZero⟩
  unfold storageBound
  rw [hCard, ← Fintype.card_prod, ← hj, ← hAlphabet]
  exact Nat.mul_le_mul_right _ hComp

/-- Each step uses the same stage data, counts the child components, and propagates the
corresponding numerical bounds to both children. -/
theorem execution_leaf_budget (hTower : Legacy.Statements.cor_lagrange_tower)
    (hChildTask : Legacy.Statements.lem_child_task) {DB : Type} [Finite DB] {J jStar r : ℕ}
    (stages : (j : ℕ) → Option (DepirStageData j jStar)) (T : ServerTree) :
    ∀ {level j e : ℕ} {Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
      [Fintype I] [Fintype O] {D : ℕ} {servers : Fin T.numLeaves → DepirStoredServer DB}
      (task : PolynomialSelectorTask DB Alphabet X I O D) (diamond : Alphabet)
      (leaf : (S : Fin 1 → DepirStoredServer DB) → DepirSubtreeExecution S X O → Prop)
      (run : DepirSubtreeExecution servers X O),
      j = J - level * jStar → level + T.height ≤ r → e ≤ 2 ^ jStar →
      Fintype.card Alphabet = 2 ^ (depirLevelBounds J jStar level).alphabetLog →
      Fintype.card X ≤ (depirLevelBounds J jStar level).targetLength →
      Fintype.card O ≤ (depirLevelBounds J jStar level).outputCount →
      Fintype.card I ≤ (depirLevelBounds J jStar level).componentCount →
      (∀ S leafRun, leaf S leafRun →
        ∃ k : Fin r, level = k.val + 1 ∧ LeafBudget J jStar k.val (S 0)) →
      followsMaskedTree jStar stages T j e task diamond leaf run →
      ∀ b : Fin T.numLeaves, ∃ k : Fin r, level + T.leafDepth b = k.val + 1 ∧
        LeafBudget J jStar k.val (servers b) := by
  induction T with
  | nil =>
    intro level j e Alphabet X I O _ _ _ _ _ D servers task diamond leaf run
      hj hHeight he hAlphabet hX' hO' hI hLeaf hRun b
    change Fin 1 at b
    obtain rfl : b = 0 := Fin.eq_zero b
    change ∃ k : Fin r, level + 0 = k.val + 1 ∧ LeafBudget J jStar k.val (servers (0 : Fin 1))
    rw [Nat.add_zero]
    exact hLeaf servers run hRun
  | node a left right ihLeft ihRight =>
    intro level j e Alphabet X I O _ _ _ _ _ D servers task diamond leaf run
      hj hHeight he hAlphabet hX' hO' hI hLeaf hRun b
    rw [followsMaskedTree] at hRun
    obtain ⟨hStar, hJ, hA, hX, hePos, hO, hDegree, hD, stage, summaries, answer, child,
      leftRun, rightRun, split, _, hSummaries, _, hAnswer, hChild, _, _, hLeft, hRight⟩ := hRun
    obtain ⟨hN, hR⟩ := node_card_le hTower (hj ▸ Nat.sub_le _ _) he hX' hO'
    have hCompExact := (hChildTask DB Alphabet X I O hA e hX hePos hO j jStar hStar hJ
      D hD diamond task hDegree answer hAnswer stage.labels stage.data stage.valid
      summaries hSummaries).1
    have hComp : Fintype.card (I × TabulationPair Alphabet stage.labels) ≤
        (depirLevelBounds J jStar (level + 1)).componentCount := by
      change _ ≤ (depirLevelBounds J jStar level).componentCount *
        tabulationPairBound (J - level * jStar) jStar
          (2 ^ (depirLevelBounds J jStar level).alphabetLog)
      rw [← hj, ← hAlphabet]
      exact hCompExact.trans (Nat.mul_le_mul_right _ hI)
    have hAlphabetNext :
        Fintype.card (Fin (lagrangeWidth jStar) → Alphabet) =
          2 ^ (depirLevelBounds J jStar (level + 1)).alphabetLog := by
      rw [Fintype.card_fun, Fintype.card_fin, hAlphabet, ← pow_mul]
      rfl
    have hjNext : j - jStar = J - (level + 1) * jStar := by
      rw [hj, Nat.add_mul, Nat.one_mul, Nat.sub_sub]
    rw [BinaryTree.height] at hHeight
    have hLevel : level < r := by omega
    have hHeightLeft : level + 1 + left.height ≤ r := by omega
    have hHeightRight : level + 1 + right.height ≤ r := by omega
    have hLeafNext (S : Fin 1 → DepirStoredServer DB)
        (leafRun : DepirSubtreeExecution S (MaskCoordinate X e (lagrangeQueryCap j))
          (O × MaskCoordinate X e j))
        (h : leafRun.seedLength = 0 ∧
          ∃ (gates : ℕ) (qc : MaskCoordinate X e (lagrangeQueryCap j) ≃ Fin (S 0).queryLength)
          (ac : (O × MaskCoordinate X e j) ≃ Fin (S 0).answerLength),
          task.tabulatesMaskedAnswer hD diamond stage.valid.labels_valid summaries answer
            (S 0) gates qc ac ∧
          (∀ q ω i, leafRun.query q ω 0 i = q (qc.symm i)) ∧
          ∀ q ω answers a, leafRun.reconstruct q ω answers a = answers 0 (ac a)) :
        ∃ k : Fin r, level + 1 = k.val + 1 ∧ LeafBudget J jStar k.val (S 0) := by
      obtain ⟨-, gates, qc, ac, hTab, -, -⟩ := h
      exact ⟨⟨level, hLevel⟩, rfl, tabulated_leaf_budget task diamond hD
        stage.valid.labels_valid summaries answer (S 0) gates qc ac hj hAlphabet hN hR hComp hTab⟩
    induction b using Fin.addCases with
    | left b =>
      obtain ⟨k, hk, hb⟩ := ihLeft child (fun _ => diamond) _ leftRun hjNext hHeightLeft
        le_rfl hAlphabetNext hN hR hComp hLeafNext hLeft b
      refine ⟨k, ?_, hb⟩
      have hd : ServerTree.leafDepth (.node a left right) (Fin.castAdd right.numLeaves b) =
          ServerTree.leafDepth left b + 1 := Fin.addCases_left b
      rw [hd]
      omega
    | right b =>
      obtain ⟨k, hk, hb⟩ := ihRight child (fun _ => diamond) _ rightRun hjNext hHeightRight
        le_rfl hAlphabetNext hN hR hComp hLeafNext hRight b
      refine ⟨k, ?_, hb⟩
      have hd : ServerTree.leafDepth (.node a left right) (Fin.natAdd left.numLeaves b) =
          ServerTree.leafDepth right b + 1 := Fin.addCases_right b
      rw [hd]
      omega

/-- The root starts with a binary alphabet and one output and component. -/
theorem follows_leaf_budget (hTower : Legacy.Statements.cor_lagrange_tower)
    (hChildTask : Legacy.Statements.lem_child_task)
    {n s J jStar r : ℕ} {P : PreprocessedPIRScheme n s} {T : ServerTree}
    {leaves : Fin s ≃ Fin T.numLeaves} (h : P.followsMaskedTree T leaves J jStar)
    (hHeight : T.height ≤ r) (b : Fin s) :
    ∃ k : Fin r, T.leafDepth (leaves b) = k.val + 1 ∧
      LeafBudget J jStar k.val ⟨P.dlen b, P.qlen b, P.alen b, P.prep b, P.answer b⟩ := by
  obtain ⟨record, task, run, seed, stages, -, -, -, -, -, hRun⟩ := h
  have hRootQuery : Fintype.card (Fin (lagrangeWidth J)) ≤
      (depirLevelBounds J jStar 0).targetLength := by
    rw [Fintype.card_fin]
    rfl
  have hRootUnit : Fintype.card Unit ≤ 1 := by simp
  have hRootExponent : 1 ≤ 2 ^ jStar := Nat.one_le_two_pow
  obtain ⟨k, hk, hb⟩ :=
    execution_leaf_budget hTower hChildTask (J := J) (r := r) stages T
      task 0 _ run (level := 0) (by simp) (by simpa only [Nat.zero_add] using hHeight)
      hRootExponent rfl hRootQuery hRootUnit hRootUnit (fun _ _ h => h.elim) hRun (leaves b)
  have hDepth : T.leafDepth (leaves b) = k.val + 1 := by simpa only [Nat.zero_add] using hk
  refine ⟨k, hDepth, ?_⟩
  let server (i : Fin s) : DepirStoredServer (Bits n) :=
    ⟨P.dlen i, P.qlen i, P.alen i, P.prep i, P.answer i⟩
  change LeafBudget J jStar k.val (server (leaves.symm (leaves b))) at hb
  rwa [Equiv.symm_apply_apply] at hb

end DesignPIR.Lib.MaskedTreeAlt
