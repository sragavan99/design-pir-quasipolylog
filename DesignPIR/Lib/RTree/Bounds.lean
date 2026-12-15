import DesignPIR.Lib.MaskedTreeAlt.Bounds
import DesignPIR.Lib.RTree.Storage

/-! The leaf budgets for a tree with chosen fields, layouts and padding letters. -/

namespace DesignPIR.Lib.RTree

open Finset
open Classical
open MaskedTreeAlt (LeafBudget storageBound tabulated_leaf_budget)

/-- Monomial masks are counted by capped subsets of the set of target coordinates. -/
private theorem mask_coordinate_card_le (hCount : ∀ w k : ℕ, (cappedDictionary (X := Fin w) k).card ≤ (w + 1) ^ k)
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
  exact hCard.trans (by simpa only [Nat.add_comm] using hCount (Fintype.card X) (e * k))

/-- The mask at the current stage meets the uniform next-level bounds. -/
private theorem node_card_le (hCount : ∀ w k : ℕ, (cappedDictionary (X := Fin w) k).card ≤ (w + 1) ^ k)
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
    (mask_coordinate_card_le hCount X e k).trans
      ((Nat.pow_le_pow_left hBase _).trans
        (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul he h)))
  refine ⟨mask_bound _ _ hCap, ?_⟩
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul hO (mask_bound _ _ hj)

/-- Each step uses the same stage data, counts the child components, and propagates the
corresponding numerical bounds to both children. -/
theorem execution_leaf_budget (hCount : ∀ w k : ℕ, (cappedDictionary (X := Fin w) k).card ≤ (w + 1) ^ k)
    (hChildTask : Statements.lem_child_task) {DB : Type} [Finite DB] {J jStar r : ℕ}
    {choices : LagrangeFieldChoices} {nodes : ℕ → NodeChoice}
    {order : (j : ℕ) → TruncationBlockOrder j jStar}
    {basis : Module.Basis (Fin (stageFieldDegree jStar)) F2 (StageField jStar)}
    (stages : (j : ℕ) → Option (DepirStageDataWith choices (nodes j) j jStar (order j))) (T : ServerTree) :
    ∀ {level j e : ℕ} {Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
      [Fintype I] [Fintype O] {D : ℕ} {servers : Fin T.numLeaves → DepirStoredServer DB}
      (task : PolynomialSelectorTask DB Alphabet X I O D) (letters : MaskedTreeLetters jStar T Alphabet)
      (leaf : (S : Fin 1 → DepirStoredServer DB) → DepirSubtreeExecution S X O → Prop)
      (run : DepirSubtreeExecution servers X O),
      j = J - level * jStar → level + T.height ≤ r → e ≤ 2 ^ jStar →
      Fintype.card Alphabet = 2 ^ (depirLevelBounds J jStar level).alphabetLog →
      Fintype.card X ≤ (depirLevelBounds J jStar level).targetLength →
      Fintype.card O ≤ (depirLevelBounds J jStar level).outputCount →
      Fintype.card I ≤ (depirLevelBounds J jStar level).componentCount →
      (∀ S leafRun, leaf S leafRun →
        ∃ k : Fin r, level = k.val + 1 ∧ LeafBudget J jStar k.val (S 0)) →
      followsMaskedTreeWithLetters choices nodes jStar order basis stages T j e task letters leaf run →
      ∀ b : Fin T.numLeaves, ∃ k : Fin r, level + T.leafDepth b = k.val + 1 ∧
        LeafBudget J jStar k.val (servers b) := by
  induction T with
  | nil =>
    intro level j e Alphabet X I O _ _ _ _ _ D servers task letters leaf run
      hj hHeight he hAlphabet hX' hO' hI hLeaf hRun b
    change Fin 1 at b
    obtain rfl : b = 0 := Fin.eq_zero b
    change ∃ k : Fin r, level + 0 = k.val + 1 ∧ LeafBudget J jStar k.val (servers (0 : Fin 1))
    rw [Nat.add_zero]
    exact hLeaf servers run hRun
  | node a left right ihLeft ihRight =>
    intro level j e Alphabet X I O _ _ _ _ _ D servers task letters leaf run
      hj hHeight he hAlphabet hX' hO' hI hLeaf hRun b
    let diamond : Alphabet := letters.1
    rw [followsMaskedTreeWithLetters] at hRun
    obtain ⟨hStar, hJ, hA, hX, hePos, hO, hDegree, hD, stage, summaries, answer, child,
      leftRun, rightRun, split, _, hSummaries, _, hAnswer, hChild, _, _, hLeft, hRight⟩ := hRun
    obtain ⟨hN, hR⟩ := node_card_le hCount (hj ▸ Nat.sub_le _ _) he hX' hO'
    have hCompExact := (hChildTask choices DB Alphabet X I O hA e hX hePos hO j jStar hStar hJ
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
      obtain ⟨k, hk, hb⟩ := ihLeft child letters.2.1 _ leftRun hjNext hHeightLeft
        le_rfl hAlphabetNext hN hR hComp hLeafNext hLeft b
      refine ⟨k, ?_, hb⟩
      have hd : ServerTree.leafDepth (.node a left right) (Fin.castAdd right.numLeaves b) =
          ServerTree.leafDepth left b + 1 := Fin.addCases_left b
      rw [hd]
      omega
    | right b =>
      obtain ⟨k, hk, hb⟩ := ihRight child letters.2.2 _ rightRun hjNext hHeightRight
        le_rfl hAlphabetNext hN hR hComp hLeafNext hRight b
      refine ⟨k, ?_, hb⟩
      have hd : ServerTree.leafDepth (.node a left right) (Fin.natAdd left.numLeaves b) =
          ServerTree.leafDepth right b + 1 := Fin.addCases_right b
      rw [hd]
      omega

/-- Translate the local leaf budget to support and probes of the common string. -/
theorem follows_leaf_budget (hTower : Statements.cor_lagrange_tower)
    (hChildTask : Statements.lem_child_task)
    {n s J jStar r : ℕ} {P : CommonPreprocessedPIRScheme n s} {T : ServerTree}
    {choices : LagrangeFieldChoices} {nodes : ℕ → NodeChoice}
    {order : (j : ℕ) → TruncationBlockOrder j jStar}
    {basis : Module.Basis (Fin (stageFieldDegree jStar)) F2 (StageField jStar)}
    {padding : MaskedTreeLetters.Below jStar T F2}
    {L : LeafTableLayout n s} {hLen : P.dlen = L.storageLength}
    {leaves : Fin s ≃ Fin T.numLeaves}
    (h : P.FollowsMaskedTreeWithLetters choices nodes T leaves J jStar order basis padding L hLen)
    (hHeight : T.height ≤ r) (b : Fin s) :
    ∃ k : Fin r, T.leafDepth (leaves b) = k.val + 1 ∧
      P.qlen b ≤ (depirLevelBounds J jStar (k.val + 1)).targetLength ∧
      P.alen b ≤ (depirLevelBounds J jStar (k.val + 1)).outputCount ∧
      P.LeafSupportBound L hLen b (storageBound J jStar k.val) ∧
      ∃ p g : ℕ, p ≤ (depirLevelBounds J jStar (k.val + 1)).componentCount ∧
        g ≤ (depirLevelBounds J jStar (k.val + 1)).outputCount *
          (depirLevelBounds J jStar (k.val + 1)).componentCount ∧
        P.ReadsLeafWithXor L hLen b p g := by
  obtain ⟨hStored, leafAnswer, hAnswer, record, task, run, seed, stages, -, -, -, -, -, hRun⟩ := h
  have hRootQuery : Fintype.card (Fin (lagrangeWidth J)) ≤
      (depirLevelBounds J jStar 0).targetLength := by
    rw [Fintype.card_fin]
    rfl
  have hRootUnit : Fintype.card Unit ≤ 1 := by simp
  obtain ⟨k, hk, hb⟩ :=
    execution_leaf_budget hTower.1 hChildTask (J := J) (r := r) stages T
      task (MaskedTreeLetters.withRoot jStar 0 T padding) _ run (level := 0)
      (by simp) (by simpa only [Nat.zero_add] using hHeight)
      Nat.one_le_two_pow rfl hRootQuery hRootUnit hRootUnit (fun _ _ h => h.elim) hRun (leaves b)
  have hDepth : T.leafDepth (leaves b) = k.val + 1 := by simpa only [Nat.zero_add] using hk
  let server (i : Fin s) : DepirStoredServer (Bits n) :=
    ⟨L.length i, P.qlen i, P.alen i, L.table i, leafAnswer i⟩
  change LeafBudget J jStar k.val (server (leaves.symm (leaves b))) at hb
  rw [Equiv.symm_apply_apply] at hb
  obtain ⟨S, hCard, hZero⟩ := hb.storage
  obtain ⟨p, g, hp, hg, address, C, hRead⟩ := hb.reads
  refine ⟨k, hDepth, hb.query, hb.answer,
    transportLeafSupport hStored b S _ hCard hZero, p, g, hp, hg, address, C, ?_⟩
  intro db q
  change Bits (P.qlen b) at q
  change P.answer b (P.prep db) q = C.eval (fun i => P.prep db (Fin.cast hLen.symm (L.address b (address q i))))
  rw [hAnswer]
  simp_rw [readLeafAddress hStored]
  exact hRead db q

end DesignPIR.Lib.RTree
