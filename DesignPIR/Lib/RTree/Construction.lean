import DesignPIR.Lib.MaskedTreeAlt.Bounds
import DesignPIR.Lib.RTrunc.Common
import DesignPIR.Statements.BlockSummary
import DesignPIR.Statements.Truncation
import DesignPIR.Lib.TPrivate.PIR

/-! The masked tree built from a common choice of interpolation nodes. -/

namespace DesignPIR.Lib.RTree

open Finset
open MaskedTreeAlt (storageBound)
open Classical

private theorem width_pos (j : ℕ) : 0 < lagrangeWidth j := by
  have h : 0 < (2 : ℕ) ^ j := Nat.two_pow_pos j
  unfold lagrangeWidth
  rw [pow_succ]
  omega

private theorem blocks_le_width (j jStar : ℕ) :
    truncationBlocks j jStar ≤ lagrangeWidth (j - jStar) := by
  have h : 0 < (2 : ℕ) ^ (j - jStar) := Nat.two_pow_pos (j - jStar)
  unfold truncationBlocks lagrangeWidth
  rw [pow_succ]
  omega

private theorem mask_card_pos (X : Type) [Fintype X] [DecidableEq X] (e k : ℕ) :
    0 < Fintype.card (MaskCoordinate X e k) :=
  Fintype.card_pos_iff.mpr ⟨⟨∅, by simp⟩⟩

private theorem alphabetLog_pos (J jStar : ℕ) :
    ∀ level, 0 < (depirLevelBounds J jStar level).alphabetLog
  | 0 => Nat.one_pos
  | level + 1 => Nat.mul_pos (alphabetLog_pos J jStar level) (width_pos jStar)

private noncomputable def splitSeed (Q : Type) [Fintype Q] (m n : ℕ) :
    Bits (Fintype.card Q + (m + n)) ≃ (Q → F2) × Bits m × Bits n :=
  (Fin.appendEquiv (Fintype.card Q) (m + n)).symm.trans
    ((Equiv.arrowCongr (Fintype.equivFin Q).symm (Equiv.refl F2)).prodCongr
      (Fin.appendEquiv m n).symm)

private theorem transport_follows {DB : Type} [Finite DB] {jStar j e : ℕ}
    {choices : LagrangeFieldChoices} {nodes : ℕ → NodeChoice}
    {order : (j : ℕ) → TruncationBlockOrder j jStar}
    {basis : Module.Basis (Fin (stageFieldDegree jStar)) F2 (StageField jStar)}
    {stages : (j : ℕ) → Option (DepirStageDataWith choices (nodes j) j jStar (order j))} {T : ServerTree}
    {Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
    [Fintype I] [Fintype O] {D : ℕ} {S S' : Fin T.numLeaves → DepirStoredServer DB}
    {task : PolynomialSelectorTask DB Alphabet X I O D} {letters : MaskedTreeLetters jStar T Alphabet}
    {leaf : (S : Fin 1 → DepirStoredServer DB) → DepirSubtreeExecution S X O → Prop}
    {run : DepirSubtreeExecution S X O} (hEq : S = S')
    (h : followsMaskedTreeWithLetters choices nodes jStar order basis stages T j e task letters leaf run) :
    followsMaskedTreeWithLetters choices nodes jStar order basis stages T j e task letters leaf (hEq ▸ run :
      DepirSubtreeExecution S' X O) := by
  subst S'
  exact h

/-- A valid interpolation choice gives stage data for every stage above the cutoff. -/
theorem stage_choice (hTrunc : Statements.prop_truncation)
    (choices : LagrangeFieldChoices) (jStar : ℕ) (hStar : 1 ≤ jStar)
    (nodes : ℕ → NodeChoice) (hNodes : ∀ j, (nodes j).Valid)
    (order : (j : ℕ) → TruncationBlockOrder j jStar) :
    ∃ stages : (j : ℕ) → Option (DepirStageDataWith choices (nodes j) j jStar (order j)),
      ∀ j, jStar < j → ∃ data, stages j = some data := by
  have hExists (j : ℕ) (hj : jStar < j) :
      Nonempty (DepirStageDataWith choices (nodes j) j jStar (order j)) := by
    have hNodesj := RTrunc.validTruncation_of_valid (j := j) (hNodes j) hStar
    obtain ⟨labels, trace, hValid, hUses, hData⟩ :=
      (hTrunc choices j jStar hStar hj (order j)).2.1 (nodes j) hNodesj
    obtain ⟨data, hv, hm⟩ := hData (choices.stageProjection j)
    exact ⟨⟨labels, data, hv, ⟨trace, hValid, hUses, hm⟩⟩⟩
  let stages (j : ℕ) : Option (DepirStageDataWith choices (nodes j) j jStar (order j)) :=
    if h : jStar < j then some (Classical.choice (hExists j h)) else none
  exact ⟨stages, fun j h => ⟨Classical.choice (hExists j h), dite_eq_left h⟩⟩

/-- Build each child execution recursively and store only the selected tabulation at a leaf. -/
theorem execution_exists (hSummary : Statements.lem_block_summary)
    (hChildTask : Statements.lem_child_task) (hLeafTable : Statements.lem_leaf_table)
    {DB : Type} [Finite DB] {J jStar r : ℕ} (hStar : 1 ≤ jStar) (hJ : r * jStar < J)
    {choices : LagrangeFieldChoices} {nodes : ℕ → NodeChoice}
    {order : (j : ℕ) → TruncationBlockOrder j jStar}
    {basis : Module.Basis (Fin (stageFieldDegree jStar)) F2 (StageField jStar)}
    (stages : (j : ℕ) → Option (DepirStageDataWith choices (nodes j) j jStar (order j)))
    (hStages : ∀ j, jStar < j → ∃ data, stages j = some data) (T : ServerTree) :
    ∀ {level j e : ℕ} {Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
      [Fintype I] [Fintype O] {D : ℕ}
      (task : PolynomialSelectorTask DB Alphabet X I O D) (letters : MaskedTreeLetters jStar T Alphabet)
      (leaf : (S : Fin 1 → DepirStoredServer DB) → DepirSubtreeExecution S X O → Prop),
      j = J - level * jStar → level + T.height ≤ r →
      1 ≤ e → task.hasSelectorDegree e → D ≤ lagrangeWidth j →
      Fintype.card Alphabet = 2 ^ (depirLevelBounds J jStar level).alphabetLog →
      1 ≤ Fintype.card X → 1 ≤ Fintype.card O →
      Fintype.card I ≤ (depirLevelBounds J jStar level).componentCount →
      (T = .nil →
        ∃ (S : Fin 1 → DepirStoredServer DB) (run : DepirSubtreeExecution S X O),
          leaf S run ∧ ∀ b : Fin 1,
            ∃ k : Fin r, level = k.val + 1 ∧ (S b).storedLength ≤ storageBound J jStar k.val) →
      ∃ (servers : Fin T.numLeaves → DepirStoredServer DB) (run : DepirSubtreeExecution servers X O),
        followsMaskedTreeWithLetters choices nodes jStar order basis stages T j e task letters leaf run ∧
        ∀ b : Fin T.numLeaves, ∃ k : Fin r, level + T.leafDepth b = k.val + 1 ∧
          (servers b).storedLength ≤ storageBound J jStar k.val := by
  induction T with
  | nil =>
    intro level j e Alphabet X I O _ _ _ _ _ D task letters leaf
      hj hHeight he hDegree hD hAlphabet hX hO hI hLeaf
    obtain ⟨S, run, hRun, hStorage⟩ := hLeaf rfl
    refine ⟨S, run, hRun, fun b => ?_⟩
    simpa only [ServerTree.leafDepth, Nat.add_zero] using hStorage b
  | node a left right ihLeft ihRight =>
    intro level j e Alphabet X I O _ _ _ _ _ D task letters leaf
      hj hHeight he hDegree hD hAlphabet hX hO hI hLeaf
    let diamond : Alphabet := letters.1
    rw [BinaryTree.height] at hHeight
    have hLevel : level < r := by omega
    have hHeightLeft : level + 1 + left.height ≤ r := by omega
    have hHeightRight : level + 1 + right.height ≤ r := by omega
    have hStage : jStar < j := by
      have h := Nat.mul_le_mul_right jStar (show level + 1 ≤ r by omega)
      rw [Nat.add_mul, Nat.one_mul] at h
      omega
    obtain ⟨stage, hStageEq⟩ := hStages j hStage
    have hAlph : 2 ≤ Fintype.card Alphabet := by
      rw [hAlphabet]
      exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (alphabetLog_pos J jStar level)
    obtain ⟨summaries, hSummaries, hLayout⟩ :=
      (hSummary choices j jStar hStar hStage Alphabet hAlph basis stage.labels stage.data stage.valid).1
    let Query := MaskCoordinate X e (lagrangeQueryCap j)
    let Output := O × MaskCoordinate X e j
    let answer : DB → (Query → F2) → (Output → F2) :=
      fun db q a => ∑ κ, ∑ c : TableCoordinate Alphabet (lagrangeAnswerDictionary j),
        task.decodingCoefficient hD diamond a.1 κ c a.2.val *
          designAnswer (lagrangeTowerWith choices j) (padArray hD diamond (task.arrays db κ))
            (task.maskedTable hD diamond (lagrangeQueryDictionary j) κ q) c
    have hAnswer : task.isMaskedAnswer (lagrangeTowerWith choices j) hD diamond
      (lagrangeQueryDictionary j) (lagrangeAnswerDictionary j) answer := fun _ _ _ _ => rfl
    obtain ⟨hComponent, child, hChild⟩ := hChildTask choices DB Alphabet X I O hAlph e hX he hO
      j jStar hStar hStage D hD diamond task hDegree answer hAnswer stage.labels stage.data
      stage.valid summaries hSummaries
    have hComp : Fintype.card (I × TabulationPair Alphabet stage.labels) ≤
        (depirLevelBounds J jStar (level + 1)).componentCount := by
      change _ ≤ (depirLevelBounds J jStar level).componentCount *
        tabulationPairBound (J - level * jStar) jStar
          (2 ^ (depirLevelBounds J jStar level).alphabetLog)
      rw [← hj, ← hAlphabet]
      exact hComponent.trans (Nat.mul_le_mul_right _ hI)
    have hAlphabetNext :
        Fintype.card (Fin (lagrangeWidth jStar) → Alphabet) =
          2 ^ (depirLevelBounds J jStar (level + 1)).alphabetLog := by
      rw [Fintype.card_fun, Fintype.card_fin, hAlphabet, ← pow_mul]
      rfl
    have hjNext : j - jStar = J - (level + 1) * jStar := by
      rw [hj, Nat.add_mul, Nat.one_mul, Nat.sub_sub]
    have hXNext : 1 ≤ Fintype.card Query := mask_card_pos X e (lagrangeQueryCap j)
    have hONext : 1 ≤ Fintype.card Output := by
      dsimp only [Output]
      rw [Fintype.card_prod]
      exact Nat.mul_pos hO (mask_card_pos X e j)
    let leafNext (S : Fin 1 → DepirStoredServer DB) (leafRun : DepirSubtreeExecution S Query Output) :=
      leafRun.seedLength = 0 ∧
      ∃ (gates : ℕ) (qc : Query ≃ Fin (S 0).queryLength) (ac : Output ≃ Fin (S 0).answerLength),
        task.tabulatesMaskedAnswer hD diamond stage.valid.labels_valid summaries answer (S 0) gates qc ac ∧
        (∀ q ω i, leafRun.query q ω 0 i = q (qc.symm i)) ∧
        ∀ q ω answers a, leafRun.reconstruct q ω answers a = answers 0 (ac a)
    have hLeafNext :
        ∃ (S : Fin 1 → DepirStoredServer DB) (run : DepirSubtreeExecution S Query Output),
          leafNext S run ∧ ∀ b : Fin 1, ∃ k : Fin r,
            level + 1 = k.val + 1 ∧ (S b).storedLength ≤ storageBound J jStar k.val := by
      obtain ⟨server, gates, qc, ac, hStorage, hTab, _⟩ := hLeafTable choices DB Alphabet X I O
        hAlph e hX he hO j jStar hStar hStage D hD diamond task hDegree answer hAnswer
        stage.labels stage.data stage.valid summaries hSummaries
      let run : DepirSubtreeExecution (fun _ : Fin 1 => server) Query Output :=
        ⟨0, fun q _ _ i => q (qc.symm i), fun _ _ answers a => answers 0 (ac a)⟩
      refine ⟨fun _ => server, run, ⟨rfl, gates, qc, ac, hTab, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩,
        fun b => ⟨⟨level, hLevel⟩, rfl, ?_⟩⟩
      apply hStorage.trans
      unfold storageBound
      rw [← hj, ← hAlphabet]
      exact Nat.mul_le_mul_right _ hComp
    obtain ⟨SL, runL, hRunL, hStoreL⟩ := ihLeft child letters.2.1 leafNext
      hjNext hHeightLeft Nat.one_le_two_pow hChild.1 (blocks_le_width j jStar) hAlphabetNext
      hXNext hONext hComp (fun h => by subst left; exact hLeafNext)
    obtain ⟨SR, runR, hRunR, hStoreR⟩ := ihRight child letters.2.2 leafNext
      hjNext hHeightRight Nat.one_le_two_pow hChild.1 (blocks_le_width j jStar) hAlphabetNext
      hXNext hONext hComp (fun h => by subst right; exact hLeafNext)
    let servers : Fin (BinaryTree.node a left right).numLeaves → DepirStoredServer DB :=
      Fin.addCases SL SR
    have eqLeft : SL = fun b : Fin left.numLeaves => servers (Fin.castAdd right.numLeaves b) :=
      funext fun b => show SL b = Fin.addCases SL SR (Fin.castAdd right.numLeaves b) from
        (Fin.addCases_left (motive := fun _ => DepirStoredServer DB) (left := SL) (right := SR) b).symm
    have eqRight : SR = fun b : Fin right.numLeaves => servers (Fin.natAdd left.numLeaves b) :=
      funext fun b => show SR b = Fin.addCases SL SR (Fin.natAdd left.numLeaves b) from
        (Fin.addCases_right (motive := fun _ => DepirStoredServer DB) (left := SL) (right := SR) b).symm
    let leftRun : DepirSubtreeExecution (fun b => servers (Fin.castAdd right.numLeaves b)) Query Output :=
      eqLeft ▸ runL
    let rightRun : DepirSubtreeExecution (fun b => servers (Fin.natAdd left.numLeaves b)) Query Output :=
      eqRight ▸ runR
    let split := splitSeed Query leftRun.seedLength rightRun.seedLength
    let rightQuery (x : X → F2) (ω : Bits (Fintype.card Query +
        (leftRun.seedLength + rightRun.seedLength))) (s : Query) :=
      (split ω).1 s + cubeMono s.val x
    let run : DepirSubtreeExecution servers X O :=
      ⟨Fintype.card Query + (leftRun.seedLength + rightRun.seedLength),
        fun x ω => Fin.addCases (motive := fun b => Bits (servers b).queryLength)
          (leftRun.query (split ω).1 (split ω).2.1)
          (rightRun.query (rightQuery x ω) (split ω).2.2),
        fun x ω answers o => ∑ s : MaskCoordinate X e j, cubeMono s.val x *
          (leftRun.reconstruct (split ω).1 (split ω).2.1
            (fun b => answers (Fin.castAdd right.numLeaves b)) (o, s) +
            rightRun.reconstruct (rightQuery x ω) (split ω).2.2
            (fun b => answers (Fin.natAdd left.numLeaves b)) (o, s))⟩
    refine ⟨servers, run, ?_, ?_⟩
    · rw [followsMaskedTreeWithLetters]
      exact ⟨hStar, hStage, hAlph, hX, he, hO, hDegree, hD, stage, summaries, answer, child,
        leftRun, rightRun, split, hStageEq, hSummaries, hLayout, hAnswer, hChild,
        fun _ _ => rfl, fun _ _ _ _ => rfl, transport_follows eqLeft hRunL,
        transport_follows eqRight hRunR⟩
    · intro b
      induction b using Fin.addCases with
      | left b =>
        obtain ⟨k, hk, hb⟩ := hStoreL b
        have hd : ServerTree.leafDepth (.node a left right) (Fin.castAdd right.numLeaves b) =
            ServerTree.leafDepth left b + 1 := Fin.addCases_left b
        refine ⟨k, ?_, ?_⟩
        · rw [hd]
          omega
        · rwa [← congrFun eqLeft b]
      | right b =>
        obtain ⟨k, hk, hb⟩ := hStoreR b
        have hd : ServerTree.leafDepth (.node a left right) (Fin.natAdd left.numLeaves b) =
            ServerTree.leafDepth right b + 1 := Fin.addCases_right b
        refine ⟨k, ?_, ?_⟩
        · rw [hd]
          omega
        · rwa [← congrFun eqRight b]

private theorem cubeDeg_le_one_of_coord {S : Type} [Fintype S] [DecidableEq S]
    {g : (S → F2) → F2} (p : S) (hg : ∀ x y : S → F2, x p = y p → g x = g y) :
    cubeDeg g ≤ ((1 : ℕ) : WithBot ℕ) := by
  unfold cubeDeg
  simp only [Finset.sup_le_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  intro a hne
  by_contra hlt
  have h2 : 1 < a.card := by
    by_contra h
    exact hlt (by exact_mod_cast (not_lt.mp h))
  obtain ⟨j, hj, hjp⟩ : ∃ j ∈ a, j ≠ p := by
    by_contra h
    push Not at h
    have hsub : a ⊆ {p} := fun j hj => Finset.mem_singleton.mpr (h j hj)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hcard
    omega
  apply hne
  rw [← Finset.insert_erase hj, cubeCoeff, Finset.sum_powerset_insert (Finset.notMem_erase j a)]
  have heq (b : Finset S) : g (ind (insert j b)) = g (ind b) :=
    hg _ _ (by simp [ind, Finset.mem_insert, hjp.symm])
  simp only [heq, ZModModule.add_self]


/-- Number the leaves by the given servers and put their tables in the common string. -/
private theorem common_scheme_of_execution
    {n s J jStar : ℕ} (choices : LagrangeFieldChoices) (nodes : ℕ → NodeChoice)
    (order : (j : ℕ) → TruncationBlockOrder j jStar)
    (basis : Module.Basis (Fin (stageFieldDegree jStar)) F2 (StageField jStar))
    (stages : (j : ℕ) → Option (DepirStageDataWith choices (nodes j) j jStar (order j)))
    (T : ServerTree) (leaves : Fin s ≃ Fin T.numLeaves)
    (padding : MaskedTreeLetters.Below jStar T F2)
    (record : Fin n ↪ Bits (lagrangeWidth J))
    (task : PolynomialSelectorTask (Bits n) F2 (Fin (lagrangeWidth J)) Unit Unit (lagrangeWidth J))
    (servers : Fin s → DepirStoredServer (Bits n))
    (run : DepirSubtreeExecution (fun b => servers (leaves.symm b)) (Fin (lagrangeWidth J)) Unit)
    (hArrays : ∀ db z, task.arrays db () z = ∑ i, if record i = z then db i else 0)
    (hSelectors : ∀ x p γ, task.selectors x () p γ = pointSelectors x p γ)
    (hCoefficient : task.coefficients () () = 1)
    (hRun : followsMaskedTreeWithLetters choices nodes jStar order basis stages T J 1 task
      (MaskedTreeLetters.withRoot jStar 0 T padding) (fun _ _ => False) run) :
    ∃ (P : CommonPreprocessedPIRScheme n s) (L : LeafTableLayout n s)
      (h : P.dlen = L.storageLength),
      P.FollowsMaskedTreeWithLetters choices nodes T leaves J jStar order basis padding L h ∧
      ∀ b, L.length b = (servers b).storedLength := by
  let L : LeafTableLayout n s := ⟨fun b => (servers b).storedLength, fun b => (servers b).prep⟩
  let queries := Equiv.piCongrLeft' (fun b => Bits (servers b).queryLength) leaves
  let answers := Equiv.piCongrLeft' (fun b => Bits (servers b).answerLength) leaves
  let P : CommonPreprocessedPIRScheme n s :=
    ⟨run.seedLength, L.storageLength, fun b => (servers b).queryLength,
      fun b => (servers b).answerLength, L.concatenate,
      fun i ω => queries.symm (run.query (record i) ω),
      fun b stored q => (servers b).answer (fun i => stored (L.address b i)) q,
      fun i ω a => run.reconstruct (record i) ω (answers a) ()⟩
  refine ⟨P, L, rfl, ?_, fun _ => rfl⟩
  refine ⟨fun _ => rfl, (fun b => (servers b).answer), (fun _ _ _ => rfl), record, task, run,
    Equiv.refl _, stages, hArrays, hSelectors, hCoefficient, ?_, (fun _ _ _ => rfl), hRun⟩
  intro i ω b
  exact Equiv.piCongrLeft'_symm_apply_apply (fun b => Bits (servers b).queryLength) leaves
    (run.query (record i) ω) b

/-- Specialize the subtree construction to the root PIR task and concatenate the leaf tables. -/
theorem root_execution_exists (hTower : Statements.cor_lagrange_tower)
    (hTrunc : Statements.prop_truncation) (hSummary : Statements.lem_block_summary)
    (hChildTask : Statements.lem_child_task) (hLeafTable : Statements.lem_leaf_table)
    (choices : LagrangeFieldChoices) (nodes : ℕ → NodeChoice)
    (hNodes : ∀ j, (nodes j).Valid) {n s jStar r : ℕ}
    (order : (j : ℕ) → TruncationBlockOrder j jStar)
    (basis : Module.Basis (Fin (stageFieldDegree jStar)) F2 (StageField jStar))
    (hn : 2 ≤ n) (hStar : 1 ≤ jStar) (hJ : r * jStar < firstTreeStage n)
    (T : ServerTree) (hT : T ≠ .nil) (hHeight : T.height ≤ r)
    (leaves : Fin s ≃ Fin T.numLeaves) (padding : MaskedTreeLetters.Below jStar T F2) :
    ∃ (P : CommonPreprocessedPIRScheme n s) (L : LeafTableLayout n s)
      (h : P.dlen = L.storageLength),
      P.FollowsMaskedTreeWithLetters choices nodes T leaves (firstTreeStage n) jStar order basis
        padding L h ∧
      ∀ b : Fin s, ∃ k : Fin r, T.leafDepth (leaves b) = k.val + 1 ∧
        L.length b ≤ storageBound (firstTreeStage n) jStar k.val := by
  let J := firstTreeStage n
  obtain ⟨K, n₀, _, _, hLagrange⟩ := hTower.2
  obtain ⟨-, -, -, ⟨P, hP, -⟩, -⟩ := hLagrange choices n hn
  obtain ⟨record, -⟩ := hP
  obtain ⟨stages, hStages⟩ := stage_choice hTrunc choices jStar hStar nodes hNodes order
  let task : PolynomialSelectorTask (Bits n) F2 (Fin (lagrangeWidth J)) Unit Unit (lagrangeWidth J) :=
    ⟨width_pos J, fun db _ => TPrivate.extendDatabase record db,
      fun x _ => pointSelectors x, fun _ _ => 1⟩
  have hDegree : task.hasSelectorDegree 1 := by
    intro κ p γ
    exact cubeDeg_le_one_of_coord p fun x y h => by
      change pointSelectors x p γ = pointSelectors y p γ
      simp [pointSelectors, h]
  have hX : 1 ≤ Fintype.card (Fin (lagrangeWidth J)) := by
    rw [Fintype.card_fin]
    exact width_pos J
  have hUnit : Fintype.card Unit = 1 := Fintype.card_unit
  let letters := MaskedTreeLetters.withRoot jStar 0 T padding
  obtain ⟨servers, run, hRun, hStore⟩ := execution_exists hSummary hChildTask hLeafTable
    hStar hJ (basis := basis) stages hStages T task letters (fun _ _ => False) (level := 0)
    (show J = J - 0 * jStar by simp) (by simpa only [Nat.zero_add] using hHeight)
    le_rfl hDegree le_rfl rfl hX hUnit.ge hUnit.le (fun h => (hT h).elim)
  let numbered := fun b => servers (leaves b)
  have hSame : servers = (fun b => numbered (leaves.symm b)) :=
    funext fun b => congrArg servers (leaves.apply_symm_apply b).symm
  obtain ⟨Q, L, hLen, hFollows, hLength⟩ := common_scheme_of_execution choices nodes order basis
    stages T leaves padding record task numbered (hSame ▸ run) (fun _ _ => rfl) (fun _ _ _ => rfl)
    rfl (transport_follows hSame hRun)
  refine ⟨Q, L, hLen, hFollows, fun b => ?_⟩
  simpa only [hLength, numbered, Nat.zero_add] using hStore (leaves b)

end DesignPIR.Lib.RTree
