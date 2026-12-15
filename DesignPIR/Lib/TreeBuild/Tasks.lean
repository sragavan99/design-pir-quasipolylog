import DesignPIR.Lib.TreeBuild.Parameters
import DesignPIR.Lib.TreeBuild.Coordinates
import DesignPIR.Lib.TreeBuild.Leaf
import DesignPIR.Lib.Block.Summary
import DesignPIR.Lib.Block.Degree
import DesignPIR.Lib.TPrivate.PIR
import DesignPIR.Lib.TreeTasks.Child
import DesignPIR.Defs.TimeTables
import DesignPIR.Statements.Tower
import DesignPIR.Lib.Legacy.Statements.Tower

/-! The ordered selector tasks and their interfaces along every root-to-leaf path. -/

namespace DesignPIR.Lib.TreeBuild

/-- The truncation schedule and the binary layouts shared by all the parties. -/
structure Configuration (jStar : ℕ) where
  cutoff_pos : 1 ≤ jStar
  tower_valid : Legacy.Statements.lem_tower
  stage : (j : ℕ) → jStar < j → DepirStageData j jStar
  summaryLayout : {Alphabet : Type} → [Fintype Alphabet] → {m : ℕ} →
    (Alphabet ≃ Fin (2 ^ m)) → BlockSummaryLayout Alphabet jStar
  pairCoord : {Alphabet : Type} → [Fintype Alphabet] → {m j : ℕ} →
    (h : jStar < j) → (Alphabet ≃ Fin (2 ^ m)) →
    TabulationPair Alphabet (stage j h).labels ↪ Fin (tabulationPairBound j jStar (2 ^ m))

/-- The schedule is defined at every stage strictly above the terminal stage. -/
noncomputable def Configuration.stages {jStar : ℕ} (cfg : Configuration jStar) (j : ℕ) :
    Option (DepirStageData j jStar) :=
  if h : jStar < j then some (cfg.stage j h) else none

@[simp] theorem Configuration.stages_of_lt {jStar j : ℕ} (cfg : Configuration jStar)
    (h : jStar < j) : cfg.stages j = some (cfg.stage j h) := by
  simp [Configuration.stages, h]

/-- Data carried at depth `level`: the task, its layout, and the path of grouped arrays. -/
structure TaskAt (n J jStar level j : ℕ) where
  Alphabet : Type
  X : Type
  I : Type
  O : Type
  [alphabetFintype : Fintype Alphabet]
  [targetFintype : Fintype X]
  [targetDecidableEq : DecidableEq X]
  [componentFintype : Fintype I]
  [outputFintype : Fintype O]
  target_nonempty : Nonempty X
  output_nonempty : Nonempty O
  D : ℕ
  task : PolynomialSelectorTask (Bits n) Alphabet X I O D
  diamond : Alphabet
  stage_eq : j = J - level * jStar
  arity_le : D ≤ lagrangeWidth j
  degree_le : task.hasSelectorDegree (selectorDegree jStar level)
  targetCoord : X ≃ Fin (targetLength J jStar level)
  outputCoord : O ≃ Fin (outputCount J jStar level)
  letterCoord : Alphabet ≃ Fin (2 ^ (depirLevelBounds J jStar level).alphabetLog)
  componentCoord : I ↪ Fin (depirLevelBounds J jStar level).componentCount
  path : TreeArrayPath n J jStar j (selectorDegree jStar level) task diamond

attribute [instance] TaskAt.alphabetFintype TaskAt.targetFintype TaskAt.targetDecidableEq
  TaskAt.componentFintype TaskAt.outputFintype

private theorem width_pos (j : ℕ) : 0 < lagrangeWidth j := by
  have h := Nat.two_pow_pos j
  unfold lagrangeWidth
  rw [pow_succ]
  omega

private theorem blocks_le_width (j jStar : ℕ) :
    truncationBlocks j jStar ≤ lagrangeWidth (j - jStar) := by
  have h := Nat.two_pow_pos (j - jStar)
  unfold truncationBlocks lagrangeWidth
  rw [pow_succ]
  omega

private theorem alphabetLog_pos (J jStar : ℕ) : ∀ level,
    0 < (depirLevelBounds J jStar level).alphabetLog
  | 0 => Nat.one_pos
  | level + 1 => Nat.mul_pos (alphabetLog_pos J jStar level) (width_pos jStar)

open Finset in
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

/-- The root task extends the database by zeros along the binary record embedding. -/
noncomputable def rootTask (n : ℕ) :
    PolynomialSelectorTask (Bits n) F2 (Fin (lagrangeWidth (firstTreeStage n))) Unit Unit
      (lagrangeWidth (firstTreeStage n)) :=
  ⟨width_pos _, fun db _ => TPrivate.extendDatabase (record n) db,
    fun x _ => pointSelectors x, fun _ _ => 1⟩

theorem rootTask_degree (n : ℕ) : (rootTask n).hasSelectorDegree 1 := by
  intro κ p γ
  exact cubeDeg_le_one_of_coord p fun x y h => by
    change pointSelectors x p γ = pointSelectors y p γ
    simp [pointSelectors, h]

/-- The ordered selector task at the root. -/
noncomputable def root (n jStar : ℕ) :
    TaskAt n (firstTreeStage n) jStar 0 (firstTreeStage n) where
  Alphabet := F2
  X := Fin (lagrangeWidth (firstTreeStage n))
  I := Unit
  O := Unit
  target_nonempty := ⟨⟨0, width_pos _⟩⟩
  output_nonempty := ⟨()⟩
  D := lagrangeWidth (firstTreeStage n)
  task := rootTask n
  diamond := 0
  stage_eq := by simp
  arity_le := le_rfl
  degree_le := rootTask_degree n
  targetCoord := Equiv.refl _
  outputCoord := finOneEquiv.symm
  letterCoord := rootLetterCoord
  componentCoord := (Equiv.ofUnique Unit (Fin 1)).toEmbedding
  path := .root (record n) (rootTask n) (fun _ _ => rfl)

namespace TaskAt

variable {n J jStar level j : ℕ} (u : TaskAt n J jStar level j)
variable (cfg : Configuration jStar) (h : jStar < j)

abbrev Query := MaskCoordinate u.X (selectorDegree jStar level) (lagrangeQueryCap j)
abbrev Output := u.O × MaskCoordinate u.X (selectorDegree jStar level) j

theorem alphabet_card : Fintype.card u.Alphabet = 2 ^ (depirLevelBounds J jStar level).alphabetLog := by
  simpa only [Fintype.card_fin] using Fintype.card_congr u.letterCoord

theorem alphabet_card_ge_two : 2 ≤ Fintype.card u.Alphabet := by
  rw [u.alphabet_card]
  exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (alphabetLog_pos J jStar level)

theorem target_card_pos : 1 ≤ Fintype.card u.X :=
  Fintype.card_pos_iff.mpr u.target_nonempty

theorem output_card_pos : 1 ≤ Fintype.card u.O :=
  Fintype.card_pos_iff.mpr u.output_nonempty

/-- The ordered query coordinates sent to either child. -/
noncomputable def queryCoord : u.Query ≃ Fin (targetLength J jStar (level + 1)) :=
  (maskCoord u.targetCoord (selectorDegree jStar level) (lagrangeQueryCap j)).trans
    (finCongr (by rw [targetLength, u.stage_eq]))

/-- The ordered answer coordinates returned by either child. -/
noncomputable def answerCoord : u.Output ≃ Fin (outputCount J jStar (level + 1)) :=
  (TreeBuild.outputCoord u.targetCoord u.outputCoord (selectorDegree jStar level) j).trans
    (finCongr (by rw [outputCount, u.stage_eq]))

/-- Pad each parent component region to the full number of pair slots. -/
noncomputable def childComponentCoord :
    (u.I × TabulationPair u.Alphabet (cfg.stage j h).labels) ↪
      Fin (depirLevelBounds J jStar (level + 1)).componentCount :=
  (u.componentCoord.prodMap (cfg.pairCoord h u.letterCoord)).trans
    (finProdFinEquiv.toEmbedding.trans (finCongr (by
      rw [depirLevelBounds, u.stage_eq])).toEmbedding)

open Classical in
/-- The common masked answer before tabulation. -/
noncomputable def maskedAnswer : Bits n → (u.Query → F2) → u.Output → F2 :=
  fun db q a => ∑ κ, ∑ c : TableCoordinate u.Alphabet (lagrangeAnswerDictionary j),
    u.task.decodingCoefficient u.arity_le u.diamond a.1 κ c a.2.val *
      designAnswer (lagrangeTower j) (padArray u.arity_le u.diamond (u.task.arrays db κ))
        (u.task.maskedTable u.arity_le u.diamond (lagrangeQueryDictionary j) κ q) c

open Classical in
theorem maskedAnswer_spec :
    u.task.isMaskedAnswer (lagrangeTower j) u.arity_le u.diamond
      (lagrangeQueryDictionary j) (lagrangeAnswerDictionary j) u.maskedAnswer :=
  fun _ _ _ _ => rfl

/-- The block summaries use the common layout of terminal-entry coordinates. -/
noncomputable def summaries : BlockSummaryFamily u.Alphabet (cfg.stage j h).labels := by
  letI : Nonempty u.Alphabet := Fintype.card_pos_iff.mp (by
    have := u.alphabet_card_ge_two
    omega)
  exact Block.summaryFamily (cfg.stage j h).data (cfg.summaryLayout u.letterCoord)

theorem summaries_hasEntryLayout :
    (u.summaries cfg h).HasEntryLayout (cfg.stage j h).data := by
  let : Nonempty u.Alphabet := Fintype.card_pos_iff.mp (by
    have := u.alphabet_card_ge_two
    omega)
  exact Block.summaryFamily_hasEntryLayout (cfg.stage j h).valid _

open Classical in
theorem summaries_valid : (u.summaries cfg h).Valid (cfg.stage j h).data := by
  have hcap : (lagrangeTower jStar).querySets ⊆ lagrangeQueryDictionary jStar := by
    intro s hs
    simpa [lagrangeQueryDictionary, cappedDictionary] using (cfg.tower_valid jStar).2.1 s hs
  have hdeg : (lagrangeTower jStar).HasTableDegree (2 ^ jStar) :=
    fun m hm => ((cfg.tower_valid jStar).2.2.2.1 m hm).1.le
  exact Block.valid_of_hasEntryLayout _ hcap hdeg _ (u.summaries_hasEntryLayout cfg h)

/-- The child selector task groups arrays and evaluates the block summaries. -/
noncomputable def childTask :
    PolynomialSelectorTask (Bits n) (Fin (lagrangeWidth jStar) → u.Alphabet)
      u.Query (u.I × TabulationPair u.Alphabet (cfg.stage j h).labels) u.Output
      (truncationBlocks j jStar) :=
  TreeTasks.maskedChild u.task u.arity_le u.diamond (cfg.stage j h).valid.labels_valid
    (u.summaries cfg h)

set_option maxHeartbeats 1000000 in
open Classical in
theorem childTask_spec :
    u.task.isMaskedChild u.arity_le u.diamond (cfg.stage j h).valid.labels_valid (u.summaries cfg h)
      u.maskedAnswer (u.childTask cfg h) := by
  refine ⟨TreeTasks.maskedChild_hasSelectorDegree u.task u.arity_le u.diamond
      (cfg.stage j h).valid.labels_valid (u.summaries_valid cfg h),
    ⟨TreeTasks.groupedArrays u.arity_le u.diamond, rfl,
      TreeTasks.groupedArrays_apply u.arity_le u.diamond⟩,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, ?_⟩
  intro db query
  funext a
  rcases a with ⟨o, s⟩
  rw [childTask, TreeTasks.maskedChild_value_eq_sum_tabulated]
  exact (TreeTasks.maskedAnswer_eq_sum_tabulated u.task u.arity_le u.diamond
    (cfg.stage j h).valid.labels_valid (u.summaries cfg h) u.maskedAnswer u.maskedAnswer_spec
    (Block.designAnswer_eq_sum_tabulated (cfg.stage j h).valid _
      (u.summaries_valid cfg h)) db query o s).symm

set_option maxHeartbeats 1000000 in
/-- Advance one level with the child selector task and its encoded interfaces. -/
noncomputable def child : TaskAt n J jStar (level + 1) (j - jStar) where
  Alphabet := Fin (lagrangeWidth jStar) → u.Alphabet
  X := u.Query
  I := u.I × TabulationPair u.Alphabet (cfg.stage j h).labels
  O := u.Output
  targetDecidableEq := inferInstance
  target_nonempty := ⟨⟨∅, by simp⟩⟩
  output_nonempty := u.output_nonempty.elim fun o => ⟨o, ⟨∅, by simp⟩⟩
  D := truncationBlocks j jStar
  task := u.childTask cfg h
  diamond := fun _ => u.diamond
  stage_eq := by rw [u.stage_eq, Nat.add_mul, Nat.one_mul, Nat.sub_sub]
  arity_le := blocks_le_width j jStar
  degree_le := (u.childTask_spec cfg h).1
  targetCoord := u.queryCoord
  outputCoord := u.answerCoord
  letterCoord := childLetterCoord u.letterCoord
  componentCoord := u.childComponentCoord cfg h
  path := TreeArrayPath.child u.path u.arity_le (cfg.stage j h) (u.summaries cfg h) u.maskedAnswer
    (u.childTask cfg h) (u.childTask_spec cfg h)

/-- The leaf layout uses precisely the child coordinates of its parent. -/
noncomputable def leafLayout :
    LeafLayout u.Alphabet u.X u.I u.O (selectorDegree jStar level)
      (targetLength J jStar (level + 1)) (outputCount J jStar (level + 1))
      (depirLevelBounds J jStar (level + 1)).componentCount (cfg.stage j h) :=
  ⟨u.queryCoord, u.answerCoord, u.childComponentCoord cfg h⟩

/-- Store the padded tabulation of this parent task at a leaf. -/
noncomputable def leaf : DepirStoredServer (Bits n) :=
  leafServer u.task u.arity_le u.diamond (cfg.stage j h) (u.summaries cfg h) (u.leafLayout cfg h)

open Classical in
theorem leaf_tabulates :
    u.task.tabulatesMaskedAnswer u.arity_le u.diamond
      (cfg.stage j h).valid.labels_valid (u.summaries cfg h) u.maskedAnswer (u.leaf cfg h)
      (outputCount J jStar (level + 1) *
        Fintype.card (u.I × TabulationPair u.Alphabet (cfg.stage j h).labels))
      u.queryCoord u.answerCoord :=
  leafServer_tabulates u.task u.arity_le u.diamond (cfg.stage j h) (u.summaries cfg h)
    (u.leafLayout cfg h) u.maskedAnswer_spec (u.summaries_valid cfg h)

@[simp] theorem leaf_storage :
    (u.leaf cfg h).storedLength =
      (depirLevelBounds J jStar (level + 1)).componentCount *
        2 ^ (truncationBlocks (J - level * jStar) jStar *
          summaryLength jStar (2 ^ (depirLevelBounds J jStar level).alphabetLog)) := by
  change _ * 2 ^ (truncationBlocks j jStar * summaryLength jStar (Fintype.card u.Alphabet)) = _
  rw [u.alphabet_card, u.stage_eq]

end TaskAt

end DesignPIR.Lib.TreeBuild
