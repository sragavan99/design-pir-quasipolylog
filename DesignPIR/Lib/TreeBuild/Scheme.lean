import DesignPIR.Lib.TreeBuild.Execution
import DesignPIR.Lib.DepirT.Assembly
import DesignPIR.Lib.MaskedTreeAlt.Correct
import DesignPIR.Lib.MaskedTreeAlt.Private

/-! The concrete balanced-tree PIR family and its per-leaf sharp storage bounds. -/

namespace DesignPIR.Lib.TreeBuild

/-- Run a nontrivial tree on the root selector task. -/
noncomputable def rootBranch {jStar n r : ℕ} (cfg : Configuration jStar) (T : ServerTree)
    (hT : T ≠ .nil) (hHeight : T.height ≤ r) (hJ : r * jStar < firstTreeStage n) :
    Branch n T (Fin (lagrangeWidth (firstTreeStage n))) Unit :=
  execution cfg hJ T (root n jStar) (by simpa only [Nat.zero_add] using hHeight)
    (fun h => (hT h).elim)

/-- The stored server of a preprocessed PIR scheme at one server number. -/
def serverAt {n s : ℕ} (P : PreprocessedPIRScheme n s) (b : Fin s) :
    DepirStoredServer (Bits n) :=
  ⟨P.dlen b, P.qlen b, P.alen b, P.prep b, P.answer b⟩

/-- Use the tree's branch as a PIR scheme on the binary records. -/
noncomputable def rootScheme {jStar n r : ℕ} (cfg : Configuration jStar) (T : ServerTree)
    (hT : T ≠ .nil) (hHeight : T.height ≤ r) (hJ : r * jStar < firstTreeStage n) :
    PreprocessedPIRScheme n T.numLeaves :=
  let B := rootBranch cfg T hT hHeight hJ
  ⟨B.run.seedLength, fun b => (B.servers b).storedLength, fun b => (B.servers b).queryLength,
    fun b => (B.servers b).answerLength, fun b => (B.servers b).prep,
    fun i ω => B.run.query (record n i) ω, fun b => (B.servers b).answer,
    fun i ω answers => B.run.reconstruct (record n i) ω answers ()⟩

theorem rootScheme_follows {jStar n r : ℕ} (cfg : Configuration jStar) (T : ServerTree)
    (hT : T ≠ .nil) (hHeight : T.height ≤ r) (hJ : r * jStar < firstTreeStage n) :
    (rootScheme cfg T hT hHeight hJ).followsMaskedTree
      T (Equiv.refl _) (firstTreeStage n) jStar := by
  let B := rootBranch cfg T hT hHeight hJ
  refine ⟨record n, rootTask n, B.run, Equiv.refl _, cfg.stages,
    fun _ _ => rfl, fun _ _ _ => rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_⟩
  exact execution_follows cfg hJ T (root n jStar)
    (by simpa only [Nat.zero_add] using hHeight) (fun h => (hT h).elim)
    (fun _ _ => False) (fun h => (hT h).elim)

theorem rootScheme_leaf_parent {jStar n r : ℕ} (cfg : Configuration jStar) (T : ServerTree)
    (hT : T ≠ .nil) (hHeight : T.height ≤ r) (hJ : r * jStar < firstTreeStage n)
    (b : Fin T.numLeaves) :
    HasLeafParent (J := firstTreeStage n) cfg (T.leafDepth b)
      (serverAt (rootScheme cfg T hT hHeight hJ) b) := by
  change HasLeafParent (J := firstTreeStage n) cfg (T.leafDepth b)
    ((rootBranch cfg T hT hHeight hJ).servers b)
  simpa only [Nat.zero_add, rootBranch] using execution_leaf_parent cfg hJ T (root n jStar)
    (by simpa only [Nat.zero_add] using hHeight) (fun h => (hT h).elim)
    (fun h => (hT h).elim) b

theorem rootScheme_seedLength {jStar n r : ℕ} (cfg : Configuration jStar) (T : ServerTree)
    (hT : T ≠ .nil) (hHeight : T.height ≤ r) (hJ : r * jStar < firstTreeStage n) :
    (rootScheme cfg T hT hHeight hJ).slen = seedLength (firstTreeStage n) jStar T 0 :=
  execution_seedLength cfg hJ T (root n jStar)
    (by simpa only [Nat.zero_add] using hHeight) (fun h => (hT h).elim)
    (fun h => (hT h).elim)

private theorem follows_transport_count {n s J jStar : ℕ} {T : ServerTree}
    (P : PreprocessedPIRScheme n T.numLeaves) (hCount : T.numLeaves = s)
    (h : P.followsMaskedTree T (Equiv.refl _) J jStar) :
    (hCount ▸ P : PreprocessedPIRScheme n s).followsMaskedTree T (finCongr hCount.symm) J jStar := by
  subst s
  simpa only [finCongr_refl] using h

private theorem serverAt_transport_count {n s : ℕ} {T : ServerTree}
    (P : PreprocessedPIRScheme n T.numLeaves) (hCount : T.numLeaves = s) (b : Fin s) :
    serverAt (hCount ▸ P : PreprocessedPIRScheme n s) b = serverAt P (finCongr hCount.symm b) := by
  subst s
  rfl

private theorem seedLength_transport_count {n s s' : ℕ}
    (P : PreprocessedPIRScheme n s) (hCount : s = s') :
    (hCount ▸ P : PreprocessedPIRScheme n s').slen = P.slen := by
  subst s'
  rfl

/-- The per-leaf variant of the masked scheme on the balanced server tree. -/
noncomputable def scheme {jStar : ℕ} (cfg : Configuration jStar) (n t : ℕ)
    (_hn : 2 ≤ n) (ht : 2 ≤ t) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) :
    PreprocessedPIRScheme n (t + 1) :=
  tree_numLeaves t ▸
    rootScheme cfg (tree t) (tree_ne_nil (by omega)) (tree_height_le t) hJ

section BalancedScheme

variable {n t jStar : ℕ} (cfg : Configuration jStar) (hn : 2 ≤ n) (ht : 2 ≤ t)
variable (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)

theorem scheme_followsMaskedTree :
    (scheme cfg n t hn ht hJ).followsMaskedTree (tree t) (leaves t) (firstTreeStage n) jStar :=
  follows_transport_count _ (tree_numLeaves t)
    (rootScheme_follows cfg _ _ (tree_height_le t) hJ)

theorem scheme_correct (hMask : Statements.lem_joint_mask) :
    (scheme cfg n t hn ht hJ).toPIRScheme.Correct (pirTask n) :=
  MaskedTreeAlt.follows_correct hMask cfg.tower_valid (scheme_followsMaskedTree cfg hn ht hJ)

theorem scheme_tPrivate :
    (scheme cfg n t hn ht hJ).toPIRScheme.TPrivate t := by
  have hp := MaskedTreeAlt.follows_private (scheme_followsMaskedTree cfg hn ht hJ)
  rw [tree_numLeaves, Nat.add_sub_cancel] at hp
  exact hp

theorem scheme_leaf_parent (b : Fin (t + 1)) :
    HasLeafParent (J := firstTreeStage n) cfg ((tree t).leafDepth (leaves t b))
      (serverAt (scheme cfg n t hn ht hJ) b) := by
  rw [scheme, serverAt_transport_count]
  exact rootScheme_leaf_parent cfg _ _ (tree_height_le t) hJ (leaves t b)

theorem scheme_seedLength :
    (scheme cfg n t hn ht hJ).slen = seedLength (firstTreeStage n) jStar (tree t) 0 :=
  (seedLength_transport_count _ (tree_numLeaves t)).trans
    (rootScheme_seedLength cfg _ _ (tree_height_le t) hJ)

theorem scheme_queryLength (b : Fin (t + 1)) :
    (scheme cfg n t hn ht hJ).qlen b =
      targetLength (firstTreeStage n) jStar ((tree t).leafDepth (leaves t b)) := by
  obtain ⟨_, _, u, h, hd, hs⟩ := scheme_leaf_parent cfg hn ht hJ b
  rw [hd]
  exact congrArg DepirStoredServer.queryLength hs

theorem scheme_answerLength (b : Fin (t + 1)) :
    (scheme cfg n t hn ht hJ).alen b =
      outputCount (firstTreeStage n) jStar ((tree t).leafDepth (leaves t b)) := by
  obtain ⟨_, _, u, h, hd, hs⟩ := scheme_leaf_parent cfg hn ht hJ b
  rw [hd]
  exact congrArg DepirStoredServer.answerLength hs

theorem scheme_storageLength (b : Fin (t + 1)) (ℓ : ℕ)
    (hDepth : (tree t).leafDepth (leaves t b) = ℓ + 1) :
    let J := firstTreeStage n
    let prev := depirLevelBounds J jStar ℓ
    let next := depirLevelBounds J jStar (ℓ + 1)
    let d := truncationBlocks (J - ℓ * jStar) jStar
    (scheme cfg n t hn ht hJ).dlen b = next.componentCount *
      2 ^ (d * summaryLength jStar (2 ^ prev.alphabetLog)) := by
  obtain ⟨level, _, u, h, hd, hs⟩ := scheme_leaf_parent cfg hn ht hJ b
  have eq : level = ℓ := by omega
  subst ℓ
  exact (congrArg DepirStoredServer.storedLength hs).trans (u.leaf_storage cfg h)

/-- The frozen per-leaf budgets hold for this scheme, with equality for the padded storage. -/
theorem scheme_leaf_bounds (htree : Legacy.Statements.lem_depir_tree) (b : Fin (t + 1)) :
    let r := Nat.clog 2 (t + 1)
    let J := firstTreeStage n
    let P := scheme cfg n t hn ht hJ
    ∃ ℓ : Fin r, (tree t).leafDepth (leaves t b) = ℓ.val + 1 ∧
      let prev := depirLevelBounds J jStar ℓ.val
      let next := depirLevelBounds J jStar (ℓ.val + 1)
      let d := truncationBlocks (J - ℓ.val * jStar) jStar
      P.qlen b ≤ next.targetLength ∧ P.alen b ≤ next.outputCount ∧
      P.dlen b = next.componentCount * 2 ^ (d * summaryLength jStar (2 ^ prev.alphabetLog)) ∧
      ∃ p g : ℕ, p ≤ next.componentCount ∧ g ≤ next.outputCount * next.componentCount ∧
        ReadsWithXor (P.prep b) (P.toPIRScheme.answer b) p g := by
  let P := scheme cfg n t hn ht hJ
  have hf := scheme_followsMaskedTree cfg hn ht hJ
  obtain ⟨ℓ, hDepth, hq, ha, -, hreads⟩ :=
    ((htree t n jStar ht hn cfg.cutoff_pos hJ (tree t) (tree_numLeaves t) (tree_height_le t)).2
      (leaves t) P hf).2.2 b
  exact ⟨ℓ, hDepth, hq, ha, scheme_storageLength cfg hn ht hJ b _ hDepth, hreads⟩

end BalancedScheme

/-- The tree's correctness, privacy and numerical bounds all concern the one padded scheme. -/
theorem scheme_conclusion (htree : Legacy.Statements.lem_depir_tree) (hcounts : Statements.lem_depir_counts)
    {n t jStar : ℕ} (cfg : Configuration jStar) (hn : 4 ≤ n) (ht : 2 ≤ t)
    (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) {ε : ℝ} (hε : 0 < ε)
    (hCut : stageCondition t ε jStar)
    (hOut : (Nat.clog 2 (t + 1) : ℝ) * 2 ^ ((jStar + 1) * Nat.clog 2 (t + 1)) *
      (firstTreeStage n : ℝ) ^ (2 * Nat.clog 2 (t + 1)) ≤
        min 1 ε / 4 * (2 ^ firstTreeStage n - 1)) :
    let r := Nat.clog 2 (t + 1)
    let α := DepirT.storageExponent r jStar
    (scheme cfg n t (by omega) ht hJ).DepirTConclusion α ε
      (DepirT.commCoefficient r jStar) ((2 : ℝ) ^ α) 2 := by
  dsimp only
  have hn₂ : 2 ≤ n := by omega
  let η := min 1 ε / 4
  have hmin : (0 : ℝ) ≤ min 1 ε := le_min zero_le_one hε.le
  have hη : 0 ≤ η := by positivity
  have hη₁ : η ≤ 1 := by dsimp [η]; linarith [min_le_left (1 : ℝ) ε]
  have hηε : η + η ≤ ε := by dsimp [η]; linarith [min_le_right (1 : ℝ) ε]
  refine DepirT.depirTConclusion_of_followsMaskedTree htree hcounts ht hn cfg.cutoff_pos
    hη hη₁ hηε (tree t) (tree_numLeaves t) (leaves t) _ (tree_height_le t) hJ ?_ ?_
    (scheme_followsMaskedTree cfg hn₂ ht hJ)
    (fun b ℓ hb => (scheme_storageLength cfg hn₂ ht hJ b ℓ.val hb).le)
  · have hCut' := hCut.2
    exact hCut'.trans (mul_le_mul_of_nonneg_right (by dsimp [η]; linarith) (by positivity))
  · have hpow := DepirT.two_pow_firstTreeStage_le hn₂
    have hlog : (2 : ℝ) ^ firstTreeStage n - 1 ≤ Real.logb 2 (n : ℝ) := by linarith
    exact hOut.trans (mul_le_mul_of_nonneg_left hlog hη)

end DesignPIR.Lib.TreeBuild
