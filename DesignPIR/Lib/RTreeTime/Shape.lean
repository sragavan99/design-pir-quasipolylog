import DesignPIR.Lib.RTimingFacts.Tree
import DesignPIR.Lib.Legacy.Proofs.lem_depir_tree

/-! The tree's legacy leaf bounds transfer to the common timed layout. -/

namespace DesignPIR.Lib.RTreeTime

open TreeBuild RTimingFacts Finset Filter

theorem least_timing_stage (t : ℕ) (ε : ℝ) (hε : 0 < ε) :
    IsLeast (treeTimingStages t ε) (leastStage t ε hε) :=
  leastStage_spec t ε hε

theorem eventually_tree_range {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 4 ≤ n ∧ depirTreeRange t ε (firstTreeStage n) (leastStage t ε hε) :=
  eventually_standing ht hε

theorem tree_eq_timingBalancedTree (t : ℕ) : tree t = timingBalancedTree (t + 1) :=
  balancedTree_eq_timingBalancedTree (t + 1)

theorem timing_tree_numLeaves (t : ℕ) : (timingBalancedTree (t + 1)).numLeaves = t + 1 := by
  rw [← tree_eq_timingBalancedTree]
  exact tree_numLeaves t

theorem timing_tree_height (t : ℕ) : (timingBalancedTree (t + 1)).height ≤ Nat.clog 2 (t + 1) := by
  rw [← tree_eq_timingBalancedTree]
  exact tree_height_le t

private theorem leafDepth_cast {T T' : ServerTree} (h : T = T') (b : Fin T.numLeaves) :
    T'.leafDepth (Fin.cast (congrArg BinaryTree.numLeaves h) b) = T.leafDepth b := by
  subst T'
  rfl

theorem timing_leaf_depth {t : ℕ} (hLeaves : (timingBalancedTree (t + 1)).numLeaves = t + 1)
    (b : Fin (t + 1)) :
    (timingBalancedTree (t + 1)).leafDepth (timingLeafNumber hLeaves b) =
      (tree t).leafDepth (leaves t b) := by
  exact (leafDepth_cast (tree_eq_timingBalancedTree t) (leaves t b))

variable {n t jStar : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ t)
  (hStar : 1 ≤ jStar) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)

theorem tree_correct (hMask : Statements.lem_joint_mask) :
    (TREE n t jStar hn ht hStar hJ).toPIRScheme.Correct (pirTask n) := by
  rw [TREE_toPIRScheme]
  exact scheme_correct (treeConfiguration hStar) hn ht hJ hMask

theorem tree_private :
    (TREE n t jStar hn ht hStar hJ).toPIRScheme.TPrivate t := by
  rw [TREE_toPIRScheme]
  exact scheme_tPrivate (treeConfiguration hStar) hn ht hJ

theorem tree_storedLength :
    (TREE n t jStar hn ht hStar hJ).dlen = (treeLayout n t jStar hn ht hStar hJ).storageLength :=
  rfl

theorem tree_preprocess_at_legacy_address (b : Fin (t + 1)) (db : Bits n)
    (i : Fin ((treeLegacy n t jStar hn ht hStar hJ).dlen b)) :
    (TREE n t jStar hn ht hStar hJ).prep db
        ((treeLayout n t jStar hn ht hStar hJ).address b
          ((treeLeafAddress n t jStar hn ht hStar hJ b).symm i)) =
      (treeLegacy n t jStar hn ht hStar hJ).prep b db i := by
  let L := treeLayout n t jStar hn ht hStar hJ
  change L.concatenate db (L.address b ((treeLeafAddress n t jStar hn ht hStar hJ b).symm i)) = _
  refine (concatenate_at_address L db b _).trans ?_
  change (treeLegacy n t jStar hn ht hStar hJ).prep b db
    ((treeLeafAddress n t jStar hn ht hStar hJ b) ((treeLeafAddress n t jStar hn ht hStar hJ b).symm i)) = _
  rw [Equiv.apply_symm_apply]

theorem tree_readsLeafWithXor (b : Fin (t + 1)) {p g : ℕ}
    (h : ReadsWithXor ((treeLegacy n t jStar hn ht hStar hJ).prep b)
      ((treeLegacy n t jStar hn ht hStar hJ).toPIRScheme.answer b) p g) :
    (TREE n t jStar hn ht hStar hJ).ReadsLeafWithXor (treeLayout n t jStar hn ht hStar hJ)
      rfl b p g := by
  unfold CommonPreprocessedPIRScheme.ReadsLeafWithXor
  rw [TREE_toPIRScheme]
  obtain ⟨addr, circ, h⟩ := h
  refine ⟨fun q i => (treeLeafAddress n t jStar hn ht hStar hJ b).symm (addr q i), circ, ?_⟩
  intro db q
  rw [h db q]
  congr 1
  funext i
  exact (tree_preprocess_at_legacy_address hn ht hStar hJ b db (addr q i)).symm

theorem tree_readsWithXor (b : Fin (t + 1)) {p g : ℕ}
    (h : ReadsWithXor ((treeLegacy n t jStar hn ht hStar hJ).prep b)
      ((treeLegacy n t jStar hn ht hStar hJ).toPIRScheme.answer b) p g) :
    ReadsWithXor (TREE n t jStar hn ht hStar hJ).prep
      ((TREE n t jStar hn ht hStar hJ).toPIRScheme.answer b) p g := by
  obtain ⟨addr, circ, h⟩ := tree_readsLeafWithXor hn ht hStar hJ b h
  exact ⟨fun q i => (treeLayout n t jStar hn ht hStar hJ).address b (addr q i), circ, h⟩

theorem tree_leaf_bounds (b : Fin (t + 1)) :
    ∃ ℓ : Fin (Nat.clog 2 (t + 1)),
      (tree t).leafDepth (leaves t b) = ℓ.val + 1 ∧
      (TREE n t jStar hn ht hStar hJ).TimingLeafBounds (treeLayout n t jStar hn ht hStar hJ)
        rfl b (firstTreeStage n) jStar ℓ.val := by
  obtain ⟨ℓ, hDepth, hq, ha, hlen, hp, hg, hpBound, hgBound, hReads⟩ :=
    scheme_leaf_bounds (treeConfiguration hStar) hn ht hJ Legacy.lem_depir_tree b
  exact ⟨ℓ, hDepth, hq, ha, hlen, hp, hg, hpBound, hgBound,
    tree_readsLeafWithXor hn ht hStar hJ b hReads⟩

theorem tree_conclusion (hcounts : Statements.lem_depir_counts)
    (hn₄ : 4 ≤ n) {ε : ℝ} (hε : 0 < ε) (hStage : jStar ∈ treeTimingStages t ε)
    (hRange : depirTreeRange t ε (firstTreeStage n) jStar) :
    let r := Nat.clog 2 (t + 1)
    let α := DepirT.storageExponent r jStar
    (TREE n t jStar hn ht hStar hJ).DepirTConclusion α ε
      (DepirT.commCoefficient r jStar) ((t + 1 : ℕ) * (2 : ℝ) ^ α) 2 := by
  dsimp only
  let r := Nat.clog 2 (t + 1)
  let α := DepirT.storageExponent r jStar
  let P := TREE n t jStar hn ht hStar hJ
  let old := treeLegacy n t jStar hn ht hStar hJ
  obtain ⟨hc, hp, hComm, hb⟩ :=
    scheme_conclusion Legacy.lem_depir_tree hcounts (treeConfiguration hStar) hn₄ ht hJ hε
      hStage hRange.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [P, TREE_toPIRScheme, treeLegacy] using hc
  · simpa only [P, TREE_toPIRScheme, treeLegacy] using hp
  · simpa only [P, TREE_toPIRScheme, treeLegacy] using hComm
  · change ((∑ b, old.dlen b : ℕ) : ℝ) ≤ _
    rw [Nat.cast_sum]
    calc
      ∑ b, (old.dlen b : ℝ) ≤ ∑ _b : Fin (t + 1), (2 : ℝ) ^ α * (n : ℝ) ^ α :=
        Finset.sum_le_sum fun b _ => (hb b).1
      _ = _ := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  · intro b
    obtain ⟨_, p, g, hp, hg, hRead⟩ := hb b
    exact ⟨p, g, hp, hg, tree_readsWithXor hn ht hStar hJ b hRead⟩

end DesignPIR.Lib.RTreeTime
