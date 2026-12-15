import DesignPIR.Defs.TimingConstruction
import DesignPIR.Lib.TreeBuild.Scheme
import DesignPIR.Lib.TreeBuild.Configuration
import DesignPIR.Lib.Legacy.Proofs.lem_tower
import DesignPIR.Lib.Legacy.Proofs.prop_truncation

namespace DesignPIR.Lib.RTimingFacts

/-- The node and summary layout shared by the timed tree routines. -/
noncomputable def treeConfiguration {jStar : ℕ} (hStar : 1 ≤ jStar) :
    TreeBuild.Configuration jStar :=
  TreeBuild.configuration Legacy.lem_tower Legacy.prop_truncation hStar

/-- The per-leaf construction of the previous proofs, before reversal within each region. -/
noncomputable def treeLegacy (n t jStar : ℕ) (hn : 2 ≤ n) (ht : 2 ≤ t)
    (hStar : 1 ≤ jStar) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) :
    PreprocessedPIRScheme n (t + 1) :=
  TreeBuild.scheme (treeConfiguration hStar) n t hn ht hJ

/-- Reverse the summary blocks at an offset while keeping the bits of each block in place. -/
def reverseSummaryOffset (d μ : ℕ) : Equiv.Perm (Fin (2 ^ (d * μ))) :=
  TreeBuild.leafSummaryTupleCode.symm.trans
    ((Equiv.arrowCongr Fin.revPerm (Equiv.refl (Bits μ))).trans TreeBuild.leafSummaryTupleCode)

/-- Reverse the summary offsets separately in each region. -/
def reverseRegionOffsets (c d μ : ℕ) : Equiv.Perm (Fin (c * 2 ^ (d * μ))) :=
  finProdFinEquiv.symm.trans
    (((Equiv.refl (Fin c)).prodCongr (reverseSummaryOffset d μ)).trans finProdFinEquiv)

theorem balancedTree_eq_timingBalancedTree (s : ℕ) :
    TreeBuild.balancedTree s = timingBalancedTree s := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    rw [TreeBuild.balancedTree, timingBalancedTree]
    by_cases h : 1 < s
    · rw [dite_eq_left h, ite_eq_left h, ih _ (by omega), ih _ (by omega)]
    · rw [dite_eq_right h, ite_eq_right h]

theorem timingBalancedTree_numLeaves {s : ℕ} (hs : 0 < s) :
    (timingBalancedTree s).numLeaves = s :=
  balancedTree_eq_timingBalancedTree s ▸ TreeBuild.balancedTree_numLeaves hs

theorem tree_eq_timingBalancedTree (t : ℕ) :
    TreeBuild.tree t = timingBalancedTree (t + 1) :=
  balancedTree_eq_timingBalancedTree (t + 1)

/-- The level of the parent of a leaf in the balanced tree. -/
def treeParentLevel {t : ℕ} (b : Fin (t + 1)) : ℕ :=
  (TreeBuild.tree t).leafDepth (TreeBuild.leaves t b) - 1

private theorem leafDepth_pos {T : ServerTree} (hT : T ≠ .nil) (b : Fin T.numLeaves) :
    0 < T.leafDepth b := by
  cases T with
  | nil => exact (hT rfl).elim
  | node a left right =>
    exact Fin.addCases (motive := fun i => 0 < ServerTree.leafDepth (BinaryTree.node a left right) i)
      (fun i => by simp [ServerTree.leafDepth]) (fun i => by simp [ServerTree.leafDepth]) b

theorem tree_leafDepth {t : ℕ} (ht : 2 ≤ t) (b : Fin (t + 1)) :
    (TreeBuild.tree t).leafDepth (TreeBuild.leaves t b) = treeParentLevel b + 1 := by
  have hp := leafDepth_pos (TreeBuild.tree_ne_nil (by omega : 1 ≤ t)) (TreeBuild.leaves t b)
  unfold treeParentLevel
  omega

theorem treeLegacy_storageLength (n t jStar : ℕ) (hn : 2 ≤ n) (ht : 2 ≤ t)
    (hStar : 1 ≤ jStar) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (b : Fin (t + 1)) :
    (treeLegacy n t jStar hn ht hStar hJ).dlen b =
      timingTreeLeafStorage (firstTreeStage n) jStar (treeParentLevel b) :=
  TreeBuild.scheme_storageLength (treeConfiguration hStar) hn ht hJ b _
    (tree_leafDepth ht b)

/-- Translate between high-first stored offsets and the legacy low-first offsets. -/
noncomputable def treeLeafAddress (n t jStar : ℕ) (hn : 2 ≤ n) (ht : 2 ≤ t)
    (hStar : 1 ≤ jStar) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (b : Fin (t + 1)) : Equiv.Perm (Fin ((treeLegacy n t jStar hn ht hStar hJ).dlen b)) :=
  let J := firstTreeStage n
  let level := treeParentLevel b
  let h := treeLegacy_storageLength n t jStar hn ht hStar hJ b
  (finCongr h).trans
    ((reverseRegionOffsets (depirLevelBounds J jStar (level + 1)).componentCount
      (truncationBlocks (J - level * jStar) jStar)
      (summaryLength jStar (2 ^ (depirLevelBounds J jStar level).alphabetLog))).trans (finCongr h.symm))

/-- A leaf table in the high-first layout of the timed tree. -/
noncomputable def treeLocal (n t jStar : ℕ) (hn : 2 ≤ n) (ht : 2 ≤ t)
    (hStar : 1 ≤ jStar) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) :
    PreprocessedPIRScheme n (t + 1) :=
  let P := treeLegacy n t jStar hn ht hStar hJ
  let coord := treeLeafAddress n t jStar hn ht hStar hJ
  { P with
    prep := fun b db => P.prep b db ∘ coord b
    answer := fun b stored => P.answer b (stored ∘ (coord b).symm) }

/-- Concatenate all leaf tables in server order. -/
def leafLayoutOf {n s : ℕ} (P : PreprocessedPIRScheme n s) : LeafTableLayout n s :=
  ⟨P.dlen, P.prep⟩

/-- Let each answer read its own block of the concatenated preprocessing string. -/
def withCommonLeafStorage {n s : ℕ} (P : PreprocessedPIRScheme n s) :
    CommonPreprocessedPIRScheme n s :=
  let L := leafLayoutOf P
  ⟨P.slen, L.storageLength, P.qlen, P.alen, L.concatenate, P.query,
    fun b stored query => P.answer b (stored ∘ L.address b) query, P.reconstruct⟩

theorem concatenate_at_address {n s : ℕ} (L : LeafTableLayout n s) (x : Bits n)
    (b : Fin s) (i : Fin (L.length b)) : L.concatenate x (L.address b i) = L.table b x i := by
  unfold LeafTableLayout.concatenate LeafTableLayout.address
  rw [Equiv.symm_apply_apply]

@[simp] theorem withCommonLeafStorage_toPIRScheme {n s : ℕ} (P : PreprocessedPIRScheme n s) :
    (withCommonLeafStorage P).toPIRScheme = P.toPIRScheme := by
  simp only [CommonPreprocessedPIRScheme.toPIRScheme,
    CommonPreprocessedPIRScheme.toPreprocessedPIRScheme, PreprocessedPIRScheme.toPIRScheme,
    withCommonLeafStorage, Function.comp_def, concatenate_at_address, leafLayoutOf]
  rfl

@[simp] theorem treeLocal_toPIRScheme (n t jStar : ℕ) (hn : 2 ≤ n) (ht : 2 ≤ t)
    (hStar : 1 ≤ jStar) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) :
    (treeLocal n t jStar hn ht hStar hJ).toPIRScheme =
      (treeLegacy n t jStar hn ht hStar hJ).toPIRScheme := by
  simp only [treeLocal, PreprocessedPIRScheme.toPIRScheme, Function.comp_def,
    Equiv.apply_symm_apply]
  rfl

/-- The common tree's blocks are the high-first tabulation tables of its leaves. -/
noncomputable def treeLayout (n t jStar : ℕ) (hn : 2 ≤ n) (ht : 2 ≤ t)
    (hStar : 1 ≤ jStar) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) :
    LeafTableLayout n (t + 1) :=
  leafLayoutOf (treeLocal n t jStar hn ht hStar hJ)

/-- The balanced masked tree with the canonical common stored string. -/
noncomputable def TREE (n t jStar : ℕ) (hn : 2 ≤ n) (ht : 2 ≤ t)
    (hStar : 1 ≤ jStar) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) :
    CommonPreprocessedPIRScheme n (t + 1) :=
  withCommonLeafStorage (treeLocal n t jStar hn ht hStar hJ)

@[simp] theorem TREE_toPIRScheme (n t jStar : ℕ) (hn : 2 ≤ n) (ht : 2 ≤ t)
    (hStar : 1 ≤ jStar) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) :
    (TREE n t jStar hn ht hStar hJ).toPIRScheme =
      (treeLegacy n t jStar hn ht hStar hJ).toPIRScheme := by
  simp [TREE]

end DesignPIR.Lib.RTimingFacts
