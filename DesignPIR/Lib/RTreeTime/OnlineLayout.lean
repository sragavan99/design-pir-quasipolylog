import DesignPIR.Lib.RTreeTime.LeafAddress
import DesignPIR.Lib.RTreeTime.Shape
import DesignPIR.Lib.RTimingFacts.TreeOrder
import DesignPIR.Lib.TreeServers.OnlineLeafScalar

/-! Numerical addresses of the online tree's high-first leaf probes. -/

namespace DesignPIR.Lib.RTreeTime

open RTimingFacts TreeBuild

variable {n t jStar : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ t) (hStar : 1 ≤ jStar)
  (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) (b : Fin (t + 1))

/-- The low-first local address used by the existing leaf semantics. -/
noncomputable def onlineLegacyAddress
    (slot : Fin (depirLevelBounds (firstTreeStage n) jStar (treeParentLevel b + 1)).componentCount)
    (h : Fin (truncationBlocks (firstTreeStage n - treeParentLevel b * jStar) jStar) →
      Bits (summaryLength jStar (2 ^ (depirLevelBounds (firstTreeStage n) jStar (treeParentLevel b)).alphabetLog))) :
    Fin ((treeLegacy n t jStar hn ht hStar hJ).dlen b) :=
  Fin.cast (treeLegacy_storageLength n t jStar hn ht hStar hJ b).symm
    (finProdFinEquiv (slot, leafSummaryTupleCode h))

/-- After translating the leaf's address, its first terminal is the high summary field and the
leaf starts at its prefix offset in the common string. -/
theorem online_common_address_val
    (slot : Fin (depirLevelBounds (firstTreeStage n) jStar (treeParentLevel b + 1)).componentCount)
    (h : Fin (truncationBlocks (firstTreeStage n - treeParentLevel b * jStar) jStar) →
      Bits (summaryLength jStar (2 ^ (depirLevelBounds (firstTreeStage n) jStar (treeParentLevel b)).alphabetLog))) :
    let L := treeLayout n t jStar hn ht hStar hJ
    let i := onlineLegacyAddress hn ht hStar hJ b slot h
    (L.address b ((treeLeafAddress n t jStar hn ht hStar hJ b).symm i)).val =
      leafOffset L b + timingTabulationIndex slot.val h := by
  intro L i
  rw [leaf_address_val L b ((treeLeafAddress n t jStar hn ht hStar hJ b).symm i),
    tree_leaf_address_symm]
  have he :
      ((treeLeafAddress n t jStar hn ht hStar hJ b) i).val =
        (reverseRegionOffsets _ _ _ (finProdFinEquiv (slot, leafSummaryTupleCode h))).val := by
    let hLen := treeLegacy_storageLength n t jStar hn ht hStar hJ b
    change (reverseRegionOffsets _ _ _
      (Fin.cast hLen (Fin.cast hLen.symm (finProdFinEquiv (slot, leafSummaryTupleCode h))))).val = _
    rfl
  rw [he, reverse_region_offsets_encode, reversed_summary_offset_eq_high]
  change _ + ((TwoBuild.summaryTupleCode _ _ h).val + _ * slot.val) =
    _ + (slot.val * _ + timingSummaryOffset h)
  rw [timingSummaryOffset_eq_summaryTupleCode]
  ac_rfl

/-- The exact high-first numerical probe reads the bit of the legacy leaf tabulation. -/
theorem online_common_probe_eq_leaf
    (slot : Fin (depirLevelBounds (firstTreeStage n) jStar (treeParentLevel b + 1)).componentCount)
    (h : Fin (truncationBlocks (firstTreeStage n - treeParentLevel b * jStar) jStar) →
      Bits (summaryLength jStar (2 ^ (depirLevelBounds (firstTreeStage n) jStar (treeParentLevel b)).alphabetLog)))
    (db : Bits n) :
    let L := treeLayout n t jStar hn ht hStar hJ
    let i := onlineLegacyAddress hn ht hStar hJ b slot h
    ∃ hi : leafOffset L b + timingTabulationIndex slot.val h <
        (TREE n t jStar hn ht hStar hJ).dlen,
      (TREE n t jStar hn ht hStar hJ).prep db
        ⟨leafOffset L b + timingTabulationIndex slot.val h, hi⟩ =
        (treeLegacy n t jStar hn ht hStar hJ).prep b db i := by
  intro L i
  let address : Fin (TREE n t jStar hn ht hStar hJ).dlen :=
    L.address b ((treeLeafAddress n t jStar hn ht hStar hJ b).symm i)
  have hVal : address.val = leafOffset L b + timingTabulationIndex slot.val h :=
    online_common_address_val hn ht hStar hJ b slot h
  refine ⟨hVal ▸ address.isLt, ?_⟩
  rw [show (⟨leafOffset L b + timingTabulationIndex slot.val h, _⟩ : Fin
    (TREE n t jStar hn ht hStar hJ).dlen) = address from Fin.ext hVal.symm]
  exact tree_preprocess_at_legacy_address hn ht hStar hJ b db i

/-- A typed local probe and its transported summary fields have the same numerical address. -/
theorem online_common_probe_eq_numeric {d μ : ℕ}
    (hD : d = truncationBlocks (firstTreeStage n - treeParentLevel b * jStar) jStar)
    (hWidth : μ = summaryLength jStar (2 ^ (depirLevelBounds (firstTreeStage n) jStar (treeParentLevel b)).alphabetLog))
    (slot : Fin (depirLevelBounds (firstTreeStage n) jStar (treeParentLevel b + 1)).componentCount)
    (h : Fin d → Bits μ) (db : Bits n) (i : Fin ((treeLegacy n t jStar hn ht hStar hJ).dlen b))
    (hi : i.val = (finProdFinEquiv (slot, leafSummaryTupleCode h)).val) :
    ∃ hIdx : leafOffset (treeLayout n t jStar hn ht hStar hJ) b + timingTabulationIndex slot.val h <
        (TREE n t jStar hn ht hStar hJ).dlen,
      (TREE n t jStar hn ht hStar hJ).prep db
        ⟨leafOffset (treeLayout n t jStar hn ht hStar hJ) b + timingTabulationIndex slot.val h, hIdx⟩ =
        (treeLegacy n t jStar hn ht hStar hJ).prep b db i := by
  subst d μ
  have hEq : i = onlineLegacyAddress hn ht hStar hJ b slot h := Fin.ext hi
  rw [hEq]
  exact online_common_probe_eq_leaf hn ht hStar hJ b slot h db

open TreeServers

private theorem server_prep_cast {n : ℕ} {S T : DepirStoredServer (Bits n)} (e : S = T)
    (db : Bits n) (i : Fin T.storedLength) :
    S.prep db (Fin.cast (congrArg DepirStoredServer.storedLength e).symm i) = T.prep db i := by
  cases e
  rfl

set_option maxHeartbeats 1000000 in
/-- The high-first physical bit is the legacy answer circuit's input at this component. -/
theorem online_common_probe_eq_task {j : ℕ}
    (u : TaskAt n (firstTreeStage n) jStar (treeParentLevel b) j) (hj : jStar < j)
    (hServer : serverAt (treeLegacy n t jStar hn ht hStar hJ) b = u.leaf (treeConfiguration hStar) hj)
    (query : Bits (targetLength (firstTreeStage n) jStar (treeParentLevel b + 1))) (κ : u.I)
    (p : TabulationPair u.Alphabet ((treeConfiguration hStar).stage j hj).labels) (db : Bits n) :
    let cfg := treeConfiguration hStar
    let slot := (u.leafLayout cfg hj).componentCoord (κ, p)
    let h := onlineLeafTerminalSummaries u cfg hj query κ p
    ∃ hi : leafOffset (treeLayout n t jStar hn ht hStar hJ) b + timingTabulationIndex slot.val h <
        (TREE n t jStar hn ht hStar hJ).dlen,
      (TREE n t jStar hn ht hStar hJ).prep db
        ⟨leafOffset (treeLayout n t jStar hn ht hStar hJ) b + timingTabulationIndex slot.val h, hi⟩ =
        onlineLeafProbe u.task u.arity_le u.diamond (cfg.stage j hj) (u.summaries cfg hj)
          (u.leafLayout cfg hj) ((u.leaf cfg hj).prep db) query (κ, p) := by
  intro cfg slot h
  let old := treeLegacy n t jStar hn ht hStar hJ
  let hLen := congrArg DepirStoredServer.storedLength hServer
  let ix := leafReadAddress u.task u.arity_le u.diamond (cfg.stage j hj) (u.summaries cfg hj)
    (u.leafLayout cfg hj) query κ p
  let i : Fin (old.dlen b) := Fin.cast hLen.symm ix
  have hD := congrArg (fun k => truncationBlocks k jStar) u.stage_eq
  have hWidth := congrArg (summaryLength jStar) u.alphabet_card
  have hi : i.val = (finProdFinEquiv (slot, leafSummaryTupleCode h)).val := rfl
  obtain ⟨hIdx, he⟩ := online_common_probe_eq_numeric hn ht hStar hJ b hD hWidth slot h db i hi
  refine ⟨hIdx, he.trans ?_⟩
  change (serverAt old b).prep db (Fin.cast hLen.symm ix) = (u.leaf cfg hj).prep db ix
  exact server_prep_cast hServer db ix

end DesignPIR.Lib.RTreeTime
