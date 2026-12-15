import DesignPIR.Lib.RTimingFacts.Tree
import DesignPIR.Lib.TwoServers.TabulateOrder
import DesignPIR.Lib.TreeServers.RegionCopy

/-! Bit positions in the common string and the order of the summary digits. -/

namespace DesignPIR.Lib.RTreeTime

open Finset TreeBuild RTimingFacts WordRAM

/-- Number of stored bits of the leaves before server `b`. -/
def leafOffset {n s : ℕ} (L : LeafTableLayout n s) (b : Fin s) : ℕ :=
  ∑ i : Fin b.val, L.length (Fin.castLE b.isLt.le i)

theorem leaf_address_val {n s : ℕ} (L : LeafTableLayout n s) (b : Fin s)
    (i : Fin (L.length b)) :
    (L.address b i).val = leafOffset L b + i.val :=
  finSigmaFinEquiv_apply ⟨b, i⟩

theorem leaf_offset_add_length_le {n s : ℕ} (L : LeafTableLayout n s) (b : Fin s) :
    leafOffset L b + L.length b ≤ L.storageLength := by
  by_cases h : L.length b = 0
  · unfold leafOffset LeafTableLayout.storageLength
    rw [h, Nat.add_zero]
    let e := Fin.castLEEmb b.isLt.le
    change (∑ i, L.length (e i)) ≤ _
    rw [← Finset.sum_map]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  · have i := (L.address b ⟨L.length b - 1, by omega⟩).isLt
    rw [leaf_address_val] at i
    change leafOffset L b + (L.length b - 1) < L.storageLength at i
    omega

theorem reverse_summary_offset_encode {d μ : ℕ} (h : Fin d → Bits μ) :
    reverseSummaryOffset d μ (leafSummaryTupleCode h) =
      leafSummaryTupleCode (h ∘ Fin.rev) := by
  change leafSummaryTupleCode (fun ν => leafSummaryTupleCode.symm (leafSummaryTupleCode h) (Fin.rev ν)) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem reverse_summary_offset_symm (d μ : ℕ) :
    (reverseSummaryOffset d μ).symm = reverseSummaryOffset d μ := by
  apply Equiv.ext
  intro i
  apply (reverseSummaryOffset d μ).injective
  rw [Equiv.apply_symm_apply]
  let h := (@leafSummaryTupleCode d μ).symm i
  have hi : leafSummaryTupleCode h = i := Equiv.apply_symm_apply _ _
  rw [← hi, reverse_summary_offset_encode, reverse_summary_offset_encode]
  congr 1
  funext ν
  simp only [Function.comp_apply, Fin.rev_rev]

theorem reverse_region_offsets_encode {c d μ : ℕ} (k : Fin c) (i : Fin (2 ^ (d * μ))) :
    reverseRegionOffsets c d μ (finProdFinEquiv (k, i)) =
      finProdFinEquiv (k, reverseSummaryOffset d μ i) := by
  change finProdFinEquiv
    (((Equiv.refl (Fin c)).prodCongr (reverseSummaryOffset d μ))
      (finProdFinEquiv.symm (finProdFinEquiv (k, i)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem reverse_region_offsets_symm (c d μ : ℕ) :
    (reverseRegionOffsets c d μ).symm = reverseRegionOffsets c d μ := by
  apply Equiv.ext
  intro i
  apply (reverseRegionOffsets c d μ).injective
  rw [Equiv.apply_symm_apply]
  let p := finProdFinEquiv.symm i
  have hi : finProdFinEquiv p = i := Equiv.apply_symm_apply _ _
  have hrev : reverseSummaryOffset d μ (reverseSummaryOffset d μ p.2) = p.2 := by
    nth_rw 1 [← reverse_summary_offset_symm d μ]
    exact Equiv.symm_apply_apply _ _
  rw [← hi, ← Prod.eta p, reverse_region_offsets_encode, reverse_region_offsets_encode, hrev]

theorem reversed_summary_offset_eq_high {d μ : ℕ} (h : Fin d → Bits μ) :
    reverseSummaryOffset d μ (leafSummaryTupleCode h) = TwoBuild.summaryTupleCode d μ h := by
  apply Fin.ext
  rw [reverse_summary_offset_encode, leafSummaryTupleCode_val, TwoBuild.summaryTupleCode_val]
  apply Finset.sum_congr rfl
  intro ν _
  rw [Function.comp_apply, leafSummaryCode_val, TwoBuild.bitCode_val]

theorem tree_leaf_address_symm {n t jStar : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ t)
    (hStar : 1 ≤ jStar) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) (b : Fin (t + 1)) :
    (treeLeafAddress n t jStar hn ht hStar hJ b).symm = treeLeafAddress n t jStar hn ht hStar hJ b := by
  have h {d e : ℕ} (hLength : d = e) (E : Equiv.Perm (Fin e)) (hE : E.symm = E) :
      ((finCongr hLength).trans (E.trans (finCongr hLength.symm))).symm =
        (finCongr hLength).trans (E.trans (finCongr hLength.symm)) := by
    subst e
    simpa using hE
  exact h (treeLegacy_storageLength n t jStar hn ht hStar hJ b) _ (reverse_region_offsets_symm ..)

theorem copy_leaf_into_concatenation {n s : ℕ} (L : LeafTableLayout n s)
    (db : Bits n) (b : Fin s) (before : Bits L.storageLength) :
    ∀ i : Fin (L.length b),
      TreeServers.overwritePackedRegion before (leafOffset L b) (L.table b db) (L.address b i) =
        L.concatenate db (L.address b i) := by
  intro i
  rw [concatenate_at_address]
  unfold TreeServers.overwritePackedRegion
  have hval := leaf_address_val L b i
  have hmem : leafOffset L b ≤ (L.address b i).val ∧
      (L.address b i).val < leafOffset L b + L.length b := by omega
  rw [dite_eq_left hmem]
  congr 1
  apply Fin.ext
  change (L.address b i).val - leafOffset L b = i.val
  omega

end DesignPIR.Lib.RTreeTime
