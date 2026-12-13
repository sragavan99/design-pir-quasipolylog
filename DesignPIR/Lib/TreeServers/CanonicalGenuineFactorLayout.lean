import DesignPIR.Lib.TreeServers.CanonicalGenuineFactor
import DesignPIR.Lib.TreeServers.CanonicalSelectorTermBounds

/-! Bound the genuine selector factor from the canonical per-level slices. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM RamKit Summaries SummariesAlt Tables TreeClient

set_option autoImplicit false

/-- The selected factor's completion, term-mask, and output regions occur in that order. -/
theorem canonical_genuine_factor_bounds {Y : Type} [DecidableEq Y]
    {W L j jStar N T geom base stride level out : ℕ}
    (coord : Y ≃ Fin N)
    (hW : 0 < W) (hParent : lagrangeWidth j ≤ W) (hCut : lagrangeWidth jStar ≤ W)
    (hField : stageFieldDegree jStar < W)
    (hRoom : CanonicalSelectorTermRoom N jStar stride)
    (hPairs : 2 * (lagrangeWidth jStar + lagrangeWidth j) ≤ stride)
    (hMasks : T * 2 ^ jStar ≤ stride)
    (hGeom : geom + truncationBlocks j jStar + truncationBlocks j jStar * lagrangeWidth jStar ≤
      canonicalSelectorProviderBase base stride)
    (hFit : Fits W (canonicalSelectorSlice base stride level 12))
    (hBelow : canonicalSelectorSlice base stride level 12 ≤ L)
    (hOut : canonicalSelectorSlice base stride level 13 ≤ out)
    (hOutFit : Fits W (out + maskLength N (2 ^ jStar)))
    (hOutBound : out + maskLength N (2 ^ jStar) ≤ L) :
    let A := canonicalSelectorSlice base stride level
    let R := canonicalSelectorFactorRegions base stride level
    let ws := canonicalSelectorTermWorkspace base stride level
    let src := selectorLinearTermCallBase jStar R.rows ws coord
    CanonicalGenuineFactorBounds W L j jStar N T geom (A 10) (A 11)
      (canonicalSelectorProviderBase base stride) ((20 * level + 12) * stride) out src
      (canonicalSelectorTermSpan stride level) := by
  intro A R ws src
  let outer := canonicalSelectorProviderBase base stride
  have hPairEnd : A 10 + 2 * (lagrangeWidth jStar + lagrangeWidth j) ≤ A 11 :=
    canonical_selector_slice_end_le (by decide) hPairs
  have hMaskEnd : A 11 + T * 2 ^ jStar ≤ A 12 :=
    canonical_selector_slice_end_le (by decide) hMasks
  have hTermEnd : outer + canonicalSelectorTermSpan stride level = A 10 :=
    canonical_selector_term_end base stride level
  have h13 : A 12 ≤ A 13 := canonical_selector_slice_mono _ _ _ (by decide)
  have hOuterEnd : outer + (20 * level + 12) * stride = A 12 := by
    simp [outer, canonicalSelectorProviderBase, A, canonicalSelectorSlice, answerProviderSlice, Nat.add_mul, Nat.add_assoc]
  have hStride : Fits W stride :=
    hFit.of_le ((Nat.le_add_left stride (A 11)).trans (canonical_selector_slice_end_le (i := 11) (by decide) le_rfl))
  have hCount : Fits W T := hStride.of_le ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos jStar)).trans hMasks)
  have hTerm := canonical_selector_term_row_bounds (base := base) (level := level) coord hRoom hStride
  have h10 : A 10 ≤ A 12 := canonical_selector_slice_mono _ _ _ (by decide)
  have h11 : A 11 ≤ A 12 := canonical_selector_slice_mono _ _ _ (by decide)
  have hGeomEnd := hGeom.trans (canonical_selector_slice_ge_outer base stride level 12)
  refine ⟨hW, hParent, hCut, hField, hFit.of_le hGeomEnd, hGeomEnd.trans hBelow,
    hFit.of_le (hPairEnd.trans h11), hPairEnd.trans (h11.trans hBelow),
    hFit.of_le hMaskEnd, hMaskEnd.trans hBelow, hOutFit, hOutBound,
    hFit.of_le (hTerm.2.trans h10), hTerm.2.trans (h10.trans hBelow), hCount,
    (canonical_selector_slice_ge_outer base stride level 9).trans hTerm.1,
    hTerm.2.trans hTermEnd.ge, hTermEnd.le.trans (canonical_selector_slice_mono _ _ _ (by decide)),
    hPairEnd, hMaskEnd.trans (h13.trans hOut), ?_⟩
  exact ⟨⟨canonical_selector_slice_ge_outer base stride level 10, hPairEnd.trans (h11.trans hOuterEnd.ge)⟩,
    ⟨canonical_selector_slice_ge_outer base stride level 11, hMaskEnd.trans hOuterEnd.ge⟩,
    ⟨le_rfl, hTermEnd.le.trans (h10.trans hOuterEnd.ge)⟩⟩

/-- The completion and mask allocations lie above all retained decoded geometry. -/
theorem canonical_genuine_factor_geometry_disjoint {j jStar geom base stride level T : ℕ}
    (ν : Fin (truncationBlocks j jStar))
    (hGeom : geom + truncationBlocks j jStar + truncationBlocks j jStar * lagrangeWidth jStar ≤
      canonicalSelectorProviderBase base stride) :
    let A := canonicalSelectorSlice base stride level
    let pos := terminalSelectorPositionBase geom j jStar ν.val
    DisjointWords (A 11) (T * 2 ^ jStar) pos (lagrangeWidth jStar) ∧
      DisjointWords pos (lagrangeWidth jStar) (A 10) (2 * (lagrangeWidth jStar + lagrangeWidth j)) := by
  intro A pos
  have hEnd : pos + lagrangeWidth jStar ≤ canonicalSelectorProviderBase base stride := by
    unfold pos terminalSelectorPositionBase
    have h := Nat.mul_le_mul_right (lagrangeWidth jStar) (Nat.succ_le_of_lt ν.isLt)
    rw [Nat.succ_mul] at h
    omega
  exact ⟨.inr (hEnd.trans (canonical_selector_slice_ge_outer base stride level 11)),
    .inl (hEnd.trans (canonical_selector_slice_ge_outer base stride level 10))⟩

end DesignPIR.Lib.TreeServers
