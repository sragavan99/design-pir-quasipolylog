import DesignPIR.Lib.TreeServers.CanonicalSelectorTermSetup
import DesignPIR.Lib.TreeServers.RecursiveSelectorEntries
import DesignPIR.Lib.TreeServers.RootSelectorProductBounds
import DesignPIR.Lib.TwoServers.SummaryBounds

/-! Bounds for the canonical nonroot term and entry workspaces. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM Finset RamKit Summaries SummariesAlt Tables TreeClient TwoServers

/-- The term writer may use all earlier provider slices and current slots 0–9. -/
def canonicalSelectorTermSpan (stride level : ℕ) : ℕ := (20 * level + 10) * stride

/-- The current matching term reads one consecutive mask row from slot 11. -/
def canonicalSelectorTermRegions (base stride level jStar index : ℕ) : SelectorFactorRegions :=
  let regions := canonicalSelectorFactorRegions base stride level
  { regions with source := regions.source + index * 2 ^ jStar }

theorem canonical_selector_slice_mono (base stride level : ℕ) :
    Monotone (canonicalSelectorSlice base stride level) := by
  intro i k h
  exact Nat.add_le_add_left (Nat.mul_le_mul_right stride (Nat.add_le_add_left h _)) _

theorem canonical_selector_slice_end_le {base stride level : ℕ} {i k : Fin 20} {words : ℕ}
    (hi : i < k) (hWords : words ≤ stride) :
    canonicalSelectorSlice base stride level i + words ≤ canonicalSelectorSlice base stride level k := by
  have hIndex : answerProviderSlice level i + 1 ≤ answerProviderSlice level k := by
    have hi' : i.val < k.val := hi
    unfold answerProviderSlice
    omega
  have h := Nat.mul_le_mul_right stride hIndex
  rw [Nat.add_mul, Nat.one_mul] at h
  unfold canonicalSelectorSlice
  omega

theorem canonical_selector_slice_ge_outer (base stride level : ℕ) (i : Fin 20) :
    base + 16 * stride ≤ canonicalSelectorSlice base stride level i :=
  Nat.add_le_add_left (Nat.mul_le_mul_right stride (by unfold answerProviderSlice; omega)) _

theorem canonical_selector_term_end (base stride level : ℕ) :
    base + 16 * stride + canonicalSelectorTermSpan stride level =
      canonicalSelectorSlice base stride level 10 := by
  simp [canonicalSelectorTermSpan, canonicalSelectorSlice, answerProviderSlice, Nat.add_mul, Nat.add_assoc]

theorem canonical_selector_unit_scratch_end (base stride level : ℕ) :
    (canonicalSelectorFactorRegions base stride level).scratch +
      (canonicalSelectorFactorRegions base stride level).scratchWords =
      canonicalSelectorSlice base stride level 4 := by
  simp [canonicalSelectorFactorRegions, canonicalSelectorSlice, answerProviderSlice, Nat.add_mul, Nat.add_assoc]

theorem canonical_selector_slice_window {base n maxDepth level : ℕ} (hLevel : level ≤ maxDepth)
    (slot : Fin 20) :
    canonicalSelectorSlice base (n / answerScratchSliceCount maxDepth) level slot ≤ base + n := by
  have h := answer_scratch_slice_bounds (base := base) (n := n)
    (answer_provider_slice_lt hLevel slot) (words := 0) (Nat.zero_le _)
  exact (Nat.add_zero _ ▸ h.2).trans
    (Nat.add_le_add_left (answer_scratch_slices_words_le n (answerScratchSliceCount maxDepth)) _)

theorem canonical_selector_term_masks_outside {base stride level a : ℕ}
    (hAddr : canonicalSelectorSlice base stride level 11 ≤ a) :
    OutsideWords (base + 16 * stride) (canonicalSelectorTermSpan stride level) a := by
  apply Or.inr
  rw [canonical_selector_term_end]
  exact (canonical_selector_slice_mono base stride level (by decide)).trans hAddr

/-- Capacity of each independently allocated term buffer. -/
structure CanonicalSelectorTermRoom (N jStar stride : ℕ) : Prop where
  rows : 2 ^ jStar * (N + 1) ≤ stride
  metadata : 2 * 2 ^ jStar ≤ stride
  identity : 1 ≤ stride
  scratch : selectorProductScratchBound N (2 ^ jStar) ≤ stride
  descriptors : 7 * 2 ^ jStar ≤ stride
  rank : selectorProductRankBound N (2 ^ jStar) (2 ^ jStar) ≤ stride

/-- The root allocator's common product budget also bounds each term buffer. -/
theorem canonical_selector_term_room_of_product_words {N jStar stride : ℕ}
    (h : rootSelectorProductWords N (2 ^ jStar) ≤ stride) :
    CanonicalSelectorTermRoom N jStar stride := by
  unfold rootSelectorProductWords at h
  have hRank := Nat.mul_le_mul_right
    (maskLength N (2 ^ jStar) ^ 2 + maskLength N (2 ^ jStar)) (Nat.le_succ (2 ^ jStar))
  change selectorProductRankBound N (2 ^ jStar) (2 ^ jStar) ≤
    selectorProductRankBound N (2 ^ jStar) (2 ^ jStar + 1) at hRank
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Slots 4–9 contain all mutable term buffers. A single read-only row in
slot 11 supplies the term's selected cutoff masks. -/
theorem canonical_selector_linear_term_bounds {W L N jStar base stride level index : ℕ}
    (hRoom : CanonicalSelectorTermRoom N jStar stride)
    (hMask : (index + 1) * 2 ^ jStar ≤ stride)
    (hFit : Fits W (canonicalSelectorSlice base stride level 12))
    (hBelow : canonicalSelectorSlice base stride level 12 ≤ L) :
    let r := canonicalSelectorTermRegions base stride level jStar index
    let ws := canonicalSelectorTermWorkspace base stride level
    SelectorLinearTermFactorBounds W L (2 ^ jStar) N r ∧
      SelectorLinearTermCallLayout W L N (2 ^ jStar) (base + 16 * stride)
        (canonicalSelectorTermSpan stride level) r ws := by
  dsimp only
  let A := canonicalSelectorSlice base stride level
  let F := 2 ^ jStar
  let outer := base + 16 * stride
  let span := canonicalSelectorTermSpan stride level
  let r := canonicalSelectorTermRegions base stride level jStar index
  let ws := canonicalSelectorTermWorkspace base stride level
  have hPos : 0 < F := by positivity
  have hRows : r.rows + F * (N + 1) ≤ A 5 :=
    canonical_selector_slice_end_le (i := 4) (by decide) hRoom.rows
  have hMeta : r.descriptors + 2 * F ≤ A 6 :=
    canonical_selector_slice_end_le (i := 5) (by decide) hRoom.metadata
  have hSourceBase : A 11 ≤ r.source := Nat.le_add_right ..
  have hSource : r.source + F ≤ A 12 := by
    have h := canonical_selector_slice_end_le (base := base) (level := level) (i := 11) (k := 12)
      (by decide) hMask
    change A 11 + index * F + F ≤ A 12
    simpa only [F, Nat.add_mul, Nat.one_mul, Nat.add_assoc] using h
  have hNested : r.scratch + r.scratchWords = A 4 := canonical_selector_unit_scratch_end base stride level
  have hOne : ws.one + 1 ≤ A 7 := canonical_selector_slice_end_le (i := 6) (by decide) hRoom.identity
  have hPrep : ws.scratch + ws.scratchWords ≤ A 8 := canonical_selector_slice_end_le (i := 7) (by decide) le_rfl
  have hDesc : ws.descriptors + 7 * F ≤ A 9 :=
    canonical_selector_slice_end_le (i := 8) (by decide) hRoom.descriptors
  have hRank : ws.rankBase + selectorProductRankBound N F F ≤ A 10 :=
    canonical_selector_slice_end_le (i := 9) (by decide) hRoom.rank
  have hMono := canonical_selector_slice_mono base stride level
  have hStart := canonical_selector_slice_ge_outer base stride level
  have hOuterEnd : outer + span = A 10 := canonical_selector_term_end base stride level
  have hRowsEnd := hRows.trans (hMono (show (5 : Fin 20) ≤ 12 by decide))
  have hMetaEnd := hMeta.trans (hMono (show (6 : Fin 20) ≤ 12 by decide))
  have hRankEnd := hRank.trans (hMono (show (10 : Fin 20) ≤ 12 by decide))
  have hStrideFit : Fits W stride := hFit.of_le
    ((Nat.le_add_left _ (A 11)).trans (canonical_selector_slice_end_le (i := 11) (by decide) le_rfl))
  refine ⟨?_, ?_⟩
  · exact
      { stride_fit := hStrideFit.of_le ((Nat.le_mul_of_pos_left _ hPos).trans hRoom.rows)
        source_fit := hFit.of_le hSource
        rows_fit := hFit.of_le hRowsEnd
        meta_fit := hFit.of_le hMetaEnd
        source_bound := hSource.trans hBelow
        rows_bound := hRowsEnd.trans hBelow
        meta_bound := hMetaEnd.trans hBelow
        source_rows := Or.inr (hRows.trans ((hMono (show (5 : Fin 20) ≤ 11 by decide)).trans hSourceBase))
        source_meta := Or.inr (hMeta.trans ((hMono (show (6 : Fin 20) ≤ 11 by decide)).trans hSourceBase))
        source_scratch := Or.inr (hNested.le.trans ((hMono (show (4 : Fin 20) ≤ 11 by decide)).trans hSourceBase))
        rows_meta := Or.inl hRows
        rows_scratch := Or.inr hNested.le
        meta_scratch := Or.inr (hNested.le.trans (hMono (show (4 : Fin 20) ≤ 5 by decide))) }
  · refine
      { scratchSize := hRoom.scratch
        scratchFit := hStrideFit
        prepOrder := hPrep
        descriptorOrder := hDesc
        metaOrder := hMeta.trans (hMono (show (6 : Fin 20) ≤ 7 by decide))
        rowsOrder := hRows.trans (hMono (show (5 : Fin 20) ≤ 7 by decide))
        oneOrder := hOne
        oneRows := Or.inr (hRows.trans (hMono (show (5 : Fin 20) ≤ 6 by decide)))
        oneMeta := Or.inr hMeta
        oneScratch := Or.inr (hNested.le.trans (hMono (show (4 : Fin 20) ≤ 6 by decide)))
        endFit := hFit.of_le hRankEnd
        endBound := hRankEnd.trans hBelow
        rowsFrame := ⟨hStart 4, hRows.trans ((hMono (show (5 : Fin 20) ≤ 10 by decide)).trans hOuterEnd.ge)⟩
        metaFrame := ⟨hStart 5, hMeta.trans ((hMono (show (6 : Fin 20) ≤ 10 by decide)).trans hOuterEnd.ge)⟩
        nestedFrame := ⟨Nat.le_refl _, hNested.le.trans ((hMono (show (4 : Fin 20) ≤ 10 by decide)).trans hOuterEnd.ge)⟩
        prepFrame := ⟨hStart 7, hPrep.trans ((hMono (show (8 : Fin 20) ≤ 10 by decide)).trans hOuterEnd.ge)⟩
        descFrame := ⟨hStart 8, hDesc.trans ((hMono (show (9 : Fin 20) ≤ 10 by decide)).trans hOuterEnd.ge)⟩
        rankFrame := ⟨hStart 9, hRank.trans hOuterEnd.ge⟩ }


/-- The generator uses current slots 0–2 and the interpreter stack uses slot 3.
The retained path and moduli lie in the prefix below the provider allocation.
Nested oracle calls use earlier provider slices. -/
theorem canonical_selector_unit_bounds {W L j jStar base stride level preorder moduli oracleBase oracleWords : ℕ}
    (hStage : 1 ≤ j) (hCut : jStar ≤ j)
    (hWidth : lagrangeWidth j < W) (hDegree : stageFieldDegree j < W)
    (hRoom : twoSummarySlotWords j ≤ stride)
    (hPreorder : preorder + nodeWorkspaceWords jStar (j - jStar) ≤ base + 16 * stride)
    (hModuli : moduli + j + 1 ≤ base + 16 * stride)
    (hOracleBase : base + 16 * stride ≤ oracleBase)
    (hOracleEnd : oracleBase + oracleWords ≤ canonicalSelectorSlice base stride level 0)
    (hFit : Fits W (canonicalSelectorSlice base stride level 4))
    (hBelow : canonicalSelectorSlice base stride level 4 ≤ L) :
    let A := canonicalSelectorSlice base stride level
    let ws := canonicalSelectorEntryWorkspace base stride level jStar (j - jStar)
    let r := canonicalSelectorFactorRegions base stride level
    SelectorUnitGeneratorBounds W L j jStar preorder moduli (A 0) (A 1) (A 2) stride ∧
      SelectorUnitInterpreterBounds W L j jStar (A 3) (canonicalSelectorStackWords jStar (j - jStar))
        oracleBase oracleWords r.scratch r.scratchWords ws := by
  dsimp only
  let A := canonicalSelectorSlice base stride level
  let outer := base + 16 * stride
  let ws := canonicalSelectorEntryWorkspace base stride level jStar (j - jStar)
  let r := canonicalSelectorFactorRegions base stride level
  let D := 6 * entryLevelCount jStar (j - jStar)
  let F := 6 * (entryLevelCount jStar (j - jStar) + 1)
  let S := canonicalSelectorStackWords jStar (j - jStar)
  have hTop : jStar + (j - jStar) = j := Nat.add_sub_of_le hCut
  have hWordsD : D ≤ stride := (twoSummary_descriptors_le_slot hStage hCut).trans hRoom
  have hWordsF : F ≤ stride := (twoSummary_frames_le_slot hStage hCut).trans hRoom
  have hWordsS : S ≤ stride := by
    rw [show S = canonicalSelectorStackWords jStar (j - jStar) from rfl, canonical_selector_stack_words_eq]
    exact (twoSummary_stack_le_slot hStage hCut).trans hRoom
  have hDs : A 0 + D ≤ A 1 := canonical_selector_slice_end_le (by decide) hWordsD
  have hFs : A 1 + F ≤ A 2 := canonical_selector_slice_end_le (by decide) hWordsF
  have hStr : A 2 + stride ≤ A 3 := canonical_selector_slice_end_le (by decide) le_rfl
  have hStack : A 3 + S ≤ A 4 := canonical_selector_slice_end_le (by decide) hWordsS
  have hMono := canonical_selector_slice_mono base stride level
  have hOuter := canonical_selector_slice_ge_outer base stride level
  have hStart : outer ≤ A 0 := hOuter 0
  have hEnd : r.scratch + r.scratchWords = A 4 := canonical_selector_unit_scratch_end base stride level
  have hUpper (i : Fin 20) (hi : i ≤ 4) : A i ≤ A 4 := hMono hi
  have hModEnd : moduli + jStar + (j - jStar) + 1 ≤ outer := by
    rwa [Nat.add_assoc moduli, hTop]
  have hSlotFit : Fits W (twoSummarySlotWords j) := hFit.of_le
    (hRoom.trans ((Nat.le_add_left _ (A 2)).trans (hStr.trans (hUpper 3 (by decide)))))
  have hDescEnd := hDs.trans (hUpper 1 (by decide))
  have hFrameEnd := hFs.trans (hUpper 2 (by decide))
  have hStreamEnd := hStr.trans (hUpper 3 (by decide))
  have hPreEnd := hPreorder.trans ((hOuter 4))
  have hModEnd4 := hModEnd.trans (hOuter 4)
  have hDescWords : ws.descriptorWords = D := by
    simp [ws, canonicalSelectorEntryWorkspace, SelectorUnitEntryWorkspace.forPath, hTop, D]
  have hFrameWords : ws.frameWords = F := by
    simp [ws, canonicalSelectorEntryWorkspace, SelectorUnitEntryWorkspace.forPath, hTop, F]
  have hDs3 := hDs.trans (hMono (show (1 : Fin 20) ≤ 3 by decide))
  have hFs3 := hFs.trans (hMono (show (2 : Fin 20) ≤ 3 by decide))
  have hOr2 := hOracleEnd.trans (hMono (show (0 : Fin 20) ≤ 2 by decide))
  refine ⟨?_, ?_⟩
  · exact
      { levels := hTop.symm ▸ twoSummary_entry_levels_fit hStage hSlotFit hDegree
        width := hTop.symm ▸ hWidth
        preorder_fit := hFit.of_le hPreEnd
        modulus_fit := hFit.of_le (by omega)
        descriptors_fit := hFit.of_le hDescEnd
        frames_fit := hFit.of_le hFrameEnd
        stream_fit := hFit.of_le hStreamEnd
        descriptors_path := Or.inr (hPreorder.trans hStart)
        descriptors_moduli := Or.inr (by simpa only [Nat.add_assoc] using hModEnd.trans hStart)
        descriptors_frames := Or.inl hDs
        descriptors_stream := Or.inl (hDs.trans (hMono (show (1 : Fin 20) ≤ 2 by decide)))
        frames_stream := Or.inl hFs
        preorder_below := hPreEnd.trans hBelow
        modulus_below := hModEnd4.trans hBelow
        descriptors_below := hDescEnd.trans hBelow
        frames_below := hFrameEnd.trans hBelow
        stream_below := hStreamEnd.trans hBelow }
  · exact
      { stack_size := (canonical_selector_stack_words_eq jStar (j - jStar)).ge
        stack_fit := hFit.of_le hStack
        stack_below := hStack.trans hBelow
        oracle_stack := Or.inl (hOracleEnd.trans (hMono (show (0 : Fin 20) ≤ 3 by decide)))
        descriptors_stack := Or.inl (hDescWords.symm ▸ hDs3)
        frames_stack := Or.inl (hFrameWords.symm ▸ hFs3)
        stream_stack := Or.inl hStr
        oracle_stream := Or.inl hOr2
        descriptor_frame := ⟨hOuter 0, (hDescWords.symm ▸ hDescEnd).trans hEnd.ge⟩
        frame_frame := ⟨hOuter 1, (hFrameWords.symm ▸ hFrameEnd).trans hEnd.ge⟩
        stream_frame := ⟨hOuter 2, hStreamEnd.trans hEnd.ge⟩
        stack_frame := ⟨hOuter 3, hStack.trans hEnd.ge⟩
        oracle_frame := ⟨hOracleBase, (hOracleEnd.trans (hUpper 0 (by decide))).trans hEnd.ge⟩ }

/-- A bound for the initial stage's summary slot also fits every ancestor stream. -/
theorem canonical_selector_summary_slot_le {j J : ℕ} (hj : j ≤ J) :
    twoSummarySlotWords j ≤ twoSummarySlotWords J :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj _))

theorem canonical_selector_stream_fits {j jStar stride : ℕ} {labels : TruncationLabels j jStar}
    (construction : TruncationConstruction labels) (η : Fin labels.count)
    (ν : Fin (truncationBlocks j jStar)) (u : Finset (Fin (lagrangeWidth jStar)))
    (hStage : 1 ≤ j) (hCut : jStar ≤ j) (hRoom : twoSummarySlotWords j ≤ stride) :
    8 * (entryStream (pathEntryPlan construction η ν u) 0).length ≤ stride :=
  (twoSummary_stream_le_slot construction η ν u hStage hCut).trans hRoom

/-- The exact term row and its full dictionary fit in the rank slice. -/
theorem canonical_selector_term_row_bounds {Y : Type} [DecidableEq Y] {W N jStar base stride level : ℕ}
    (coord : Y ≃ Fin N) (hRoom : CanonicalSelectorTermRoom N jStar stride) (hFit : Fits W stride) :
    let r := canonicalSelectorFactorRegions base stride level
    let ws := canonicalSelectorTermWorkspace base stride level
    let out := selectorLinearTermCallBase jStar r.rows ws coord
    ws.rankBase ≤ out ∧ out + maskLength N (2 ^ jStar) ≤ canonicalSelectorSlice base stride level 10 := by
  dsimp only
  let F := 2 ^ jStar
  let r := canonicalSelectorFactorRegions base stride level
  let ws := canonicalSelectorTermWorkspace base stride level
  let forms : Fin F → (Y → F2) →ₗ[F2] StageField jStar := fun _ => 0
  have hPos : 0 < F := by positivity
  obtain ⟨hStart, hEnd⟩ := selectorLinearFactors_product_row_bounds r.rows F ws coord forms le_rfl hPos
  obtain ⟨_, hRank, _, _⟩ :=
    selectorLinearFactors_product_bounds r.rows F ws coord forms le_rfl hRoom.scratch hFit
  have hLimit : ws.rankBase + selectorProductRankBound N F F ≤ canonicalSelectorSlice base stride level 10 :=
    canonical_selector_slice_end_le (i := 9) (by decide) hRoom.rank
  exact ⟨hStart, hEnd.le.trans (hRank.trans hLimit)⟩

end DesignPIR.Lib.TreeServers
