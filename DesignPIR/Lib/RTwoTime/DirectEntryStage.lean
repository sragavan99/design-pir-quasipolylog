import DesignPIR.Lib.RTwoTime.DirectEntryLevels
import DesignPIR.Lib.RTwoTime.DirectGeneratorWorkspace
import DesignPIR.Lib.RTwoTime.DirectEntryTraversal

/-! Instantiate the split-root descriptor builder on a canonical trace. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM DesignPIR.WordRAM RAddr RamKit Summaries SummariesAlt Tables TwoServers
open EntryGeneratorRegs

open private descriptorBank from DesignPIR.Lib.RTwoTime.DirectEntryLevels

/-- Initialize the constants shared by staging and traversal. -/
private def directEntryConstantsCode : Code Basis.standard 64 :=
  .seq (.op (.const 27 1)) <|
  .seq (.op (.const 28 0)) <|
  .seq (.op (.const 29 2)) <|
  .seq (.op (.const 30 4)) <|
  .seq (.op (.const 31 5)) <|
  .seq (.op (.const 32 6)) <|
  .seq (.op (.const 33 7)) (.op (.const 34 8))

private def directEntryConstantsData (x : Data 64) : Data 64 :=
  (((((((x.set 27 1).set 28 0).set 29 2).set 30 4).set 31 5).set 32 6).set 33 7).set 34 8

/-- Setting up the eight constants preserves the input registers and memory. -/
private theorem direct_entry_constants_exec {W L J : ℕ} {x : Data 64} (hNum : EntryLevelsFit W J) :
    ∃ y, ExecBounded W L directEntryConstantsCode x y 8 ∧
      y.mem = x.mem ∧ (∀ i : Fin 64, i.val < 9 → y.regs i = x.regs i) ∧
      EntryLevelConstants (y.comap descriptorBank) ∧ DirectEntryConstants y := by
  have hFit (k : ℕ) (hk : k ≤ 8) : Fits W k := hNum.scalar.of_le (by
    have hs : 1 ≤ (J + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega)
  refine ⟨directEntryConstantsData x, ?_, rfl, ?_, by constructor <;> rfl,
    by constructor <;> rfl⟩
  · apply ExecBounded.of_execWithin_regOnly (by decide)
    unfold directEntryConstantsCode directEntryConstantsData
    wram_exec [hFit 0 (by decide), hFit 1 (by decide), hFit 2 (by decide), hFit 4 (by decide),
      hFit 5 (by decide), hFit 6 (by decide), hFit 7 (by decide), hFit 8 (by decide)]
  · intro i hi
    have hne (k : Fin 64) (hk : 9 ≤ k.val) : i ≠ k := by
      rintro rfl
      omega
    simp only [directEntryConstantsData, Data.set_regs_of_ne (hne 27 (by decide)),
      Data.set_regs_of_ne (hne 28 (by decide)), Data.set_regs_of_ne (hne 29 (by decide)),
      Data.set_regs_of_ne (hne 30 (by decide)), Data.set_regs_of_ne (hne 31 (by decide)),
      Data.set_regs_of_ne (hne 32 (by decide)), Data.set_regs_of_ne (hne 33 (by decide)),
      Data.set_regs_of_ne (hne 34 (by decide))]

/-- Canonical path geometry and the summary workspace satisfy the split-root staging call. -/
private theorem directEntryLevelsCall_of_trace {W L b d streamWords : ℕ} {ws : TwoSummaryWorkspace}
    {stage : TruncationStage (b + d)} {earlier : TruncationStages b d}
    {ρ : Fin stage.childLabels.count} {left right : TruncationTrace b d earlier}
    {ν : Fin (2 ^ (d + 1))} {x : Data 64}
    (hStages : TruncationStages.Valid (d + 1) (stage, earlier))
    (hTrace : TruncationTrace.Valid (d + 1) (stages := (stage, earlier)) (ρ, left, right))
    (hChild : lagrangeWidth (b + d) ≤ W) (hDegree : stageFieldDegree (b + d + 1) ≤ W)
    (hBottom : x.regs 0 = b) (hTop : x.regs 1 = b + d + 1) (hOrdinal : x.regs 2 = ν.val)
    (hTree : x.regs 4 = ws.tree) (hMod : x.regs 5 = ws.moduli) (hDest : x.regs 6 = ws.descriptors)
    (hConstants : EntryLevelConstants (x.comap descriptorBank)) (hEight : x.regs 34 = 8)
    (hMem : DirectGeneratorMemory ws
      (.node (decodedNodeOfTrace stage ρ) (decodedPathOfTrace d left) (decodedPathOfTrace d right))
      W (b + d + 1) x.mem)
    (hBounds : DirectGeneratorBounds W L (b + d + 1) b
      (wideRootWorkspaceWords W
        (.node (decodedNodeOfTrace stage ρ) (decodedPathOfTrace d left) (decodedPathOfTrace d right))).length
      streamWords ws) :
    DirectEntryLevelsCall W L b d (decodedNodeOfTrace stage ρ)
      (decodedPathOfTrace d left) (decodedPathOfTrace d right) ν x := by
  let trace : TruncationTrace b (d + 1) (stage, earlier) := (ρ, left, right)
  let path := decodedPathOfTrace (d + 1) trace
  have hGeometry : GeometryWorkspace b (d + 1) path :=
    geometryWorkspace_decodedPathOfTrace hStages trace hTrace
  have hLength := wideRootWorkspaceWords_length (W := W) hGeometry
  have hDepth : b + d + 1 - b = d + 1 := by omega
  have hWords : directEntryDescriptorWords b (b + d + 1 - b) = directEntryLevelWords b d := by
    rw [hDepth, directEntryLevelWords_eq]
  have hDescEnd := hBounds.descriptorsEnd
  have hFrameEnd := hBounds.framesEnd
  have hStreamEnd := hBounds.streamEnd
  have hStackEnd := hBounds.stackEnd
  rw [hWords] at hDescEnd
  have hScratchEnd : ws.descriptors + directEntryLevelWords b d ≤ ws.scratch + ws.scratchWords := by
    omega
  have hTreeSep := hBounds.scratchTree
  change DisjointWords ws.scratch ws.scratchWords ws.tree (wideRootWorkspaceWords W path).length at hTreeSep
  rw [hLength] at hTreeSep
  have hModSep := hBounds.scratchModuli
  have hDescStart := hBounds.scratchStart
  have hChildDegree : stageFieldDegree (b + d) ≤ W := by
    unfold stageFieldDegree at hDegree ⊢
    omega
  obtain ⟨hLeft, hRight, hLower⟩ := direct_entry_trace_points_fit stage ρ hDegree
  refine
    { bottom_reg := hBottom
      top_reg := hTop
      ordinal_reg := hOrdinal
      constants := hConstants
      eight_reg := hEight
      shape := entry_path_shape_of_trace (d + 1) trace
      geometry := hGeometry
      numeric := hBounds.numeric
      source := hTree.symm ▸ hMem.tree
      moduli := hMod.symm ▸ hMem.moduli
      leftPoint_fit := hLeft
      rightPoint_fit := hRight
      loweringPoint_fit := hLower
      child_fit := ?_
      source_fit := ?_
      moduli_fit := ?_
      output_fit := ?_
      source_bound := ?_
      moduli_bound := ?_
      output_bound := ?_
      source_sep := ?_
      moduli_sep := ?_ }
  · split
    · exact entry_decoded_path_words_fit d right hChild hChildDegree
    · exact entry_decoded_path_words_fit d left hChild hChildDegree
  · rw [hTree, Nat.add_assoc, ← hLength]
    exact hBounds.treeFits
  · rw [hMod, Nat.add_assoc, Nat.add_assoc]
    exact hBounds.moduliFit
  · rw [hDest, ← hWords]
    exact hBounds.descriptorsFit
  · rw [hTree, Nat.add_assoc, ← hLength]
    exact hBounds.treeBelow
  · rw [hMod]
    simpa only [Nat.add_assoc] using hBounds.moduliBelow
  · rw [hDest, ← hWords]
    exact hBounds.descriptorsBelow
  · rw [hDest, hTree]
    unfold DisjointWords at hTreeSep ⊢
    omega
  · rw [hDest, hMod]
    unfold DisjointWords at hModSep ⊢
    omega

private theorem direct_branch_mask_fields_fit {W b d : ℕ} {path : DecodedPath}
    (hWidth : lagrangeWidth (b + d) ≤ W) (ν : Fin (2 ^ d))
    (hValues : ∀ v ∈ path.workspaceWords, Fits W v) :
    ∀ row ∈ entryBranchLevels b d path ν, Fits W (row.record 1) ∧ Fits W (row.record 2) := by
  induction d generalizing path with
  | zero => simp [entryBranchLevels]
  | succ d ih =>
    cases path with
    | terminal _ => simp [entryBranchLevels]
    | node node left right =>
      let branch := splitTerminalIndex d ν
      have hWords : (DecodedPath.node node left right).workspaceWords =
          node.words ++ left.workspaceWords ++ right.workspaceWords := by
        simp [DecodedPath.workspaceWords, DecodedPath.preorderRows, List.flatMap_append, List.append_assoc]
      have hChildWidth : lagrangeWidth (b + d) ≤ W := by
        rw [Nat.add_succ, lagrangeWidth_successor] at hWidth
        omega
      have hChildValues : ∀ v ∈ (if branch.1 then right else left).workspaceWords, Fits W v := by
        intro v hv
        apply hValues
        rw [hWords]
        split at hv
        · exact List.mem_append_right _ hv
        · exact List.mem_append_left _ (List.mem_append_right _ hv)
      have hParentWidth : Fits W (lagrangeWidth (b + d + 1)) :=
        hWidth.trans_lt Nat.lt_two_pow_self
      intro row hRow
      rw [entryBranchLevels, List.mem_append] at hRow
      rcases hRow with hChild | hRoot
      · exact ih hChildWidth branch.2 hChildValues row hChild
      · rw [List.mem_cons] at hRoot
        rcases hRoot with rfl | hLower
        · refine ⟨hParentWidth, hParentWidth.of_le ?_⟩
          change cyclePosition (lagrangeWidth (b + d)) node.pivot branch.1.toNat 0 ≤ _
          rw [lagrangeWidth_successor]
          exact (Nat.mod_lt _ (by omega)).le
        · obtain ⟨lowering, hLowering, rfl⟩ := List.mem_map.mp hLower
          have hLowerFits (v : ℕ) (hv : v ∈ lowering.words) : Fits W v := by
            apply hValues
            rw [hWords]
            apply List.mem_append_left
            apply List.mem_append_left
            exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨lowering, hLowering, hv⟩)
          by_cases hKeep : lowering.keep = true
          · simp only [entryLoweringLevel, hKeep, ite_true, EntryLevel.record]
            exact ⟨fits_zero W, fits_zero W⟩
          · simp only [entryLoweringLevel, hKeep, EntryLevel.record]
            exact ⟨hLowerFits lowering.current (by simp [DecodedLowering.words]),
              hLowerFits lowering.subset (by simp [DecodedLowering.words])⟩

private theorem directFieldsAt_of_flatMap {n : ℕ} {α : Type} (fields : α → Fin n → ℕ)
    {base : ℕ} {mem : ℕ → ℕ} {rows : List α}
    (h : Block.HoldsList base (rows.flatMap (List.ofFn ∘ fields)) mem) :
    ∀ i (hi : i < rows.length), directFieldsAt mem (base + n * i) (fields rows[i]) := by
  induction rows generalizing base with
  | nil => simp
  | cons row tail ih =>
    rw [List.flatMap_cons, Block.holdsList_append_iff, Function.comp_apply, List.length_ofFn] at h
    obtain ⟨hHead, hTail⟩ := h
    intro i hi k
    cases i with
    | zero =>
      have hk : k.val < (List.ofFn (fields row)).length := by simp [k.isLt]
      have hh := hHead.get k.val hk
      change mem (base + k.val) = (List.ofFn (fields row))[k.val] at hh
      rw [List.getElem_ofFn] at hh
      simpa only [directFieldsAt, Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] using hh
    | succ i =>
      have hf := ih hTail i (by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hi) k
      simpa only [Nat.mul_succ, Nat.add_right_comm base, ← Nat.add_assoc, List.getElem_cons_succ]
        using hf

private theorem direct_narrow_entry_words (row : EntryLevel) :
    List.ofFn row.record = row.words := by
  simp [List.ofFn_succ, EntryLevel.record, EntryLevel.words]

private theorem direct_root_entry_words {W j : ℕ} (row : DecodedNode) (side : Bool)
    (hWidth : Fits W (lagrangeWidth (j + 1))) :
    let rows := entryChildLevel j row side :: row.lowerings.map (entryLoweringLevel j)
    rows.flatMap (List.ofFn ∘ directWideEntryLevelWords W ∘ EntryLevel.record) =
      directEntryRootLevels W j row side := by
  have hShift : Fits W (cyclePosition (lagrangeWidth j) row.pivot side.toNat 0) := by
    apply hWidth.of_le
    rw [lagrangeWidth_successor]
    exact (Nat.mod_lt _ (by omega)).le
  have hChild : List.ofFn (directWideEntryLevelWords W (entryChildLevel j row side).record) =
      (entryChildLevel j row side).words ++ [0, 0] := by
    simp [List.ofFn_succ, directWideEntryLevelWords, entryChildLevel, EntryLevel.record, EntryLevel.words,
      Nat.mod_eq_of_lt hWidth, Nat.mod_eq_of_lt hShift, Nat.div_eq_of_lt hWidth, Nat.div_eq_of_lt hShift]
  simp only [List.flatMap_cons, Function.comp_apply, List.flatMap_map, hChild, directEntryRootLevels]
  congr 1

/-- The selected branch has six-word descriptors below the root and eight-word root descriptors. -/
private noncomputable def directEntryTraversalLayout (b d : ℕ) (row : DecodedNode) (left right : DecodedPath)
    (ν : Fin (2 ^ (d + 1))) (ws : TwoSummaryWorkspace) (streamWords : ℕ) :
    DirectEntryTraversalLayout :=
  let branch := splitTerminalIndex d ν
  { top := b + d + 1
    child := (entryBranchLevels b d (if branch.1 then right else left) branch.2).map EntryLevel.record
    root := (entryChildLevel (b + d) row branch.1 :: row.lowerings.map (entryLoweringLevel (b + d))).map
      EntryLevel.record
    descriptorBase := ws.descriptors
    frameBase := ws.frames
    streamBase := ws.stream
    streamSpace := streamWords }

private theorem directEntryTraversalLayout_rows (b d : ℕ) (row : DecodedNode) (left right : DecodedPath)
    (ν : Fin (2 ^ (d + 1))) (ws : TwoSummaryWorkspace) (streamWords : ℕ) :
    (directEntryTraversalLayout b d row left right ν ws streamWords).rows =
      (entryBranchLevels b (d + 1) (.node row left right) ν).map EntryLevel.record := by
  simp only [directEntryTraversalLayout, DirectEntryTraversalLayout.rows, entryBranchLevels, List.map_append]

open private entry_level_count_eq from DesignPIR.Lib.SummariesAlt.EntryInterpreter

/-- The staged canonical branch meets the traversal's cursor, frame and stream bounds. -/
private theorem directEntryTraversalLayout_valid {W L b d treeWords streamWords : ℕ} {ws : TwoSummaryWorkspace}
    {row : DecodedNode} {left right : DecodedPath} {ν : Fin (2 ^ (d + 1))}
    (hShape : EntryPathShape b (d + 1) (.node row left right))
    (hBits : b + d + 1 + 1 < W) (hWidth : lagrangeWidth (b + d + 1) ≤ 2 * W)
    (hBounds : DirectGeneratorBounds W L (b + d + 1) b treeWords streamWords ws) :
    (directEntryTraversalLayout b d row left right ν ws streamWords).Valid W L := by
  let layout := directEntryTraversalLayout b d row left right ν ws streamWords
  let D := directEntryDescriptorWords b (b + d + 1 - b)
  let F := directEntryFrameWords b (b + d + 1 - b)
  have hDepth : b + d + 1 - b = d + 1 := by omega
  have hRows : layout.rows.length = entryLevelCount b (d + 1) := by
    rw [directEntryTraversalLayout_rows, List.length_map, entry_branch_levels_length hShape]
  have hChildRows : layout.child.length = entryLevelCount b d := by
    change ((entryBranchLevels b d _ _).map EntryLevel.record).length = _
    rw [List.length_map]
    apply entry_branch_levels_length
    split
    · exact hShape.2.2.2
    · exact hShape.2.2.1
  have hRootRows : layout.root.length = b + d + 1 := by
    change ((entryChildLevel (b + d) row _ :: row.lowerings.map (entryLoweringLevel (b + d))).map
      EntryLevel.record).length = _
    simp only [List.length_map, List.length_cons, hShape.1]
  have hDesc : layout.descriptorEnd = ws.descriptors + D := by
    unfold DirectEntryTraversalLayout.descriptorEnd DirectEntryTraversalLayout.childEnd D
    rw [hChildRows, hRootRows, hDepth, directEntryDescriptorWords, Nat.add_assoc]
    rfl
  have hFrame : layout.frameWords = F := by
    unfold DirectEntryTraversalLayout.frameWords F directEntryFrameWords
    rw [hRows, hDepth]
  have hSlots : Fits W (2 * layout.rows.length + 2) := by
    rw [hRows, entry_level_count_eq]
    apply hBounds.numeric.scalar.of_le
    have hLower := (loweringCount_le b (d + 1)).trans (Nat.div_le_self _ _)
    change 2 * ((d + 1) + loweringCount b (d + 1)) + 2 ≤ 12 * (b + d + 1 + 1) ^ 2 + 32
    rw [← Nat.add_assoc b d 1] at hLower
    nlinarith only [hLower, Nat.zero_le b, Nat.zero_le d]
  refine
    { wordWidth := hBits
      maskWidth := hWidth
      slots := hSlots
      descriptorFit := hDesc.symm ▸ hBounds.descriptorsFit
      frameFit := ?_
      streamFit := hBounds.streamFits
      descriptorBelow := hDesc.symm ▸ hBounds.descriptorsBelow
      frameBelow := ?_
      streamBelow := hBounds.streamBelow
      descriptorFrame := Or.inl ?_
      descriptorStream := Or.inl ?_
      frameStream := Or.inl ?_ }
  · rw [hFrame]
    exact hBounds.framesFit
  · rw [hFrame]
    exact hBounds.framesBelow
  · change ws.descriptors + (layout.descriptorEnd - ws.descriptors) ≤ ws.frames
    rw [hDesc, Nat.add_sub_cancel_left]
    exact hBounds.descriptorsEnd
  · change ws.descriptors + (layout.descriptorEnd - ws.descriptors) ≤ ws.stream
    rw [hDesc, Nat.add_sub_cancel_left]
    exact hBounds.descriptorsEnd.trans (hBounds.framesEnd.trans' (Nat.le_add_right ..))
  · rw [hFrame]
    exact hBounds.framesEnd

set_option maxHeartbeats 700000 in
/-- Prepare both physical descriptor blocks and preserve the traversal's inputs. -/
private theorem direct_entry_stage_exec {W L b d streamWords : ℕ} {ws : TwoSummaryWorkspace}
    {stage : TruncationStage (b + d)} {earlier : TruncationStages b d}
    {ρ : Fin stage.childLabels.count} {left right : TruncationTrace b d earlier}
    {ν : Fin (2 ^ (d + 1))} {x : Data 64}
    (hStages : TruncationStages.Valid (d + 1) (stage, earlier))
    (hTrace : TruncationTrace.Valid (d + 1) (stages := (stage, earlier)) (ρ, left, right))
    (hBits : b + d + 1 + 1 < W) (hChild : lagrangeWidth (b + d) ≤ W)
    (hDegree : stageFieldDegree (b + d + 1) ≤ W)
    (hBottom : x.regs 0 = b) (hTop : x.regs 1 = b + d + 1) (hOrdinal : x.regs 2 = ν.val)
    (hTree : x.regs 4 = ws.tree) (hMod : x.regs 5 = ws.moduli) (hDest : x.regs 6 = ws.descriptors)
    (hMem : DirectGeneratorMemory ws
      (.node (decodedNodeOfTrace stage ρ) (decodedPathOfTrace d left) (decodedPathOfTrace d right))
      W (b + d + 1) x.mem)
    (hBounds : DirectGeneratorBounds W L (b + d + 1) b
      (wideRootWorkspaceWords W
        (.node (decodedNodeOfTrace stage ρ) (decodedPathOfTrace d left) (decodedPathOfTrace d right))).length
      streamWords ws) :
    let layout := directEntryTraversalLayout b d (decodedNodeOfTrace stage ρ)
      (decodedPathOfTrace d left) (decodedPathOfTrace d right) ν ws streamWords
    ∃ y, ExecBounded W L (.seq directEntryConstantsCode directEntryLevelsCode) x y
      (8 + directEntryLevelsTime b d) ∧
      y.regs 55 = layout.childEnd ∧ y.regs 10 = layout.descriptorEnd ∧
      layout.Staged W y.mem ∧ FrameWords x y ws.descriptors (directEntryLevelWords b d) ∧
      (∀ i : Fin 64, i.val < 9 → y.regs i = x.regs i) ∧ DirectEntryConstants y := by
  let row := decodedNodeOfTrace stage ρ
  let lt := decodedPathOfTrace d left
  let rt := decodedPathOfTrace d right
  let branch := splitTerminalIndex d ν
  let layout := directEntryTraversalLayout b d row lt rt ν ws streamWords
  obtain ⟨a, ha, haMem, haRegs, haConst, haTraversal⟩ := direct_entry_constants_exec
    (L := L) (x := x) hBounds.numeric
  have haDest := (haRegs 6 (by decide)).trans hDest
  have hCall := directEntryLevelsCall_of_trace (ν := ν) (x := a) hStages hTrace hChild hDegree
    ((haRegs 0 (by decide)).trans hBottom) ((haRegs 1 (by decide)).trans hTop)
    ((haRegs 2 (by decide)).trans hOrdinal) ((haRegs 4 (by decide)).trans hTree)
    ((haRegs 5 (by decide)).trans hMod) haDest haConst haTraversal.eight (haMem.symm ▸ hMem) hBounds
  obtain ⟨y, hy, hyChildEnd, hyEnd, hyChild, hyRoot, hyMem, hyRegs⟩ := direct_entry_levels_execBounded hCall
  have hChildValues : ∀ v ∈ (if branch.1 then rt else lt).workspaceWords, Fits W v := hCall.child_fit
  have hChildLen : layout.child.length = entryLevelCount b d := by
    change ((entryBranchLevels b d (if branch.1 then rt else lt) branch.2).map EntryLevel.record).length = _
    rw [List.length_map]
    apply entry_branch_levels_length
    split
    · exact hCall.shape.2.2.2
    · exact hCall.shape.2.2.1
  have hChildEnd : a.regs 6 + directEntryChildWords b d = layout.childEnd := by
    unfold DirectEntryTraversalLayout.childEnd directEntryChildWords
    rw [haDest, hChildLen]
    rfl
  have hRootLen : layout.root.length = b + d + 1 := by
    change ((entryChildLevel (b + d) row branch.1 :: row.lowerings.map (entryLoweringLevel (b + d))).map
      EntryLevel.record).length = _
    simp only [List.length_map, List.length_cons, row, decodedNodeOfTrace_lowering_count]
  have hEnd : a.regs 6 + directEntryLevelWords b d = layout.descriptorEnd := by
    unfold directEntryLevelWords directEntryRootWords DirectEntryTraversalLayout.descriptorEnd
    rw [hRootLen, ← hChildEnd, Nat.add_assoc (a.regs 6)]
  have hRootWidth : Fits W (lagrangeWidth (b + d + 1)) :=
    (Nat.sub_lt (Nat.two_pow_pos _) (by decide : 0 < 1)).trans_le
      (Nat.pow_le_pow_right two_pos hBits.le)
  have hChildAt : Block.HoldsList ws.descriptors (layout.child.flatMap (List.ofFn ∘ id)) y.mem := by
    simpa only [layout, directEntryTraversalLayout, List.flatMap_map, Function.comp_def, id_eq,
      direct_narrow_entry_words, haDest] using hyChild
  have hRootAt : Block.HoldsList layout.childEnd
      (layout.root.flatMap (List.ofFn ∘ directWideEntryLevelWords W)) y.mem := by
    rw [← hChildEnd]
    change Block.HoldsList _ (((entryChildLevel (b + d) row branch.1 ::
      row.lowerings.map (entryLoweringLevel (b + d))).map EntryLevel.record).flatMap
      (List.ofFn ∘ directWideEntryLevelWords W)) _
    rw [List.flatMap_map]
    change Block.HoldsList _ ((entryChildLevel (b + d) row branch.1 ::
      row.lowerings.map (entryLoweringLevel (b + d))).flatMap
      (List.ofFn ∘ directWideEntryLevelWords W ∘ EntryLevel.record)) _
    rw [direct_root_entry_words row branch.1 hRootWidth]
    exact hyRoot
  refine ⟨y, ha.seq hy, hyChildEnd.trans hChildEnd, hyEnd.trans hEnd,
    ⟨directFieldsAt_of_flatMap id hChildAt, ?_, directFieldsAt_of_flatMap (directWideEntryLevelWords W) hRootAt⟩,
    ?_, fun i hi => (hyRegs i (Or.inl (by omega))).trans (haRegs i hi), ?_⟩
  · intro record hRecord
    obtain ⟨level, hLevel, rfl⟩ := List.mem_map.mp hRecord
    exact direct_branch_mask_fields_fit hChild branch.2 hChildValues level hLevel
  · intro k hk
    exact (hyMem k (haDest.symm ▸ hk)).trans (congrFun haMem k)
  · refine ⟨(hyRegs _ (by decide)).trans haTraversal.one,
      (hyRegs _ (by decide)).trans haTraversal.zero, (hyRegs _ (by decide)).trans haTraversal.two,
      (hyRegs _ (by decide)).trans haTraversal.four, (hyRegs _ (by decide)).trans haTraversal.six,
      (hyRegs _ (by decide)).trans haTraversal.eight⟩

/-- Stage the selected path before running the summary generator's traversal. -/
def directEntryStageCode : Code Basis.standard 64 :=
  .seq directEntryConstantsCode directEntryLevelsCode

/-- Every positive-depth canonical trace supplies the staged traversal layout, the
matching logical rows, and a frame for the descriptor writes. -/
theorem direct_entry_stage_of_trace {W L b depth streamWords : ℕ} {ws : TwoSummaryWorkspace}
    {stages : TruncationStages b depth} {x : Data 64}
    (trace : TruncationTrace b depth stages) (ν : Fin (2 ^ depth)) (hDepth : 0 < depth)
    (hStages : TruncationStages.Valid depth stages) (hTrace : TruncationTrace.Valid depth trace)
    (hBits : b + depth + 1 < W) (hWidth : lagrangeWidth (b + depth) ≤ 2 * W)
    (hChild : lagrangeWidth (b + (depth - 1)) ≤ W) (hDegree : stageFieldDegree (b + depth) ≤ W)
    (hBottom : x.regs 0 = b) (hTop : x.regs 1 = b + depth) (hOrdinal : x.regs 2 = ν.val)
    (hTree : x.regs 4 = ws.tree) (hMod : x.regs 5 = ws.moduli) (hDest : x.regs 6 = ws.descriptors)
    (hMem : DirectGeneratorMemory ws (decodedPathOfTrace depth trace) W (b + depth) x.mem)
    (hBounds : DirectGeneratorBounds W L (b + depth) b
      (wideRootWorkspaceWords W (decodedPathOfTrace depth trace)).length streamWords ws) :
    ∃ (layout : DirectEntryTraversalLayout) (y : Data 64),
      ExecBounded W L directEntryStageCode x y (8 + directEntryLevelsTime b (depth - 1)) ∧
      layout.Valid W L ∧ layout.Staged W y.mem ∧ layout.top = b + depth ∧
      layout.rows = (entryBranchLevels b depth (decodedPathOfTrace depth trace) ν).map EntryLevel.record ∧
      layout.descriptorBase = ws.descriptors ∧ layout.frameBase = ws.frames ∧
      layout.frameWords = directEntryFrameWords b depth ∧
      layout.streamBase = ws.stream ∧ layout.streamSpace = streamWords ∧
      y.regs 55 = layout.childEnd ∧ y.regs 10 = layout.descriptorEnd ∧
      FrameWords x y ws.descriptors (directEntryDescriptorWords b depth) ∧
      (∀ i : Fin 64, i.val < 9 → y.regs i = x.regs i) ∧ DirectEntryConstants y := by
  cases depth with
  | zero => omega
  | succ d =>
    rcases stages with ⟨stage, earlier⟩
    rcases trace with ⟨ρ, left, right⟩
    let row := decodedNodeOfTrace stage ρ
    let lt := decodedPathOfTrace d left
    let rt := decodedPathOfTrace d right
    let layout := directEntryTraversalLayout b d row lt rt ν ws streamWords
    have hShape : EntryPathShape b (d + 1) (.node row lt rt) :=
      entry_path_shape_of_trace (d + 1) (stages := (stage, earlier)) (ρ, left, right)
    have hRows := directEntryTraversalLayout_rows b d row lt rt ν ws streamWords
    have hFrameWords : layout.frameWords = directEntryFrameWords b (d + 1) := by
      unfold DirectEntryTraversalLayout.frameWords directEntryFrameWords
      rw [hRows, List.length_map, entry_branch_levels_length hShape]
    have hValid : layout.Valid W L := directEntryTraversalLayout_valid hShape hBits hWidth hBounds
    obtain ⟨y, hy, hyChild, hyEnd, hyStaged, hyFrame, hyRegs, hyConst⟩ :=
      direct_entry_stage_exec hStages hTrace hBits hChild hDegree hBottom hTop hOrdinal
        hTree hMod hDest hMem hBounds
    refine ⟨layout, y, hy, hValid, hyStaged, rfl, hRows, rfl, rfl, hFrameWords, rfl, rfl,
      hyChild, hyEnd, ?_, hyRegs, hyConst⟩
    rw [← directEntryLevelWords_eq]
    exact hyFrame

end DesignPIR.Lib.RTwoTime
