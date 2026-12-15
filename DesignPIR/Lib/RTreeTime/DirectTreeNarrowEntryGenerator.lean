import DesignPIR.Lib.RTreeTime.DirectTreeEntryGenerator

/-! Generate TREE entry streams for narrow descendant paths. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM RAddr RTwoTime Summaries SummariesAlt Tables TwoServers

private theorem narrowDescriptorWords_le (bottom depth : ℕ) :
    6 * entryLevelCount bottom depth ≤ directEntryDescriptorWords bottom depth := by
  cases depth with
  | zero => rfl
  | succ d =>
    simp only [entryLevelCount, directEntryDescriptorWords]
    omega

private theorem narrowFrameWords_le (bottom depth : ℕ) :
    6 * (entryLevelCount bottom depth + 1) ≤ directEntryFrameWords bottom depth := by
  unfold directEntryFrameWords
  omega

set_option maxHeartbeats 700000 in
/-- A descendant whose masks fit a word emits the direct stream using the original
entry generator and the narrow prefix of each declared workspace interval. -/
theorem direct_tree_narrow_entry_generator_execBounded {W L j jStar tree modBase : ℕ}
    {labels : TruncationLabels j jStar} (construction : TruncationConstruction labels)
    (hc : construction.Valid) (η : Fin labels.count) (ν : Fin (truncationBlocks j jStar))
    (u : Finset (Fin (lagrangeWidth jStar))) {ws : SelectorUnitEntryWorkspace} {x : Data 64}
    (hInput : DirectTreeEntryInput j jStar ν.val (entryMask u) tree modBase ws x)
    (hWs : ws = directSelectorUnitWorkspace j jStar ws.descriptors ws.frames ws.stream ws.streamWords)
    (hWidth : lagrangeWidth j < W) (hDegree : stageFieldDegree j ≤ W)
    (hSource : Block.HoldsList tree
      (decodedPathOfTrace (j - jStar) (construction.label η).val).workspaceWords x.mem)
    (hModuli : EntryModuliAt modBase j x.mem)
    (hBounds : DirectGeneratorBounds W L j jStar
      (nodeWorkspaceWords jStar (j - jStar)) ws.streamWords (directTreeEntryWorkspace tree modBase ws))
    (hSpace : 8 * (entryStream (pathEntryPlan construction η ν u) 0).length ≤ ws.streamWords) :
    ∃ y, ExecBounded W L directEntryGeneratorNarrowCode x y (entryGeneratorCost jStar (j - jStar)) ∧
      DirectSelectorUnitGenerated W L ws (entryStream (pathEntryPlan construction η ν u) 0) x y := by
  let depth := j - jStar
  let descriptorWords := 6 * entryLevelCount jStar depth
  let frameWords := 6 * (entryLevelCount jStar depth + 1)
  let stream := entryStream (pathEntryPlan construction η ν u) 0
  have hStage := construction.stage_eq
  have hDesc := narrowDescriptorWords_le jStar depth
  have hFrame := narrowFrameWords_le jStar depth
  have hDescLe : descriptorWords ≤ ws.descriptorWords :=
    (congrArg SelectorUnitEntryWorkspace.descriptorWords hWs).symm ▸ hDesc
  have hFrameLe : frameWords ≤ ws.frameWords :=
    (congrArg SelectorUnitEntryWorkspace.frameWords hWs).symm ▸ hFrame
  have hDF : ws.descriptors + descriptorWords ≤ ws.frames :=
    (Nat.add_le_add_left hDesc _).trans hBounds.descriptorsEnd
  have hFS : ws.frames + frameWords ≤ ws.stream :=
    (Nat.add_le_add_left hFrame _).trans hBounds.framesEnd
  have hDS : ws.descriptors + descriptorWords ≤ ws.stream := by omega
  have hScratchEnd : ws.descriptors + descriptorWords ≤
      ws.descriptors + (ws.stream + ws.streamWords - ws.descriptors) := by omega
  have hDT : DisjointWords ws.descriptors descriptorWords tree (nodeWorkspaceWords jStar depth) := by
    have hSep := hBounds.scratchTree
    change DisjointWords ws.descriptors (ws.stream + ws.streamWords - ws.descriptors)
      tree (nodeWorkspaceWords jStar depth) at hSep
    unfold DisjointWords at hSep ⊢
    omega
  have hDM : DisjointWords ws.descriptors descriptorWords modBase (j + 1) := by
    have hSep := hBounds.scratchModuli
    change DisjointWords ws.descriptors (ws.stream + ws.streamWords - ws.descriptors) modBase (j + 1) at hSep
    unfold DisjointWords at hSep ⊢
    omega
  have hValues := entry_decoded_path_words_fit (W := W) depth (construction.label η).val
    (by rw [hStage]; exact hWidth.le) (by rwa [hStage])
  have hDescFit : Fits W (ws.descriptors + descriptorWords) :=
    hBounds.descriptorsFit.of_le (Nat.add_le_add_left hDesc _)
  have hFramesFit : Fits W (ws.frames + frameWords) :=
    hBounds.framesFit.of_le (Nat.add_le_add_left hFrame _)
  have hExec := entry_generator_code_execBounded (W := W) (L := L) (x.comap (Fin.castAdd 14)) construction hc η ν u
    hInput.bottom_reg (hInput.top_reg.trans hStage.symm) hInput.ordinal_reg hInput.mask_reg
    hInput.tree_reg hInput.moduli_reg hInput.descriptors_reg hInput.frames_reg hInput.stream_reg
    (hStage.symm ▸ hBounds.numeric) (hStage.symm ▸ hWidth) hSource (hStage.symm ▸ hModuli) hValues
    hBounds.treeFits (by rw [Nat.add_assoc, hStage]; exact hBounds.moduliFit)
    hDescFit hFramesFit hBounds.streamFits hDT
    (by rw [hStage]; exact hDM) (Or.inl hDF) (Or.inl hDS) (Or.inl hFS)
    hBounds.treeBelow (by rw [Nat.add_assoc modBase, hStage]; exact hBounds.moduliBelow)
    ((Nat.add_le_add_left hDesc _).trans hBounds.descriptorsBelow)
    ((Nat.add_le_add_left hFrame _).trans hBounds.framesBelow) hBounds.streamBelow hSpace
  have hPost : ∃ a, ExecBounded W L entryGeneratorCode (x.comap (Fin.castAdd 14)) a
      (entryGeneratorCost jStar depth) ∧
      a.regs 9 = ws.stream + 8 * stream.length ∧ EntryStreamAt a ws.stream stream ∧
      (∀ i : Fin 50, i.val < 9 → a.regs i = (x.comap (Fin.castAdd 14)).regs i) ∧
      SelectorUnitEntryGenFrame ws (x.comap (Fin.castAdd 14)) a := by
    obtain ⟨a, ha, haEnd, haStream, haMem⟩ := hExec
    refine ⟨a, ha, haEnd, haStream, fun i hi => ha.regs_eq (entry_generator_code_preserves_input i hi), ?_⟩
    intro p hpD hpF hpS
    apply haMem p _ _ hpS
    · change OutsideWords ws.descriptors descriptorWords p
      unfold OutsideWords at hpD ⊢
      omega
    · change OutsideWords ws.frames frameWords p
      unfold OutsideWords at hpF ⊢
      omega
  obtain ⟨y, hy, ⟨hyEnd, hyStream, hyRegs, hyMem⟩, _⟩ :=
    TreeMain.execBounded_rename_post (Fin.castAdd_injective 50 14) hPost
  have hStreamEnd : ws.stream + 8 * stream.length ≤ ws.stream + ws.streamWords :=
    Nat.add_le_add_left hSpace _
  have hyNarrow := direct_entry_stream_of_narrow hyStream (hStage.symm ▸ hWidth.le)
  refine ⟨y, hy, hyEnd, hBounds.streamFits.of_le hStreamEnd, hStreamEnd.trans hBounds.streamBelow,
    hyNarrow.of_mem_eq rfl, ?_, hyMem⟩
  intro i hi
  let k : Fin 50 := ⟨i.val, by omega⟩
  have he : k.castAdd 14 = i := Fin.ext rfl
  have hk := hyRegs k hi
  change y.regs (k.castAdd 14) = x.regs (k.castAdd 14) at hk
  rwa [he] at hk

/-- The one-word descendant generator runs within the cubic stage allowance. -/
theorem direct_tree_narrow_entry_time_le {j jStar : ℕ} (hJ : 1 ≤ j) (hStage : jStar ≤ j) :
    entryGeneratorCost jStar (j - jStar) ≤ 2 ^ (18 * j ^ 3) :=
  twoSummary_generator_cost_le hJ hStage

end DesignPIR.Lib.RTreeTime
