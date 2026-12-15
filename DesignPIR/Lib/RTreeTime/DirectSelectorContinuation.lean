import DesignPIR.Lib.RTreeTime.DirectFinalCoordinateEval
import DesignPIR.Lib.RTreeTime.DirectSelectorStagePrepare
import DesignPIR.Lib.RTreeTime.DirectSelectorStageFinish
import DesignPIR.Lib.RTreeTime.DirectSelectorAncestorFit
import DesignPIR.Lib.RTreeTime.DirectSelectorFullStageAdmission
import DesignPIR.Lib.RTreeTime.DirectRootSummaryInit
import DesignPIR.Lib.RTreeTime.DirectSelectorUnitReady
import DesignPIR.Lib.TreeServers.LeafPreparationComposition

/-! Assemble exact direct selector stages from the retained component and the native factor calls. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM Finset RamKit RAddr RTimingFacts RTwoTime Summaries SummariesAlt
  Tables TreeBuild TreeClient TreeMain TreeServers TwoServers

set_option autoImplicit false
open private split_high_fits from DesignPIR.Lib.RTreeTime.DirectRootSummaryInit
open private expanded_shared_word_lt from DesignPIR.Lib.TwoServers.SharedCode

/-- The fixed provider family depends on the cutoff and the selected leaf depth. -/
noncomputable def directConcreteSelectorStages (jStar level : ℕ) : DirectSelectorStages :=
  directNativeSelectorStages jStar (directSelectorFullStagePrepareCode jStar (level + 1))
    directFinalSummaryGeneratorCode

/-- Time for the complete native prelude at the current ancestor. -/
abbrev directConcreteSelectorPrepTime (J jStar : ℕ) : ℕ → ℕ :=
  directSelectorFullStagePrepareTime J jStar

/-- Charge each selected factor for its matching-term calls to the preceding exact provider. -/
noncomputable def directConcreteSelectorRowTime (n jStar : ℕ) : ℕ → ℕ
  | 0 =>
    let J := firstTreeStage n
    directStageFactorRowTime J jStar 0 (targetLength J jStar 1)
      (directFinalSummaryGeneratorTime J jStar 0) (wideCanonicalRootSelectorTime n jStar)
  | d + 1 =>
    let J := firstTreeStage n
    let j := J - (d + 1) * jStar
    let cost := directSelectorStageTime n J jStar (directConcreteSelectorPrepTime J jStar)
      (fun _ => directConcreteSelectorRowTime n jStar d) (d + 1)
    directStageFactorRowTime j jStar (d + 1) (targetLength J jStar (d + 2))
      (directFinalSummaryGeneratorTime j jStar (d + 1)) cost

set_option maxHeartbeats 1600000 in
/-- A factor row calls the same bounded provider whose time appears in the stage recurrence. -/
theorem direct_concrete_selector_row_time (n jStar d : ℕ) :
    let J := firstTreeStage n
    let j := J - d * jStar
    directConcreteSelectorRowTime n jStar d =
      directStageFactorRowTime j jStar d (targetLength J jStar (d + 1))
        (directFinalSummaryGeneratorTime j jStar d)
        (directSelectorStageTime n J jStar (directConcreteSelectorPrepTime J jStar)
          (directConcreteSelectorRowTime n jStar) d) := by
  cases d <;> simp only [directConcreteSelectorRowTime, directSelectorStageTime, Nat.zero_mul, Nat.sub_zero, Nat.zero_add]

/-- The native preparation preserves the seven-word provider header. -/
theorem direct_concrete_selector_prepare_preserves_global (jStar level d : ℕ) (i : Fin 7) :
    ((directConcreteSelectorStages jStar level).prepare d).Preserves
      ((recursiveSelectorProviderSlots 7 (d + 1)).global i) :=
  direct_selector_full_stage_prepare_preserves_global jStar (level + 1) d i

set_option maxHeartbeats 1200000 in
/-- The caller's native record pointer or low root limb survives the provider code. -/
theorem direct_concrete_selector_preserves_record (jStar level d : ℕ) :
    ((directConcreteSelectorStages jStar level).code d).Preserves (directFinalProviderRecordReg d) := by
  cases d with
  | zero => exact (directConcreteSelectorStages jStar level).code_preserves_root_record
  | succ d =>
    exact (directConcreteSelectorStages jStar level).code_preserves_descendant_record d
      (direct_selector_full_stage_prepare_preserves_record jStar (level + 1) d)

/-- The canonical padding letter is the zero word at every depth. -/
theorem canonical_task_ancestry_diamond_word {n J jStar d j : ℕ}
    {cfg : Configuration jStar} {v : TaskAt n J jStar d j}
    (hv : CanonicalTaskAncestry cfg v) : (v.letterCoord v.diamond).val = 0 := by
  induction hv with
  | root => rfl
  | @child J d j v hj hv ih =>
    change (childLetterCoord (jStar := jStar) v.letterCoord (fun _ => v.diamond)).val = 0
    simp [childLetterCoord_val, ih]

private theorem direct_continuation_scalar_address {J jStar j H stride d level : ℕ}
    (hd : d < level) (hj : j ≤ J) (hRows : level * truncationBlocks J jStar ≤ stride)
    (ν : Fin (truncationBlocks j jStar)) :
    selectorScalarAddress H stride J jStar d 0 + ν.val < H + 3 * stride := by
  have hBlocks : truncationBlocks j jStar ≤ truncationBlocks J jStar :=
    Nat.pow_le_pow_right two_pos (Nat.sub_le_sub_right hj _)
  have hEnd := (Nat.mul_le_mul_right (truncationBlocks J jStar) (Nat.succ_le_of_lt hd)).trans hRows
  rw [Nat.succ_mul] at hEnd
  have hν := ν.isLt.trans_le hBlocks
  unfold selectorScalarAddress
  omega

private theorem direct_continuation_moduli_end {H J jStar count stride : ℕ}
    (hWork : prepComponentWorkspaceEnd H J jStar count ≤ H + stride) :
    prepComponentModuliBase H J jStar count ≤ H + stride := by
  have hEnd : prepComponentModuliBase H J jStar count ≤ prepComponentWorkspaceEnd H J jStar count := by
    unfold prepComponentWorkspaceEnd prepComponentScalarBase
    omega
  exact hEnd.trans hWork

private theorem direct_continuation_retained_frame {n J jStar j H level slot W stride : ℕ}
    {tower : Legacy.Statements.lem_tower} {trunc : Legacy.Statements.prop_truncation} {hStar : 1 ≤ jStar}
    {i : Fin (level + 1)} {v : TaskAt n J jStar i.val j} {hj : jStar < j}
    {p : TabulationPair v.Alphabet ((configuration tower trunc hStar).stage j hj).labels}
    {memory after : ℕ → ℕ}
    (hRow : DirectSelectorRetainedRow (H := H) (slot := slot) W tower trunc hStar i v hj p memory)
    (hJ : i.val = 0 → 3 ≤ J) (hWork : prepComponentWorkspaceEnd H J jStar (level + 1) ≤ H + stride)
    (hMem : ∀ a < H + stride, after a = memory a) :
    DirectSelectorRetainedRow (H := H) (slot := slot) W tower trunc hStar i v hj p after := by
  let M := prepComponentModuliBase H J jStar (level + 1)
  have hMod := direct_continuation_moduli_end hWork
  have hHeader : prepComponentHeaderBase H (level + 1) + 5 * i.val + 5 ≤ M := by
    unfold M prepComponentHeaderBase prepComponentModuliBase prepComponentCandidateBase prepComponentPathBase
    have := i.isLt
    omega
  let stage := certifiedStage trunc hStar hj
  let t := stage.trace.label p.1
  have hShape := geometryWorkspace_decodedPathOfTrace stage.trace_valid.1 t.val t.property
  by_cases hz : i.val = 0
  · have hStage := v.stage_eq
    rw [hz, Nat.zero_mul, Nat.sub_zero] at hStage
    subst j
    have hNext : prepComponentCandidateBase H J jStar (level + 1) 1 ≤ M := by
      unfold M prepComponentModuliBase prepComponentCandidateBase
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_pos level)) _
    rw [DirectSelectorRetainedRow, ite_eq_left hz] at hRow ⊢
    refine hRow.frame hShape hj (hJ hz) (fun a _ ha => hMem a (ha.trans_le (hNext.trans hMod))) ?_
    intro a _ ha
    exact hMem a (ha.trans_le (by rw [hz, Nat.mul_zero, Nat.add_zero] at hHeader; exact hHeader.trans hMod))
  · have hjTop : j ≤ J := v.stage_eq.le.trans (Nat.sub_le ..)
    obtain ⟨hPre, hGeom⟩ := canonical_prep_path_ends_before_moduli (H := H) i hjTop hj.le
    rw [DirectSelectorRetainedRow, ite_eq_right hz] at hRow ⊢
    refine ⟨hRow.1.frame ?_, hRow.2.1.frame ?_, hRow.2.2.frame ?_⟩
    · intro a _ ha
      change a < _ + (decodedPathOfTrace (j - jStar) t.val).workspaceWords.length at ha
      rw [hShape.length_words] at ha
      exact hMem a (ha.trans_le (hPre.trans hMod))
    · intro a _ ha
      change a < _ + ((decodedPathOfTrace (j - jStar) t.val).geometryWords jStar).length at ha
      rw [hShape.geometry_length] at ha
      exact hMem a (ha.trans_le (hGeom.trans hMod))
    · intro a _ ha
      exact hMem a (ha.trans_le (hHeader.trans hMod))


private theorem direct_continuation_lift_input
    {n J jStar d j H level slot W L stride termSource : ℕ}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (v : TaskAt n J jStar d j) (hj : jStar < j)
    (p : TabulationPair v.Alphabet ((configuration tower trunc hStar).stage j hj).labels)
    (hd : d < level) (ν : Fin (truncationBlocks j jStar)) (σ : Fin (lagrangeWidth jStar) → v.Alphabet)
    {memory : ℕ → ℕ} {x : Data (DirectStageFactorSize d)}
    (hv : CanonicalTaskAncestry (configuration tower trunc hStar) v)
    (hDigit : ((configuration tower trunc hStar).pairCoord hj v.letterCoord p).val =
      componentPairDigit J jStar (level + 1) slot (⟨d, by omega⟩ : Fin (level + 1)))
    (hRow : DirectSelectorRetainedRow (H := H) (slot := slot) W tower trunc hStar (⟨d, by omega⟩ : Fin (level + 1)) v hj p memory)
    (hComponent : memory (H + 6 * d + 5) =
      componentRow J jStar d (componentPairDigit J jStar (level + 1) slot (⟨d, by omega⟩ : Fin (level + 1))) 5)
    (hb : DirectSelectorAncestorFit W J jStar d j stride)
    (hFit : Fits W (canonicalSelectorSlice H stride (d + 1) 10 + lagrangeWidth j))
    (hBound : canonicalSelectorSlice H stride (d + 1) 10 + lagrangeWidth j ≤ L)
    (hGeometry : prepComponentGeometryBase H J jStar (level + 1) d + truncationBlocks j jStar +
      truncationBlocks j jStar * lagrangeWidth jStar ≤ canonicalSelectorProviderBase H stride)
    (hx : DirectSelectorStageFactorReady W H J jStar (level + 1) d stride termSource memory x) :
    let labels := ((configuration tower trunc hStar).stage j hj).labels
    DirectStageFactorLiftInput (W := W) (L := L) (base := canonicalSelectorSlice H stride (d + 1) 10)
      (geom := terminalSelectorPositionBase (prepComponentGeometryBase H J jStar (level + 1) d) j jStar ν.val)
      ((labels.path p.1).terminalEmbedding ν) (labels.path p.1).sharedPositions
      (m := (depirLevelBounds J jStar d).alphabetLog) d v.letterCoord p.2 σ x := by
  dsimp only
  let cfg := configuration tower trunc hStar
  let stage := certifiedStage trunc hStar hj
  let path := decodedPathOfTrace (j - jStar) (stage.trace.label p.1).val
  let shared := (cfg.stage j hj).labels.path p.1 |>.sharedPositions
  have hMask : path.sharedMask = recordPositionMask shared :=
    ((decodedPathOfLabel_geometry stage.trace stage.trace_valid p.1).2.1).trans
      (finset_position_mask_eq_record_position_mask _)
  have hPacked := (canonicalComponentPair_split v tower trunc hStar hj p).2
  rw [hDigit, shared_word_code_eq_digits,
    TwoBuild.listCode_binaryDigits_of_lt (packedSharedCode v.letterCoord _ p.2).isLt] at hPacked
  cases d with
  | zero =>
    cases hv
    have hLetter : (root n jStar).letterCoord = TwoBuild.binaryLetter := by
      ext a
      exact Fin.ext rfl
    rw [hLetter] at hPacked ⊢
    simp only [DirectSelectorRetainedRow, Fin.val_mk, ite_true] at hRow
    let compact := componentPairDigit (firstTreeStage n) jStar (level + 1) slot
      (⟨0, by omega⟩ : Fin (level + 1)) % componentSharedRadix (firstTreeStage n) jStar 0
    let sparse := expandedSharedWord path.sharedMask compact (lagrangeWidth (firstTreeStage n))
    obtain ⟨hMlo, hMhi, hSlo, hShi, hPhysical⟩ := hx.static.shared
    have hml : x.regs (directStageRootLiftBank 35) = path.sharedMask % 2 ^ W :=
      hMlo.trans (hRow.header.get 1 (by change 1 < 5; decide))
    have hmh : x.regs (directStageRootLiftBank 36) = path.sharedMask / 2 ^ W :=
      hMhi.trans (hRow.masks.get 0 (by change 0 < 5; decide))
    have hsl : x.regs (directStageRootLiftBank 37) = sparse % 2 ^ W :=
      hSlo.trans (hRow.masks.get 3 (by change 3 < 5; decide))
    have hsh : x.regs (directStageRootLiftBank 38) = sparse / 2 ^ W :=
      hShi.trans (hRow.masks.get 4 (by change 4 < 5; decide))
    have hMaskSmall : path.sharedMask < 2 ^ lagrangeWidth (firstTreeStage n) := by
      rw [hMask, ← finset_position_mask_eq_record_position_mask]
      exact finsetPositionMask_fits _
    refine .root p.2 σ x hb.root_width hx.static.lift hPhysical ?_ ?_
    · intro i
      fin_cases i
      · exact hml.symm ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
      · exact hmh.symm ▸ split_high_fits hMaskSmall hb.root_width
      · exact hsl.symm ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
      · exact hsh.symm ▸ split_high_fits (expanded_shared_word_lt ..) hb.root_width
    · rw [hml, hmh, hsl, hsh, twoWordValue_split, twoWordValue_split]
      dsimp only [sparse, compact]
      rw [hMask, hPacked]
      exact direct_root_sparse_shared_assignment _ _
  | succ d =>
    obtain ⟨hBase, hWidth, hBits, hCutoff⟩ := hx.static.lift
    obtain ⟨hShared, hAssignment⟩ := hx.static.shared
    simp only [DirectSelectorRetainedRow, Fin.val_mk, Nat.succ_ne_zero, ite_false] at hRow
    have hMaskWord := hShared.trans ((hRow.2.2.get 1 (by change 1 < 5; decide)).trans hMask)
    have hAssignmentWord := hAssignment.trans (hComponent.trans hPacked)
    have hWidth' := hWidth.trans (congrArg lagrangeWidth v.stage_eq.symm)
    obtain ⟨hMaskFit, hAssignmentFit, hDenseFit, hPower⟩ := hb.lift_words (Nat.succ_pos _) v tower trunc hStar hj p σ
    have hSep := (canonical_genuine_factor_geometry_disjoint (T := 0) (level := d + 2) ν hGeometry).2
    refine .descendant d v.letterCoord p.2 σ x hBase hWidth' hBits hMaskWord hAssignmentWord hCutoff
      hMaskFit hAssignmentFit hDenseFit hPower hFit hBound ?_
    exact hSep.elim (fun h => .inr h) (fun h => .inl ((Nat.add_le_add_left (by omega) _).trans h))

private theorem direct_continuation_unit_source
    {n J jStar j H level slot W stride : ℕ}
    {tower : Legacy.Statements.lem_tower} {trunc : Legacy.Statements.prop_truncation}
    {hStar : 1 ≤ jStar} {i : Fin (level + 1)}
    {v : TaskAt n J jStar i.val j} {hj : jStar < j}
    {p : TabulationPair v.Alphabet ((configuration tower trunc hStar).stage j hj).labels}
    {memory : ℕ → ℕ}
    (hRow : DirectSelectorRetainedRow (H := H) (slot := slot) W tower trunc hStar i v hj p memory)
    (hModuli : EntryModuliAt (H + stride) J memory) (hModuliRoom : J + 1 ≤ stride)
    (hWork : prepComponentWorkspaceEnd H J jStar (level + 1) ≤ H + stride) :
    let path := decodedPathOfTrace (j - jStar) ((certifiedStage trunc hStar hj).trace.label p.1).val
    let tree := prepComponentCandidateBase H J jStar (level + 1) i.val + 1
    let geom := prepComponentGeometryBase H J jStar (level + 1) i.val
    DirectSelectorUnitSource W j jStar i.val H stride tree (H + stride) geom path memory := by
  intro path tree geom
  have hTop : j ≤ J := v.stage_eq.le.trans (Nat.sub_le ..)
  have hMod := direct_continuation_moduli_end hWork
  have hOuter : H + stride ≤ canonicalSelectorProviderBase H stride := by
    unfold canonicalSelectorProviderBase
    omega
  have hModEnd : H + stride + j + 1 ≤ canonicalSelectorProviderBase H stride := by
    unfold canonicalSelectorProviderBase
    omega
  have hShape := geometryWorkspace_decodedPathOfTrace (certifiedStage trunc hStar hj).trace_valid.1 _
    ((certifiedStage trunc hStar hj).trace.label p.1).property
  obtain ⟨hPre, hGeom⟩ := canonical_prep_path_ends_before_moduli (H := H) i hTop hj.le
  apply direct_selector_unit_source_of_retained hRow (fun k hk => hModuli k (hk.trans hTop)) hModEnd
  · change tree + (directSelectorUnitPreorder W i.val path).length ≤ _
    by_cases hz : i.val = 0
    · have hEq := v.stage_eq
      rw [hz, Nat.zero_mul, Nat.sub_zero] at hEq
      have hWide := directComponentWidePreorder_le_stack (H := H) (count := level + 1)
        (hj.trans_le hTop)
      have hStackMod : prepComponentStackBase H J jStar (level + 1) 0 ≤
          prepComponentModuliBase H J jStar (level + 1) := by
        unfold prepComponentStackBase prepComponentModuliBase prepComponentCandidateBase prepComponentPathStride
        simp only [Nat.zero_mul, Nat.add_zero, Nat.succ_mul]
        omega
      have hLen : (wideRootWorkspaceWords W path).length =
          nodeWorkspaceWords jStar (j - jStar) + rootMaskSuffixSize jStar (j - jStar) := by
        exact direct_final_summary_path_words_length (W := W) (level := 0) hShape
      change prepComponentCandidateBase H J jStar (level + 1) i.val + 1 + _ ≤ _
      rw [directSelectorUnitPreorder, hz, ite_eq_left rfl, hLen, hEq]
      simpa only [Nat.add_assoc] using hWide.trans (hStackMod.trans (hMod.trans hOuter))
    · rw [directSelectorUnitPreorder, ite_eq_right hz]
      change _ + (decodedPathOfTrace (j - jStar) _).workspaceWords.length ≤ _
      rw [hShape.length_words]
      exact hPre.trans (hMod.trans hOuter)
  · rw [hShape.geometry_length]
    exact hGeom.trans (hMod.trans hOuter)

private theorem direct_continuation_pair_separation {H stride j d : ℕ} (hRoom : lagrangeWidth j ≤ stride) :
    DisjointWords (canonicalNonrootRegions H stride d).factors.source (2 * lagrangeWidth j)
      (canonicalSelectorSlice H stride (d + 1) 10) (lagrangeWidth j) := by
  apply Or.inl
  change H + (16 + 20 * d + 12) * stride + 2 * lagrangeWidth j ≤ H + (16 + 20 * (d + 1) + 10) * stride
  rw [Nat.mul_succ, show 16 + (20 * d + 20) + 10 = 16 + 20 * d + 12 + 18 by omega, Nat.add_mul (16 + 20 * d + 12) 18 stride]
  omega


set_option maxHeartbeats 2500000 in
open Classical in
private theorem direct_continuation_genuine_inputs
    {n jStar d j W L H stride level slot row : ℕ} {memory : ℕ → ℕ}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (v : TaskAt n (firstTreeStage n) jStar d j) (hj : jStar < j)
    (κ : v.I) (p : TabulationPair v.Alphabet ((configuration tower trunc hStar).stage j hj).labels)
    (hd : d < level) (ν : Fin (truncationBlocks j jStar)) (σ : Fin (lagrangeWidth jStar) → v.Alphabet)
    (hb : DirectSelectorAncestorFit W (firstTreeStage n) jStar d j stride)
    (hRoom : CanonicalSelectorTermRoom (targetLength (firstTreeStage n) jStar (d + 1)) jStar stride)
    (hMasks : (lagrangeTower jStar).terms.card * 2 ^ jStar ≤ stride)
    (hWork : prepComponentWorkspaceEnd H (firstTreeStage n) jStar (level + 1) ≤ H + stride)
    (hModRoom : firstTreeStage n + 1 ≤ stride)
    (hStack : canonicalSelectorStackWords jStar (firstTreeStage n - (d + 1) * jStar) ≤ stride)
    (hFit : Fits W (canonicalSelectorSlice H stride (d + 1) 12))
    (hBound : canonicalSelectorSlice H stride (d + 1) 12 ≤ L)
    (hRow : DirectSelectorRetainedRow (H := H) (slot := slot) W tower trunc hStar
      (⟨d, by omega⟩ : Fin (level + 1)) v hj p memory)
    (hModuli : EntryModuliAt (H + stride) (firstTreeStage n) memory)
    (hProvider : DirectCanonicalSelectorProvider (directConcreteSelectorStages jStar level)
      (directConcreteSelectorPrepTime (firstTreeStage n) jStar) (directConcreteSelectorRowTime n jStar)
      v κ W L H stride memory) :
    let J := firstTreeStage n
    let cfg := configuration tower trunc hStar
    let stage := certifiedStage trunc hStar hj
    let stages := directConcreteSelectorStages jStar level
    let cost := directSelectorStageTime n J jStar (directConcreteSelectorPrepTime J jStar)
      (directConcreteSelectorRowTime n jStar) d
    let A := canonicalSelectorSlice H stride (d + 1)
    let C := maskLength (targetLength J jStar (d + 1)) (2 ^ jStar)
    let source := selectorLinearTermCallBase jStar (canonicalSelectorFactorRegions H stride (d + 1)).rows
      (canonicalSelectorTermWorkspace H stride (d + 1)) v.queryCoord
    let geometry := prepComponentGeometryBase H J jStar (level + 1) d
    let genTime := directFinalSummaryGeneratorTime j jStar d
    let unitTime := directSelectorUnitTime j jStar genTime
      (directParentUnitOracleTime j (directSelectorParentCallTime d cost))
    let ready := DirectSelectorStageFactorReady W H J jStar (level + 1) d stride source memory
    ∀ {x : Data (DirectStageFactorSize d)}, ready x → A 13 ≤ row → Fits W (row + C) → row + C ≤ L →
    ∃ keep unitReady, DirectNativeGenuineStageFactorInputs (W := W) (L := L) (H := H) (stride := stride)
      (geom := geometry) (recordBase := A 10) (out := row) (unitTime := unitTime)
      v.task v.arity_le v.diamond (v.summaries cfg hj) (cfg.summaryLayout v.letterCoord)
      κ p ν σ v.queryCoord v.letterCoord (directFinalSummaryGeneratorCode d)
      (directStageFactorOracleCode d (stages.code d)) (directSelectorParentRegs (decodingWeightProviderRegs d).row).slots
      tower (certifiedStageTerminalScalar stage p.1 ν) ready keep unitReady (x := x) := by
  intro J cfg stage stages cost A C source geometry genTime unitTime ready x hx hOut hOutFit hOutBound
  let outer := canonicalSelectorProviderBase H stride
  let banks := (recursiveSelectorLevelBanks 7 d).factor
  let mounted := directStageFactorMatchingBanks d
  let tree := prepComponentCandidateBase H J jStar (level + 1) d + 1
  let path := decodedPathOfTrace (j - jStar) (stage.trace.label p.1).val
  let stackWords := canonicalSelectorStackWords jStar (j - jStar)
  let ws := directSelectorUnitWorkspace j jStar (A 0) (A 1) (A 2) stride
  let answer := (cfg.stage j hj).labels.path p.1 |>.terminalAnswerSet ν
  let T := terminalMatchingTermCount jStar answer
  let unitReady := fun z => DirectSelectorUnitReady W L H stride v z (A 10) (A 3) stackWords
    tree (H + stride) geometry ν.val ws path memory
  let keep := fun y : Data (DirectStageFactorSize d) =>
    (∀ a < outer, y.mem a = x.mem a) ∧
    (∀ i, DirectSelectorFactorPersistentReg d i → (∀ l, mounted.term l ≠ i) →
      (∀ l, banks.writer l ≠ i) → y.regs i = x.regs i)
  have hSlice (i : Fin 20) (hi : i ≤ 12) : A i ≤ A 12 := canonical_selector_slice_mono H stride (d + 1) hi
  have hFour := hSlice 4 (by decide)
  have hOne : 1 ≤ stride := hRoom.identity
  have hStage := v.stage_eq
  have hDepth : j - jStar = J - (d + 1) * jStar := by rw [hStage, Nat.succ_mul, Nat.sub_sub]
  have hStackSize : 2 * ((j - jStar) + loweringCount jStar (j - jStar)) + 1 ≤ stackWords := by
    exact (canonical_selector_stack_words_eq jStar (j - jStar)).ge
  have hLayout : DirectSelectorUnitLayout H stride d j (A 10) (A 3) stackWords ws :=
    direct_selector_unit_layout (hStar.trans hj.le) hj.le hb.slot_room hb.record_room
  have hUnitSource := direct_continuation_unit_source hRow hModuli hModRoom hWork
  have hField : stageFieldDegree jStar < W :=
    (Nat.mul_le_mul_left 4 (Nat.succ_le_succ hj.le)).trans_lt hb.degree
  have hT : T ≤ stride := ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos jStar)).trans
    ((Nat.mul_le_mul_right _ (terminal_matching_term_count_le jStar answer)).trans hMasks))
  have hStrideFit : Fits W stride := hFit.of_le ((Nat.le_add_left stride (A 11)).trans
    (canonical_selector_slice_end_le (i := 11) (by decide) le_rfl))
  have hTerm := canonical_selector_term_row_bounds (base := H) (level := d + 1) v.queryCoord hRoom hStrideFit
  have hTermEnd : outer + canonicalSelectorTermSpan stride (d + 1) = A 10 :=
    canonical_selector_term_end H stride (d + 1)
  have hTermBefore : outer + canonicalSelectorTermSpan stride (d + 1) ≤ row := by
    rw [hTermEnd]
    exact (canonical_selector_slice_mono H stride (d + 1) (by decide : (10 : Fin 20) ≤ 13)).trans hOut
  have hOuterRow : outer ≤ row := (canonical_selector_slice_ge_outer H stride (d + 1) 13).trans hOut
  have hRecEnd : A 10 + lagrangeWidth j ≤ A 11 :=
    canonical_selector_slice_end_le (i := 10) (by decide) hb.record_room
  refine ⟨keep, unitReady, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    have hr := ha.stage_ready hx hOne hStack
    obtain ⟨_, _, _, hMod, hDegree⟩ := hr.static.operands.writer_args
    exact ha.writer hField hOutFit hOutBound (hFit.of_le (hTerm.2.trans (hSlice 10 (by decide))))
      (hTerm.2.trans ((hSlice 10 (by decide)).trans hBound)) (hStrideFit.of_le hT) (.inr hTermBefore)
      ((canonical_selector_slice_ge_outer H stride (d + 1) 9).trans hTerm.1)
      (hTerm.2.trans hTermEnd.ge) hr.static.term.writer_source hMod hDegree
  · intro a z ha hRecord _
    let flag := (decide (a.regs (directStageFactorFlag d) ≠ 0)).toNat
    let b := a.set (banks.writer 27) flag
    have hr := (ha.stage_ready hx hOne hStack).set_writer_flag (flag := flag)
    obtain ⟨hWidth, hCap⟩ := hr.static.operands.parent_args
    have hInput := hr.static.generator
    have hOrd := ha.ordinal (flag := flag)
    rw [hStage.symm] at hInput
    change DirectTreeEntryInput j jStar
      ((b.comap (directStageFactorUnitBank d)).regs (directSelectorUnitGeneratorBank _ 2))
      ((b.comap (directStageFactorUnitBank d)).regs (directSelectorUnitMask _)) tree (H + stride) ws
      ((b.comap (directStageFactorUnitBank d)).comap (directSelectorUnitGeneratorBank _)) at hInput
    change (b.comap (directStageFactorUnitBank d)).regs (directSelectorUnitGeneratorBank _ 2) = ν.val at hOrd
    rw [hOrd] at hInput
    have hUnit : unitReady z (b.comap (directStageFactorUnitBank d)) :=
      direct_selector_unit_mounted_ready hRecord (hr.static.parent_header hr.retained)
        (hWidth.trans (congrArg lagrangeWidth hStage.symm)) (hCap.trans (congrArg lagrangeQueryCap hStage.symm))
        hInput hr.static.term.stack (fun k hk => hr.static.term.stack_fit k (hDepth ▸ hk)) hUnitSource
    exact ⟨ha.matching (unitReady z) hRecEnd hr.static.term.inputs hr.static.term.identity hUnit,
      ⟨fun addr ha' => (hr.retained addr ha').trans (hx.retained addr ha').symm,
        fun i hi _ _ => ha.normalized_persistent_regs (flag := flag) hx i hi⟩⟩
  · intro z hz i
    let term := terminalMatchingTermEquiv jStar answer i
    let terms := terminalTermFactorEquiv tower term
    have hStream (a) := canonical_selector_stream_fits stage.trace p.1 ν (terms a).val
      (hStar.trans hj.le) hj.le hb.slot_room
    apply direct_stage_factor_linear_units_ready (index := i.val) stages (directConcreteSelectorPrepTime J jStar)
      (directConcreteSelectorRowTime n jStar) v hj tower trunc hStar κ p ν σ z hz.1 hz.2 term ws
      (directFinalSummaryGeneratorCode d) hLayout hRoom hStackSize (hFit.of_le hFour) (hFour.trans hBound)
      hb.root_width (fun hd => (hb.narrow_width hd).le)
      (fun _ => direct_continuation_pair_separation hb.record_room)
      (fun k _ l => direct_concrete_selector_prepare_preserves_global jStar level k l) hProvider
      (by simpa only [Nat.add_sub_of_le hj.le] using hb.degree) hStream
    intro a t ha ht
    by_cases hRoot : d = 0
    · simpa only [genTime, directFinalSummaryGeneratorCode, directFinalSummaryGeneratorTime, hRoot, ite_true] using
          ha.generate_root stage.trace stage.trace_valid p.1 ν (terms t).val hRoot ht hLayout rfl hb.levels
            (hFit.of_le hFour) (hFour.trans hBound) hj hb.stage_bits hb.root_width hb.child_width hb.degree.le (hStream t)
    · simpa only [genTime, directFinalSummaryGeneratorCode, directFinalSummaryGeneratorTime, ite_eq_right hRoot] using
          ha.generate_descendant stage.trace stage.trace_valid p.1 ν (terms t).val hRoot ht hLayout rfl hb.levels
            (hFit.of_le hFour) (hFour.trans hBound) (hb.narrow_width (Nat.pos_of_ne_zero hRoot)) hb.degree.le (hStream t)
  · intro z a b ha hReg hFrame
    exact hLayout.of_product_frame hRoom ha hReg hFrame
  · intro z a b ha hReg hFrame
    exact hLayout.of_output_frame hOut ha hReg hFrame
  · intro a b ha hMem hReg
    exact ⟨fun addr haddr => (hMem addr (.inl haddr)).trans (ha.1 addr haddr),
      fun i hi ht hw => (hReg i ht).trans (ha.2 i hi ht hw)⟩
  · intro a b hMem hReg ha
    exact ⟨fun addr haddr => (hMem addr (.inl (haddr.trans_le hOuterRow))).trans (ha.1 addr haddr),
      fun i hi ht hw => (hReg i hw).trans (ha.2 i hi ht hw)⟩
  · intro a y ha hy hRegs
    obtain ⟨z, _, hMatching, hKeep⟩ := hy
    apply DirectSelectorStageFactorReady.finish (L := L) (ordinal := ν.val) v z path answer hx hKeep.2
      (fun k hk hw => (hRegs k hw).trans (ha.normalized_persistent_regs hx _ hk))
    simpa only [unitReady, stackWords, hDepth, answer] using hMatching
  · intro a y ha _ hMem hRegs hWriter
    let flag := (decide (a.regs (directStageFactorFlag d) ≠ 0)).toNat
    have hr := (ha.stage_ready hx hOne hStack).set_writer_flag (flag := flag)
    exact hr.frame_writer hOut hMem hRegs hWriter hOne hStack


set_option maxHeartbeats 3000000 in
open Classical in
/-- The native continuation mounts one selected-factor row call for each retained ancestor. -/
theorem direct_concrete_selector_continuation
    {n jStar W L H stride level slot : ℕ}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (memory : ℕ → ℕ)
    (hScalars : CanonicalAncestorScalarRowsAt (n := n) (J := firstTreeStage n) (level := level)
      tower trunc hStar H stride slot memory)
    (hScalarRoom : level * truncationBlocks (firstTreeStage n) jStar ≤ stride)
    (hModRoom : firstTreeStage n + 1 ≤ stride)
    (hWork : prepComponentWorkspaceEnd H (firstTreeStage n) jStar (level + 1) ≤ H + stride)
    (hMasks : (lagrangeTower jStar).terms.card * 2 ^ jStar ≤ stride)
    (hStageBounds : ∀ d < level, DirectSelectorFullStageBounds W L (firstTreeStage n) jStar (level + 1) d H stride)
    (hTermRoom : ∀ d < level, CanonicalSelectorTermRoom (targetLength (firstTreeStage n) jStar (d + 1)) jStar stride)
    (hAncestors : ∀ d < level, ∀ j, j = firstTreeStage n - d * jStar → jStar < j →
      DirectSelectorAncestorFit W (firstTreeStage n) jStar d j stride) :
    DirectSelectorContinuation (n := n) (W := W) (L := L) (H := H) (stride := stride) (level := level)
      (slot := slot) (directConcreteSelectorStages jStar level) (directConcreteSelectorPrepTime (firstTreeStage n) jStar)
      (directConcreteSelectorRowTime n jStar) tower trunc hStar memory := by
  intro d j v hj κ p hd i hv hDigit hRow hComponent _ hEntryModuli hProvider
  let J := firstTreeStage n
  let stages := directConcreteSelectorStages jStar level
  let cfg := configuration tower trunc hStar
  let child := v.child cfg hj
  let geom := prepComponentGeometryBase H J jStar (level + 1) d
  let outer := canonicalSelectorProviderBase H stride
  let A := canonicalSelectorSlice H stride (d + 1)
  let room := hTermRoom d hd
  have hb := hStageBounds d hd
  have hFit := hAncestors d hd j v.stage_eq hj
  have hTop : j ≤ J := v.stage_eq.le.trans (Nat.sub_le ..)
  have hPrefix : H + stride ≤ outer := by unfold outer canonicalSelectorProviderBase; omega
  have hScalarEnd (ν : Fin (truncationBlocks j jStar)) : selectorScalarAddress H stride J jStar d 0 + ν.val < outer := by
    have h := direct_continuation_scalar_address (H := H) hd hTop hScalarRoom ν
    unfold outer canonicalSelectorProviderBase
    omega
  have hGeomEnd : geom + truncationBlocks j jStar + truncationBlocks j jStar * lagrangeWidth jStar ≤ outer :=
    (prep_component_terminal_geometry_end (H := H) i hTop hj.le).trans
      ((direct_continuation_moduli_end hWork).trans hPrefix)
  have h12 : A 12 ≤ outer + canonicalSelectorProviderSpan stride (d + 1) := by
    change H + (16 + 20 * (d + 1) + 12) * stride ≤ H + 16 * stride + (20 * (d + 1 + 1)) * stride
    rw [Nat.add_assoc 16, Nat.add_mul, ← Nat.add_assoc]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have hField : stageFieldDegree jStar < W :=
    (Nat.mul_le_mul_left 4 (Nat.succ_le_succ hj.le)).trans_lt hFit.degree
  have hRecEnd : A 10 + lagrangeWidth j ≤ A 12 :=
    canonical_selector_slice_end_le (i := 10) (by decide) hFit.record_room
  have hDiam : (child.letterCoord child.diamond).val = 0 := canonical_task_ancestry_diamond_word (CanonicalTaskAncestry.child hj hv)
  have hDeg : selectorDegree jStar (d + 1) = 2 ^ jStar := rfl
  apply direct_selector_full_stage_setup_ready child (κ, p) v.queryCoord memory stages hb rfl (hWork.trans hPrefix)
  intro active _
  rw [direct_concrete_selector_row_time]
  rw [← v.stage_eq]
  apply direct_canonical_stage_factor_row_call tower trunc hStar v hj κ p hd (directFinalSummaryGeneratorCode d)
    (stages.code d) _ hb.word_pos hFit.cutoff_width hField room hMasks hFit.record_room
    (hb.fits.of_le h12) (h12.trans hb.bound) hDigit hGeomEnd hScalarEnd
  · intro x q σ row hx
    let b := (recursiveSelectorLevelBanks 7 d).factor
    let a := b.slots.setInputs x q.val (child.letterCoord σ).val row
    change a.regs b.slots.position = q.val ∧ a.regs b.slots.letter = (child.letterCoord σ).val ∧
      a.regs b.slots.row = row ∧ a.regs b.arity = truncationBlocks j jStar ∧
      a.regs b.len = maskLength (targetLength J jStar (d + 1)) (2 ^ jStar) ∧
      a.regs b.diamond = (child.letterCoord child.diamond).val
    rw [hDiam]
    simpa only [← v.stage_eq, hDeg] using hx.row_args (p := q.val) (letter := (child.letterCoord σ).val) (row := row)
  · intro x ν σ row hx hOut _ hrFit hrBound
    let a := (recursiveSelectorLevelBanks 7 d).factor.slots.setInputs x ν.val (child.letterCoord σ).val row
    have ha := hx.set_inputs (p := ν.val) (letter := (child.letterCoord σ).val) (row := row) hb.room.identity hb.stack_room
    have haRow := direct_continuation_retained_frame hRow hb.root_stage hWork
      (fun addr haddr => ha.retained addr (haddr.trans_le hPrefix))
    have haScalars := hScalars.frame_slice hScalarRoom fun addr _ hAddr =>
      ha.retained addr (hAddr.trans_le (by unfold canonicalSelectorProviderBase; omega))
    refine ⟨?_, haRow, haScalars, ?_, ?_⟩
    · simpa only [← v.stage_eq] using ha.static.input
    · intro b hh
      have hReady := hh.stage_ready ha hb.room.identity hb.stack_room
      exact direct_continuation_lift_input tower trunc hStar v hj p hd ν σ hv hDigit hRow hComponent hFit
        (hb.fits.of_le (hRecEnd.trans h12)) (hRecEnd.trans (h12.trans hb.bound)) hGeomEnd hReady
    · exact direct_continuation_genuine_inputs tower trunc hStar v hj κ p hd ν σ hFit room hMasks hWork hModRoom
        hb.stack_room (hb.fits.of_le h12) (h12.trans hb.bound) hRow hEntryModuli hProvider ha hOut hrFit hrBound
  · intro x y q σ row hx hOut hMem hRegs
    exact hx.frame_padding hOut hMem hRegs hb.room.identity hb.stack_room
  · intro x y hx hRegs hMem
    exact hx.frame_descriptors hRegs hMem hb.room.identity hb.stack_room

/-- Wide leaf admission supplies every native selector stage for the occupied component. -/
theorem DirectWideAdmission.concrete_selector_continuation
    {n t jStar W L T slot : ℕ} {b : Fin (t + 1)}
    (h : DirectWideAdmission n t jStar W L T b) (hn : 2 ≤ n) (ht : 2 ≤ t) (hStar : 1 ≤ jStar)
    (hTree : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) (hAddr : n + L ≤ 2 ^ W)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (memory : ℕ → ℕ) :
    let level := serverLeafLevel t b
    let J := firstTreeStage n
    let H := answerLeafScratchBase .direct W n jStar level
    let stride := n / answerScratchSliceCount (Nat.clog 2 (t + 1))
    CanonicalAncestorScalarRowsAt (n := n) (J := J) (level := level) tower trunc hStar H stride slot memory →
    DirectSelectorContinuation (n := n) (W := W) (L := L) (H := H) (stride := stride) (level := level)
      (slot := slot) (directConcreteSelectorStages jStar level) (directConcreteSelectorPrepTime J jStar)
      (directConcreteSelectorRowTime n jStar) tower trunc hStar memory := by
  intro level J H stride hScalars
  have hLevel := (server_leaf_level_lt_clog ht b).le
  have hScalarRoom : level * truncationBlocks J jStar ≤ stride :=
    (Nat.mul_le_mul_right _ hLevel).trans h.room.scalars
  intro d j
  exact direct_concrete_selector_continuation tower trunc hStar memory hScalars hScalarRoom h.room.moduli
    (h.room.component level hLevel H) h.room.masks
    (fun _ hd => (h.full_stage_bounds hn ht hStar hTree hAddr hd).1)
    (fun _ hd => (h.full_stage_bounds hn ht hStar hTree hAddr hd).2)
    (fun _ hd _ hj hCut => h.selector_ancestor_fit hn ht hStar hTree hAddr hd.le hj hCut) (d := d) (j := j)

end DesignPIR.Lib.RTreeTime
