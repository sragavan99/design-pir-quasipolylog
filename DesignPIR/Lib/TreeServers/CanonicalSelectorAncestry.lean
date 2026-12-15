import DesignPIR.Lib.TreeServers.CanonicalTaskSelectorFactor
import DesignPIR.Lib.TreeServers.CanonicalSelectorProviderStep
import DesignPIR.Lib.TreeServers.CanonicalSelectorStageBounds
import DesignPIR.Lib.TreeServers.CanonicalAncestorScalarSweep

/-! The retained component identifies the inputs to every canonical selector step. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM RamKit Summaries SummariesAlt Tables TreeBuild TreeClient TreeMain TwoServers

set_option autoImplicit false

/-- Normalized descriptors for the occupied pairs at the earlier stages of one leaf. -/
def CanonicalSelectorDescriptorRowsAt {n J jStar level : ℕ}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (H slot : ℕ) (mem : ℕ → ℕ) : Prop :=
  let cfg := configuration tower trunc hStar
  ∀ (i : Fin level) {j : ℕ} (v : TaskAt n J jStar i.val j) (hj : jStar < j)
    (p : TabulationPair v.Alphabet (cfg.stage j hj).labels),
    (cfg.pairCoord hj v.letterCoord p).val = componentPairDigit J jStar (level + 1) slot i.castSucc →
    let geom := prepComponentGeometryBase H J jStar (level + 1) i.val
    Block.HoldsList (prepComponentDescriptorBase H (level + 1) + 6 * i.val)
      (inverseTaskDescriptor v cfg hj p (geom + truncationBlocks j jStar)).words mem

theorem CanonicalSelectorDescriptorRowsAt.of_component
    {n J jStar level H slot : ℕ} {origin x : Data 144}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (h : PrepComponentResult H J jStar (level + 1) slot trunc hStar origin x)
    (hv : x.regs 94 = 1) :
    CanonicalSelectorDescriptorRowsAt (n := n) (J := J) (level := level)
      tower trunc hStar H slot x.mem := by
  intro i j v hj p hDigit
  exact (h.occupied i.castSucc hv v tower hj p hDigit).2.2

private theorem canonical_selector_descriptor_end {H J jStar level : ℕ} (i : Fin level) :
    prepComponentDescriptorBase H (level + 1) + 6 * i.val + 6 ≤
      prepComponentModuliBase H J jStar (level + 1) := by
  unfold prepComponentModuliBase prepComponentCandidateBase prepComponentPathBase prepComponentDescriptorBase
  have hi := i.isLt
  omega

/-- The normalized descriptors remain available when a later call preserves the
component slice. -/
theorem CanonicalSelectorDescriptorRowsAt.frame_slice
    {n J jStar level H stride slot : ℕ} {tower : Legacy.Statements.lem_tower}
    {trunc : Legacy.Statements.prop_truncation} {hStar : 1 ≤ jStar} {before after : ℕ → ℕ}
    (h : CanonicalSelectorDescriptorRowsAt (n := n) (J := J) (level := level) tower trunc hStar H slot before)
    (hRoom : prepComponentWorkspaceEnd H J jStar (level + 1) ≤ H + stride)
    (hMem : ∀ a, H ≤ a → a < H + stride → after a = before a) :
    CanonicalSelectorDescriptorRowsAt (n := n) (J := J) (level := level) tower trunc hStar H slot after := by
  intro i j v hj p hDigit
  have hModuli : prepComponentModuliBase H J jStar (level + 1) ≤
      prepComponentWorkspaceEnd H J jStar (level + 1) := by
    unfold prepComponentWorkspaceEnd prepComponentScalarBase
    omega
  refine (h i v hj p hDigit).frame fun a ha hEnd => hMem a ?_ ?_
  · exact (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans ha)
  · change a < prepComponentDescriptorBase H (level + 1) + 6 * i.val + 6 at hEnd
    exact hEnd.trans_le ((canonical_selector_descriptor_end i).trans (hModuli.trans hRoom))

private theorem canonical_selector_retained_row
    {n J jStar level r H slot stride : ℕ}
    {decoder : Fin 144 → Fin r} {header : Fin 7 → Fin r} {origin x : Data r}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (hp : LeafPreparedComponent decoder header H J jStar (level + 1) slot stride trunc hStar origin x)
    (hv : x.regs (decoder 94) = 1)
    (hDesc : CanonicalSelectorDescriptorRowsAt (n := n) (J := J) (level := level) tower trunc hStar H slot x.mem)
    (hScalar : CanonicalAncestorScalarRowsAt (n := n) (J := J) (level := level)
      tower trunc hStar H stride slot x.mem)
    (hRoom : prepComponentWorkspaceEnd H J jStar (level + 1) ≤ H + stride)
    (hModuli : J + 1 ≤ stride)
    (hScalars : level * truncationBlocks J jStar ≤ stride)
    (i : Fin level) {j : ℕ} (v : TaskAt n J jStar i.val j) (hj : jStar < j)
    (p : TabulationPair v.Alphabet ((configuration tower trunc hStar).stage j hj).labels)
    (hDigit : ((configuration tower trunc hStar).pairCoord hj v.letterCoord p).val =
      componentPairDigit J jStar (level + 1) slot i.castSucc) :
    let outer := canonicalSelectorProviderBase H stride
    let cfg := configuration tower trunc hStar
    let stage := certifiedStage trunc hStar hj
    let path := decodedPathOfTrace (j - jStar) (stage.trace.label p.1).val
    let geom := prepComponentGeometryBase H J jStar (level + 1) i.val
    let preorder := prepComponentCandidateBase H J jStar (level + 1) i.val + 1
    let row := inverseTaskDescriptor v cfg hj p (geom + truncationBlocks j jStar)
    Block.HoldsList (prepComponentDescriptorBase H (level + 1) + 6 * i.val) row.words x.mem ∧
    prepComponentDescriptorBase H (level + 1) + 6 * i.val + row.words.length ≤ outer ∧
    Block.HoldsList geom (path.geometryWords jStar) x.mem ∧
    geom + truncationBlocks j jStar + truncationBlocks j jStar * lagrangeWidth jStar ≤ outer ∧
    Block.HoldsList preorder path.workspaceWords x.mem ∧
    preorder + nodeWorkspaceWords jStar (j - jStar) ≤ outer ∧
    EntryModuliAt (H + stride) j x.mem ∧ H + stride + j + 1 ≤ outer ∧
    ∀ ν : Fin (truncationBlocks j jStar),
      selectorScalarAddress H stride J jStar i.val ν.val < outer ∧
      x.mem (selectorScalarAddress H stride J jStar i.val ν.val) =
        stageWord jStar (certifiedStageTerminalScalar stage p.1 ν) := by
  dsimp only
  have hjTop : j ≤ J := v.stage_eq.le.trans (Nat.sub_le ..)
  obtain ⟨hPreorder, hGeometry, _⟩ := (hp.ancestors.rows i.castSucc i.castSucc.isLt hv).occupied
    v tower hj p hDigit
  have hWorkspace : prepComponentModuliBase H J jStar (level + 1) ≤
      canonicalSelectorProviderBase H stride := by
    have hEnd : prepComponentModuliBase H J jStar (level + 1) ≤
        prepComponentWorkspaceEnd H J jStar (level + 1) := by
      unfold prepComponentWorkspaceEnd prepComponentScalarBase
      omega
    exact hEnd.trans (hRoom.trans (by unfold canonicalSelectorProviderBase; omega))
  refine ⟨hDesc i v hj p hDigit, ?_, hGeometry, ?_, hPreorder, ?_, ?_, ?_, ?_⟩
  · apply Nat.le_trans _ hWorkspace
    change prepComponentDescriptorBase H (level + 1) + 6 * i.val + 6 ≤ _
    exact canonical_selector_descriptor_end i
  · exact (prep_component_terminal_geometry_end i.castSucc hjTop hj.le).trans hWorkspace
  · exact (canonical_prep_path_ends_before_moduli i.castSucc hjTop hj.le).1.trans hWorkspace
  · intro a ha
    exact (hp.modulus hv).2.2 a (ha.trans hjTop)
  · unfold canonicalSelectorProviderBase
    omega
  · intro ν
    refine ⟨?_, hScalar i v hj p hDigit ν⟩
    have hCap : truncationBlocks j jStar ≤ truncationBlocks J jStar :=
      Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right hjTop _)
    have hIndex := Nat.mul_le_mul_right (truncationBlocks J jStar) (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at hIndex
    unfold selectorScalarAddress canonicalSelectorProviderBase
    have hν := ν.isLt
    omega

private theorem canonical_selector_provider_window {n H maxDepth d : ℕ} (hd : d ≤ maxDepth) :
    let stride := n / answerScratchSliceCount maxDepth
    canonicalSelectorProviderBase H stride + canonicalSelectorProviderSpan stride d ≤ H + n := by
  intro stride
  have hs := answer_scratch_slices_words_le n (answerScratchSliceCount maxDepth)
  have hMul : (16 + 20 * (d + 1)) * stride ≤ answerScratchSliceCount maxDepth * stride := by
    apply Nat.mul_le_mul_right
    unfold answerScratchSliceCount
    omega
  change H + 16 * stride + 20 * (d + 1) * stride ≤ H + n
  rw [Nat.add_assoc, ← Nat.add_mul]
  exact Nat.add_le_add_left (hMul.trans hs) _

private theorem canonical_selector_width_mono {j J : ℕ} (h : j ≤ J) :
    lagrangeWidth j ≤ lagrangeWidth J :=
  Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ h)) _

private theorem canonical_selector_field_mono {j J : ℕ} (h : j ≤ J) :
    stageFieldDegree j ≤ stageFieldDegree J :=
  Nat.mul_le_mul_left _ (Nat.succ_le_succ h)

open Classical in
/-- The fixed table program expressed in the current task’s query coordinate. -/
def CanonicalSelectorProvider {n J jStar d j : ℕ} (u : TaskAt n J jStar d j) (κ : u.I)
    (W L H stride count : ℕ) (memory : ℕ → ℕ) : Prop :=
  let native := recursiveSelectorProviderSlots 7 d
  let outer := canonicalSelectorProviderBase H stride
  let words := canonicalSelectorHeaderWords J jStar H stride H (H + stride)
  ExactSelectorTableProvider (W := W) (L := L)
    (cost := canonicalSelectorProviderTime n jStar d) (base := outer)
    (span := canonicalSelectorProviderSpan stride d) u.task u.arity_le u.diamond κ
    u.queryCoord u.letterCoord native.tableRegs (canonicalSelectorTableCode jStar count d)
    (SelectorHeaderReady native.global words outer memory)

/-- The same provider applies after changes above its retained input prefix. -/
theorem CanonicalSelectorProvider.frame_prefix
    {n J jStar d j W L H stride count : ℕ} {u : TaskAt n J jStar d j} {κ : u.I}
    {before after : ℕ → ℕ} (h : CanonicalSelectorProvider u κ W L H stride count before)
    (hMem : ∀ a < canonicalSelectorProviderBase H stride, after a = before a) :
    CanonicalSelectorProvider u κ W L H stride count after := by
  intro x a ha z hx hMask hRecord
  obtain ⟨y, hy, hr, hf, hFit, hBound, hRow, hBase⟩ :=
    h x a ha z ⟨hx.registers, fun i hi => (hx.memory_eq i hi).trans (hMem i hi)⟩ hMask hRecord
  exact ⟨y, hy, ⟨hr.registers, fun i hi => (hr.memory_eq i hi).trans (hMem i hi).symm⟩,
    hf, hFit, hBound, hRow, hBase⟩

open Classical in
/-- The decoding-weight sweep uses the colex coordinate before the task-length cast. -/
theorem CanonicalSelectorProvider.mask_coord
    {n J jStar d j W L H stride count : ℕ} {u : TaskAt n J jStar d j} {κ : u.I}
    {memory : ℕ → ℕ} (h : CanonicalSelectorProvider u κ W L H stride count memory) :
    let native := recursiveSelectorProviderSlots 7 d
    let outer := canonicalSelectorProviderBase H stride
    let words := canonicalSelectorHeaderWords J jStar H stride H (H + stride)
    ExactSelectorTableProvider (W := W) (L := L)
      (cost := canonicalSelectorProviderTime n jStar d) (base := outer)
      (span := canonicalSelectorProviderSpan stride d) u.task u.arity_le u.diamond κ
      (TreeBuild.maskCoord u.targetCoord (selectorDegree jStar d) (lagrangeQueryCap j))
      u.letterCoord native.tableRegs (canonicalSelectorTableCode jStar count d)
      (SelectorHeaderReady native.global words outer memory) := by
  intro native outer words
  let e := selectorDegree jStar d
  let cap := lagrangeQueryCap j
  have hLen : maskLength (targetLength J jStar d) (e * cap) = targetLength J jStar (d + 1) := by
    rw [targetLength]
    simp only [e, cap, u.stage_eq]
  intro x a ha z hx hm hr
  obtain ⟨y, hy, hyReady, hyFrame, hyFit, hyBound, hyRow, hyBase⟩ := h x a ha z hx hm hr
  refine ⟨y, hy, hyReady, hyFrame, hLen.symm ▸ hyFit, hLen.symm ▸ hyBound, ?_, hyBase⟩
  intro i
  let k := Fin.cast hLen i
  change y.mem (y.regs native.tableRegs.row + k.val) = _
  rw [hyRow k]
  rfl

/-- The shorter component coordinate agrees with the corresponding digits of
the full leaf slot. -/
def RetainedSelectorDigits {n J jStar d j : ℕ} (u : TaskAt n J jStar d j) (κ : u.I)
    (leafLevel slot : ℕ) (hd : d ≤ leafLevel) : Prop :=
  ∀ i : Fin d, componentPairDigit J jStar d (u.componentCoord κ).val i =
    componentPairDigit J jStar (leafLevel + 1) slot
      ⟨i.val, i.isLt.trans_le (hd.trans (Nat.le_succ _))⟩

private theorem canonical_selector_ancestry_induction
    {n J jStar d j W L H stride leafLevel slot : ℕ}
    {cfg : Configuration jStar} {u : TaskAt n J jStar d j}
    (hu : CanonicalTaskAncestry cfg u) (memory : ℕ → ℕ)
    (root : ∀ κ : (TreeBuild.root n jStar).I,
      CanonicalSelectorProvider (TreeBuild.root n jStar) κ W L H stride (leafLevel + 1) memory)
    (step : ∀ {J d j} (v : TaskAt n J jStar d j) (hj : jStar < j) (κ : v.I)
      (p : TabulationPair v.Alphabet (cfg.stage j hj).labels) (hd : d < leafLevel),
      CanonicalTaskAncestry cfg v →
      J = firstTreeStage n →
      (cfg.pairCoord hj v.letterCoord p).val =
        componentPairDigit J jStar (leafLevel + 1) slot ⟨d, hd.trans_le (Nat.le_succ _)⟩ →
      CanonicalSelectorProvider v κ W L H stride (leafLevel + 1) memory →
      CanonicalSelectorProvider (v.child cfg hj) (κ, p) W L H stride (leafLevel + 1) memory) :
    J = firstTreeStage n → ∀ (κ : u.I) (hd : d ≤ leafLevel), RetainedSelectorDigits u κ leafLevel slot hd →
      CanonicalSelectorProvider u κ W L H stride (leafLevel + 1) memory := by
  induction hu with
  | root =>
    intro _ κ _ _
    exact root κ
  | @child J d j v hj hv ih =>
    intro hJ κ hd hDigits
    let component : v.I × TabulationPair v.Alphabet (cfg.stage j hj).labels := κ
    have hd' : d < leafLevel := hd
    have hParent : RetainedSelectorDigits v component.1 leafLevel slot hd'.le := by
      intro i
      have hDigit := hDigits i.castSucc
      exact (componentPairDigit_used_parent v cfg hj component.1 component.2 i).symm.trans hDigit
    have hLast := (componentPairDigit_used_last v cfg hj component.1 component.2).symm.trans
      (hDigits (Fin.last d))
    exact step v hj component.1 component.2 hd' hv hJ hLast (ih hJ component.1 hd'.le hParent)

private theorem canonical_selector_active_bounds
    {n t jStar W L d : ℕ} {mode : ServerSetupMode} {b : Fin (t + 1)}
    (ht : 2 ≤ t) (hStar : 1 ≤ jStar) (hd : d < serverLeafLevel t b)
    (hHeight : serverLeafLevel t b < (tree t).height)
    (hj : jStar < firstTreeStage n - d * jStar)
    (hb : CanonicalSelectorLeafBounds mode n t jStar W b)
    (hL : answerLeafScratchBase mode W n jStar (serverLeafLevel t b) + n ≤ L) :
    let J := firstTreeStage n
    let H := answerLeafScratchBase mode W n jStar (serverLeafLevel t b)
    let stride := n / answerScratchSliceCount (Nat.clog 2 (t + 1))
    CanonicalActiveSelectorBounds W L J (J - d * jStar) jStar d
      (depirLevelBounds J jStar d).alphabetLog (targetLength J jStar (d + 1)) H stride := by
  intro J H stride
  let j := J - d * jStar
  have hjTop : j ≤ J := Nat.sub_le ..
  have hStarTop := hj.le.trans hjTop
  have hField := hb.field
  have hWindow : canonicalSelectorSlice H stride (d + 1) 12 ≤ H + n :=
    canonical_selector_slice_window ((Nat.succ_le_of_lt hd).trans (server_leaf_level_lt_clog ht b).le) 12
  have hBlocks : truncationBlocks J jStar ≤ stride :=
    (twoSummary_blocks_le_slot (hStar.trans hStarTop)).trans hb.room.summary
  have hWords := hb.parent_words d hd.le
  rw [alphabet_bits_eq]
  refine ⟨by omega, (canonical_selector_width_mono hjTop).trans_lt hb.initial_width,
    (canonical_selector_width_mono hStarTop).trans hb.initial_width.le,
    (canonical_selector_field_mono hjTop).trans_lt hb.field,
    (canonical_selector_field_mono hStarTop).trans_lt hb.field, hWords.1, hWords.2,
    hb.initial_stage.of_le hStarTop, ?_, ?_, hb.initial_stage.of_le (Nat.sub_le ..),
    (hb.scratch.of_le (Nat.le_add_left ..)).of_le (hBlocks.trans (Nat.div_le_self ..)),
    (hb.room.child (d + 1) (Nat.succ_pos _) ((Nat.succ_le_of_lt hd).trans_lt hHeight)).1,
    ?_, hb.room.masks, (canonical_selector_summary_slot_le hjTop).trans hb.room.summary,
    hb.scratch.of_le hWindow, hWindow.trans hL⟩
  · have hStage : d * jStar ≤ J := by
      change jStar < J - d * jStar at hj
      omega
    exact hb.initial_stage.of_le ((Nat.le_mul_of_pos_right _ hStar).trans hStage)
  · change 4 * (J + 1) < W at hField
    exact (show 2 ≤ W by omega).trans_lt Nat.lt_two_pow_self
  · have hCut := canonical_selector_width_mono hStarTop
    have hParent : lagrangeWidth (J - d * jStar) ≤ lagrangeWidth J := canonical_selector_width_mono hjTop
    have hRoom := hb.room.completion
    change 4 * lagrangeWidth J ≤ stride at hRoom
    omega

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2048 in
open Classical in
/-- The fixed selector is exact at every depth whose component digits agree
with the corresponding prefix of the occupied leaf slot. -/
theorem canonical_selector_provider_of_retained_digits
    {n t jStar W L d j r slot : ℕ}
    {mode : ServerSetupMode} {b : Fin (t + 1)}
    {decoder : Fin 144 → Fin r} {header : Fin 7 → Fin r} {origin x : Data r}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (u : TaskAt n (firstTreeStage n) jStar d j)
    (hu : CanonicalTaskAncestry (configuration tower trunc hStar) u)
    (κ : u.I) (hd : d ≤ serverLeafLevel t b)
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hTree : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (hb : CanonicalSelectorLeafBounds mode n t jStar W b) :
    let J := firstTreeStage n
    let level := serverLeafLevel t b
    let H := answerLeafScratchBase mode W n jStar level
    let stride := n / answerScratchSliceCount (Nat.clog 2 (t + 1))
    H + n ≤ L →
    RetainedSelectorDigits u κ level slot hd →
    LeafPreparedComponent decoder header H J jStar (level + 1) slot stride trunc hStar origin x →
    x.regs (decoder 94) = 1 →
    CanonicalSelectorDescriptorRowsAt (n := n) (J := J) (level := level) tower trunc hStar H slot x.mem →
    CanonicalAncestorScalarRowsAt (n := n) (J := J) (level := level) tower trunc hStar H stride slot x.mem →
    CanonicalSelectorProvider u κ W L H stride (level + 1) x.mem := by
  intro J level H stride hL hDigits hp hv hDesc hScalars
  let cfg := configuration tower trunc hStar
  have hMax := server_leaf_level_lt_clog ht b
  have hHeight : level < (tree t).height := by
    have hDepth := server_leaf_depth cfg hn ht hTree b
    have hTreeDepth := leaf_depth_le_height (tree t) (leaves t b)
    change serverLeafLevel t b < _
    omega
  have hRoot : ∀ k : (TreeBuild.root n jStar).I,
      CanonicalSelectorProvider (TreeBuild.root n jStar) k W L H stride (level + 1) x.mem := by
    intro k
    cases k
    have hCutoff : jStar ≤ firstTreeStage n :=
      (Nat.le_mul_of_pos_left _ ((Nat.zero_le _).trans_lt hMax)).trans hTree.le
    have hNative := canonical_selector_provider_root (jStar := jStar) (maxDepth := Nat.clog 2 (t + 1))
      (component := H) (moduli := H + stride) x.mem hn hCutoff hb.word hb.room.root hb.scratch hL
    apply exact_selector_table_provider_for_task (TreeBuild.root n jStar) ()
    have hDegree : selectorDegree jStar 0 * lagrangeQueryCap (firstTreeStage n) =
        lagrangeQueryCap (firstTreeStage n) := by simp [selectorDegree]
    rw [hDegree]
    have hDecidable : ZMod.decidableEq 2 = (fun a b : F2 => Classical.propDecidable (a = b)) :=
      Subsingleton.elim _ _
    rw [hDecidable] at hNative
    exact hNative
  have hStep {K d k : ℕ} (v : TaskAt n K jStar d k) (hk : jStar < k) (a : v.I)
      (q : TabulationPair v.Alphabet (cfg.stage k hk).labels) (hd : d < level)
      (ha : CanonicalTaskAncestry cfg v) (hK : K = J)
      (hDigit : (cfg.pairCoord hk v.letterCoord q).val =
        componentPairDigit K jStar (level + 1) slot ⟨d, hd.trans_le (Nat.le_succ _)⟩)
      (hParent : CanonicalSelectorProvider v a W L H stride (level + 1) x.mem) :
      CanonicalSelectorProvider (v.child cfg hk) (a, q) W L H stride (level + 1) x.mem := by
    subst K
    have hkEq := v.stage_eq
    subst k
    let i : Fin level := ⟨d, hd⟩
    have hScalarRoom : level * truncationBlocks J jStar ≤ stride :=
      (Nat.mul_le_mul_right _ hMax.le).trans hb.room.scalars
    obtain ⟨hRow, hRowEnd, hGeom, hGeomEnd, hPre, hPreEnd, hMod, hModEnd, hScalar⟩ :=
      canonical_selector_retained_row tower trunc hStar hp hv hDesc hScalars
        (hb.room.component level hMax.le H) hb.room.moduli hScalarRoom i v hk q hDigit
    have hActive := canonical_selector_active_bounds ht hStar hd hHeight hk hb hL
    let geom := prepComponentGeometryBase H J jStar (level + 1) d
    let row := inverseTaskDescriptor v cfg hk q (geom + truncationBlocks (J - d * jStar) jStar)
    have hAssets : CanonicalActiveSelectorAssets (certifiedStage trunc hStar hk).trace q.1
        (canonicalSelectorProviderBase H stride) geom
        (prepComponentCandidateBase H J jStar (level + 1) d + 1) (H + stride) x.mem :=
      ⟨hGeom, hGeomEnd, hPre, hPreEnd, hMod, hModEnd⟩
    obtain ⟨ready, hSetup, hCall, hFrame⟩ :=
      canonical_task_selector_factor tower trunc hStar v hk ha a q x.mem
        (canonicalSelectorTableCode jStar (level + 1) d) hParent hActive hAssets hScalar
    have hNext : d + 1 ≤ level := Nat.succ_le_of_lt hd
    have hField := hActive.cutoff_degree
    have hEnd := canonical_selector_provider_window (n := n) (H := H) (hNext.trans hMax.le)
    have hWords := hb.parent_words (d + 1) hNext
    have hNextRoom := (hb.room.child (d + 1) (Nat.succ_pos _) (hNext.trans_lt hHeight)).2
    have hBounds : CanonicalSelectorChildProviderBounds W L J jStar d (level + 1) H H stride := by
      refine ⟨hb.child_setup d hd L hL, ?_, ?_, ?_, hField, ?_, hb.scratch.of_le hEnd, hEnd.trans hL⟩
      · exact (canonical_selector_width_mono (Nat.sub_le ..)).trans hb.initial_width.le
      · rw [alphabet_bits_eq]
        exact hWords.1
      · rw [alphabet_bits_eq]
        exact (Nat.mul_le_mul_left _ (le_max_right ..)).trans hWords.2
      · simpa only [queryCap, selectorDegree, Nat.succ_ne_zero, ite_false] using hNextRoom
    have hChild := canonical_selector_provider_child_step v cfg hk a q row x.mem hRow hRowEnd
      (canonicalSelectorTableCode jStar (level + 1) d) hBounds ready hSetup
      (fun active _ => hCall active) hFrame
    simpa only [CanonicalSelectorProvider, canonicalSelectorProviderTime, recursiveSelectorStepTime,
      canonicalActiveSelectorTime, canonical_selector_table_succ, J] using hChild
  exact canonical_selector_ancestry_induction hu x.mem hRoot hStep rfl κ hd hDigits

/-- The canonical TREE table provider is exact for the leaf's parent, at the
uniform recursive cost and using the component selected by the leaf fold. -/
theorem canonical_selector_provider_of_retained_ancestors
    {n t jStar W L j r slot : ℕ}
    {mode : ServerSetupMode} {b : Fin (t + 1)}
    {decoder : Fin 144 → Fin r} {header : Fin 7 → Fin r} {origin x : Data r}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (u : TaskAt n (firstTreeStage n) jStar (serverLeafLevel t b) j) (hj : jStar < j)
    (hu : CanonicalTaskAncestry (configuration tower trunc hStar) u)
    (κ : u.I) (p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j hj).labels)
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hTree : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (hb : CanonicalSelectorLeafBounds mode n t jStar W b) :
    let J := firstTreeStage n
    let level := serverLeafLevel t b
    let H := answerLeafScratchBase mode W n jStar level
    let stride := n / answerScratchSliceCount (Nat.clog 2 (t + 1))
    let cfg := configuration tower trunc hStar
    H + n ≤ L →
    slot = ((u.leafLayout cfg hj).componentCoord (κ, p)).val →
    LeafPreparedComponent decoder header H J jStar (level + 1) slot stride trunc hStar origin x →
    x.regs (decoder 94) = 1 →
    CanonicalSelectorDescriptorRowsAt (n := n) (J := J) (level := level) tower trunc hStar H slot x.mem →
    CanonicalAncestorScalarRowsAt (n := n) (J := J) (level := level) tower trunc hStar H stride slot x.mem →
    CanonicalSelectorProvider u κ W L H stride (level + 1) x.mem := by
  intro J level H stride cfg hL hSlot hp hv hDesc hScalars
  refine canonical_selector_provider_of_retained_digits tower trunc hStar u hu κ le_rfl
    hn ht hTree hb hL ?_ hp hv hDesc hScalars
  intro i
  change slot = (u.childComponentCoord cfg hj (κ, p)).val at hSlot
  rw [hSlot]
  exact (componentPairDigit_used_parent u cfg hj κ p i).symm

end DesignPIR.Lib.TreeServers
