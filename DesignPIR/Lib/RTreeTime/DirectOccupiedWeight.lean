import DesignPIR.Lib.RTreeTime.DirectLeafWeightStageInstall
import DesignPIR.Lib.RTreeTime.DirectOccupiedPrograms
import DesignPIR.Lib.RTreeTime.DirectSelectorAncestryBounds

/-! Mount the canonical direct decoding-weight program in the occupied leaf. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM Filter RamKit SummariesAlt Tables TreeBuild TreeClient TreeMain TreeServers

open private LeafPreparationHeaderAt.frame from DesignPIR.Lib.TreeServers.LeafPreparationPrefix
open private PrepComponentLayoutRegisters.frame from DesignPIR.Lib.TreeServers.PrepRegionSource
open private direct_leaf_weight_row_length from DesignPIR.Lib.RTreeTime.DirectLeafWeights

set_option autoImplicit false

/-- The repeatable weight program mounts the split root and array-backed
descendant installers in the canonical weight scratch registers. -/
def directOccupiedWeightCode (maxDepth jStar level : ℕ) (stages : DirectSelectorStages)
    (outputs : DirectOccupiedOutputRegs (canonicalLeafCallbackRegisters maxDepth)) :
    Code Basis.standard (canonicalLeafCallbackRegisters maxDepth) :=
  let b := directCanonicalLeafWeightBanks maxDepth
  let decoder := leafPreparationDecoderBank (canonicalLeafPreparationBanks maxDepth)
  directLeafWeightsCode b jStar level stages
    (fun i => directLeafWeightStageInstallCode b (directCanonicalLeafWeightWorkBank maxDepth) decoder jStar i.val)
    outputs.weight

/-- The previously staged arrays are kept in the prefix or summary register
windows. The result has its own slot outside the retained prefix. -/
structure DirectOccupiedWeightPlacement (maxDepth : ℕ)
    (outputs : DirectOccupiedOutputRegs (canonicalLeafCallbackRegisters maxDepth)) : Prop where
  arrays : ∀ k, k ∈ [outputs.masks, outputs.scalars, outputs.summary, outputs.count] → k.val < 460 ∨
    (552 ≤ k.val ∧ k.val < 552 + (leafPackedOracleRegisters maxDepth + 180))
  separate : outputs.weight ∉ [outputs.masks, outputs.scalars, outputs.summary, outputs.count]
  result : 231 ≤ outputs.weight.val
  digit : outputs.weight.val ≠ 479

/-- The prefix holds the fold, component decoder and selector header. The
weight write preserves the four staged terminal-array arguments as well. -/
def directOccupiedWeightKeep {maxDepth : ℕ}
    (outputs : DirectOccupiedOutputRegs (canonicalLeafCallbackRegisters maxDepth))
    (k : Fin (canonicalLeafCallbackRegisters maxDepth)) : Prop :=
  k.val < 231 ∨ k ∈ [outputs.masks, outputs.scalars, outputs.summary, outputs.count]

/-- Address and dimension bounds for the occupied leaf's decoding-weight sweep. -/
structure DirectOccupiedWeightBounds (n jStar W L maxDepth level : ℕ) : Prop where
  width : 0 < W
  stage : (level + 1) * jStar ≤ firstTreeStage n
  initial : 3 ≤ firstTreeStage n
  fit : Fits W L
  rootWidth : lagrangeWidth (firstTreeStage n) ≤ 2 * W
  childWidth : lagrangeWidth (firstTreeStage n - 1) ≤ W
  component : Fits W (2 ^ componentBits (firstTreeStage n) jStar (level + 1))
  radix : Fits W (2 ^ (firstTreeStage n + 1))
  dimensions : ∀ d ≤ level, MessageDimensionsFit W (firstTreeStage n) jStar d
  digits : 8 * (level + 1) ≤ n / answerScratchSliceCount maxDepth
  rows : ∀ d ≤ level, targetLength (firstTreeStage n) jStar (d + 1) ≤
    (n / answerScratchSliceCount maxDepth) / (level + 1)
  work : prepComponentWorkspaceEnd (answerLeafScratchBase .direct W n jStar level)
      (firstTreeStage n) jStar (level + 1) ≤
    answerLeafScratchBase .direct W n jStar level + n / answerScratchSliceCount maxDepth
  moduli : firstTreeStage n + 1 ≤ n / answerScratchSliceCount maxDepth
  scalars : level * truncationBlocks (firstTreeStage n) jStar ≤ n / answerScratchSliceCount maxDepth
  ancestry : DirectSelectorAncestryBounds n jStar W L
    (answerLeafScratchBase .direct W n jStar level) maxDepth level

set_option maxHeartbeats 1400000 in
open Classical in
/-- Compute the exact decoding bit from the occupied component and its answer
coordinate. The fold, descriptor inputs, and terminal arrays survive the
entire weight sweep. -/
theorem direct_occupied_weight_execBounded
    {W L n jStar level j b maxDepth stageTime : ℕ}
    (outputs : DirectOccupiedOutputRegs (canonicalLeafCallbackRegisters maxDepth))
    (place : DirectOccupiedWeightPlacement maxDepth outputs)
    (stages : DirectSelectorStages) (prepTime rowTime : ℕ → ℕ)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (u : TaskAt n (firstTreeStage n) jStar level j) (h : jStar < j)
    (hu : CanonicalTaskAncestry (configuration tower trunc hStar) u)
    (db : Bits n) (query : Bits (targetLength (firstTreeStage n) jStar (level + 1)))
    (i : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level))
    (κ : u.I) (p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j h).labels)
    (hb : DirectOccupiedWeightBounds n jStar W L maxDepth level)
    {x : Data (canonicalLeafCallbackRegisters maxDepth)} :
    let banks := canonicalLeafPreparationBanks maxDepth
    let cfg := configuration tower trunc hStar
    let J := firstTreeStage n
    let H := answerLeafScratchBase .direct W n jStar level
    let span := n / answerScratchSliceCount maxDepth
    let D := H + 9 * span
    let ans := (u.leafLayout cfg h).answerCoord.symm i.modNat
    let input := n :: b :: (pack W query ++ pack W db)
    let value := directLeafFlattenedContribution u cfg h db query
    (∀ d ≤ level, directLeafWeightStageInstallTime J jStar d +
      (8 + (directSelectorStageTime n J jStar prepTime rowTime d + (7 * targetLength J jStar (d + 1) + 10))) ≤
      stageTime) →
    (∀ mem, CanonicalAncestorScalarRowsAt (n := n) (J := J) (level := level) tower trunc hStar H span i.divNat.val mem →
      DirectSelectorContinuation (n := n) (W := W) (L := L) (H := H) (stride := span)
        (level := level) (slot := i.divNat.val) stages prepTime rowTime tower trunc hStar mem) →
    DirectOccupiedAfterScalars (W := W) (b := b) (maxDepth := maxDepth)
      banks outputs tower trunc hStar u h db query i κ p x →
    (∃ ζ, DirectOccupiedTerminalArrays u cfg h query κ p outputs D ζ x) →
    ∃ y, ExecBounded W L (directOccupiedWeightCode maxDepth jStar level stages outputs) x y
        (directLeafWeightsTime J jStar level stageTime) ∧
      DirectScalarFrame (W := W) banks.fold input value i y ∧
      y.regs (leafPreparationValidityReg banks) = 1 ∧
      PrepComponentLayoutRegisters H J jStar (level + 1) i.divNat.val
        (y.comap (leafPreparationDecoderBank banks)) ∧
      LeafPreparationHeaderAt (leafPreparationHeaderBank banks) J jStar H span y ∧
      DirectCanonicalRecordSources W H J jStar (level + 1) D
        (directRecordSteps u.path κ (p, fun _ => 0) (directLeafPositionBase H J jStar (level + 1))) y.mem ∧
      y.regs outputs.weight = (directScalarWeight u cfg h κ p ans.1 ans.2).val ∧
      (∃ ζ, DirectOccupiedTerminalArrays u cfg h query κ p outputs D ζ y) ∧
      (∀ addr < D, y.mem addr = x.mem addr) := by
  intro banks cfg J H span D ans input value hTime hContinuation hx hArrays
  let weights := directCanonicalLeafWeightBanks maxDepth
  let keep := directOccupiedWeightKeep outputs
  obtain ⟨⟨origin, hSlot, hFold, _, hPrepared, hValid, _, hSources⟩, hScalars⟩ := hx
  obtain ⟨ζ, hArrays⟩ := hArrays
  have hMemContinuation (mem : ℕ → ℕ)
      (hm : ∀ addr < directLeafWeightRadixBase H span, mem addr = x.mem addr) :
      DirectSelectorContinuation (n := n) (W := W) (L := L) (H := H) (stride := span)
        (level := level) (slot := i.divNat.val) stages prepTime rowTime tower trunc hStar mem :=
    hContinuation mem (hScalars.frame_slice hb.scalars (fun addr _ ha =>
      hm addr (ha.trans_le (by unfold directLeafWeightRadixBase; omega))))
  obtain ⟨picks, hPairs, hOrdinals, hWeights, hProviders⟩ :=
    direct_leaf_weight_picks_of_retained_ancestors tower trunc hStar u h hu κ p stages prepTime rowTime i
      hb.initial hb.ancestry hSlot hPrepared hValid hb.work hb.moduli hMemContinuation
  let work := directCanonicalLeafWeightWorkBank maxDepth
  let decoder := leafPreparationDecoderBank banks
  let setup (d : Fin (level + 1)) := directLeafWeightStageInstallCode weights work decoder jStar d.val
  let setupTime (d : Fin (level + 1)) := directLeafWeightStageInstallTime J jStar d.val
  let sweepKeep := directLeafWeightSweepKeep weights keep
  have hDepth (d : Fin (level + 1)) : d.val ≤ level := Nat.le_of_lt_succ d.isLt
  have hKeepSupport (k : Fin (canonicalLeafCallbackRegisters maxDepth)) (hk : keep k) :
      k.val < 460 ∨ (552 ≤ k.val ∧ k.val < 552 + (leafPackedOracleRegisters maxDepth + 180)) := by
    rcases hk with hk | hk
    · exact Or.inl (hk.trans (by decide))
    · exact place.arrays k hk
  have hFoldKeep (k : Fin 64) : keep (banks.fold k) :=
    Or.inl (show 0 + k.val < 231 by have := k.isLt; omega)
  have hDecoderKeep (k : Fin 144) : keep (decoder k) := Or.inl (show 65 + k.val < 231 by have := k.isLt; omega)
  have hHeaderKeep (k : Fin 7) : keep (weights.header k) :=
    Or.inl (show 65 + (144 + k.val) < 231 by have := k.isLt; omega)
  have hFull : H + 16 * span ≤ L := by
    have h16 : 16 ≤ answerScratchSliceCount maxDepth := by unfold answerScratchSliceCount; omega
    exact (Nat.add_le_add_left ((Nat.mul_le_mul_right span h16).trans
      (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self ..)) H).trans hb.ancestry.bound
  have hShort : H + 12 * span ≤ L := (show H + 12 * span ≤ H + 16 * span by omega).trans hFull
  have hTop : jStar < J := h.trans_le (u.stage_eq.trans_le (Nat.sub_le ..))
  have hInstall (d : Fin (level + 1)) (reference : Data (canonicalLeafCallbackRegisters maxDepth))
      (hm : ∀ addr < directLeafWeightRadixBase H span, reference.mem addr = x.mem addr)
      (hr : ∀ k, keep k → reference.regs k = x.regs k) :
      let e := (picks d).entry
      DirectLeafWeightStageInstall (W := W) (L := L) (T := setupTime d) (H := H) (span := span)
        weights e (DirectSelectorArguments e.task W L H span) (setup d) sweepKeep reference := by
    let e := (picks d).entry
    let retained : Data (canonicalLeafCallbackRegisters maxDepth) := ⟨x.regs, reference.mem⟩
    have hRetained := hPrepared.weight_frame hTop hb.initial hb.work hb.moduli hm
    have hRefValid : reference.regs (decoder 94) = 1 := (hr _ (hDecoderKeep 94)).trans hValid
    have hRef : DirectLeafPreparedComponent decoder weights.header W H J jStar level i.divNat.val span
        trunc hStar origin reference := by
      have hd (k : Fin 144) : (reference.comap decoder).regs k = (retained.comap decoder).regs k :=
        hr _ (hDecoderKeep k)
      have hh (k : Fin 7) : reference.regs (weights.header k) = retained.regs (weights.header k) :=
        hr _ (hHeaderKeep k)
      refine ⟨⟨PrepComponentLayoutRegisters.frame hRetained.ancestors.layout (fun k _ => hd k),
        ?_, ?_, ?_, hRetained.ancestors.component, hRetained.ancestors.preservedPrefix⟩,
        LeafPreparationHeaderAt.frame hRetained.headerAt (fun k _ => hh k), ?_⟩
      · change reference.regs (decoder 94) = 1 ↔ _
        rw [hr _ (hDecoderKeep 94)]
        exact hRetained.ancestors.valid
      · intro hDone _
        exact hRetained.ancestors.root hDone hValid
      · intro k hk hDone _
        exact hRetained.ancestors.rows k hk hDone hValid
      · intro _
        obtain ⟨hm1, hm2, hm3⟩ := hRetained.modulus hValid
        exact ⟨(hh 1).trans hm1, hm2, hm3⟩
    exact direct_leaf_weight_stage_install_of_prepared weights work sweepKeep tower trunc hStar e d.isLt
      (direct_canonical_leaf_weight_install_placement ((hDepth d).trans hb.ancestry.depth) keep hKeepSupport)
      (fun k => Or.inl (hDecoderKeep k))
      (fun k => Or.inl (hHeaderKeep k)) hRef hRefValid (hPairs d)
      hb.fit hFull hb.work hb.initial hb.rootWidth hb.childWidth hb.component
      (fun k hk => hb.dimensions k (hk.trans (hDepth d)))
  have hDigit : weights.digit.Injective := by
    intro a b he
    apply Fin.ext
    have hv : 460 + a.val = 460 + b.val := congrArg Fin.val he
    omega
  have hGather : weights.gather.Injective := by
    intro a b he
    apply Fin.ext
    have hv : 494 + a.val = 494 + b.val := congrArg Fin.val he
    omega
  have hDigitLoop (a : Fin 23) (b : Fin 11) : weights.digit a ≠ weights.loop b := by
    intro he
    have hv : 460 + a.val = 483 + b.val := congrArg Fin.val he
    have := a.isLt
    omega
  have hInitSource (a : Fin 4) (k : Fin 23) : directLeafWeightInitSources weights a ≠ weights.digit k := by
    intro he
    have hv := congrArg Fin.val he
    fin_cases a
    · change 209 = 460 + k.val at hv
      omega
    · change 3 = 460 + k.val at hv
      omega
    · change 212 = 460 + k.val at hv
      omega
    · change 213 = 460 + k.val at hv
      omega
  have hDigitKeep (k : Fin 23) : ¬keep (weights.digit k) := by
    intro hk
    have hv := hKeepSupport _ hk
    change 460 + k.val < 460 ∨ (552 ≤ 460 + k.val ∧
      460 + k.val < 552 + (leafPackedOracleRegisters maxDepth + 180)) at hv
    have := k.isLt
    omega
  have hGatherKeep (k : Fin 7) : ¬sweepKeep (weights.gather k) := by
    rintro (hk | he)
    · have hv := hKeepSupport _ hk
      change 494 + k.val < 460 ∨ (552 ≤ 494 + k.val ∧
        494 + k.val < 552 + (leafPackedOracleRegisters maxDepth + 180)) at hv
      have := k.isLt
      omega
    · have hv : 494 + k.val = 460 + 19 := congrArg Fin.val he
      omega
  have hResultKeep (hResultDigit : outputs.weight ≠ weights.digit 19) : ¬sweepKeep outputs.weight := by
    rintro ((hPrefix | hArray) | hDigit)
    · exact (Nat.not_lt_of_ge place.result) hPrefix
    · exact place.separate hArray
    · exact hResultDigit hDigit
  have hHeader (k : Fin 7) : x.regs (weights.header k) = canonicalSelectorHeaderWords J jStar H span H (H + span) k := by
    fin_cases k
    · exact hPrepared.headerAt.initialStage
    · exact (hPrepared.modulus hValid).1
    · exact hPrepared.headerAt.degree
    · exact hPrepared.headerAt.scratchBase
    · exact hPrepared.headerAt.sliceWidth
    · exact hPrepared.headerAt.componentBase
    · exact hPrepared.headerAt.stageModuliBase
  have hAnswer : (u.answerCoord (ans.1, ans.2)).val = i.modNat.val :=
    congrArg Fin.val ((u.leafLayout cfg h).answerCoord.apply_symm_apply i.modNat)
  have hDigitResult : outputs.weight ≠ weights.digit 19 := by
    intro he
    have hv : outputs.weight.val = 460 + 19 := congrArg Fin.val he
    exact place.digit hv
  obtain ⟨y, hy, hyWeight, hyMem, hyKeep⟩ :=
    direct_leaf_weights_execBounded hu h κ p ans.1 ans.2 weights outputs.weight keep stages prepTime rowTime setup setupTime
      picks (fun d => by simpa only [hAnswer] using hOrdinals d) hWeights hProviders hInstall
      (fun d => direct_canonical_leaf_weight_stage_placement ((hDepth d).trans hb.ancestry.depth) keep hKeepSupport)
      hDigit hGather hDigitLoop hInitSource hDigitKeep hGatherKeep (hResultKeep hDigitResult) hHeaderKeep hHeader
      (hFold.coordinate.trans hAnswer.symm) hb.width hb.stage
      (fun d hd => hb.dimensions d (Nat.le_of_lt_succ hd)) hb.radix hb.digits (hb.fit.of_le hShort) hShort
      (fun d => (direct_leaf_weight_row_length _).trans_le (hb.rows d.val (hDepth d)))
      (fun d => by simpa only [setupTime, direct_leaf_weight_row_length] using hTime d.val (hDepth d))
  have hyFold := hFold.frame_scratch hb.width (fun k _ => hyKeep _ (hFoldKeep k))
    (fun addr ha => hyMem addr (ha.trans_le (Nat.le_add_right ..)))
  have hyValid := (hyKeep _ (hDecoderKeep 94)).trans hValid
  have hBase : prepComponentModuliBase H J jStar (level + 1) ≤ D := by
    have hWork : prepComponentWorkspaceEnd H J jStar (level + 1) ≤ H + span := hb.work
    unfold prepComponentWorkspaceEnd prepComponentScalarBase at hWork
    unfold D
    omega
  refine ⟨y, hy, hyFold, hyValid, ?_, ?_, hSources.frame hb.initial (fun addr ha => hyMem addr (ha.trans_le hBase)),
    hyWeight, ⟨ζ, ?_⟩, hyMem⟩
  · exact PrepComponentLayoutRegisters.frame hPrepared.ancestors.layout (fun k _ => hyKeep _ (hDecoderKeep k))
  · exact LeafPreparationHeaderAt.frame hPrepared.headerAt (fun k _ => hyKeep _ (hHeaderKeep k))
  · exact hArrays.frame (hyKeep _ (Or.inr (by simp))) (hyKeep _ (Or.inr (by simp)))
      (hyKeep _ (Or.inr (by simp))) (hyKeep _ (Or.inr (by simp))) hyMem

/-- Pair a summary program that retains the occupied scalar state with the
concrete weight program expected by the occupied schedule. -/
theorem direct_occupied_summary_weight_callbacks_of_weight
    {W L n jStar level j b maxDepth Tsummary stageTime : ℕ}
    (outputs : DirectOccupiedOutputRegs (canonicalLeafCallbackRegisters maxDepth))
    (place : DirectOccupiedWeightPlacement maxDepth outputs)
    (stages : DirectSelectorStages) (prepTime rowTime : ℕ → ℕ)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (u : TaskAt n (firstTreeStage n) jStar level j) (h : jStar < j)
    (hu : CanonicalTaskAncestry (configuration tower trunc hStar) u)
    (db : Bits n) (query : Bits (targetLength (firstTreeStage n) jStar (level + 1)))
    (hb : DirectOccupiedWeightBounds n jStar W L maxDepth level)
    (summary : Code Basis.standard (canonicalLeafCallbackRegisters maxDepth)) :
    let banks := canonicalLeafPreparationBanks maxDepth
    let cfg := configuration tower trunc hStar
    let J := firstTreeStage n
    let H := answerLeafScratchBase .direct W n jStar level
    let span := n / answerScratchSliceCount maxDepth
    let D := H + 9 * span
    let Slot := Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level)
    let afterScalars := DirectOccupiedAfterScalars (W := W) (b := b) (maxDepth := maxDepth)
      banks outputs tower trunc hStar u h db query
    (∀ d ≤ level, directLeafWeightStageInstallTime J jStar d +
      (8 + (directSelectorStageTime n J jStar prepTime rowTime d + (7 * targetLength J jStar (d + 1) + 10))) ≤
      stageTime) →
    (∀ (i : Slot) mem,
      CanonicalAncestorScalarRowsAt (n := n) (J := J) (level := level) tower trunc hStar H span i.divNat.val mem →
      DirectSelectorContinuation (n := n) (W := W) (L := L) (H := H) (stride := span)
        (level := level) (slot := i.divNat.val) stages prepTime rowTime tower trunc hStar mem) →
    (∀ i κ p x, afterScalars i κ p x →
      ∃ y, ExecBounded W L summary x y Tsummary ∧ afterScalars i κ p y ∧
        ∃ ζ, DirectOccupiedTerminalArrays u cfg h query κ p outputs D ζ y) →
    DirectOccupiedSummaryWeightCallbacks (W := W) (L := L) (b := b) (maxDepth := maxDepth)
      (Tsummary := Tsummary) (Tweight := directLeafWeightsTime J jStar level stageTime)
      banks outputs tower trunc hStar u h db query summary (directOccupiedWeightCode maxDepth jStar level stages outputs) := by
  intro banks cfg J H span D Slot afterScalars hTime hContinuation hSummary
  refine ⟨fun i κ p x => afterScalars i κ p x ∧
    ∃ ζ, DirectOccupiedTerminalArrays u cfg h query κ p outputs D ζ x, hSummary, ?_⟩
  intro i κ p x hx
  obtain ⟨y, hy, hFold, hValid, hLayout, hHeader, hSources, hWeight, hArrays, _⟩ :=
    direct_occupied_weight_execBounded outputs place stages prepTime rowTime tower trunc hStar u h hu
      db query i κ p hb hTime (hContinuation i) hx.1 hx.2
  exact ⟨y, hy, hFold, hValid, hLayout, hHeader, hSources, hWeight, hArrays⟩

/-- The direct leaf admission already bounds the initializer dimensions,
component workspace, and provider windows. The two extra room estimates are
for the colex table and the retained rows. -/
theorem DirectWideAdmission.occupied_weight_bounds {n t jStar W L T : ℕ} {server : Fin (t + 1)}
    (h : DirectWideAdmission n t jStar W L T server) (hn : 2 ≤ n) (ht : 2 ≤ t) (hStar : 1 ≤ jStar)
    (hTree : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) (hAddress : n + L ≤ 2 ^ W)
    (hDigits : 8 * (serverLeafLevel t server + 1) ≤ n / answerScratchSliceCount (Nat.clog 2 (t + 1)))
    (hRows : ∀ d ≤ serverLeafLevel t server, targetLength (firstTreeStage n) jStar (d + 1) ≤
      (n / answerScratchSliceCount (Nat.clog 2 (t + 1))) / (serverLeafLevel t server + 1)) :
    DirectOccupiedWeightBounds n jStar W L (Nat.clog 2 (t + 1)) (serverLeafLevel t server) := by
  obtain ⟨_, hJ, _, hChild, _, hFit, hWork⟩ := direct_wide_prefix_admission hn ht hStar hTree hAddress h
  have hLevel := (server_leaf_level_lt_clog ht server).le
  refine ⟨h.setup.width_pos, h.setup.stage, hJ, hFit, by simpa only [two_mul] using h.rootWidth, hChild.le,
    h.setup.components, h.moduli, ?_, hDigits, hRows, hWork, h.room.moduli,
    (Nat.mul_le_mul_right _ hLevel).trans h.room.scalars, h.selector_ancestry_bounds ht⟩
  intro d hd
  let hdims := h.setup.levels d hd
  exact ⟨hdims.caps, hdims.query, hdims.answer, hdims.output⟩

/-- For fixed tree and cutoff, the canonical slice subdivision gives room for
every leaf's digit table and every retained colex row. -/
theorem eventually_direct_occupied_weight_bounds (hcounts : Statements.lem_depir_counts)
    {t jStar : ℕ} (ht : 2 ≤ t) (hStar : 1 ≤ jStar) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n → Nat.clog 2 (t + 1) * jStar < firstTreeStage n →
      ∀ (server : Fin (t + 1)) (W L T : ℕ), n + L ≤ 2 ^ W → DirectWideAdmission n t jStar W L T server →
      DirectOccupiedWeightBounds n jStar W L (Nat.clog 2 (t + 1)) (serverLeafLevel t server) := by
  let depth := Nat.clog 2 (t + 1)
  let slices := answerScratchSliceCount depth
  let C := 21 + 4 * (2 : ℝ) ^ ((jStar + 1) * depth + 1)
  have hDepth : 0 < depth := Nat.clog_pos (by decide) (by omega)
  have hSlices : 0 < slices := by unfold slices answerScratchSliceCount; omega
  filter_upwards [eventually_answer_scratch_slice_room (Nat.mul_pos hSlices hDepth),
    eventually_level_factor_le depth C (δ := 1 / 2) (by norm_num),
    eventually_ge_atTop (8 * depth * slices)] with n hRoom hSize hDigit
  intro hn hTree server W L T hAddress h
  have hLevel : serverLeafLevel t server < depth := server_leaf_level_lt_clog ht server
  have hCount : serverLeafLevel t server + 1 ≤ depth := Nat.succ_le_of_lt hLevel
  apply h.occupied_weight_bounds hn ht hStar hTree hAddress
  · exact (Nat.mul_le_mul_left 8 hCount).trans ((Nat.le_div_iff_mul_le hSlices).mpr hDigit)
  · intro d hd
    have hdDepth := hd.trans_lt hLevel
    have hBudget := selector_product_budget_le_at_depth hcounts hStar hTree hdDepth
    let S : ℝ := targetLength (firstTreeStage n) jStar (d + 1)
    let B : ℝ := 4 * (S + 1) + 1
    have hS : 0 ≤ S := by positivity
    have hB : 1 ≤ B := by unfold B; linarith
    have hSB : S ≤ B := by unfold B; linarith
    have hB4 : B ≤ B ^ (4 : ℕ) := by
      simpa only [pow_one] using (pow_le_pow_right₀ hB (show 1 ≤ (4 : ℕ) by decide))
    have hCast : S ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      refine ((hSB.trans hB4).trans ?_).trans (hBudget.trans (hSize ⟨d, hdDepth⟩))
      have hPos : 0 ≤ B ^ (4 : ℕ) := by positivity
      linarith
    have hEach : targetLength (firstTreeStage n) jStar (d + 1) ≤ (n / slices) / depth := by
      rw [Nat.div_div_eq_div_mul]
      exact hRoom.2 _ hCast
    exact hEach.trans (Nat.div_le_div_left hCount (Nat.succ_pos _))

end DesignPIR.Lib.RTreeTime
