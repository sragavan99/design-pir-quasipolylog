import DesignPIR.Lib.TreeServers.CanonicalSelectorChildSetup
import DesignPIR.Lib.TreeServers.CanonicalRecursiveSelector

/-! Exact table providers at the root and after one native recursive child step. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM Finset RamKit Summaries SummariesAlt Tables TreeBuild TreeClient TreeMain DesignPIR.WordRAM

set_option autoImplicit false

theorem canonical_selector_provider_root {W L n jStar base maxDepth component moduli : ℕ}
    (memory : ℕ → ℕ) (hn : 2 ≤ n) (hj : jStar ≤ firstTreeStage n) (hW : logWidth 5 n ≤ W)
    (hRoom : rootSelectorProductWords (lagrangeWidth (firstTreeStage n)) (lagrangeQueryCap (firstTreeStage n)) ≤
      n / answerScratchSliceCount maxDepth)
    (hFit : Fits W (base + n)) (hBound : base + n ≤ L) :
    let stride := n / answerScratchSliceCount maxDepth
    let outer := canonicalSelectorProviderBase base stride
    let r := recursiveSelectorProviderSlots 7 0
    let words := canonicalSelectorHeaderWords (firstTreeStage n) jStar base stride component moduli
    ExactSelectorTableProvider (W := W) (L := L) (cost := canonicalRootSelectorTime n jStar)
      (base := outer) (span := canonicalSelectorProviderSpan stride 0)
      (rootTask n) le_rfl 0 () (selectorOrdinal (Equiv.refl _) (lagrangeQueryCap (firstTreeStage n)))
      rootLetterCoord r.tableRegs (canonicalSelectorTableCode jStar 0 0)
      (SelectorHeaderReady r.global words outer memory) := by
  intro stride outer r words
  have hReady : ∀ x y, SelectorHeaderReady r.global words outer memory x →
      FrameWords x y outer (canonicalSelectorProviderSpan stride 0) →
      (∀ i : Fin 7, y.regs (r.global i) = x.regs (r.global i)) →
      SelectorHeaderReady r.global words outer memory y :=
    fun _ _ hx hFrame hReg => hx.of_frame hReg (fun a ha => hFrame a (.inl ha))
  exact canonical_root_selector_table_provider canonicalSelectorHeader _
    (fun _ hx => ⟨hx.registers 0, hx.registers 1, hx.registers 2, hx.registers 3, hx.registers 4⟩)
    hReady hn hj hW hRoom hFit hBound

private theorem canonical_provider_region_mono (base stride level : ℕ) {i k : Fin 20} (h : i ≤ k) :
    nonrootSliceBase base stride level i ≤ nonrootSliceBase base stride level k :=
  Nat.add_le_add_left (Nat.mul_le_mul_right stride (Nat.add_le_add_left h _)) base

/-- Fitted common slice endpoints and packed inputs of the child provider. -/
structure CanonicalSelectorChildProviderBounds (W L J jStar d count H base stride : ℕ) : Prop
    extends CanonicalSelectorChildSetupBounds W L J jStar d count H base stride where
  width : lagrangeWidth (J - (d + 1) * jStar) ≤ W
  digit : (depirLevelBounds J jStar (d + 1)).alphabetLog < W
  record : (depirLevelBounds J jStar (d + 1)).alphabetLog * lagrangeWidth (J - (d + 1) * jStar) ≤ W
  field : stageFieldDegree jStar < W
  room : CanonicalNonrootSliceRoom stride (lagrangeWidth (J - (d + 1) * jStar))
    (targetLength J jStar (d + 1)) (selectorDegree jStar (d + 1))
    (queryCap J jStar (d + 1)) (lagrangeQueryCap (J - (d + 1) * jStar))
  span_fit : Fits W (canonicalSelectorProviderBase base stride + canonicalSelectorProviderSpan stride (d + 1))
  span_bound : canonicalSelectorProviderBase base stride + canonicalSelectorProviderSpan stride (d + 1) ≤ L

set_option maxHeartbeats 1600000 in
open Classical in
/-- Execute the child setup and binary product using the exact selected factor call.
Only the active factor implementation and its retained state are needed from the recursion. -/
theorem canonical_selector_provider_child_step
    {n J jStar d W L count H base stride moduli rowTime : ℕ}
    (u : TaskAt n J jStar d (J - d * jStar)) (cfg : Configuration jStar)
    (hj : jStar < J - d * jStar)
    (κ : u.I) (p : TabulationPair u.Alphabet (cfg.stage _ hj).labels)
    (row : InverseDescriptor) (memory : ℕ → ℕ)
    (hDesc : Block.HoldsList (prepComponentDescriptorBase H count + 6 * d) row.words memory)
    (hDescEnd : prepComponentDescriptorBase H count + 6 * d + row.words.length ≤
      canonicalSelectorProviderBase base stride)
    (provider : Code Basis.standard (recursiveSelectorRegisters 7 d))
    (hb : CanonicalSelectorChildProviderBounds W L J jStar d count H base stride)
    (factorReady : Data (recursiveSelectorFactorRegisters 7 (recursiveSelectorRegisters 7 d)) → Prop) :
    let child := u.child cfg hj
    let banks := canonicalSelectorChildBanks jStar count d
    let native := recursiveSelectorProviderSlots 7 (d + 1)
    let regions := canonicalNonrootRegions base stride (d + 1)
    let outer := canonicalSelectorProviderBase base stride
    let span := canonicalSelectorProviderSpan stride (d + 1)
    let words := canonicalSelectorHeaderWords J jStar base stride H moduli
    let ready := SelectorHeaderReady native.global words outer memory
    let j := J - d * jStar - jStar
    let N := targetLength J jStar (d + 1)
    let limit := lagrangeQueryCap j
    let cap := selectorDegree jStar (d + 1) * limit
    let factor := selectedNonrootFactorCode banks.factor.slots banks.factor.arity banks.factor.len
      banks.factor.diamond banks.factor.padding (recursiveGenuineSelectorFactorCode jStar banks.factor provider)
    (∀ x v y : Data (CanonicalNonrootRegisters d), ready x →
      CanonicalSelectorChildSetupAt W J jStar d H base stride moduli count row x v y →
      factorReady (y.comap (canonicalSelectorFactorMount d))) →
    (∀ active ≤ limit, SelectedFactorRowCall W L rowTime active regions.factors factor banks.factor.slots
      (fun a => (child.letterCoord a).val) (fun i a =>
        (uniformPaddedSelectorFactor child.task child.arity_le child.diamond (κ, p)
          child.targetCoord 0 (selectorDegree jStar (d + 1)) jStar i a).coefficients) factorReady) →
    (∀ x y, factorReady x → y.regs = x.regs →
      (∀ addr < regions.factors.source, y.mem addr = x.mem addr) → factorReady y) →
    ExactSelectorTableProvider (W := W) (L := L) (base := outer) (span := span)
      (cost := canonicalSelectorChildPrepareTime J jStar d +
        nonrootTableProductTime (lagrangeWidth j) N cap limit rowTime (stageFieldDegree jStar))
      child.task child.arity_le child.diamond (κ, p) child.queryCoord child.letterCoord native.tableRegs
      (recursiveSelectorStepCode jStar banks provider) ready := by
  intro child banks native regions outer span words ready j N limit cap factor hFactorSetup hCall hFrame
  let par := recursiveSelectorProviderSlots 7 d
  let place := recursive_selector_row_placement par
  have hStage : J - (d + 1) * jStar = j := by
    simp [j, Nat.add_mul, Nat.sub_sub]
  have hRoom : CanonicalNonrootSliceRoom stride (lagrangeWidth j) N
      (selectorDegree jStar (d + 1)) cap limit := by
    simpa only [queryCap, hStage] using hb.room
  have hWithin' := canonical_nonroot_regions_within_provider (base := base) (level := d + 1) hRoom
  have hWithin : SelectorTableProductWithin regions (lagrangeWidth j) N
      (selectorDegree jStar (d + 1)) cap limit outer span := by
    have hSpan : (20 * (d + 1) + 19) * stride ≤ span :=
      Nat.mul_le_mul_right _ (by omega : 20 * (d + 1) + 19 ≤ 20 * ((d + 1) + 1))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      first
      | exact ⟨hWithin'.pairs.1, hWithin'.pairs.2.trans (Nat.add_le_add_left hSpan _)⟩
      | exact ⟨hWithin'.factors.1, hWithin'.factors.2.trans (Nat.add_le_add_left hSpan _)⟩
      | exact ⟨hWithin'.metadata.1, hWithin'.metadata.2.trans (Nat.add_le_add_left hSpan _)⟩
      | exact ⟨hWithin'.factorScratch.1, hWithin'.factorScratch.2.trans (Nat.add_le_add_left hSpan _)⟩
      | exact ⟨hWithin'.identity.1, hWithin'.identity.2.trans (Nat.add_le_add_left hSpan _)⟩
      | exact ⟨hWithin'.productScratch.1, hWithin'.productScratch.2.trans (Nat.add_le_add_left hSpan _)⟩
      | exact ⟨hWithin'.descriptors.1, hWithin'.descriptors.2.trans (Nat.add_le_add_left hSpan _)⟩
      | exact ⟨hWithin'.rank.1, hWithin'.rank.2.trans (Nat.add_le_add_left hSpan _)⟩
  apply exact_selector_table_provider_for_task child
  refine recursive_selector_step_table_provider child.task child.arity_le child.diamond (κ, p)
    child.targetCoord child.letterCoord child.degree_le native.tableRegs banks provider regions ready factorReady
    place.call place.call_outside place.selection place.rows place.product place.selection_rows
    place.selection_product place.rows_product rfl hb.field hWithin hb.span_fit hb.span_bound ?_ ?_ ?_ ?_
  · intro x a ha z hx hMask hRecord
    let active := (selectorPairsOfRecord z a).length
    have hActive : active = a.card := selector_pairs_card child.letterCoord z a
    have haLimit : active ≤ limit := hActive.trans_le (mem_filter.mp ha).2
    have haWidth : active ≤ lagrangeWidth j := hActive.trans_le (by simpa using card_le_univ a)
    have hAt : Block.HoldsList (prepComponentDescriptorBase H count + 6 * d) row.words x.mem :=
      hDesc.frame (fun addr _ hh => hx.memory_eq _ (hh.trans_le hDescEnd))
    obtain ⟨v, y, hy, hSetup⟩ := canonical_selector_child_prepare_execBounded hb.toCanonicalSelectorChildSetupBounds
      hx.registers row hAt
    have hReady := hx.of_frame hSetup.header (fun addr ha => hSetup.frame addr (.inl ha))
    have hEnd12 : nonrootSliceBase base stride (d + 1) 12 + 2 * lagrangeWidth j ≤ outer + span :=
      hWithin.pairs.2
    have hEnd16 : nonrootSliceBase base stride (d + 1) 16 ≤ outer + span :=
      (Nat.le_add_right ..).trans hWithin.productScratch.2
    have hzFit : Fits W (recordCode child.letterCoord z).val :=
      (recordCode child.letterCoord z).isLt.trans_le (Nat.pow_le_pow_right (by decide) (by
        simpa only [hStage] using hb.record))
    have haFit : Fits W (recordPositionMask a) := by
      rw [← finset_position_mask_eq_record_position_mask]
      exact (finsetPositionMask_fits a).trans_le (Nat.pow_le_pow_right (by decide) (by
        simpa only [hStage] using hb.width))
    have hMask' := hMask.trans ((entry_mask_eq_finset_position_mask a).trans
      (finset_position_mask_eq_record_position_mask a))
    have hDigits : Fits W (2 ^ (depirLevelBounds J jStar (d + 1)).alphabetLog) :=
      Nat.pow_lt_pow_right (by decide) hb.digit
    have hShift : Fits W ((depirLevelBounds J jStar (d + 1)).alphabetLog *
        lagrangeWidth (J - (d + 1) * jStar)) := hb.record.trans_lt Nat.lt_two_pow_self
    have hPairEnd : nonrootSliceBase base stride (d + 1) 12 +
        2 * lagrangeWidth (J - (d + 1) * jStar) ≤ outer + span := by
      simpa only [hStage] using hEnd12
    have hSelection := hSetup.selectionInputs hRecord hMask' hzFit haFit hDigits hShift
      (hb.span_fit.of_le hPairEnd) (hPairEnd.trans hb.span_bound)
    have hRows := hSetup.factorRowsInputs hb.room (hStage.symm ▸ haWidth) (hStage.symm ▸ haLimit)
      (hb.span_fit.of_le hEnd16) (hEnd16.trans hb.span_bound)
    have hProduct := hSetup.productInputs (active := active)
    rw [hStage] at hSelection
    rw [queryCap, hStage] at hProduct
    refine ⟨y, hy, hReady, hSetup.frame, hSelection, hCall _ haLimit, hRows, hProduct, ?_, hFactorSetup x v y hx hSetup⟩
    · exact canonical_nonroot_regions_layout hRoom haLimit
  · intro active ha x y hx hr hm
    exact hFrame x y hx hr (fun a ha => hm a (.inl ha))
  · intro active ha x y hx hr hm
    have hRegion (i : Fin 20) (hi : (12 : Fin 20) ≤ i) :
        regions.factors.source ≤ nonrootSliceBase base stride (d + 1) i :=
      canonical_provider_region_mono _ _ _ hi
    exact hFrame x y hx hr (fun a ha =>
      hm a (.inl (ha.trans_le ((hRegion 14 (by decide)).trans (Nat.le_add_right ..))))
        (.inl (ha.trans_le (hRegion 15 (by decide)))) (.inl (ha.trans_le (hRegion 16 (by decide))))
        (.inl (ha.trans_le (hRegion 17 (by decide)))) (.inl (ha.trans_le (hRegion 18 (by decide)))))
  · intro x y hx hm hr
    refine hx.of_frame ?_ (fun a ha => hm a (.inl ha))
    intro i
    obtain ⟨h₁, h₂, h₃⟩ := recursive_selector_child_global_disjoint par i
    exact hr _ (fun k => (h₁ k).symm) (fun k => (h₂ k).symm) (fun k => (h₃ k).symm)

end DesignPIR.Lib.TreeServers
