import DesignPIR.Lib.RTreeTime.DirectComponentGeometry
import DesignPIR.Lib.RTreeTime.DirectNonrootSelector
import DesignPIR.Lib.RTreeTime.DirectParentRecordLift
import DesignPIR.Lib.RTreeTime.DirectRootSelector
import DesignPIR.Lib.TreeServers.CanonicalSelectorAncestry

/-! Exact wide decoding-weight providers along the retained component ancestry. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM Finset RamKit RAddr Summaries SummariesAlt
  Tables TreeBuild TreeClient TreeMain TreeServers

open private selector_ordinal_mask_coord_symm_val from DesignPIR.Lib.TreeServers.CanonicalRecursiveSelector
open private canonical_selector_provider_window from DesignPIR.Lib.TreeServers.CanonicalSelectorAncestry

set_option autoImplicit false

/-- Fixed preparation code and a factor code generator with access to the parent provider. -/
structure DirectSelectorStages where
  prepare (d : ℕ) : Code Basis.standard (recursiveSelectorRegisters 7 (d + 1))
  factor (d : ℕ) (parent : Code Basis.standard (recursiveSelectorRegisters 7 d)) :
    Code Basis.standard (recursiveSelectorLevelBanks 7 d).factor.size

/-- Retain the native bank layout and use the array-backed preparation code. -/
def DirectSelectorStages.banks (stages : DirectSelectorStages) (d : ℕ) :
    RecursiveSelectorRowBanks (recursiveSelectorRegisters 7 d) (recursiveSelectorRegisters 7 (d + 1)) :=
  { recursiveSelectorLevelBanks 7 d with prepare := stages.prepare d }

/-- At each depth, the factor code receives the fixed provider from the preceding depth. -/
def DirectSelectorStages.code (stages : DirectSelectorStages) :
    (d : ℕ) → Code Basis.standard (recursiveSelectorRegisters 7 d)
  | 0 => wideCanonicalRootSelectorCode canonicalSelectorHeader
  | d + 1 => directNonrootSelectorStepCode (stages.banks d) (stages.factor d (stages.code d))

/-- The common provider header and the retained memory below the provider workspace. -/
abbrev DirectSelectorReady (d J jStar H stride : ℕ) (memory : ℕ → ℕ) :
    Data (recursiveSelectorRegisters 7 d) → Prop :=
  SelectorHeaderReady (recursiveSelectorProviderSlots 7 d).global
    (canonicalSelectorHeaderWords J jStar H stride H (H + stride))
    (canonicalSelectorProviderBase H stride) memory

open private wide_root_selector_setup_keeps_pair from DesignPIR.Lib.RTreeTime.DirectRootSelector
open private rootLoadHeaderCode from DesignPIR.Lib.TreeServers.CanonicalRootSelector
open private nonrootTableProductCounts from DesignPIR.Lib.TreeServers.NonrootTableProduct

/-- Provider banks are disjoint from the global header. A successor only needs
its own preparation to preserve that header. -/
theorem DirectSelectorStages.code_preserves_global (stages : DirectSelectorStages) (d : ℕ) (i : Fin 7)
    (hPrepare : ∀ k, d = k + 1 → (stages.prepare k).Preserves ((recursiveSelectorProviderSlots 7 (k + 1)).global i)) :
    (stages.code d).Preserves ((recursiveSelectorProviderSlots 7 d).global i) := by
  cases d with
  | zero =>
    have hBank (k : Fin 67) :
        recursiveSelectorRootBank 7 k ≠ (recursiveSelectorRootSlots 7).global i :=
      (recursive_selector_root_global_disjoint 7 i k).symm
    change (wideCanonicalRootSelectorCode canonicalSelectorHeader).Preserves
      ((recursiveSelectorRootSlots 7).global i)
    unfold wideCanonicalRootSelectorCode canonicalRootSelectorSetupCode recursiveSelectorRootCode
    refine ⟨⟨?_, Code.preserves_rename_of_forall_ne _ _ _ hBank⟩,
      Code.preserves_rename_of_forall_ne _ _ _ hBank⟩
    simp [rootLoadHeaderCode, Code.Preserves, Op.dest, hBank]
  | succ d =>
    let banks := stages.banks d
    let h := (recursiveSelectorProviderSlots 7 (d + 1)).global i
    obtain ⟨hSelection, hRows, hProduct⟩ :=
      recursive_selector_child_global_disjoint (recursiveSelectorProviderSlots 7 d) i
    have hScan (k : Fin 12) : banks.selection k ≠ h := (hSelection k).symm
    have hRow (k : Fin _) : banks.rows k ≠ h := (hRows k).symm
    have hProd (k : Fin 64) : banks.product k ≠ h := (hProduct k).symm
    change (directNonrootSelectorStepCode banks (stages.factor d (stages.code d))).Preserves h
    unfold directNonrootSelectorStepCode nonrootArrayTableProductCode selectedTableProductCode
    refine ⟨hPrepare d rfl, Code.preserves_rename_of_forall_ne _ _ _ hScan, ?_,
      Code.preserves_rename_of_forall_ne _ _ _ hRow, Code.preserves_rename_of_forall_ne _ _ _ hProd⟩
    simp only [nonrootTableProductCounts, Code.Preserves, Op.dest_bin]
    simp [Op.dest, hRow, hScan, hProd]

/-- The split root preserves its low record limb. The high limb shares a
register with the product workspace and can be retained in the caller's bank. -/
theorem DirectSelectorStages.code_preserves_root_record (stages : DirectSelectorStages) :
    (stages.code 0).Preserves (decodingWeightProviderRegs 0).record := by
  change (wideCanonicalRootSelectorCode canonicalSelectorHeader).Preserves (recursiveSelectorRootBank 7 56)
  exact ⟨wide_root_selector_setup_keeps_pair canonicalSelectorHeader 56 (by decide),
    Code.preserves_rename (recursive_selector_root_bank_injective 7) (by
      decide : wideRootSelectorProductCode.Preserves 56)⟩

/-- The descendant scan reads the record pointer, and the row and product
banks are disjoint from its register. -/
theorem DirectSelectorStages.code_preserves_descendant_record (stages : DirectSelectorStages) (d : ℕ)
    (hPrepare : (stages.prepare d).Preserves (decodingWeightProviderRegs (d + 1)).record) :
    (stages.code (d + 1)).Preserves (decodingWeightProviderRegs (d + 1)).record := by
  let banks := stages.banks d
  let record := (decodingWeightProviderRegs (d + 1)).record
  let place := recursive_selector_row_placement (recursiveSelectorProviderSlots 7 d)
  have hScan : banks.selection 0 = record := rfl
  have hRows (k : Fin _) : banks.rows k ≠ record := fun he => place.selection_rows 0 k (hScan.trans he.symm)
  have hProduct (k : Fin 64) : banks.product k ≠ record :=
    fun he => place.selection_product 0 k (hScan.trans he.symm)
  have hCounter : banks.selection 5 ≠ record := fun he =>
    (by decide : (5 : Fin 12) ≠ 0) (place.selection (he.trans hScan.symm))
  change (directNonrootSelectorStepCode banks (stages.factor d (stages.code d))).Preserves record
  unfold directNonrootSelectorStepCode nonrootArrayTableProductCode selectedTableProductCode
  refine ⟨hPrepare, ?_, ?_, Code.preserves_rename_of_forall_ne _ _ _ hRows,
    Code.preserves_rename_of_forall_ne _ _ _ hProduct⟩
  · rw [← hScan]
    exact Code.preserves_rename place.selection (by decide)
  · simp only [nonrootTableProductCounts, Code.Preserves, Op.dest_bin]
    simp [Op.dest, hRows, hCounter, hProduct]

/-- A bounded provider execution with its workspace frame reestablishes the
forwarded header and retained prefix. -/
theorem DirectSelectorReady.of_execution
    {d J jStar W L T H stride : ℕ} {memory : ℕ → ℕ}
    {x y : Data (recursiveSelectorRegisters 7 d)} {stages : DirectSelectorStages}
    (hx : DirectSelectorReady d J jStar H stride memory x)
    (hy : ExecBounded W L (stages.code d) x y T)
    (hFrame : FrameWords x y (canonicalSelectorProviderBase H stride) (canonicalSelectorProviderSpan stride d))
    (hPrepare : ∀ k, d = k + 1 → ∀ i,
      (stages.prepare k).Preserves ((recursiveSelectorProviderSlots 7 (k + 1)).global i)) :
    DirectSelectorReady d J jStar H stride memory y :=
  hx.of_frame (fun i => hy.regs_eq (stages.code_preserves_global d i (fun k hk => hPrepare k hk i)))
    (fun a ha => hFrame a (.inl ha))

/-- Exact input record and selected positions in the provider's native representation.
The descendant record stays outside the provider workspace. -/
def DirectSelectorArguments {n J jStar d j : ℕ} (u : TaskAt n J jStar d j) (W L H stride : ℕ)
    (mask : Finset (Fin (lagrangeWidth j))) (record : Fin (lagrangeWidth j) → u.Alphabet)
    (x : Data (recursiveSelectorRegisters 7 d)) : Prop :=
  match d, u, x with
  | 0, u, x =>
    let bank := recursiveSelectorRootBank 7
    DirectParentRecordAt W L u.letterCoord record (.root bank) x ∧
      twoWordValue W (x.regs (bank 57)) (x.regs (bank 53)) = recordPositionMask mask ∧
      Fits W (x.regs (bank 57)) ∧ Fits W (x.regs (bank 53))
  | d + 1, u, x =>
    let regs := decodingWeightProviderRegs (d + 1)
    DirectParentRecordAt W L u.letterCoord record (.array regs.record (x.regs regs.record)) x ∧
      x.regs regs.mask = recordPositionMask mask ∧ Fits W (recordPositionMask mask) ∧
      DisjointWords (canonicalSelectorProviderBase H stride) (canonicalSelectorProviderSpan stride (d + 1))
        (x.regs regs.record) (lagrangeWidth j)

/-- Both query enumerations give a subset the same ordinal, so the physical row is unchanged. -/
theorem direct_weight_stage_provider_for_task
    {n J jStar d j r W L cost base span : ℕ}
    (u : TaskAt n J jStar d j) [DecidableEq u.Alphabet]
    (κ : u.I) (row : Fin r) (code : Code Basis.standard r) (ready : Data r → Prop)
    (input : Finset (Fin (lagrangeWidth j)) → (Fin (lagrangeWidth j) → u.Alphabet) → Data r → Prop)
    (h : DirectWeightStageProvider (W := W) (L := L) (cost := cost) (base := base) (span := span)
      u.task u.arity_le u.diamond κ
      (selectorOrdinal u.targetCoord (selectorDegree jStar d * lagrangeQueryCap j)) row code ready input) :
    DirectWeightStageProvider (W := W) (L := L) (cost := cost) (base := base) (span := span)
      u.task u.arity_le u.diamond κ u.queryCoord row code ready input := by
  let e := selectorDegree jStar d
  let k := lagrangeQueryCap j
  let η := selectorOrdinal u.targetCoord (e * k)
  let θ := TreeBuild.maskCoord u.targetCoord e k
  have hLen : maskLength (targetLength J jStar d) (e * k) = targetLength J jStar (d + 1) := by
    rw [targetLength]
    simp only [e, k, u.stage_eq]
  intro x a ha z hx hz
  obtain ⟨y, hy, hyFrame, hyFit, hyBound, hyAt, hyBase⟩ := h x a ha z hx hz
  refine ⟨y, hy, hyFrame, hLen ▸ hyFit, hLen ▸ hyBound, ?_, hyBase⟩
  intro i
  let t := Fin.cast hLen.symm i
  have hi : (u.queryCoord.symm i).val = (θ.symm t).val := rfl
  have hValue : (η.symm t).val = (u.queryCoord.symm i).val :=
    (selector_ordinal_mask_coord_symm_val u.targetCoord t).trans hi.symm
  change y.mem (y.regs row + t.val) = _
  rw [hyAt t]
  exact congrArg (fun s => (cubeCoeff
    (fun q => selectorVector (padSelectors u.arity_le u.diamond (u.task.selectors q κ))
      (⟨⟨a, ha⟩, fun p => z p⟩ : TableCoordinate u.Alphabet (lagrangeQueryDictionary j))) s).val) hValue

set_option maxHeartbeats 1200000 in
open Classical in
/-- The native split-record implementation supplies the fixed provider at depth zero. -/
theorem direct_canonical_selector_root {n jStar W L H maxDepth : ℕ}
    (stages : DirectSelectorStages) (memory : ℕ → ℕ)
    (hW : stageFieldDegree jStar < W)
    (hRoom : rootSelectorProductWords (lagrangeWidth (firstTreeStage n)) (lagrangeQueryCap (firstTreeStage n)) ≤
      n / answerScratchSliceCount maxDepth)
    (hCaps : Fits W ((firstTreeStage n + 1) ^ 2)) (hFit : Fits W (H + n)) (hBound : H + n ≤ L)
    (κ : (TreeBuild.root n jStar).I) :
    let u := TreeBuild.root n jStar
    let stride := n / answerScratchSliceCount maxDepth
    DirectWeightStageProvider (W := W) (L := L) (cost := wideCanonicalRootSelectorTime n jStar)
      (base := canonicalSelectorProviderBase H stride) (span := canonicalSelectorProviderSpan stride 0)
      u.task u.arity_le u.diamond κ u.queryCoord (decodingWeightProviderRegs 0).row (stages.code 0)
      (DirectSelectorReady 0 (firstTreeStage n) jStar H stride memory) (DirectSelectorArguments u W L H stride) := by
  intro u stride
  cases κ
  let ready := DirectSelectorReady 0 (firstTreeStage n) jStar H stride memory
  have hNative := wide_canonical_root_weight_provider (W := W) (L := L) (n := n)
    (j := jStar) (base := H) (maxDepth := maxDepth) canonicalSelectorHeader ready
    (fun _ hx => ⟨hx.registers 0, hx.registers 1, hx.registers 2, hx.registers 3, hx.registers 4⟩)
    hW hRoom hCaps hFit hBound
  have hDegree : selectorDegree jStar 0 * lagrangeQueryCap (firstTreeStage n) =
      lagrangeQueryCap (firstTreeStage n) := by simp [selectorDegree]
  have hDecidable : ZMod.decidableEq 2 = (fun a b : F2 => Classical.propDecidable (a = b)) :=
    Subsingleton.elim _ _
  rw [hDecidable] at hNative
  refine direct_weight_stage_provider_for_task u () (decodingWeightProviderRegs 0).row
    (stages.code 0) ready (DirectSelectorArguments u W L H stride) ?_
  rw [hDegree]
  intro x mask hm record hx hInput
  obtain ⟨⟨hr, hl, hh⟩, hm', hml, hmh⟩ := hInput
  exact hNative x mask hm record hx ⟨hr, hm', hl, hh, hml, hmh⟩


/-- The remaining per-stage preparation and selected-factor adapter. Array
selection, row collection, and the product execute in the fixed native banks. -/
def DirectSelectorStageSetup {n J jStar d j W L H stride prepTime rowTime : ℕ}
    (stages : DirectSelectorStages) (u : TaskAt n J jStar (d + 1) j) [DecidableEq u.Alphabet]
    (κ : u.I) (memory : ℕ → ℕ) : Prop :=
  let regs := decodingWeightProviderRegs (d + 1)
  let banks := stages.banks d
  let factor := stages.factor d (stages.code d)
  let regions := canonicalNonrootRegions H stride (d + 1)
  let outer := canonicalSelectorProviderBase H stride
  let span := canonicalSelectorProviderSpan stride (d + 1)
  let e := selectorDegree jStar (d + 1)
  let N := targetLength J jStar (d + 1)
  let limit := lagrangeQueryCap j
  let cap := e * limit
  ∃ factorReady : Data banks.factor.size → Prop,
    (∀ (x : Data (recursiveSelectorRegisters 7 (d + 1))) (a : Finset (Fin (lagrangeWidth j)))
      (_ : a ∈ lagrangeQueryDictionary j) (z : Fin (lagrangeWidth j) → u.Alphabet),
      DirectSelectorReady (d + 1) J jStar H stride memory x →
      DirectSelectorArguments u W L H stride a z x →
      let active := (selectorPairsOfRecord z a).length
      ∃ y, ExecBounded W L banks.prepare x y prepTime ∧ FrameWords x y outer span ∧
        NonrootArraySelection W L (recordCode u.letterCoord z).val (x.regs regs.record)
          (recordPositionMask a) (lagrangeWidth j) (depirLevelBounds J jStar (d + 1)).alphabetLog
          regions.factors.source (y.comap banks.selection) ∧
        SelectedFactorRowsInput W L active (maskLength N e) e regions.factors
          (nonrootFactorCountInput (y.comap banks.rows) active) ∧
        PreparedSelectorProductInputs N regions.scratch regions.descriptors regions.factors.descriptors
          active regions.identity regions.rank cap jStar
          (nonrootProductCountInput (y.comap banks.product) active) ∧
        factorReady ((y.comap banks.rows).comap banks.call)) ∧
    (∀ active ≤ limit, SelectedFactorRowCall W L rowTime active regions.factors factor banks.factor.slots
      (fun a => (u.letterCoord a).val) (fun i a =>
        (uniformPaddedSelectorFactor u.task u.arity_le u.diamond κ u.targetCoord 0 e jStar i a).coefficients) factorReady) ∧
    (∀ active ≤ limit, ∀ x y : Data banks.factor.size, factorReady x → y.regs = x.regs →
      FrameWords x y regions.factors.source (2 * active) → factorReady y) ∧
    (∀ active ≤ limit, ∀ x y : Data banks.factor.size, factorReady x → y.regs = x.regs →
      regions.ProductFrame N cap active limit x y → factorReady y)

private theorem direct_nonroot_regions_within_provider {H stride d width N e cap limit : ℕ}
    (hRoom : CanonicalNonrootSliceRoom stride width N e cap limit) :
    SelectorTableProductWithin (canonicalNonrootRegions H stride (d + 1)) width N e cap limit
      (canonicalSelectorProviderBase H stride) (canonicalSelectorProviderSpan stride (d + 1)) := by
  have h := canonical_nonroot_regions_within_provider (base := H) (level := d + 1) hRoom
  have hSpan := Nat.mul_le_mul_right stride (by omega : 20 * (d + 1) + 19 ≤ 20 * (d + 1 + 1))
  have hEnd := Nat.add_le_add_left hSpan (canonicalSelectorProviderBase H stride)
  exact ⟨⟨h.pairs.1, h.pairs.2.trans hEnd⟩, ⟨h.factors.1, h.factors.2.trans hEnd⟩,
    ⟨h.metadata.1, h.metadata.2.trans hEnd⟩, ⟨h.factorScratch.1, h.factorScratch.2.trans hEnd⟩,
    ⟨h.identity.1, h.identity.2.trans hEnd⟩, ⟨h.productScratch.1, h.productScratch.2.trans hEnd⟩,
    ⟨h.descriptors.1, h.descriptors.2.trans hEnd⟩, ⟨h.rank.1, h.rank.2.trans hEnd⟩⟩

set_option maxHeartbeats 800000 in
/-- A prepared descendant stage supplies the exact task-ordered coefficient row. -/
theorem direct_canonical_selector_step {n J jStar d j W L H stride prepTime rowTime : ℕ}
    (stages : DirectSelectorStages) (u : TaskAt n J jStar (d + 1) j) [DecidableEq u.Alphabet]
    (κ : u.I) (memory : ℕ → ℕ) (hW : stageFieldDegree jStar < W)
    (hFit : Fits W (canonicalSelectorProviderBase H stride + canonicalSelectorProviderSpan stride (d + 1)))
    (hBound : canonicalSelectorProviderBase H stride + canonicalSelectorProviderSpan stride (d + 1) ≤ L)
    (hRoom : CanonicalNonrootSliceRoom stride (lagrangeWidth j) (targetLength J jStar (d + 1))
      (selectorDegree jStar (d + 1)) (selectorDegree jStar (d + 1) * lagrangeQueryCap j) (lagrangeQueryCap j))
    (hSetup : DirectSelectorStageSetup (W := W) (L := L) (H := H) (stride := stride)
      (prepTime := prepTime) (rowTime := rowTime) stages u κ memory) :
    DirectWeightStageProvider (W := W) (L := L)
      (cost := prepTime + nonrootTableProductTime (lagrangeWidth j) (targetLength J jStar (d + 1))
        (selectorDegree jStar (d + 1) * lagrangeQueryCap j) (lagrangeQueryCap j) rowTime
        (stageFieldDegree jStar))
      (base := canonicalSelectorProviderBase H stride) (span := canonicalSelectorProviderSpan stride (d + 1))
      u.task u.arity_le u.diamond κ u.queryCoord (decodingWeightProviderRegs (d + 1)).row
      (stages.code (d + 1)) (DirectSelectorReady (d + 1) J jStar H stride memory)
      (DirectSelectorArguments u W L H stride) := by
  let banks := stages.banks d
  let place := recursive_selector_row_placement (recursiveSelectorProviderSlots 7 d)
  obtain ⟨ready, hPrepare, hCall, hPairs, hProd⟩ := hSetup
  apply direct_weight_stage_provider_for_task u
  refine direct_nonroot_selector_step_table_provider u.task u.arity_le u.diamond κ
    u.targetCoord u.letterCoord u.degree_le (decodingWeightProviderRegs (d + 1))
    banks (stages.factor d (stages.code d)) (canonicalNonrootRegions H stride (d + 1))
    _ _ ready place.call place.call_outside place.selection place.rows place.product
    place.selection_rows place.selection_product place.rows_product rfl hW
    (direct_nonroot_regions_within_provider hRoom) hFit hBound ?_ hPairs hProd
  intro x a ha z hx hz
  have hCount : (selectorPairsOfRecord z a).length ≤ lagrangeQueryCap j :=
    (selector_pairs_card u.letterCoord z a).trans_le (mem_filter.mp ha).2
  obtain ⟨y, hy, hyFrame, hySelection, hyRows, hyProd, hyReady⟩ := hPrepare x a ha z hx hz
  exact ⟨y, hy, hyFrame, hySelection, hCall _ hCount, hyRows, hyProd,
    canonical_nonroot_regions_layout hRoom hCount, hyReady⟩


/-- The root uses its split geometry, while a positive predecessor depth uses
the retained preorder, terminal geometry, and header from that component row. -/
def DirectSelectorRetainedRow {n J jStar j H level slot : ℕ}
    (W : ℕ) (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation)
    (hStar : 1 ≤ jStar) (i : Fin (level + 1)) (u : TaskAt n J jStar i.val j) (hj : jStar < j)
    (p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j hj).labels)
    (mem : ℕ → ℕ) : Prop :=
  let stage := certifiedStage trunc hStar hj
  let path := decodedPathOfTrace (j - jStar) (stage.trace.label p.1).val
  if i.val = 0 then
    DirectRootGeometryAt W H J jStar (level + 1)
      (componentPairDigit J jStar (level + 1) slot i % componentSharedRadix J jStar 0) path mem
  else
    let geom := prepComponentGeometryBase H J jStar (level + 1) i.val
    Block.HoldsList (prepComponentCandidateBase H J jStar (level + 1) i.val + 1) path.workspaceWords mem ∧
    Block.HoldsList geom (path.geometryWords jStar) mem ∧
    Block.HoldsList (prepComponentHeaderBase H (level + 1) + 5 * i.val)
      (componentGeometryHeader jStar (j - jStar) geom path.sharedMask).words mem

/-- Select the retained geometry for the exact pair identified by a component digit. -/
theorem DirectLeafPreparedComponent.selectorRow
    {r W n J jStar j H level slot stride : ℕ} {decoder : Fin 144 → Fin r} {header : Fin 7 → Fin r}
    {origin x : Data r} {tower : Legacy.Statements.lem_tower}
    {trunc : Legacy.Statements.prop_truncation} {hStar : 1 ≤ jStar}
    (h : DirectLeafPreparedComponent decoder header W H J jStar level slot stride trunc hStar origin x)
    (hv : x.regs (decoder 94) = 1) (i : Fin (level + 1)) (v : TaskAt n J jStar i.val j) (hj : jStar < j)
    (p : TabulationPair v.Alphabet ((configuration tower trunc hStar).stage j hj).labels)
    (hDigit : ((configuration tower trunc hStar).pairCoord hj v.letterCoord p).val =
      componentPairDigit J jStar (level + 1) slot i) :
    DirectSelectorRetainedRow (H := H) (slot := slot) W tower trunc hStar i v hj p x.mem := by
  by_cases hi : i.val = 0
  · have hi' : i = ⟨0, Nat.succ_pos _⟩ := Fin.ext hi
    subst i
    exact (h.ancestors.root (Nat.succ_pos _) hv).occupied v tower hj p hDigit
  · simpa only [DirectSelectorRetainedRow, ite_eq_right hi, Data.comap] using
      (h.ancestors.rows i (Nat.pos_of_ne_zero hi) i.isLt hv).occupied v tower hj p hDigit

/-- The stage cost is the preparation followed by a product of the selected factor rows. -/
def directSelectorStageTime (n J jStar : ℕ) (prepTime rowTime : ℕ → ℕ) : ℕ → ℕ
  | 0 => wideCanonicalRootSelectorTime n jStar
  | d + 1 =>
    let j := J - (d + 1) * jStar
    let e := selectorDegree jStar (d + 1)
    let limit := lagrangeQueryCap j
    prepTime d + nonrootTableProductTime (lagrangeWidth j) (targetLength J jStar (d + 1)) (e * limit)
      limit (rowTime d) (stageFieldDegree jStar)

/-- The exact provider at a task's depth, with its fixed code and native arguments. -/
abbrev DirectCanonicalSelectorProvider {n J jStar d j : ℕ} (stages : DirectSelectorStages)
    (prepTime rowTime : ℕ → ℕ) (u : TaskAt n J jStar d j) [DecidableEq u.Alphabet]
    (κ : u.I) (W L H stride : ℕ) (memory : ℕ → ℕ) : Prop :=
  DirectWeightStageProvider (W := W) (L := L) (cost := directSelectorStageTime n J jStar prepTime rowTime d)
    (base := canonicalSelectorProviderBase H stride) (span := canonicalSelectorProviderSpan stride d)
    u.task u.arity_le u.diamond κ u.queryCoord (decodingWeightProviderRegs d).row (stages.code d)
    (DirectSelectorReady d J jStar H stride memory) (DirectSelectorArguments u W L H stride)

/-- Address and slice bounds for the native products at the occupied leaf's depths. -/
structure DirectSelectorAncestryBounds (n jStar W L H maxDepth level : ℕ) : Prop where
  depth : level ≤ maxDepth
  field : stageFieldDegree jStar < W
  root : rootSelectorProductWords (lagrangeWidth (firstTreeStage n))
    (lagrangeQueryCap (firstTreeStage n)) ≤ n / answerScratchSliceCount maxDepth
  caps : Fits W ((firstTreeStage n + 1) ^ 2)
  fits : Fits W (H + n)
  bound : H + n ≤ L
  descendant : ∀ d < level,
    let J := firstTreeStage n
    let j := J - (d + 1) * jStar
    let e := selectorDegree jStar (d + 1)
    let limit := lagrangeQueryCap j
    CanonicalNonrootSliceRoom (n / answerScratchSliceCount maxDepth) (lagrangeWidth j)
      (targetLength J jStar (d + 1)) e (e * limit) limit

open Classical in
/-- Mount the selected-factor call from the exact occupied predecessor pair,
its retained geometry and modulus tables, and the preceding exact provider. -/
def DirectSelectorContinuation {n jStar W L H stride level slot : ℕ}
    (stages : DirectSelectorStages) (prepTime rowTime : ℕ → ℕ)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (memory : ℕ → ℕ) : Prop :=
  let J := firstTreeStage n
  let cfg := configuration tower trunc hStar
  ∀ {d j : ℕ} (v : TaskAt n J jStar d j) (hj : jStar < j) (κ : v.I)
    (p : TabulationPair v.Alphabet (cfg.stage j hj).labels) (hd : d < level),
    let i : Fin (level + 1) := ⟨d, hd.trans_le (Nat.le_succ _)⟩
    CanonicalTaskAncestry cfg v →
    (cfg.pairCoord hj v.letterCoord p).val = componentPairDigit J jStar (level + 1) slot i →
    DirectSelectorRetainedRow (H := H) (slot := slot) W tower trunc hStar i v hj p memory →
    memory (H + 6 * d + 5) =
      componentRow J jStar d (componentPairDigit J jStar (level + 1) slot i) 5 →
    DegreeModuliAt (prepComponentModuliBase H J jStar (level + 1)) (stageFieldDegree J) memory →
    EntryModuliAt (H + stride) J memory →
    DirectCanonicalSelectorProvider stages prepTime rowTime v κ W L H stride memory →
    DirectSelectorStageSetup (W := W) (L := L) (H := H) (stride := stride)
      (prepTime := prepTime d) (rowTime := rowTime d) stages (v.child cfg hj) (κ, p) memory

set_option maxHeartbeats 1600000 in
open Classical in
/-- Each prefix uses the same selected code and the occupied pair retained at
that prefix. The adapter is needed only to mount the selected factor call. -/
theorem direct_selector_provider_of_retained_digits
    {n jStar W L H maxDepth level d j r slot : ℕ}
    {decoder : Fin 144 → Fin r} {header : Fin 7 → Fin r} {origin x : Data r}
    (stages : DirectSelectorStages) (prepTime rowTime : ℕ → ℕ)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (u : TaskAt n (firstTreeStage n) jStar d j) (hu : CanonicalTaskAncestry (configuration tower trunc hStar) u)
    (κ : u.I) (hd : d ≤ level) (hDigits : RetainedSelectorDigits u κ level slot hd)
    (hb : DirectSelectorAncestryBounds n jStar W L H maxDepth level) :
    let stride := n / answerScratchSliceCount maxDepth
    DirectLeafPreparedComponent decoder header W H (firstTreeStage n) jStar level slot stride
      trunc hStar origin x →
    x.regs (decoder 94) = 1 →
    DirectSelectorContinuation (n := n) (W := W) (L := L) (H := H) (stride := stride)
      (level := level) (slot := slot) stages prepTime rowTime tower trunc hStar x.mem →
    DirectCanonicalSelectorProvider stages prepTime rowTime u κ W L H stride x.mem := by
  intro stride hp hv hContinuation
  let cfg := configuration tower trunc hStar
  have hRoot (k : (TreeBuild.root n jStar).I) :
      DirectCanonicalSelectorProvider stages prepTime rowTime (TreeBuild.root n jStar) k W L H stride x.mem :=
    direct_canonical_selector_root stages x.mem hb.field hb.root hb.caps hb.fits hb.bound k
  have hStep {d j : ℕ} (v : TaskAt n (firstTreeStage n) jStar d j) (hj : jStar < j) (k : v.I)
      (p : TabulationPair v.Alphabet (cfg.stage j hj).labels) (hd : d < level)
      (hAncestry : CanonicalTaskAncestry cfg v)
      (hDigit : (cfg.pairCoord hj v.letterCoord p).val =
        componentPairDigit (firstTreeStage n) jStar (level + 1) slot ⟨d, hd.trans_le (Nat.le_succ _)⟩)
      (hProvider : DirectCanonicalSelectorProvider stages prepTime rowTime v k W L H stride x.mem) :
      DirectCanonicalSelectorProvider stages prepTime rowTime (v.child cfg hj) (k, p) W L H stride x.mem := by
    let i : Fin (level + 1) := ⟨d, hd.trans_le (Nat.le_succ _)⟩
    let child := v.child cfg hj
    have hRow := hp.selectorRow (tower := tower) hv i v hj p hDigit
    have hModuli := hp.modulus hv
    have hComponent := hp.ancestors.component i 5
    have hSetup := hContinuation v hj k p hd hAncestry hDigit hRow hComponent hModuli.2.1 hModuli.2.2 hProvider
    have hEnd : canonicalSelectorProviderBase H stride + canonicalSelectorProviderSpan stride (d + 1) ≤ H + n :=
      canonical_selector_provider_window ((Nat.succ_le_of_lt hd).trans hb.depth)
    have hRoom : CanonicalNonrootSliceRoom stride (lagrangeWidth (j - jStar))
        (targetLength (firstTreeStage n) jStar (d + 1)) (selectorDegree jStar (d + 1))
        (selectorDegree jStar (d + 1) * lagrangeQueryCap (j - jStar)) (lagrangeQueryCap (j - jStar)) := by
      rw [child.stage_eq]
      exact hb.descendant d hd
    have hNative := direct_canonical_selector_step stages child (k, p) x.mem hb.field
      (hb.fits.of_le hEnd) (hEnd.trans hb.bound) hRoom hSetup
    simpa only [DirectCanonicalSelectorProvider, directSelectorStageTime, ← child.stage_eq] using hNative
  have aux {J d j : ℕ} {v : TaskAt n J jStar d j} (hv : CanonicalTaskAncestry cfg v) :
      J = firstTreeStage n → ∀ (k : v.I) (hd : d ≤ level), RetainedSelectorDigits v k level slot hd →
      DirectCanonicalSelectorProvider stages prepTime rowTime v k W L H stride x.mem := by
    induction hv with
    | root =>
      intro _ k _ _
      exact hRoot k
    | @child J d j v hj hv ih =>
      intro hJ k hd hDigits
      subst J
      let component : v.I × TabulationPair v.Alphabet (cfg.stage j hj).labels := k
      have hd' : d < level := hd
      have hParent : RetainedSelectorDigits v component.1 level slot hd'.le := by
        intro i
        exact (componentPairDigit_used_parent v cfg hj component.1 component.2 i).symm.trans
          (hDigits i.castSucc)
      have hLast := (componentPairDigit_used_last v cfg hj component.1 component.2).symm.trans
        (hDigits (Fin.last d))
      exact hStep v hj component.1 component.2 hd' hv hLast (ih rfl component.1 hd'.le hParent)
  exact aux hu rfl κ hd hDigits

open Classical in
/-- The occupied leaf slot determines the retained prefix for its exact weight provider. -/
theorem direct_selector_provider_of_retained_ancestors
    {n jStar W L H maxDepth level j r slot : ℕ}
    {decoder : Fin 144 → Fin r} {header : Fin 7 → Fin r} {origin x : Data r}
    (stages : DirectSelectorStages) (prepTime rowTime : ℕ → ℕ)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (u : TaskAt n (firstTreeStage n) jStar level j) (hj : jStar < j)
    (hu : CanonicalTaskAncestry (configuration tower trunc hStar) u)
    (κ : u.I) (p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j hj).labels)
    (hb : DirectSelectorAncestryBounds n jStar W L H maxDepth level) :
    let stride := n / answerScratchSliceCount maxDepth
    slot = ((u.leafLayout (configuration tower trunc hStar) hj).componentCoord (κ, p)).val →
    DirectLeafPreparedComponent decoder header W H (firstTreeStage n) jStar level slot stride
      trunc hStar origin x →
    x.regs (decoder 94) = 1 →
    DirectSelectorContinuation (n := n) (W := W) (L := L) (H := H) (stride := stride)
      (level := level) (slot := slot) stages prepTime rowTime tower trunc hStar x.mem →
    DirectCanonicalSelectorProvider stages prepTime rowTime u κ W L H stride x.mem := by
  intro stride hSlot hp hv hContinuation
  refine direct_selector_provider_of_retained_digits stages prepTime rowTime tower trunc hStar u hu κ
    le_rfl ?_ hb hp hv hContinuation
  intro i
  change slot = (u.childComponentCoord (configuration tower trunc hStar) hj (κ, p)).val at hSlot
  rw [hSlot]
  exact (componentPairDigit_used_parent u (configuration tower trunc hStar) hj κ p i).symm

end DesignPIR.Lib.RTreeTime
