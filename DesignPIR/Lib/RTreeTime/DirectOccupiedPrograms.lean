import DesignPIR.Lib.RTreeTime.DirectAncestorScalarSweep
import DesignPIR.Lib.RTreeTime.DirectOccupiedSchedule
import DesignPIR.Lib.RTreeTime.DirectOccupiedTime
import DesignPIR.Lib.RTreeTime.DirectLeafRecordBounds

/-! Uniform occupied direct leaf programs from the summary and weight stages. -/

namespace DesignPIR.Lib.RTreeTime

set_option autoImplicit false

open Cslib.WordRAM DesignPIR.WordRAM Filter RamKit RTimingFacts SummariesAlt
  TreeBuild TreeMain TreeServers

open private leaf_stage_budget_mono from DesignPIR.Lib.TreeServers.CanonicalLeafOccupiedTime

/-- The checked multiplier supplies both terminal rows and keeps every
source of the descriptor installer. -/
def DirectOccupiedAfterMultiplier {r W n jStar level j b maxDepth : ℕ}
    (banks : LeafPreparationBanks r) (outputs : DirectOccupiedOutputRegs r)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation)
    (hStar : 1 ≤ jStar) (u : TaskAt n (firstTreeStage n) jStar level j) (h : jStar < j)
    (db : Bits n) (query : Bits (targetLength (firstTreeStage n) jStar (level + 1)))
    (i : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level))
    (κ : u.I) (p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j h).labels)
    (x : Data r) : Prop :=
  let cfg := configuration tower trunc hStar
  let J := firstTreeStage n
  let H := answerLeafScratchBase .direct W n jStar level
  let span := n / answerScratchSliceCount maxDepth
  let decoder := leafPreparationDecoderBank banks
  let header := leafPreparationHeaderBank banks
  ∃ origin,
    directLeafSlot i.divNat = (u.leafLayout cfg h).componentCoord (κ, p) ∧
    DirectScalarFrame (W := W) banks.fold (n :: b :: (pack W query ++ pack W db))
      (directLeafFlattenedContribution u cfg h db query) i x ∧
    x.regs banks.component = i.divNat.val ∧
    DirectLeafPreparedComponent decoder header W H J jStar level i.divNat.val span trunc hStar origin x ∧
    x.regs (leafPreparationValidityReg banks) = 1 ∧
    DirectTerminalRowsAt tower trunc hStar u h p H (directOccupiedMultiplierOutputs outputs) x ∧
    DirectCanonicalRecordSources W H J jStar (level + 1) (H + 9 * span)
      (directRecordSteps u.path κ (p, fun _ => 0) (directLeafPositionBase H J jStar (level + 1))) x.mem

/-- The summary starts with the earlier scalar rows and the unchanged terminal data. -/
def DirectOccupiedAfterScalars {r W n jStar level j b maxDepth : ℕ}
    (banks : LeafPreparationBanks r) (outputs : DirectOccupiedOutputRegs r)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation)
    (hStar : 1 ≤ jStar) (u : TaskAt n (firstTreeStage n) jStar level j) (h : jStar < j)
    (db : Bits n) (query : Bits (targetLength (firstTreeStage n) jStar (level + 1)))
    (i : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level))
    (κ : u.I) (p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j h).labels)
    (x : Data r) : Prop :=
  DirectOccupiedAfterMultiplier (W := W) (b := b) (maxDepth := maxDepth)
    banks outputs tower trunc hStar u h db query i κ p x ∧
  CanonicalAncestorScalarRowsAt (n := n) (J := firstTreeStage n) (level := level) tower trunc hStar
    (answerLeafScratchBase .direct W n jStar level) (n / answerScratchSliceCount maxDepth) i.divNat.val x.mem

/-- One setup step and one bounded scalar call for each earlier depth. -/
def directOccupiedScalarTime (J jStar level : ℕ) : ℕ :=
  1 + level * (2 * canonicalAncestorScalarStageTime J jStar)

/-- After multiplying the terminal factors, the two remaining stages produce
the packed summaries and the scalar's exact decoding weight. -/
def DirectOccupiedSummaryWeightCallbacks {r W L n jStar level j b maxDepth Tsummary Tweight : ℕ}
    (banks : LeafPreparationBanks r) (outputs : DirectOccupiedOutputRegs r)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation)
    (hStar : 1 ≤ jStar) (u : TaskAt n (firstTreeStage n) jStar level j) (h : jStar < j)
    (db : Bits n) (query : Bits (targetLength (firstTreeStage n) jStar (level + 1)))
    (summary weight : Code Basis.standard r) : Prop :=
  let cfg := configuration tower trunc hStar
  let J := firstTreeStage n
  let H := answerLeafScratchBase .direct W n jStar level
  let span := n / answerScratchSliceCount maxDepth
  let Slot := Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level)
  let value := directLeafFlattenedContribution u cfg h db query
  let input := n :: b :: (pack W query ++ pack W db)
  let D := H + 9 * span
  ∃ summarized : Slot → (κ : u.I) → TabulationPair u.Alphabet (cfg.stage j h).labels → Data r → Prop,
    (∀ i κ p a, DirectOccupiedAfterScalars (W := W) (b := b) (maxDepth := maxDepth)
      banks outputs tower trunc hStar u h db query i κ p a →
      ∃ c, ExecBounded W L summary a c Tsummary ∧ summarized i κ p c) ∧
    (∀ i κ p c, summarized i κ p c →
      ∃ z, ExecBounded W L weight c z Tweight ∧
        DirectScalarFrame (W := W) banks.fold input value i z ∧
        z.regs (leafPreparationValidityReg banks) = 1 ∧
        PrepComponentLayoutRegisters H J jStar (level + 1) i.divNat.val
          (z.comap (leafPreparationDecoderBank banks)) ∧
        LeafPreparationHeaderAt (leafPreparationHeaderBank banks) J jStar H span z ∧
        DirectCanonicalRecordSources W H J jStar (level + 1) D
          (directRecordSteps u.path κ (p, fun _ => 0) (directLeafPositionBase H J jStar (level + 1))) z.mem ∧
        z.regs outputs.weight = (directScalarWeight u cfg h κ p
          ((u.leafLayout cfg h).answerCoord.symm i.modNat).1
          ((u.leafLayout cfg h).answerCoord.symm i.modNat).2).val ∧
        ∃ ζ, DirectOccupiedTerminalArrays u cfg h query κ p outputs D ζ z)

/-- The full schedule includes eleven steps to install the native scan arguments. -/
def directOccupiedProgramTime (J jStar level Tsummary Tweight : ℕ) : ℕ :=
  directTerminalRowsTime (J - level * jStar) jStar +
    ((directOccupiedScalarTime J jStar level + Tsummary) +
      (Tweight + (3 + directRecordDescriptorTableTime J (level + 1) + 11)))

/-- Fixed register banks for the preparation, multiplier, and scanner. -/
structure DirectOccupiedProgramBanks (r : ℕ) where
  prep : LeafPreparationBanks r
  kernel : Fin 89 → Fin r
  native : Fin 73 → Fin r
  outputs : DirectOccupiedOutputRegs r
  foldInjective : prep.fold.Injective
  nativeInjective : native.Injective
  nativeFold : ∀ k i, native k ≠ prep.fold i
  nativeSource : ∀ k i, native k ≠ directOccupiedScanSources prep outputs i
  nativeValid : ∀ k, native k ≠ leafPreparationValidityReg prep
  foldComponent : ∀ k, prep.fold k ≠ prep.component
  kernelInjective : kernel.Injective
  kernelOut : ∀ k i, kernel k ≠ directOccupiedMultiplierOutputs outputs i
  outInjective : (directOccupiedMultiplierOutputs outputs).Injective
  kernelDecoder : ∀ k i, kernel k ≠ leafPreparationDecoderBank prep i
  outDecoder : ∀ k i, directOccupiedMultiplierOutputs outputs k ≠ leafPreparationDecoderBank prep i
  kernelFold : ∀ k i, kernel k ≠ prep.fold i
  outFold : ∀ k i, directOccupiedMultiplierOutputs outputs k ≠ prep.fold i
  kernelHeader : ∀ k i, kernel k ≠ leafPreparationHeaderBank prep i
  outHeader : ∀ k i, directOccupiedMultiplierOutputs outputs k ≠ leafPreparationHeaderBank prep i
  kernelComponent : ∀ k, kernel k ≠ prep.component
  outComponent : ∀ k, directOccupiedMultiplierOutputs outputs k ≠ prep.component
  summaryOutside : ∀ k, leafPreparationDecoderBank prep k ≠ outputs.summary
  weightOutside : ∀ k, leafPreparationDecoderBank prep k ≠ outputs.weight

/-- Reuse the multiplier's register bank to fill the earlier scalar rows.
Only slices two and three are written. -/
def directOccupiedScalarCode {r : ℕ} (banks : DirectOccupiedProgramBanks r) (jStar level : ℕ) :
    Code Basis.standard r :=
  directAncestorScalarSweepCode (banks.prep.fold 5) (leafPreparationDecoderBank banks.prep)
    (leafPreparationHeaderBank banks.prep) banks.kernel jStar level

/-- The sweep preserves the prepared component, descriptor sources, and terminal arrays. -/
theorem direct_occupied_scalar_setup_execBounded {r W L n jStar level j b maxDepth : ℕ}
    (banks : DirectOccupiedProgramBanks r)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation)
    (hStar : 1 ≤ jStar) (u : TaskAt n (firstTreeStage n) jStar level j) (h : jStar < j)
    (hu : CanonicalTaskAncestry (configuration tower trunc hStar) u)
    (db : Bits n) (query : Bits (targetLength (firstTreeStage n) jStar (level + 1)))
    (i : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level))
    (κ : u.I) (p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j h).labels)
    {x : Data r} :
    let J := firstTreeStage n
    let H := answerLeafScratchBase .direct W n jStar level
    let span := n / answerScratchSliceCount maxDepth
    3 ≤ J → J + 1 ≤ span →
    DirectAncestorScalarSpace W L H J jStar (level + 1) span →
    prepComponentWorkspaceEnd H J jStar (level + 1) ≤ H + span →
    DirectOccupiedAfterMultiplier (W := W) (b := b) (maxDepth := maxDepth)
      banks.prep banks.outputs tower trunc hStar u h db query i κ p x →
    ∃ y, ExecBounded W L (directOccupiedScalarCode banks jStar level) x y
        (directOccupiedScalarTime J jStar level) ∧
      DirectOccupiedAfterScalars (W := W) (b := b) (maxDepth := maxDepth)
        banks.prep banks.outputs tower trunc hStar u h db query i κ p y := by
  intro J H span hJ hStageRoom hSpace hWork hx
  obtain ⟨origin, hSlot, hFold, hComponent, hPrepared, hValid, hRows, hSources⟩ := hx
  have hSlotVal : (u.childComponentCoord (configuration tower trunc hStar) h (κ, p)).val = i.divNat.val :=
    congrArg Fin.val hSlot.symm
  obtain ⟨y, hy, hyScalars, hyPrepared, hyMem, hyRegs⟩ :=
    direct_ancestor_scalar_sweep_execBounded tower trunc hStar h hu κ p hSlotVal
      (leafPreparationDecoderBank banks.prep) (leafPreparationHeaderBank banks.prep) banks.kernel
      (banks.prep.fold 5) banks.kernelInjective (fun i k => banks.kernelDecoder k i)
      (fun i k => banks.kernelHeader k i) hSpace hJ hStageRoom
      (fun k hk => direct_ancestor_scalar_stage_time_le
        ((Nat.mul_le_mul_right jStar ((Nat.succ_le_of_lt hk).trans (Nat.le_succ _))).trans hSpace.stage.le))
      hPrepared hValid
  have hLow (addr : ℕ) (ha : addr < H + 2 * span) : y.mem addr = x.mem addr :=
    hyMem addr (Or.inl ha) (Or.inl (ha.trans_le (by omega)))
  have hModBase : prepComponentModuliBase H J jStar (level + 1) ≤ H + span := by
    have hBound := hWork
    unfold prepComponentWorkspaceEnd prepComponentScalarBase at hBound
    omega
  obtain ⟨hMasks, hScalar⟩ := hRows.bounds hWork
  have hyRows := hRows.frame (fun i => hyRegs _ (banks.kernelOut · i))
    (fun k hk => hLow _ ((Nat.add_lt_add_left hk _).trans_le (hMasks.trans (by omega))))
    (fun k hk => hLow _ ((Nat.add_lt_add_left hk _).trans_le (hScalar.trans (by omega))))
  have hyFold := hFold.frame_scratch hSpace.word
    (fun i _ => hyRegs _ (banks.kernelFold · i)) (fun a ha => hLow a (ha.trans_le (Nat.le_add_right ..)))
  refine ⟨y, hy, ⟨origin, hSlot, hyFold, ?_, hyPrepared, ?_, hyRows, ?_⟩, hyScalars⟩
  · exact (hyRegs _ banks.kernelComponent).trans hComponent
  · exact (hyRegs _ (banks.kernelDecoder · 94)).trans hValid
  · exact hSources.frame hJ (fun addr ha => hLow addr (ha.trans_le (hModBase.trans (by omega))))

private theorem direct_occupied_scalar_summary_time_le {J jStar level maxDepth Tsummary : ℕ} {Csummary : ℝ}
    (hJ : 1 ≤ J) (hLevel : level ≤ maxDepth)
    (hSummary : (Tsummary : ℝ) ≤ (2 : ℝ) ^ (Csummary * (J : ℝ) ^ (2 * level + 3))) :
    ((directOccupiedScalarTime J jStar level + Tsummary : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((max (canonicalLeafScalarTimeCoefficient jStar maxDepth : ℝ) Csummary + 2) *
        (J : ℝ) ^ (2 * level + 3)) := by
  let P := (J : ℝ) ^ (2 * level + 3)
  let C := max (canonicalLeafScalarTimeCoefficient jStar maxDepth : ℝ) Csummary
  let E := (2 : ℝ) ^ (C * P)
  have hP : 1 ≤ P := one_le_pow₀ (by exact_mod_cast hJ)
  have hScalar := leaf_stage_budget_mono (C := C) (le_max_left ..)
    (canonical_leaf_normalize_scalar_time_le (jStar := jStar) hJ hLevel)
  have hSummary' := leaf_stage_budget_mono (C := C) (le_max_right ..) hSummary
  have hDouble : directOccupiedScalarTime J jStar level ≤
      2 * (sharedDescriptorNormalizeTime (level + 1) + (1 + level * canonicalAncestorScalarStageTime J jStar)) := by
    unfold directOccupiedScalarTime
    rw [← Nat.mul_left_comm]
    omega
  have hCast : (directOccupiedScalarTime J jStar level : ℝ) ≤
      2 * ((sharedDescriptorNormalizeTime (level + 1) + (1 + level * canonicalAncestorScalarStageTime J jStar) : ℕ) : ℝ) := by
    exact_mod_cast hDouble
  have hFour : (2 : ℝ) ^ (2 : ℝ) = 4 := by
    change (2 : ℝ) ^ ((2 : ℕ) : ℝ) = _
    rw [Real.rpow_natCast]
    norm_num
  calc
    _ ≤ 4 * E := by
      push_cast
      linarith only [hCast, hScalar, hSummary', show 0 ≤ E by positivity]
    _ = (2 : ℝ) ^ (2 + C * P) := by rw [Real.rpow_add (by positivity : 0 < (2 : ℝ)), hFour]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le one_le_two
      change 2 + C * P ≤ (C + 2) * P
      rw [add_mul]
      linarith only [hP]

/-- Run the concrete multiplier and final descriptor/scan installation around the
certified summary and weight stages. -/
theorem direct_occupied_preparation_of_summary_weight {r n t jStar W B T j Tsummary Tweight : ℕ}
    {b : Fin (t + 1)} (banks : DirectOccupiedProgramBanks r)
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hStar : 1 ≤ jStar)
    (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (hAddress : n + B ≤ 2 ^ W) (hAdmission : DirectWideAdmission n t jStar W B T b)
    (hRecord : DirectLeafRecordBounds n jStar (serverLeafLevel t b) W B)
    (u : TaskAt n (firstTreeStage n) jStar (serverLeafLevel t b) j) (h : jStar < j)
    (hu : CanonicalTaskAncestry (treeConfiguration hStar) u)
    (db : Bits n) (query : Bits (targetLength (firstTreeStage n) jStar (serverLeafLevel t b + 1)))
    (summary weight : Code Basis.standard r)
    (hStages : DirectOccupiedSummaryWeightCallbacks (W := W) (L := B) (b := b.val)
      (maxDepth := Nat.clog 2 (t + 1)) (Tsummary := Tsummary) (Tweight := Tweight)
      banks.prep banks.outputs Legacy.lem_tower Legacy.prop_truncation hStar u h db query summary weight) :
    DirectOccupiedPreparation (q := 64) (W := W) (L := B) (b := b.val) (maxDepth := Nat.clog 2 (t + 1))
      (T := directOccupiedProgramTime (firstTreeStage n) jStar (serverLeafLevel t b) Tsummary Tweight)
      banks.prep banks.native 59 63 Legacy.lem_tower Legacy.prop_truncation hStar u h db query
      (fun κ p x => DirectLeafRecordReady u (treeConfiguration hStar) h W B κ p
        (x.comap (scanOracleBank 64)))
      (directOccupiedScheduleCode banks.prep banks.native banks.outputs jStar (serverLeafLevel t b)
        (directTerminalRowsCode banks.prep banks.kernel (directOccupiedMultiplierOutputs banks.outputs)
          jStar (serverLeafLevel t b)) (.seq (directOccupiedScalarCode banks jStar (serverLeafLevel t b)) summary) weight) := by
  let level := serverLeafLevel t b
  let J := firstTreeStage n
  let cfg := treeConfiguration hStar
  let H := answerLeafScratchBase .direct W n jStar level
  let maxDepth := Nat.clog 2 (t + 1)
  let span := n / answerScratchSliceCount maxDepth
  obtain ⟨hStage, hJ₃, hJFit, hChild, _, hFit, hWork⟩ :=
    direct_wide_prefix_admission hn ht hStar hJ hAddress hAdmission
  have hWide : lagrangeWidth J ≤ 2 * W := by simpa only [two_mul] using hAdmission.rootWidth
  have hNarrow (hLevel : level ≠ 0) : lagrangeWidth j ≤ W := by
    rw [u.stage_eq]
    exact hAdmission.nonrootWidth level (Nat.pos_of_ne_zero hLevel)
  have hCut : jStar ≤ J :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos level)).trans hStage.le
  have hWidthPositive : 0 < lagrangeWidth jStar := by
    unfold lagrangeWidth
    exact Nat.sub_pos_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero _))
  have hRadix (row : ℕ) (hr : row ≤ level) (_ : 0 < row) : Fits W (2 ^ alphabetBits jStar row) := by
    apply Nat.pow_lt_pow_right Nat.one_lt_two
    have hKeyFit := hRecord.coefficient
    change 2 ^ terminalFactorWidth jStar (2 ^ alphabetBits jStar level)
      (alphabetBits jStar level * lagrangeWidth jStar) < 2 ^ W at hKeyFit
    have hKey : terminalFactorWidth jStar (2 ^ alphabetBits jStar level)
        (alphabetBits jStar level * lagrangeWidth jStar) < W := by
      by_contra! hNot
      exact hKeyFit.not_ge (Nat.pow_le_pow_right two_pos hNot)
    refine (Nat.pow_le_pow_right hWidthPositive hr).trans_lt ?_
    have hWord : alphabetBits jStar level * lagrangeWidth jStar ≤
        terminalFactorWidth jStar (2 ^ alphabetBits jStar level) (alphabetBits jStar level * lagrangeWidth jStar) := by
      unfold terminalFactorWidth
      exact (Nat.le_add_left ..).trans (Nat.le_add_right ..)
    exact ((Nat.le_mul_of_pos_right _ hWidthPositive).trans hWord).trans_lt hKey
  have hFour : H + 4 * span ≤ B :=
    (show H + 4 * span ≤ H + 10 * span by omega).trans
      ((direct_record_install_slice_within H n maxDepth).trans hAdmission.frontier)
  have hSpace := direct_ancestor_scalar_space_of_prefix hAdmission.setup.width_pos hAdmission.field
    hWide hChild.le hStage hFit hFour hWork
  obtain ⟨summarized, hSummary, hWeight⟩ := hStages
  let multiplied := DirectOccupiedAfterMultiplier (W := W) (b := b.val) (maxDepth := Nat.clog 2 (t + 1))
    banks.prep banks.outputs Legacy.lem_tower Legacy.prop_truncation hStar u h db query
  apply direct_occupied_preparation_of_schedule banks.prep banks.native banks.outputs
    banks.nativeInjective banks.nativeFold banks.nativeSource banks.nativeValid
    (fun k => (banks.outDecoder 0 k).symm) (fun k => (banks.outDecoder 1 k).symm)
    banks.summaryOutside (fun k => (banks.outDecoder 2 k).symm) banks.weightOutside
    Legacy.lem_tower Legacy.prop_truncation hStar u h db query _
    (.seq (directOccupiedScalarCode banks jStar level) summary) weight multiplied summarized hAdmission.setup.width_pos hJ₃ hCut hFit hAdmission.frontier hWork
    ?_ ?_ hWeight
  · intro i origin x hx hComp hPrep hValid κ p hSlot
    obtain ⟨a, ha, haFold, haComp, haPrepared, haValid, haRows, haSources⟩ :=
      direct_occupied_multiplier_execBounded (b := b.val) (maxDepth := Nat.clog 2 (t + 1))
        banks.prep banks.kernel banks.outputs banks.kernelInjective banks.outInjective banks.kernelDecoder
        banks.outDecoder banks.kernelFold banks.outFold banks.kernelHeader banks.outHeader banks.kernelComponent
        banks.outComponent Legacy.lem_tower Legacy.prop_truncation hStar u h hu db query i κ p hx hComp hPrep
        hValid hSlot hAdmission.setup.width_pos hJ₃ hJFit hAdmission.field hWide hChild.le hNarrow hFit
        hAdmission.frontier hWork hAdmission.setup.components hRadix
    refine ⟨a, ha.mono ?_, origin, hSlot, haFold, haComp, haPrepared, haValid, haRows, haSources⟩
    rw [u.stage_eq]

  · intro i κ p a ha
    obtain ⟨x, hx, hxScalars⟩ := direct_occupied_scalar_setup_execBounded
      (b := b.val) (maxDepth := maxDepth) banks Legacy.lem_tower Legacy.prop_truncation hStar u h hu db query
      i κ p hJ₃ hAdmission.room.moduli hSpace hWork ha
    obtain ⟨c, hc, hcSummary⟩ := hSummary i κ p x hxScalars
    exact ⟨c, hx.seq hc, hcSummary⟩

/-- Canonical fixed register banks and the two stage certificates supply the
uniform occupied continuation and its per-record oracle. -/
theorem direct_occupied_programs_of_summary_weight {t r : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε)
    (banks : DirectOccupiedProgramBanks r)
    (summary weight : Fin (t + 1) → Code Basis.standard r)
    (summaryTime weightTime : ℕ → Fin (t + 1) → ℕ)
    {Csummary Cweight : ℝ}
    (hTime : ∀ᶠ n : ℕ in atTop, ∀ b : Fin (t + 1),
      (summaryTime n b : ℝ) ≤ (2 : ℝ) ^ (Csummary * (firstTreeStage n : ℝ) ^ (2 * serverLeafLevel t b + 3)) ∧
      (weightTime n b : ℝ) ≤ (2 : ℝ) ^ (Cweight * (firstTreeStage n : ℝ) ^ (2 * serverLeafLevel t b + 3)))
    (hStages :
      let jStar := leastStage t ε hε
      let hStar := leastStage_pos t ε hε
      let cfg := treeConfiguration hStar
      let maxDepth := Nat.clog 2 (t + 1)
      ∀ᶠ n : ℕ in atTop, ∀ (hn : 2 ≤ n) (hJ : maxDepth * jStar < firstTreeStage n)
        (b : Fin (t + 1)) (W B T : ℕ), n + B ≤ 2 ^ W → DirectWideAdmission n t jStar W B T b →
        let P := TREE n t jStar hn ht hStar hJ
        let level := serverLeafLevel t b
        ∀ (a : Bits n × Bits (P.qlen b)) {j : ℕ}
          (u : TaskAt n (firstTreeStage n) jStar level j) (h : jStar < j),
          CanonicalTaskAncestry cfg u → serverAt (treeLegacy n t jStar hn ht hStar hJ) b = u.leaf cfg h →
          DirectOccupiedSummaryWeightCallbacks (W := W) (L := B) (b := b.val) (maxDepth := maxDepth)
            (Tsummary := summaryTime n b) (Tweight := weightTime n b) banks.prep banks.outputs
            Legacy.lem_tower Legacy.prop_truncation hStar u h a.1
            (directLeafSchemeQuery cfg hn ht hJ b a.2) (summary b) (weight b)) :
    DirectOccupiedProgramsFor ht hε := by
  let jStar := leastStage t ε hε
  let hStar := leastStage_pos t ε hε
  let maxDepth := Nat.clog 2 (t + 1)
  let occTime (n : ℕ) (b : Fin (t + 1)) :=
    directOccupiedProgramTime (firstTreeStage n) jStar (serverLeafLevel t b) (summaryTime n b) (weightTime n b)
  let rowTime (n : ℕ) (b : Fin (t + 1)) := canonicalDirectLeafRecordTime (firstTreeStage n) jStar (serverLeafLevel t b)
  let C := max (canonicalLeafScalarTimeCoefficient jStar maxDepth : ℝ) Csummary + 2
  obtain ⟨Crow, hRowTime⟩ := eventually_canonical_direct_leaf_record_time_le t jStar
  have hBothTimes : ∀ᶠ n : ℕ in atTop, ∀ b : Fin (t + 1),
      (occTime n b : ℝ) ≤
        (2 : ℝ) ^ ((max (max C Cweight) 32 + 3) * (firstTreeStage n : ℝ) ^ (2 * serverLeafLevel t b + 3)) ∧
      (rowTime n b : ℝ) ≤ (2 : ℝ) ^ (Crow * (firstTreeStage n : ℝ) ^ (2 * serverLeafLevel t b + 3)) := by
    filter_upwards [hTime, hRowTime, DepirT.tendsto_firstTreeStage.eventually_ge_atTop (max 1 (maxDepth * jStar))]
      with n hStageTime hRow hn b
    have hStage : (serverLeafLevel t b + 1) * jStar ≤ firstTreeStage n :=
      (Nat.mul_le_mul_right _ (server_leaf_level_lt_clog ht b)).trans ((le_max_right ..).trans hn)
    exact ⟨direct_occupied_schedule_time_le ((le_max_left ..).trans hn) hStar hStage
      (direct_occupied_scalar_summary_time_le (jStar := jStar) ((le_max_left ..).trans hn)
        (server_leaf_level_lt_clog ht b).le (hStageTime b).1) (hStageTime b).2, hRow b⟩
  obtain ⟨nCode, hCode⟩ := eventually_atTop.mp (hStages.and (eventually_direct_leaf_record_bounds (jStar := jStar) ht))
  refine ⟨max (max C Cweight) 32 + 3, Crow, nCode, r, 64, banks.prep, banks.native,
    directRecordIndexReg, directRecordResultReg, 59, directRecordWeightReg, ?_, ?_, occTime, rowTime,
    banks.foldInjective, banks.nativeInjective, fun i k => banks.nativeFold k i,
    banks.foldComponent, hBothTimes, ?_⟩
  · intro b
    let level := serverLeafLevel t b
    exact directOccupiedScheduleCode banks.prep banks.native banks.outputs jStar level
      (directTerminalRowsCode banks.prep banks.kernel (directOccupiedMultiplierOutputs banks.outputs) jStar level)
      (.seq (directOccupiedScalarCode banks jStar level) (summary b)) (weight b)
  · exact fun b => canonicalDirectLeafRecordCode Legacy.lem_tower Legacy.prop_truncation hStar (serverLeafLevel t b)
  · intro n hnCode hn hJ b W B T hAddress hAdmission P level a j u h hu hServer
    have hRecord := (hCode n hnCode).2 b W B T hAddress hAdmission
    have hCertificates := (hCode n hnCode).1 hn hJ b W B T hAddress hAdmission a u h hu hServer
    let query := directLeafSchemeQuery (treeConfiguration hStar) hn ht hJ b a.2
    exact ⟨fun κ p x => DirectLeafRecordReady u (treeConfiguration hStar) h W B κ p
      (x.comap (scanOracleBank 64)),
      direct_occupied_preparation_of_summary_weight banks hn ht hStar hJ hAddress hAdmission hRecord
        u h hu a.1 query (summary b) (weight b) hCertificates,
      hRecord.oracle Legacy.lem_tower Legacy.prop_truncation hStar u h hu a.1 query⟩

end DesignPIR.Lib.RTreeTime
