import DesignPIR.Lib.RTreeTime.DirectLeafRecordOracle
import DesignPIR.Lib.RTreeTime.DirectRecordInstall
import DesignPIR.Lib.RTreeTime.DirectScanInstall
import DesignPIR.Lib.RTreeTime.DirectTerminalRows
import DesignPIR.Lib.RTreeTime.DirectWidePreparation

/-! Assemble the occupied branch of direct scalar preparation. -/

namespace DesignPIR.Lib.RTreeTime

set_option autoImplicit false

open Cslib.WordRAM DesignPIR.WordRAM RamKit SummariesAlt Tables TreeBuild TreeMain TreeServers TwoServers

open private prefixDecoder prefixHeader LeafPreparationHeaderAt.frame
  from DesignPIR.Lib.TreeServers.LeafPreparationPrefix
open private PrepComponentLayoutRegisters.frame from DesignPIR.Lib.TreeServers.PrepRegionSource
open private DirectComponentAncestorsResult.frame_before_moduli from DesignPIR.Lib.RTreeTime.DirectComponentGeometry
open private direct_leaf_terminal_end_le from DesignPIR.Lib.TreeServers.DirectLeafProbeSetup

/-- The terminal preparation stages leave these five registers outside the descriptor bank. -/
structure DirectOccupiedOutputRegs (r : ℕ) where
  masks : Fin r
  scalars : Fin r
  summary : Fin r
  count : Fin r
  weight : Fin r

/-- The descriptor installer supplies the first three pointers and the terminal
stages supply the remaining scan arguments. -/
def directOccupiedScanSources {r : ℕ} (banks : LeafPreparationBanks r) (outputs : DirectOccupiedOutputRegs r) :
    Fin 8 → Fin r :=
  let decoder := leafPreparationDecoderBank banks
  ![decoder 124, decoder 122, decoder 123, outputs.masks, outputs.scalars, outputs.summary,
    outputs.count, outputs.weight]

/-- The multiplier publishes the mask and scalar pointers and the number of terminal groups. -/
def directOccupiedMultiplierOutputs {r : ℕ} (outputs : DirectOccupiedOutputRegs r) : Fin 3 → Fin r :=
  ![outputs.masks, outputs.scalars, outputs.count]

/-- The occupied multiplier writes its terminal scalar row and retains the prepared
component, including all sources of the final descriptor table. -/
theorem direct_occupied_multiplier_execBounded {r W L n jStar level j maxDepth b : ℕ}
    (banks : LeafPreparationBanks r) (kernel : Fin 89 → Fin r) (outputs : DirectOccupiedOutputRegs r)
    (hKernel : kernel.Injective) (hOut : (directOccupiedMultiplierOutputs outputs).Injective)
    (hKernelDecoder : ∀ k i, kernel k ≠ leafPreparationDecoderBank banks i)
    (hOutDecoder : ∀ k i, directOccupiedMultiplierOutputs outputs k ≠ leafPreparationDecoderBank banks i)
    (hKernelFold : ∀ k i, kernel k ≠ banks.fold i)
    (hOutFold : ∀ k i, directOccupiedMultiplierOutputs outputs k ≠ banks.fold i)
    (hKernelHeader : ∀ k i, kernel k ≠ leafPreparationHeaderBank banks i)
    (hOutHeader : ∀ k i, directOccupiedMultiplierOutputs outputs k ≠ leafPreparationHeaderBank banks i)
    (hKernelComponent : ∀ k, kernel k ≠ banks.component)
    (hOutComponent : ∀ k, directOccupiedMultiplierOutputs outputs k ≠ banks.component)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (u : TaskAt n (firstTreeStage n) jStar level j) (h : jStar < j)
    (hu : CanonicalTaskAncestry (configuration tower trunc hStar) u)
    (db : Bits n) (query : Bits (targetLength (firstTreeStage n) jStar (level + 1)))
    (i : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level))
    (κ : u.I) (p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j h).labels)
    {origin x : Data r} :
    let cfg := configuration tower trunc hStar
    let J := firstTreeStage n
    let H := answerLeafScratchBase .direct W n jStar level
    let span := n / answerScratchSliceCount maxDepth
    let decoder := leafPreparationDecoderBank banks
    let header := leafPreparationHeaderBank banks
    let input := n :: b :: (pack W query ++ pack W db)
    let value := directLeafFlattenedContribution u cfg h db query
    let out := directOccupiedMultiplierOutputs outputs
    let sources := directRecordSteps u.path κ (p, fun _ => 0) (directLeafPositionBase H J jStar (level + 1))
    DirectScalarFrame (W := W) banks.fold input value i x → x.regs banks.component = i.divNat.val →
    DirectLeafPreparedComponent decoder header W H J jStar level i.divNat.val span trunc hStar origin x →
    x.regs (leafPreparationValidityReg banks) = 1 →
    directLeafSlot i.divNat = (u.leafLayout cfg h).componentCoord (κ, p) →
    0 < W → 3 ≤ J → Fits W J → stageFieldDegree J < W →
    lagrangeWidth J ≤ 2 * W → lagrangeWidth (J - 1) ≤ W → (level ≠ 0 → lagrangeWidth j ≤ W) →
    Fits W L → H + n ≤ L → prepComponentWorkspaceEnd H J jStar (level + 1) ≤ H + span →
    Fits W (answerLeafComponents n jStar level) →
    (∀ row ≤ level, 0 < row → Fits W (2 ^ alphabetBits jStar row)) →
    ∃ y, ExecBounded W L (directTerminalRowsCode banks kernel out jStar level) x y (directTerminalRowsTime j jStar) ∧
      DirectScalarFrame (W := W) banks.fold input value i y ∧ y.regs banks.component = i.divNat.val ∧
      DirectLeafPreparedComponent decoder header W H J jStar level i.divNat.val span trunc hStar origin y ∧
      y.regs (leafPreparationValidityReg banks) = 1 ∧
      DirectTerminalRowsAt tower trunc hStar u h p H out y ∧
      DirectCanonicalRecordSources W H J jStar (level + 1) (H + 9 * span) sources y.mem := by
  intro cfg J H span decoder header input value out sources hx hComponent hPrepared hValid hSlot
    hW hJ hJFit hField hWide hChild hNarrow hFit hEnd hWork hComp hRadix
  have hSlotVal : (u.childComponentCoord cfg h (κ, p)).val = i.divNat.val :=
    congrArg Fin.val hSlot.symm
  have hDigit : (cfg.pairCoord h u.letterCoord p).val =
      componentPairDigit J jStar (level + 1) i.divNat.val (Fin.last level) := by
    rw [← hSlotVal, componentPairDigit_used_last]
  have hSpanEnd : H + span ≤ L :=
    (Nat.add_le_add_left (Nat.div_le_self ..) H).trans hEnd
  obtain ⟨y, hy, hRows, hyMem, hyDecoder, hyOutside⟩ :=
    direct_terminal_rows_execBounded banks kernel out hKernel hOut hKernelDecoder hOutDecoder
      tower trunc hStar u h p hPrepared hValid hDigit hW hJ hJFit hField hWide hChild hNarrow
      hFit (hWork.trans hSpanEnd)
  have hValidReg : y.regs (leafPreparationValidityReg banks) = x.regs (leafPreparationValidityReg banks) :=
    hyDecoder 94 (Or.inl (by decide))
  have hyValid := hValidReg.trans hValid
  have hModuliBase : H ≤ prepComponentModuliBase H J jStar (level + 1) := by
    unfold prepComponentModuliBase prepComponentCandidateBase prepComponentPathBase
    omega
  have hBeforeModuli (addr : ℕ) (ha : addr < prepComponentModuliBase H J jStar (level + 1)) :
      y.mem addr = x.mem addr :=
    hyMem addr (Or.inl (ha.trans_le (Nat.le_add_right ..)))
  have hHeaderRegs (k : Fin 7) : y.regs (header k) = x.regs (header k) :=
    hyOutside _ (fun i he => by
      have he' := congrArg Fin.val (banks.workInjective he)
      change i.val = 144 + k.val at he'
      omega) (hKernelHeader · k) (hOutHeader · k)
  have hFoldRegs (k : Fin 64) : y.regs (banks.fold k) = x.regs (banks.fold k) :=
    hyOutside _ (fun i => (banks.foldSeparate k (prefixDecoder i)).symm) (hKernelFold · k) (hOutFold · k)
  have hyComponent : y.regs banks.component = i.divNat.val :=
    (hyOutside _ (fun i => (banks.componentSeparate (prefixDecoder i)).symm)
      hKernelComponent hOutComponent).trans hComponent
  have hTop : j ≤ J := u.stage_eq.le.trans (Nat.sub_le ..)
  let retained : Data 144 := ⟨(x.comap decoder).regs, y.mem⟩
  have hAncestors := DirectComponentAncestorsResult.frame_before_moduli (y := retained) hPrepared.ancestors
    (h.trans_le hTop) hJ (fun _ => rfl) hBeforeModuli
  have hyPrep : DirectLeafPreparedComponent decoder header W H J jStar level i.divNat.val span trunc hStar origin y := by
    refine ⟨⟨PrepComponentLayoutRegisters.frame hAncestors.layout (fun k hk => hyDecoder k (Or.inr (by omega))), ?_, ?_, ?_,
      hAncestors.component, hAncestors.preservedPrefix⟩, LeafPreparationHeaderAt.frame hPrepared.headerAt (fun k _ => hHeaderRegs k), ?_⟩
    · change y.regs (leafPreparationValidityReg banks) = 1 ↔ _
      rw [hValidReg]
      exact hAncestors.valid
    · intro hDone _
      exact hAncestors.root hDone hValid
    · intro k hk hDone _
      exact hAncestors.rows k hk hDone hValid
    · intro _
      obtain ⟨hHeaderMod, hDegreeMem, hStageMem⟩ := hPrepared.modulus hValid
      refine ⟨(hHeaderRegs 1).trans hHeaderMod, ?_, ?_⟩
      · intro degree hPos hDegree
        have hAddr : prepComponentModuliBase H J jStar (level + 1) + degree <
            prepComponentScalarBase H J jStar (level + 1) :=
          Nat.add_lt_add_left (Nat.lt_succ_of_le hDegree) _
        rw [hyMem _ (Or.inl hAddr)]
        exact hDegreeMem degree hPos hDegree
      · intro stage hStage
        have hWritesEnd := (direct_leaf_terminal_end_le (H := H) (jStar := jStar)
          (count := level + 1) hTop).trans hWork
        rw [Nat.add_assoc] at hWritesEnd
        rw [hyMem _ (Or.inr (hWritesEnd.trans (Nat.le_add_right ..)))]
        exact hStageMem stage hStage
  have hSources := direct_canonical_record_sources (base := H + 9 * span) trunc hStar tower
    hyPrep.ancestors hyValid u h hu κ (p, fun _ => 0) hSlotVal hComp hRadix
  exact ⟨y, hy, hx.frame_scratch hW (fun k _ => hFoldRegs k)
    (fun addr ha => hBeforeModuli addr (ha.trans_le hModuliBase)), hyComponent, hyPrep, hyValid, hRows, hSources⟩

/-- The staged arrays are below the descriptor slice and survive installation. -/
structure DirectOccupiedTerminalArrays {r n jStar level j : ℕ}
    (u : TaskAt n (firstTreeStage n) jStar level j) (cfg : Configuration jStar) (h : jStar < j)
    (query : Bits (targetLength (firstTreeStage n) jStar (level + 1))) (κ : u.I)
    (p : TabulationPair u.Alphabet (cfg.stage j h).labels)
    (outputs : DirectOccupiedOutputRegs r) (stop : ℕ) (ζ : Fin (truncationBlocks j jStar) → StageField jStar)
    (x : Data r) : Prop where
  count : x.regs outputs.count = truncationBlocks j jStar
  masks : ∀ ν : Fin (truncationBlocks j jStar), x.mem (x.regs outputs.masks + ν.val) =
    terminalAnswerMask (((cfg.stage j h).labels.path p.1).terminalAnswerSet ν)
  scalars : ∀ ν : Fin (truncationBlocks j jStar), x.mem (x.regs outputs.scalars + ν.val) = stageWord jStar (ζ ν)
  summary : ∀ ν : Fin (truncationBlocks j jStar), x.mem (x.regs outputs.summary + ν.val) =
    (leafSummaryCode ((directLeafTerminalAddress u cfg h query κ p).2 ν)).val
  masks_end : x.regs outputs.masks + truncationBlocks j jStar ≤ stop
  scalars_end : x.regs outputs.scalars + truncationBlocks j jStar ≤ stop
  summary_end : x.regs outputs.summary + truncationBlocks j jStar ≤ stop
  functional : ∀ ν c, (cfg.stage j h).data.functional p.1 ν c = stageProjection jStar (ζ ν * c)

/-- The weight sweep can use the higher slices while retaining the terminal arrays. -/
theorem DirectOccupiedTerminalArrays.frame {r n jStar level j stop : ℕ}
    {u : TaskAt n (firstTreeStage n) jStar level j} {cfg : Configuration jStar} {h : jStar < j}
    {query : Bits (targetLength (firstTreeStage n) jStar (level + 1))} {κ : u.I}
    {p : TabulationPair u.Alphabet (cfg.stage j h).labels} {outputs : DirectOccupiedOutputRegs r}
    {ζ : Fin (truncationBlocks j jStar) → StageField jStar} {x y : Data r}
    (hx : DirectOccupiedTerminalArrays u cfg h query κ p outputs stop ζ x)
    (hMasks : y.regs outputs.masks = x.regs outputs.masks)
    (hScalars : y.regs outputs.scalars = x.regs outputs.scalars)
    (hSummary : y.regs outputs.summary = x.regs outputs.summary)
    (hCount : y.regs outputs.count = x.regs outputs.count)
    (hMem : ∀ a < stop, y.mem a = x.mem a) :
    DirectOccupiedTerminalArrays u cfg h query κ p outputs stop ζ y := by
  refine ⟨hCount.trans hx.count, ?_, ?_, ?_, hMasks.symm ▸ hx.masks_end,
    hScalars.symm ▸ hx.scalars_end, hSummary.symm ▸ hx.summary_end, hx.functional⟩
  · intro ν
    rw [hMasks, hMem _ ((Nat.add_lt_add_left ν.isLt _).trans_le hx.masks_end)]
    exact hx.masks ν
  · intro ν
    rw [hScalars, hMem _ ((Nat.add_lt_add_left ν.isLt _).trans_le hx.scalars_end)]
    exact hx.scalars ν
  · intro ν
    rw [hSummary, hMem _ ((Nat.add_lt_add_left ν.isLt _).trans_le hx.summary_end)]
    exact hx.summary ν

/-- Install the descriptor slice and copy the scanner's inputs into its native bank. -/
def directOccupiedInstallCode {r : ℕ} (banks : LeafPreparationBanks r) (native : Fin 73 → Fin r)
    (outputs : DirectOccupiedOutputRegs r) (jStar level : ℕ) : Code Basis.standard r :=
  .seq (directRecordInstallCode banks jStar (level + 1))
    (directScanInstallCode banks.fold (directOccupiedScanSources banks outputs) native)

/-- After all terminal data are staged, install the native scanner state and its
descriptor witness. The installer and copy preserve the original fold state. -/
theorem direct_occupied_install_execBounded {r W L n jStar level j maxDepth b : ℕ}
    (banks : LeafPreparationBanks r) (native : Fin 73 → Fin r) (outputs : DirectOccupiedOutputRegs r)
    (hNative : native.Injective) (hNativeFold : ∀ k i, native k ≠ banks.fold i)
    (hNativeSource : ∀ k i, native k ≠ directOccupiedScanSources banks outputs i)
    (hNativeValid : ∀ k, native k ≠ leafPreparationValidityReg banks)
    (hMasksOutside : ∀ k, leafPreparationDecoderBank banks k ≠ outputs.masks)
    (hScalarsOutside : ∀ k, leafPreparationDecoderBank banks k ≠ outputs.scalars)
    (hSummaryOutside : ∀ k, leafPreparationDecoderBank banks k ≠ outputs.summary)
    (hCountOutside : ∀ k, leafPreparationDecoderBank banks k ≠ outputs.count)
    (hWeightOutside : ∀ k, leafPreparationDecoderBank banks k ≠ outputs.weight)
    (u : TaskAt n (firstTreeStage n) jStar level j) (cfg : Configuration jStar) (h : jStar < j)
    (db : Bits n) (query : Bits (targetLength (firstTreeStage n) jStar (level + 1)))
    (i : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level))
    (κ : u.I) (p : TabulationPair u.Alphabet (cfg.stage j h).labels) {x : Data r} :
    let J := firstTreeStage n
    let H := answerLeafScratchBase .direct W n jStar level
    let span := n / answerScratchSliceCount maxDepth
    let D := H + 9 * span
    let o := ((u.leafLayout cfg h).answerCoord.symm i.modNat).1
    let s := ((u.leafLayout cfg h).answerCoord.symm i.modNat).2
    let input := n :: b :: (pack W query ++ pack W db)
    let value := directLeafFlattenedContribution u cfg h db query
    0 < W → 3 ≤ J → jStar ≤ J → Fits W L → H + n ≤ L →
    prepComponentWorkspaceEnd H J jStar (level + 1) ≤ H + span →
    DirectScalarFrame (W := W) banks.fold input value i x →
    x.regs (leafPreparationValidityReg banks) = 1 →
    PrepComponentLayoutRegisters H J jStar (level + 1) i.divNat.val (x.comap (leafPreparationDecoderBank banks)) →
    LeafPreparationHeaderAt (leafPreparationHeaderBank banks) J jStar H span x →
    DirectCanonicalRecordSources W H J jStar (level + 1) D
      (directRecordSteps u.path κ (p, fun _ => 0) (directLeafPositionBase H J jStar (level + 1))) x.mem →
    x.regs outputs.weight = (directScalarWeight u cfg h κ p o s).val →
    (∃ ζ, DirectOccupiedTerminalArrays u cfg h query κ p outputs D ζ x) →
    ∃ y, ExecBounded W L (directOccupiedInstallCode banks native outputs jStar level) x y
        (3 + directRecordDescriptorTableTime J (level + 1) + 11) ∧
      DirectScalarFrame (W := W) banks.fold input value i y ∧
      y.regs (leafPreparationValidityReg banks) = 1 ∧
      DirectScanReady (q := 64) u cfg h W L 59 63 query κ p o s (y.comap native) ∧
      DirectLeafRecordReady u cfg h W L κ p ((y.comap native).comap (scanOracleBank 64)) := by
  intro J H span D o s input value hW hJ hStar hFit hEnd hWorkspace hx hValid hLayout hHeader hSources
    hWeight hTerminal
  obtain ⟨ζ, hTerminal⟩ := hTerminal
  have hSliceEnd : H + 10 * span ≤ L :=
    (direct_record_install_slice_within H n maxDepth).trans hEnd
  obtain ⟨a, ha, hInstall⟩ :=
    direct_record_install_execBounded banks hLayout hHeader hSources hJ hStar hFit hWorkspace hSliceEnd
  have hBefore (addr : ℕ) (ha' : addr < D) : a.mem addr = x.mem addr :=
    hInstall.table.memory addr (Or.inl ha')
  have hD : D ≤ L := by
    change H + 9 * span ≤ L
    omega
  have haSummary : a.regs outputs.summary = x.regs outputs.summary := hInstall.outside _ hSummaryOutside
  have haSummaryEnd : a.regs outputs.summary + truncationBlocks j jStar ≤ L :=
    haSummary.symm ▸ hTerminal.summary_end.trans hD
  have haSummaryWord (ν : Fin (truncationBlocks j jStar)) :
      a.mem (a.regs outputs.summary + ν.val) =
        (leafSummaryCode ((directLeafTerminalAddress u cfg h query κ p).2 ν)).val := by
    rw [haSummary, hBefore _ ((Nat.add_lt_add_left ν.isLt _).trans_le hTerminal.summary_end)]
    exact hTerminal.summary ν
  obtain ⟨y, hy, hScan, hCopied, hMemory, hFold, hyValid⟩ :=
    direct_scan_install_execBounded u cfg h banks.fold (directOccupiedScanSources banks outputs)
      native (leafPreparationValidityReg banks) hNative hNativeFold hNativeSource hNativeValid query κ p o s
      ((hInstall.fold 28).trans hx.inputFrame.registers.payloadBase)
      ((hInstall.fold 26).trans hx.inputFrame.registers.databaseLength)
      (hFit.of_le haSummaryEnd) haSummaryEnd haSummaryWord
      ((hInstall.outside _ hWeightOutside).trans hWeight)
  have hFrame : DirectScalarFrame (W := W) banks.fold input value i y :=
    hx.frame_scratch hW (fun k _ => (hFold k).trans (hInstall.fold k))
      (fun addr ha' => (congrFun hMemory addr).trans (hBefore addr (ha'.trans_le (Nat.le_add_right H _))))
  refine ⟨y, ha.seq hy, hFrame, hyValid.trans (hInstall.validity.trans hValid), hScan, ?_⟩
  let scan := (y.comap native).comap (scanOracleBank 64)
  have hMaskReg : scan.regs 57 = x.regs outputs.masks :=
    (hCopied 3).trans (hInstall.outside _ hMasksOutside)
  have hScalarReg : scan.regs 58 = x.regs outputs.scalars :=
    (hCopied 4).trans (hInstall.outside _ hScalarsOutside)
  have hSummaryReg : scan.regs 59 = x.regs outputs.summary :=
    (hCopied 5).trans haSummary
  have hBuffer : D ≤ directRecordWorkspaceBuffer D J (level + 1) false := by
    unfold directRecordWorkspaceBuffer directRecordSharedBase
    exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  refine ⟨D, x.comap (leafPreparationDecoderBank banks), a.comap (leafPreparationDecoderBank banks), ζ,
    { sources := hSources
      descriptors := hInstall.table
      before := hInstall.before
      descriptor_base := (hCopied 0).trans hInstall.table.baseAddress
      bufferA := (hCopied 1).trans hInstall.table.bufferA
      bufferB := (hCopied 2).trans hInstall.table.bufferB
      buffers_end := (direct_record_install_slice_end hWorkspace).trans hSliceEnd
      image := fun addr _ => congrFun hMemory addr
      count := (hCopied 6).trans ((hInstall.outside _ hCountOutside).trans hTerminal.count)
      answer := ?_
      scalar := ?_
      answer_end := hMaskReg.symm ▸ hTerminal.masks_end.trans hD
      scalar_end := hScalarReg.symm ▸ hTerminal.scalars_end.trans hD
      answer_keep := ?_
      scalar_keep := ?_
      summary_keep := ?_
      functional := hTerminal.functional }⟩
  · intro ν
    change scan.mem (scan.regs 57 + ν.val) = _
    rw [hMaskReg]
    have hAddr := (Nat.add_lt_add_left ν.isLt (x.regs outputs.masks)).trans_le hTerminal.masks_end
    exact (congrFun hMemory _).trans ((hBefore _ hAddr).trans (hTerminal.masks ν))
  · intro ν
    change scan.mem (scan.regs 58 + ν.val) = _
    rw [hScalarReg]
    have hAddr := (Nat.add_lt_add_left ν.isLt (x.regs outputs.scalars)).trans_le hTerminal.scalars_end
    exact (congrFun hMemory _).trans ((hBefore _ hAddr).trans (hTerminal.scalars ν))
  · intro ν
    change directLeafRecordKeep J level D (scan.regs 57 + ν.val)
    rw [hMaskReg]
    exact Or.inl (((Nat.add_lt_add_left ν.isLt _).trans_le hTerminal.masks_end).trans_le hBuffer)
  · intro ν
    change directLeafRecordKeep J level D (scan.regs 58 + ν.val)
    rw [hScalarReg]
    exact Or.inl (((Nat.add_lt_add_left ν.isLt _).trans_le hTerminal.scalars_end).trans_le hBuffer)
  · intro ν
    change directLeafRecordKeep J level D (scan.regs 59 + ν.val)
    rw [hSummaryReg]
    exact Or.inl (((Nat.add_lt_add_left ν.isLt _).trans_le hTerminal.summary_end).trans_le hBuffer)

/-- Build the terminal arrays and weight before reclaiming the completion scratch
for descriptors. The final copy mounts the installed arrays in the scanner bank. -/
def directOccupiedScheduleCode {r : ℕ} (banks : LeafPreparationBanks r) (native : Fin 73 → Fin r)
    (outputs : DirectOccupiedOutputRegs r) (jStar level : ℕ)
    (multiplier summary weight : Code Basis.standard r) : Code Basis.standard r :=
  .seq multiplier (.seq summary (.seq weight (directOccupiedInstallCode banks native outputs jStar level)))

/-- Three checked stages that retain the terminal data and descriptor sources
give the occupied continuation with its exact scanner contract. -/
theorem direct_occupied_preparation_of_schedule {r W L n jStar level j maxDepth b Tmul Tsummary Tweight : ℕ}
    (banks : LeafPreparationBanks r) (native : Fin 73 → Fin r) (outputs : DirectOccupiedOutputRegs r)
    (hNative : native.Injective) (hNativeFold : ∀ k i, native k ≠ banks.fold i)
    (hNativeSource : ∀ k i, native k ≠ directOccupiedScanSources banks outputs i)
    (hNativeValid : ∀ k, native k ≠ leafPreparationValidityReg banks)
    (hMasksOutside : ∀ k, leafPreparationDecoderBank banks k ≠ outputs.masks)
    (hScalarsOutside : ∀ k, leafPreparationDecoderBank banks k ≠ outputs.scalars)
    (hSummaryOutside : ∀ k, leafPreparationDecoderBank banks k ≠ outputs.summary)
    (hCountOutside : ∀ k, leafPreparationDecoderBank banks k ≠ outputs.count)
    (hWeightOutside : ∀ k, leafPreparationDecoderBank banks k ≠ outputs.weight)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation)
    (hStar : 1 ≤ jStar) (u : TaskAt n (firstTreeStage n) jStar level j) (h : jStar < j)
    (db : Bits n) (query : Bits (targetLength (firstTreeStage n) jStar (level + 1)))
    (multiplier summary weight : Code Basis.standard r) :
    let cfg := configuration tower trunc hStar
    let J := firstTreeStage n
    let H := answerLeafScratchBase .direct W n jStar level
    let span := n / answerScratchSliceCount maxDepth
    let Slot := Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level)
    let value := directLeafFlattenedContribution u cfg h db query
    let input := n :: b :: (pack W query ++ pack W db)
    let D := H + 9 * span
    ∀ (multiplied summarized : Slot → (κ : u.I) → TabulationPair u.Alphabet (cfg.stage j h).labels → Data r → Prop),
    0 < W → 3 ≤ J → jStar ≤ J → Fits W L → H + n ≤ L →
    prepComponentWorkspaceEnd H J jStar (level + 1) ≤ H + span →
    (∀ i origin x, DirectScalarFrame (W := W) banks.fold input value i x →
      x.regs banks.component = i.divNat.val →
      DirectLeafPreparedComponent (leafPreparationDecoderBank banks) (leafPreparationHeaderBank banks)
        W H J jStar level i.divNat.val span trunc hStar origin x →
      x.regs (leafPreparationValidityReg banks) = 1 →
      ∀ κ p, directLeafSlot i.divNat = (u.leafLayout cfg h).componentCoord (κ, p) →
      ∃ a, ExecBounded W L multiplier x a Tmul ∧ multiplied i κ p a) →
    (∀ i κ p a, multiplied i κ p a →
      ∃ c, ExecBounded W L summary a c Tsummary ∧ summarized i κ p c) →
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
        ∃ ζ, DirectOccupiedTerminalArrays u cfg h query κ p outputs D ζ z) →
    DirectOccupiedPreparation (q := 64) (W := W) (L := L) (b := b) (maxDepth := maxDepth)
      (T := Tmul + (Tsummary + (Tweight + (3 + directRecordDescriptorTableTime J (level + 1) + 11))))
      banks native 59 63 tower trunc hStar u h db query
      (fun κ p x => DirectLeafRecordReady u cfg h W L κ p (x.comap (scanOracleBank 64)))
      (directOccupiedScheduleCode banks native outputs jStar level multiplier summary weight) := by
  intro cfg J H span Slot value input D multiplied summarized hW hJ hCut hFit hEnd hWork hMul hSummary hWeight
    i origin x hx hComponent hPrepared hValid κ p hSlot
  obtain ⟨a, ha, haPost⟩ := hMul i origin x hx hComponent hPrepared hValid κ p hSlot
  obtain ⟨c, hc, hcPost⟩ := hSummary i κ p a haPost
  obtain ⟨z, hz, hzFrame, hzValid, hzLayout, hzHeader, hzSources, hzWeight, hzArrays⟩ := hWeight i κ p c hcPost
  obtain ⟨y, hy, hyFrame, hyValid, hyScan, hyReady⟩ :=
    direct_occupied_install_execBounded (maxDepth := maxDepth) (b := b)
      banks native outputs hNative hNativeFold hNativeSource hNativeValid hMasksOutside hScalarsOutside
      hSummaryOutside hCountOutside hWeightOutside u cfg h db query i κ p
      hW hJ hCut hFit hEnd hWork hzFrame hzValid hzLayout hzHeader hzSources hzWeight hzArrays
  exact ⟨y, ha.seq (hc.seq (hz.seq hy)), hyFrame, hyValid, hyScan, hyReady⟩

end DesignPIR.Lib.RTreeTime
