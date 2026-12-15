import DesignPIR.Lib.TreeServers.CanonicalDecodingWeightPreparation
import DesignPIR.Lib.TreeServers.CanonicalSelectorProgram
import DesignPIR.Lib.TreeServers.LeafPreparationPrefix
import DesignPIR.Lib.TreeServers.SharedCompletion

/-! Marshal an accepted ancestor into the native decoding-weight selector. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM RamKit Summaries SummariesAlt Tables TreeBuild TreeClient TreeMain

set_option autoImplicit false

/-- The native stage reserves 27 completion registers, 16 dimension registers, and one answer mask. -/
abbrev decodingWeightStageRegisters : ℕ := 44

private abbrev completionBank : Fin 27 → Fin 44 := Fin.castAdd 17
private abbrev dimensionsBank (i : Fin 16) : Fin 44 := (i.natAdd 27).castAdd 1
private abbrev lengthSlot : Fin 44 := dimensionsBank 4
private abbrev answerMaskSlot : Fin 44 := 43

private theorem dimensionsBank_injective : dimensionsBank.Injective :=
  (Fin.castAdd_injective 43 1).comp (Fin.natAdd_injective 16 27)

private abbrev stageInputSlots : Fin 6 → Fin 44 := ![27, 0, 1, 2, 4, 5]

private def stageInputSources {r : ℕ} (decoder : Fin 144 → Fin r) (header : Fin 7 → Fin r) :
    Fin 6 → Fin r := ![header 0, header 3, header 4, decoder 136, decoder 137, decoder 139]

private def weightStageAddresses (depth : ℕ) : Code Basis.standard 44 :=
  let pairs : Fin 44 := 0
  let geometry : Fin 44 := 1
  let count : Fin 44 := 2
  let width : Fin 44 := 3
  let bits : Fin 44 := 4
  let terminal : Fin 44 := 5
  let sharedMask : Fin 44 := 6
  let sharedWord : Fin 44 := 7
  let offset : Fin 44 := 8
  let answerMask : Fin 44 := 43
  ram[
    answerMask ← #depth; answerMask ← answerMask * count;
    answerMask ← bits + answerMask; offset ← #5; answerMask ← answerMask + offset;
    sharedMask ← #(6 * depth); sharedMask ← terminal + sharedMask;
    offset ← #1; sharedWord ← sharedMask + offset; width ← sharedWord + offset; bits ← width + offset;
    offset ← #7; offset ← offset * geometry; pairs ← pairs + offset;
    geometry ← #0; count ← #0; terminal ← #0
  ]

private def weightStageRead : Code Basis.standard 44 :=
  .seq (.op (.load 43 43)) <|
  .seq (.op (.load 6 6)) <|
  .seq (.op (.load 7 7)) <|
  .seq (.op (.load 3 3)) (.op (.load 4 4))

/-- The preorder begins after its validity word, and the root answer mask is field four. -/
def decodingWeightStagePreorderAddress (path stride depth : ℕ) : ℕ := path + depth * stride + 5

private structure WeightStageAddresses (scratch path stride descriptor depth : ℕ) (x y : Data 44) : Prop where
  scratchBase : y.regs 0 = scratch
  geometry : y.regs 1 = 0
  count : y.regs 2 = 0
  width : y.regs 3 = descriptor + 6 * depth + 2
  bits : y.regs 4 = descriptor + 6 * depth + 3
  terminal : y.regs 5 = 0
  sharedMask : y.regs 6 = descriptor + 6 * depth
  sharedWord : y.regs 7 = descriptor + 6 * depth + 1
  answerMask : y.regs 43 = decodingWeightStagePreorderAddress path stride depth
  length : y.regs lengthSlot = x.regs lengthSlot
  memory : y.mem = x.mem

set_option maxHeartbeats 1600000 in
private theorem weight_stage_addresses_exec {W L depth H span path stride descriptor : ℕ} {x : Data 44}
    (hBase : x.regs 0 = H) (hSpan : x.regs 1 = span) (hStride : x.regs 2 = stride)
    (hPath : x.regs 4 = path) (hDescriptor : x.regs 5 = descriptor)
    (hConstants : Fits W (max 7 depth))
    (hPreorder : Fits W (decodingWeightStagePreorderAddress path stride depth))
    (hDesc : Fits W (descriptor + 6 * depth + 3)) (hScratch : Fits W (H + 7 * span)) :
    ∃ y, ExecBounded W L (weightStageAddresses depth) x y 17 ∧
      WeightStageAddresses (H + 7 * span) path stride descriptor depth x y := by
  have hD := hConstants.of_le (le_max_right ..)
  have hC := hConstants.of_le (le_max_left ..)
  have hMul := hPreorder.of_le (show depth * stride ≤ decodingWeightStagePreorderAddress path stride depth by
    unfold decodingWeightStagePreorderAddress
    omega)
  have hPre := hPreorder.of_le (show path + depth * stride ≤ decodingWeightStagePreorderAddress path stride depth by
    unfold decodingWeightStagePreorderAddress
    omega)
  have hD₀ := hDesc.of_le (show 6 * depth ≤ descriptor + 6 * depth + 3 by omega)
  have hD₁ := hDesc.of_le (show descriptor + 6 * depth ≤ descriptor + 6 * depth + 3 by omega)
  have hD₂ := hDesc.of_le (show descriptor + 6 * depth + 1 ≤ descriptor + 6 * depth + 3 by omega)
  have hD₃ := hDesc.of_le (show descriptor + 6 * depth + 2 ≤ descriptor + 6 * depth + 3 by omega)
  have hMulScratch := hScratch.of_le (Nat.le_add_left ..)
  have hPreorder' : Fits W (path + depth * stride + 5) := hPreorder
  have hFive := hC.of_le (show 5 ≤ 7 by decide)
  have hOne := hC.of_le (show 1 ≤ 7 by decide)
  have hZero := fits_zero W
  have h : ∃ y, Exec W (weightStageAddresses depth) x y 17 ∧
      WeightStageAddresses (H + 7 * span) path stride descriptor depth x y := by
    unfold weightStageAddresses
    dsimp only
    wram_exec (disch := assumption) [hBase, hSpan, hStride, hPath, hDescriptor]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    all_goals wram_simp [hBase, hSpan, hStride, hPath, hDescriptor, decodingWeightStagePreorderAddress, lengthSlot, dimensionsBank]
  obtain ⟨y, hy, hPost⟩ := h
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by unfold weightStageAddresses; repeat' constructor) hy.within, hPost⟩

private theorem weight_stage_read_exec {W L scratch path stride descriptor depth : ℕ} {x origin : Data 44}
    (h : WeightStageAddresses scratch path stride descriptor depth origin x)
    (hPre : decodingWeightStagePreorderAddress path stride depth < L) (hDesc : descriptor + 6 * depth + 3 < L) :
    ∃ y, ExecBounded W L weightStageRead x y 5 ∧
      y.regs 0 = scratch ∧ y.regs 1 = 0 ∧ y.regs 2 = 0 ∧ y.regs 5 = 0 ∧
      y.regs 3 = x.mem (descriptor + 6 * depth + 2) ∧ y.regs 4 = x.mem (descriptor + 6 * depth + 3) ∧
      y.regs 6 = x.mem (descriptor + 6 * depth) ∧ y.regs 7 = x.mem (descriptor + 6 * depth + 1) ∧
      y.regs 43 = x.mem (decodingWeightStagePreorderAddress path stride depth) ∧
      y.regs lengthSlot = x.regs lengthSlot ∧ y.mem = x.mem := by
  let a := x.set 43 (x.mem (x.regs 43))
  let b := a.set 6 (a.mem (a.regs 6))
  let c := b.set 7 (b.mem (b.regs 7))
  let d := c.set 3 (c.mem (c.regs 3))
  let y := d.set 4 (d.mem (d.regs 4))
  have ha : ExecBounded W L (.op (.load 43 43) : Code Basis.standard 44) x a 1 :=
    ExecBounded.load (h.answerMask ▸ hPre)
  have hb : ExecBounded W L (.op (.load 6 6) : Code Basis.standard 44) a b 1 :=
    ExecBounded.load (by
      have he : a.regs 6 = descriptor + 6 * depth := by simpa [a, Data.set] using h.sharedMask
      omega)
  have hc : ExecBounded W L (.op (.load 7 7) : Code Basis.standard 44) b c 1 :=
    ExecBounded.load (by
      have he : b.regs 7 = descriptor + 6 * depth + 1 := by simpa [b, a, Data.set] using h.sharedWord
      omega)
  have hd : ExecBounded W L (.op (.load 3 3) : Code Basis.standard 44) c d 1 :=
    ExecBounded.load (by
      have he : c.regs 3 = descriptor + 6 * depth + 2 := by simpa [c, b, a, Data.set] using h.width
      omega)
  have hy : ExecBounded W L (.op (.load 4 4) : Code Basis.standard 44) d y 1 :=
    ExecBounded.load (by
      have he : d.regs 4 = descriptor + 6 * depth + 3 := by simpa [d, c, b, a, Data.set] using h.bits
      omega)
  refine ⟨y, ha.seq (hb.seq (hc.seq (hd.seq hy))), ?_⟩
  simp [a, b, c, d, y, Data.set, h.scratchBase, h.geometry, h.count, h.terminal,
    h.width, h.bits, h.sharedMask, h.sharedWord, h.answerMask, lengthSlot, dimensionsBank]

/-- The four normalized descriptor fields and the preorder answer mask used by the stage. -/
structure DecodingWeightStageSource (path stride descriptor depth width m mask sharedMask sharedWord : ℕ)
    (mem : ℕ → ℕ) : Prop where
  answer : mem (decodingWeightStagePreorderAddress path stride depth) = mask
  shared : mem (descriptor + 6 * depth) = sharedMask
  compact : mem (descriptor + 6 * depth + 1) = sharedWord
  widthWord : mem (descriptor + 6 * depth + 2) = width
  bitsWord : mem (descriptor + 6 * depth + 3) = m

private def weightStageSetupCode (jStar depth : ℕ) : Code Basis.standard 44 :=
  .seq ((canonicalRowDimensionsCode jStar depth).rename dimensionsBank) <|
  .seq (weightStageAddresses depth) <|
  .seq weightStageRead (terminalCompletionCode.rename completionBank)

/-- Runtime allowance for one stage's input copies, dimensions, and shared completion. -/
def decodingWeightStageSetupTime (J jStar depth width : ℕ) : ℕ :=
  7 + (canonicalRowDimensionsTime J jStar depth + (22 + (regionAssignmentsTime 0 width + 10 * width + 8))) + 3

private theorem outside_dimensions {i : Fin 44} (hi : i.val < 27) (k : Fin 16) : dimensionsBank k ≠ i := by
  intro e
  have he := congrArg Fin.val e
  change 27 + k.val = i.val at he
  omega

set_option maxHeartbeats 1800000 in
private theorem weight_stage_setup_exec {W L J jStar depth H span path stride descriptor width m mask : ℕ}
    {Alphabet : Type} (letter : Alphabet ≃ Fin (2 ^ m)) (shared : Finset (Fin width)) (letters : shared → Alphabet)
    {x : Data 44} (hJ : x.regs 27 = J) (hBase : x.regs 0 = H) (hSpan : x.regs 1 = span)
    (hStride : x.regs 2 = stride) (hPath : x.regs 4 = path) (hDescriptor : x.regs 5 = descriptor)
    (hSource : DecodingWeightStageSource path stride descriptor depth width m mask
      (recordPositionMask shared) (packedSharedCode letter shared letters).val x.mem)
    (hW : 0 < W) (hLFit : Fits W L) (hConst : Fits W (max 7 depth))
    (hPre : decodingWeightStagePreorderAddress path stride depth < L) (hDesc : descriptor + 6 * depth + 3 < L)
    (hStage : depth * jStar ≤ J)
    (hCaps : ∀ i ≤ depth, Fits W ((selectorDegree jStar i + 2) * (J + 1) ^ 2))
    (hQuery : ∀ i ≤ depth, Fits W (targetLength J jStar (i + 1) * (targetLength J jStar i + 1)))
    (hPairs : H + 7 * span + 2 * width ≤ L) (hMaskFit : Fits W (recordPositionMask shared))
    (hDigitFit : Fits W (2 ^ m)) (hWord : m * width ≤ W) :
    ∃ y, ExecBounded W L (weightStageSetupCode jStar depth) x y
        (canonicalRowDimensionsTime J jStar depth + (22 + (regionAssignmentsTime 0 width + 10 * width + 8))) ∧
      y.regs 21 = (recordCode letter (sharedCompletionRecord letter shared letters)).val ∧
      y.regs 43 = mask ∧ y.regs lengthSlot = targetLength J jStar (depth + 1) ∧
      FrameWords x y (H + 7 * span) (2 * width) := by
  obtain ⟨a, ha, ⟨_, _, _, _, haLength, _, haMem⟩, haRegs⟩ := execBounded_rename_post
    (x := x) dimensionsBank_injective (canonical_row_dimensions_execBounded (L := L) hStage hJ hCaps hQuery)
  have hKeep (i : Fin 44) (hi : i.val < 27) : a.regs i = x.regs i := haRegs i (outside_dimensions hi)
  obtain ⟨b, hb, hbPost⟩ := weight_stage_addresses_exec (L := L)
    ((hKeep 0 (by decide)).trans hBase) ((hKeep 1 (by decide)).trans hSpan)
    ((hKeep 2 (by decide)).trans hStride) ((hKeep 4 (by decide)).trans hPath)
    ((hKeep 5 (by decide)).trans hDescriptor) hConst (hLFit.of_le hPre.le) (hLFit.of_le hDesc.le)
    (hLFit.of_le (Nat.le_add_right .. |>.trans hPairs))
  obtain ⟨c, hc, hcBase, hcGeom, hcCount, hcTerminal, hcWidth, hcBits, hcShared, hcWord, hcMask, hcLen, hcMem⟩ :=
    weight_stage_read_exec hbPost hPre hDesc
  change a.mem = x.mem at haMem
  have hbMem := hbPost.memory.trans haMem
  have hCompactFit : Fits W (packedSharedCode letter shared letters).val :=
    (packedSharedCode letter shared letters).isLt.trans_le
      (Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left _ (by simpa using shared.card_le_univ)).trans hWord))
  have hReady : RegionAssignmentsCall W (H + 7 * span) 0 0 width m 0 (recordPositionMask shared)
      (packedSharedCode letter shared letters).val (fun _ => 0) ((c.comap completionBank).comap (Fin.castAdd 9)) := by
    refine ⟨hcBase, hcGeom, hcCount, hcWidth.trans ?_, hcBits.trans ?_, hcTerminal,
      hcShared.trans ?_, hcWord.trans ?_, fun _ hi => (Nat.not_lt_zero _ hi).elim,
      fits_zero _, ?_, fits_zero _, hMaskFit, hCompactFit, hDigitFit, ?_, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    · rw [hbMem]; exact hSource.widthWord
    · rw [hbMem]; exact hSource.bitsWord
    · rw [hbMem]; exact hSource.shared
    · rw [hbMem]; exact hSource.compact
    · simpa only [Nat.zero_add] using hLFit.of_le hPairs
    · simpa only [Nat.zero_le, max_eq_right] using hWord
  obtain ⟨y, hy, ⟨hyRecord, _, hyMem⟩, hyRegs⟩ :=
    execBounded_rename_post (x := c) (Fin.castAdd_injective 27 17)
      (shared_completion_execBounded letter shared letters hW (Nat.zero_le L) hPairs hReady)
  have hOut (q : Fin 44) (hq : 27 ≤ q.val) (i : Fin 27) : completionBank i ≠ q := by
    intro he
    exact (Nat.not_lt_of_ge hq) ((congrArg Fin.val he) ▸ i.isLt)
  have haLength' : a.regs lengthSlot = targetLength J jStar (depth + 1) := by
    simpa only [Data.comap_regs, targetLength, lengthSlot, queryCap] using haLength
  refine ⟨y, (ha.seq (hb.seq (hc.seq hy))).mono (by omega), hyRecord, ?_, ?_, ?_⟩
  · exact (hyRegs 43 (hOut 43 (by decide))).trans (hcMask.trans ((congrFun hbMem _).trans hSource.answer))
  · exact (hyRegs lengthSlot (hOut lengthSlot (by decide))).trans (hcLen.trans (hbPost.length.trans haLength'))
  · intro addr hAddr
    exact (hyMem addr hAddr).trans (congrFun (hcMem.trans hbMem) addr)

private theorem trace_answer_mask_word {jStar depth base : ℕ} {stages : TruncationStages jStar depth}
    (trace : TruncationTrace jStar depth stages) (hDepth : 0 < depth) {mem : ℕ → ℕ}
    (hWords : Block.HoldsList base (decodedPathOfTrace depth trace).workspaceWords mem) :
    mem (base + 4) = (decodedPathOfTrace depth trace).answerMask := by
  cases depth with
  | zero => omega
  | succ depth =>
    rcases stages with ⟨stage, rest⟩
    rcases trace with ⟨i, l, r⟩
    let row := decodedNodeOfTrace stage i
    let left := decodedPathOfTrace depth l
    let right := decodedPathOfTrace depth r
    change Block.HoldsList base (DecodedPath.node row left right).workspaceWords mem at hWords
    have he : (DecodedPath.node row left right).workspaceWords =
        row.words ++ (left.workspaceWords ++ right.workspaceWords) := by
      simp [DecodedPath.workspaceWords, DecodedPath.preorderRows, List.flatMap_append]
    have hRoot := (Block.holdsList_append_iff.mp (he ▸ hWords)).1
    have h4 : 4 < row.words.length := by rw [DecodedNode.length_words]; omega
    change mem (base + 4) = row.finalAnswer
    simpa [DecodedNode.words] using hRoot.get 4 h4

/-- The accepted descriptor supplies the shared word and the preorder supplies the answer mask. -/
theorem PrepComponentResult.decoding_weight_stage_source
    {r n J jStar count slot j H : ℕ} {decoder : Fin 144 → Fin r} {origin x : Data r}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (i : Fin count) (u : TaskAt n J jStar i.val j) (hj : jStar < j)
    (p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j hj).labels)
    (hPair : ((configuration tower trunc hStar).pairCoord hj u.letterCoord p).val =
      componentPairDigit J jStar count slot i)
    (hPrepared : PrepComponentResult H J jStar count slot trunc hStar (origin.comap decoder) (x.comap decoder))
    (hOccupied : x.regs (decoder 94) = 1) :
    let label := ((configuration tower trunc hStar).stage j hj).labels.path p.1
    DecodingWeightStageSource (prepComponentPathBase H count) (prepComponentPathStride J jStar)
      (prepComponentDescriptorBase H count) i.val (lagrangeWidth j) (depirLevelBounds J jStar i.val).alphabetLog
      (entryMask label.answerSet) (recordPositionMask label.sharedPositions)
      (packedSharedCode u.letterCoord label.sharedPositions p.2).val x.mem := by
  obtain ⟨hPre, _, hDesc⟩ := hPrepared.occupied i hOccupied u tower hj p hPair
  let stage := certifiedStage trunc hStar hj
  have hAns := (decodedPathOfLabel_geometry stage.trace stage.trace_valid p.1).1
  have hAt := trace_answer_mask_word (stage.trace.label p.1).val (Nat.sub_pos_of_lt hj) hPre
  have hPos : decodingWeightStagePreorderAddress (prepComponentPathBase H count) (prepComponentPathStride J jStar) i.val =
      prepComponentCandidateBase H J jStar count i.val + 1 + 4 := by
    simp [decodingWeightStagePreorderAddress, prepComponentCandidateBase, Nat.add_assoc]
  have hRoot := hAt.trans (hAns.trans (entry_mask_eq_finset_position_mask _).symm)
  refine ⟨hPos ▸ hRoot, ?_, ?_, ?_, ?_⟩
  · simpa [inverseTaskDescriptor, InverseDescriptor.words] using hDesc.get 0 (by change 0 < 6; decide)
  · simpa [inverseTaskDescriptor, InverseDescriptor.words] using hDesc.get 1 (by change 1 < 6; decide)
  · simpa [inverseTaskDescriptor, InverseDescriptor.words] using hDesc.get 2 (by change 2 < 6; decide)
  · simpa [inverseTaskDescriptor, InverseDescriptor.words] using hDesc.get 3 (by change 3 < 6; decide)

/-- Register banks for one compiled ancestor call. The loop inputs and retained header are disjoint from stage setup. -/
structure DecodingWeightStageBanks (r depth : ℕ) where
  decoder : Fin 144 → Fin r
  header : Fin 7 → Fin r
  loop : Fin 11 → Fin r
  work : Fin 44 → Fin r
  copy : Fin 7 → Fin r
  provider : Fin (recursiveSelectorRegisters 7 depth) → Fin r

structure DecodingWeightStageBanks.Separate {r depth : ℕ} (b : DecodingWeightStageBanks r depth) : Prop where
  loopInjective : b.loop.Injective
  workInjective : b.work.Injective
  copyInjective : b.copy.Injective
  providerInjective : b.provider.Injective
  workDecoder : ∀ i k, b.work i ≠ b.decoder k
  workHeader : ∀ i k, b.work i ≠ b.header k
  workLoop : ∀ i k, b.work i ≠ b.loop k
  workProvider : ∀ i k, b.work i ≠ b.provider k
  workCopy : ∀ i k, b.work i ≠ b.copy k
  providerLoop : ∀ i k, b.provider i ≠ b.loop k
  providerHeader : ∀ i k, b.provider i ≠ b.header k
  copyLoop : ∀ i k, b.copy i ≠ b.loop k
  copyProvider : ∀ i k, b.copy i ≠ b.provider k

private def stageNativeTargets {r depth : ℕ} (b : DecodingWeightStageBanks r depth) : Fin 2 → Fin r :=
  let slots := recursiveSelectorProviderSlots 7 depth
  ![b.provider slots.record, b.provider slots.mask]

private def stageNativeSources {r depth : ℕ} (b : DecodingWeightStageBanks r depth) : Fin 2 → Fin r :=
  ![b.work 21, b.work 43]

private def stageInputCode {r depth : ℕ} (b : DecodingWeightStageBanks r depth) : Code Basis.standard r :=
  copyBank (stageInputSources b.decoder b.header) (b.work ∘ stageInputSlots) (b.work 8)

private def stageNativeCode {r depth : ℕ} (b : DecodingWeightStageBanks r depth) : Code Basis.standard r :=
  copyBank (stageNativeSources b) (stageNativeTargets b) (b.work 8)

/-- Build the exact native selector argument from the accepted ancestor entry and retain its row. -/
noncomputable def canonicalDecodingWeightStageCode {r : ℕ} (jStar count depth : ℕ)
    (b : DecodingWeightStageBanks r depth) : Code Basis.standard r :=
  .seq (stageInputCode b) <|
  .seq ((weightStageSetupCode jStar depth).rename b.work) <|
  .seq (stageNativeCode b) <|
    decodingWeightStageCode depth b.header b.provider b.loop b.copy (b.work lengthSlot)
      (canonicalSelectorTableCode jStar count depth)

/-- Dispatch the fixed-depth stage and retain its selector row in the decoding interval. -/
noncomputable def canonicalDecodingWeightStagesCode {r : ℕ} (jStar count : ℕ) (loop : Fin 11 → Fin r)
    (banks : (i : Fin count) → DecodingWeightStageBanks r i.val) : Code Basis.standard r :=
  decodingWeightStageDispatchCode loop (fun i => canonicalDecodingWeightStageCode jStar count i.val (banks i))

open Classical in
/-- Padded colex coefficients for the answer entry of the accepted pair. -/
noncomputable def decodingWeightStageCoefficients {n J jStar depth j : ℕ} {cfg : Configuration jStar}
    (u : TaskAt n J jStar depth j) (hj : jStar < j) (κ : u.I)
    (p : TabulationPair u.Alphabet (cfg.stage j hj).labels) :
    Bits (maskLength (targetLength J jStar depth) (selectorDegree jStar depth * lagrangeQueryCap j)) :=
  maskedTableCoefficientRow u.task u.arity_le u.diamond κ
    (TreeBuild.maskCoord u.targetCoord (selectorDegree jStar depth) (lagrangeQueryCap j))
    (answerTableInQuery (tabulationCoordinate (cfg.stage j hj).valid.labels_valid p))

set_option maxHeartbeats 2600000 in
open Classical in
/-- Read the accepted stage's answer mask and packed shared letters, complete its record, and call the exact provider. -/
theorem canonical_decoding_weight_stage_execBounded
    {r W L n J jStar count depth j H span slot time : ℕ} {cfg : Configuration jStar} {x : Data r}
    (u : TaskAt n J jStar depth j) (hj : jStar < j) (κ : u.I)
    (p : TabulationPair u.Alphabet (cfg.stage j hj).labels)
    (b : DecodingWeightStageBanks r depth) (hBanks : b.Separate)
    (ready : Data (recursiveSelectorRegisters 7 depth) → Prop)
    (hProvider : ExactSelectorTableProvider (W := W) (L := L) (cost := time)
      (base := canonicalSelectorProviderBase H span) (span := canonicalSelectorProviderSpan span depth)
      u.task u.arity_le u.diamond κ (TreeBuild.maskCoord u.targetCoord (selectorDegree jStar depth) (lagrangeQueryCap j))
      u.letterCoord (decodingWeightProviderRegs depth) (canonicalSelectorTableCode jStar count depth) ready)
    (hReady : ∀ a : Data r, FrameWords x a (H + 7 * span) (2 * lagrangeWidth j) →
      (∀ i, a.regs (b.provider ((recursiveSelectorProviderSlots 7 depth).global i)) = x.regs (b.header i)) →
      ready (a.comap b.provider))
    (hLayout : PrepComponentLayoutRegisters H J jStar count slot (x.comap b.decoder))
    (hHeader : LeafPreparationHeaderAt b.header J jStar H span x)
    (hSource : let label := (cfg.stage j hj).labels.path p.1
      DecodingWeightStageSource (prepComponentPathBase H count) (prepComponentPathStride J jStar)
        (prepComponentDescriptorBase H count) depth (lagrangeWidth j) (depirLevelBounds J jStar depth).alphabetLog
        (entryMask label.answerSet) (recordPositionMask label.sharedPositions)
        (packedSharedCode u.letterCoord label.sharedPositions p.2).val x.mem)
    (hW : 0 < W) (hFit : Fits W L) (hConst : Fits W (max 7 depth))
    (hPre : decodingWeightStagePreorderAddress (prepComponentPathBase H count) (prepComponentPathStride J jStar) depth < L)
    (hDesc : prepComponentDescriptorBase H count + 6 * depth + 3 < L)
    (hCaps : ∀ i ≤ depth, Fits W ((selectorDegree jStar i + 2) * (J + 1) ^ 2))
    (hQuery : ∀ i ≤ depth, Fits W (targetLength J jStar (i + 1) * (targetLength J jStar i + 1)))
    (hPairs : H + 7 * span + 2 * lagrangeWidth j ≤ L)
    (hWidth : lagrangeWidth j ≤ W)
    (hDigit : Fits W (2 ^ (depirLevelBounds J jStar depth).alphabetLog))
    (hWord : (depirLevelBounds J jStar depth).alphabetLog * lagrangeWidth j ≤ W)
    (hRowSpace : x.regs (b.loop 3) + maskLength (targetLength J jStar depth)
      (selectorDegree jStar depth * lagrangeQueryCap j) ≤ H + 7 * span) :
    let bits := decodingWeightStageCoefficients u hj κ p
    let N := maskLength (targetLength J jStar depth) (selectorDegree jStar depth * lagrangeQueryCap j)
    ∃ y, ExecBounded W L (canonicalDecodingWeightStageCode jStar count depth b) x y
        (decodingWeightStageSetupTime J jStar depth (lagrangeWidth j) + (8 + (time + (7 * N + 10)))) ∧
      y.regs (b.loop 7) = x.regs (b.loop 3) ∧ y.regs (b.loop 3) = x.regs (b.loop 3) + N ∧
      BitsAt (y.regs (b.loop 7)) y.mem bits ∧
      (∀ addr, OutsideWords (x.regs (b.loop 3)) N addr →
        OutsideWords (H + 7 * span) (2 * lagrangeWidth j) addr →
        OutsideWords (canonicalSelectorProviderBase H span) (canonicalSelectorProviderSpan span depth) addr →
        y.mem addr = x.mem addr) ∧
      (∀ i, TerminalQueryRowLoopRegister i → y.regs (b.loop i) = x.regs (b.loop i)) ∧
      (∀ q, q ≠ b.loop 3 → q ≠ b.loop 7 → (∀ i, b.work i ≠ q) →
        (∀ i, b.provider i ≠ q) → (∀ i, b.copy i ≠ q) → y.regs q = x.regs q) := by
  dsimp only
  let label := (cfg.stage j hj).labels.path p.1
  let shared := label.sharedPositions
  let N := maskLength (targetLength J jStar depth) (selectorDegree jStar depth * lagrangeQueryCap j)
  let slots := recursiveSelectorProviderSlots 7 depth
  let coordinates := answerTableInQuery (tabulationCoordinate (cfg.stage j hj).valid.labels_valid p)
  have hCount : depth * jStar ≤ J := by have := u.stage_eq; omega
  have hMaskFit : Fits W (recordPositionMask shared) := by
    rw [← TreeMain.finset_position_mask_eq_record_position_mask]
    exact (finsetPositionMask_fits _).trans_le (Nat.pow_le_pow_right two_pos hWidth)
  have hInputSep (i k : Fin 6) : stageInputSources b.decoder b.header i ≠ b.work (stageInputSlots k) := by
    fin_cases i
    · exact (hBanks.workHeader _ 0).symm
    · exact (hBanks.workHeader _ 3).symm
    · exact (hBanks.workHeader _ 4).symm
    · exact (hBanks.workDecoder _ 136).symm
    · exact (hBanks.workDecoder _ 137).symm
    · exact (hBanks.workDecoder _ 139).symm
  obtain ⟨a, ha, haMem, haInputs, haRegs⟩ := copyBank_execBounded (B := Basis.standard)
    (stageInputSources b.decoder b.header) (b.work ∘ stageInputSlots) (b.work 8)
    (hBanks.workInjective.comp (by decide : stageInputSlots.Injective)) hInputSep W L x
  have hSource' : DecodingWeightStageSource (prepComponentPathBase H count) (prepComponentPathStride J jStar)
      (prepComponentDescriptorBase H count) depth (lagrangeWidth j) (depirLevelBounds J jStar depth).alphabetLog
      (entryMask label.answerSet) (recordPositionMask shared) (packedSharedCode u.letterCoord shared p.2).val a.mem :=
    haMem.symm ▸ hSource
  obtain ⟨c, hc, ⟨hcRecord, hcMask, hcLength, hcMem⟩, hcRegs⟩ := execBounded_rename_post (x := a) hBanks.workInjective
    (weight_stage_setup_exec u.letterCoord shared p.2 ((haInputs 0).trans hHeader.initialStage)
      ((haInputs 1).trans hHeader.scratchBase) ((haInputs 2).trans hHeader.sliceWidth)
      ((haInputs 3).trans hLayout.stride) ((haInputs 4).trans hLayout.pathBase)
      ((haInputs 5).trans hLayout.descriptorBase) hSource' hW hFit hConst hPre hDesc hCount hCaps hQuery
      hPairs hMaskFit hDigit hWord)
  have hNativeInjective : (stageNativeTargets b).Injective := by
    intro i k he
    fin_cases i <;> fin_cases k
    · rfl
    · exact (slots.record_ne_mask (hBanks.providerInjective he)).elim
    · exact (slots.record_ne_mask (hBanks.providerInjective he.symm)).elim
    · rfl
  have hNativeSeparate (i k : Fin 2) : stageNativeSources b i ≠ stageNativeTargets b k := by
    fin_cases i <;> fin_cases k <;> exact hBanks.workProvider _ _
  obtain ⟨d, hd, hdMem, hdInputs, hdRegs⟩ := copyBank_execBounded (B := Basis.standard)
    (stageNativeSources b) (stageNativeTargets b) (b.work 8) hNativeInjective hNativeSeparate W L c
  have hdKeep (q : Fin r) (hw : ∀ i, b.work i ≠ q) (hp : ∀ i, b.provider i ≠ q) : d.regs q = x.regs q := by
    have ht (i : Fin 2) : stageNativeTargets b i ≠ q := by fin_cases i <;> exact hp _
    exact (hdRegs q ht).trans ((hcRegs q hw).trans (haRegs q (fun i => hw _)))
  have hdFrame : FrameWords x d (H + 7 * span) (2 * lagrangeWidth j) :=
    fun addr hAddr => (congrFun hdMem addr).trans ((hcMem addr hAddr).trans (congrFun haMem addr))
  have hdFrontier := hdKeep (b.loop 3) (fun i => hBanks.workLoop i 3) (fun i => hBanks.providerLoop i 3)
  have hdLen : d.regs (b.work lengthSlot) = N := by
    have hNe (i : Fin 2) : stageNativeTargets b i ≠ b.work lengthSlot := by
      fin_cases i <;> exact (hBanks.workProvider _ _).symm
    refine (hdRegs _ hNe).trans ?_
    simpa only [Data.comap_regs, N, targetLength, u.stage_eq] using hcLength
  have hRowBound := hRowSpace.trans (Nat.le_add_right _ _ |>.trans hPairs)
  have hRowSeparate : x.regs (b.loop 3) + N ≤ canonicalSelectorProviderBase H span :=
    hRowSpace.trans (by unfold canonicalSelectorProviderBase; omega)
  obtain ⟨y, hy, hyRow, hyFrontier, hyBits, hyMem, hyLoop, hyRegs⟩ :=
    decoding_weight_stage_execBounded u.task u.arity_le u.diamond κ
      (TreeBuild.maskCoord u.targetCoord (selectorDegree jStar depth) (lagrangeQueryCap j))
      u.letterCoord coordinates.1.val coordinates.1.property (sharedCompletionRecord u.letterCoord shared p.2)
      b.header b.provider b.loop b.copy (b.work lengthSlot) (canonicalSelectorTableCode jStar count depth) ready
      hBanks.loopInjective hBanks.providerInjective hBanks.copyInjective (fun i k => (hBanks.providerHeader _ i).symm)
      hBanks.providerLoop hBanks.copyLoop hBanks.copyProvider (fun i => (hBanks.workProvider _ i).symm)
      (fun i => (hBanks.workCopy _ i).symm) hProvider
      (fun z hzMem hzHeader _ => hReady z (fun addr ha => (congrFun hzMem addr).trans (hdFrame addr ha))
        (fun i => (hzHeader i).trans (hdKeep _ (fun k => hBanks.workHeader k i) (fun k => hBanks.providerHeader k i))))
      ((hdInputs 1).trans hcMask) ((hdInputs 0).trans hcRecord) hW hdLen
      (hdFrontier.symm ▸ hFit.of_le hRowBound) (hdFrontier.symm ▸ hRowBound) (hdFrontier.symm ▸ hRowSeparate)
  have hLetters : (fun i : coordinates.1.val => sharedCompletionRecord u.letterCoord shared p.2 i) = coordinates.2 :=
    shared_completion_answer_compatible u.letterCoord (cfg.stage j hj).valid.labels_valid p
  rw [hLetters] at hyBits
  refine ⟨y, (ha.seq (hc.seq (hd.seq hy))).mono ?_, hyRow.trans hdFrontier, ?_, ?_, ?_, ?_, ?_⟩
  · unfold decodingWeightStageSetupTime
    omega
  · exact hyFrontier.trans (congrArg (fun a => a + N) hdFrontier)
  · rw [hyRow]
    exact hyBits
  · intro addr hRow hScratch hProvider
    exact (hyMem addr (hdFrontier.symm ▸ hRow) hProvider).trans (hdFrame addr hScratch)
  · intro i hi
    exact (hyLoop i hi).trans (hdKeep _ (fun k => hBanks.workLoop k i) (fun k => hBanks.providerLoop k i))
  · intro q h₃ h₇ hWork hProvider hCopy
    exact (hyRegs q h₃ h₇ hProvider hCopy).trans (hdKeep q hWork hProvider)

/-- The selector reads only the accepted ancestor source words below the sweep table. -/
theorem DecodingWeightStageSource.frame_before {path stride descriptor depth width m mask shared compact left : ℕ}
    {mem mem' : ℕ → ℕ} (h : DecodingWeightStageSource path stride descriptor depth width m mask shared compact mem)
    (hPre : decodingWeightStagePreorderAddress path stride depth < left)
    (hDesc : descriptor + 6 * depth + 3 < left) (hMem : ∀ a < left, mem' a = mem a) :
    DecodingWeightStageSource path stride descriptor depth width m mask shared compact mem' :=
  ⟨(hMem _ hPre).trans h.answer, (hMem _ (by omega)).trans h.shared,
    (hMem _ (by omega)).trans h.compact, (hMem _ (by omega)).trans h.widthWord, (hMem _ hDesc).trans h.bitsWord⟩

/-- Assemble the fixed-depth calls into the framed pointer-table emitter. The reusable completion pairs
lie after the retained decoding rows and before the completed summary interval. -/
theorem canonical_decoding_weight_stages_callback
    {r W L J jStar count H span T left initialFrontier rowBudget summaryBase summaryWords : ℕ}
    (loop : Fin 11 → Fin r) (hLoop : loop.Injective)
    (banks : (i : Fin count) → DecodingWeightStageBanks r i.val) (hLoops : ∀ i, (banks i).loop = loop)
    (keep : Fin r → Prop) (hKeep : ∀ i, ¬keep (loop i))
    (hWorkKeep : ∀ i k, ¬keep ((banks i).work k)) (hCopyKeep : ∀ i k, ¬keep ((banks i).copy k))
    (hProviderKeep : ∀ i k, ¬keep ((banks i).provider k)) (reference : Data r)
    (hCount : Fits W count) (hSpace : initialFrontier + count * rowBudget ≤ H + 7 * span)
    (hSummary : summaryBase + summaryWords ≤ canonicalSelectorProviderBase H span)
    (hPairs : ∀ i : Fin count, H + 7 * span + 2 * lagrangeWidth (J - i.val * jStar) ≤ summaryBase)
    (rowLength : Fin count → ℕ) (coefficients : (i : Fin count) → Bits (rowLength i))
    (hRowBudget : ∀ i, rowLength i ≤ rowBudget)
    (hStages : ∀ (a : Data r) (i : Fin count),
      a.regs (loop 5) = i.val → a.regs (loop 6) = 0 →
      initialFrontier ≤ a.regs (loop 3) → a.regs (loop 3) ≤ initialFrontier + i.val * rowBudget →
      (∀ addr, addr < left ∨ (summaryBase ≤ addr ∧ addr < summaryBase + summaryWords) →
        a.mem addr = reference.mem addr) → (∀ k, keep k → a.regs k = reference.regs k) →
      a.regs (loop 3) + rowLength i ≤ H + 7 * span →
      ∃ b, ExecBounded W L (canonicalDecodingWeightStageCode jStar count i.val (banks i)) a b T ∧
        b.regs (loop 7) = a.regs (loop 3) ∧ b.regs (loop 3) = a.regs (loop 3) + rowLength i ∧
        BitsAt (b.regs (loop 7)) b.mem (coefficients i) ∧
        (∀ addr, OutsideWords (a.regs (loop 3)) (rowLength i) addr →
          OutsideWords (H + 7 * span) (2 * lagrangeWidth (J - i.val * jStar)) addr →
          OutsideWords (canonicalSelectorProviderBase H span) (canonicalSelectorProviderSpan span i.val) addr →
          b.mem addr = a.mem addr) ∧
        (∀ k, TerminalQueryRowLoopRegister k → b.regs (loop k) = a.regs (loop k)) ∧
        (∀ q, q ≠ (banks i).loop 3 → q ≠ (banks i).loop 7 → (∀ k, (banks i).work k ≠ q) →
          (∀ k, (banks i).provider k ≠ q) → (∀ k, (banks i).copy k ≠ q) → b.regs q = a.regs q)) :
    TerminalQuerySizedRowCallbackFramed (W := W) (L := L) (d := count) (μ := 1) loop
      (canonicalDecodingWeightStagesCode jStar count loop banks) (3 * count + T) left initialFrontier rowBudget
      keep (fun addr => summaryBase ≤ addr ∧ addr < summaryBase + summaryWords) reference
      (rowLength := fun i _ => rowLength i) (fun i _ => coefficients i) := by
  apply decoding_weight_stage_dispatch_callback loop hLoop _ hCount keep hKeep _ reference coefficients
  intro a i hIndex hBit hLow hHigh hMem hRegs
  have hNext : initialFrontier + (i.val + 1) * rowBudget ≤ H + 7 * span :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)) _).trans hSpace
  have hEnd : a.regs (loop 3) + rowLength i ≤ initialFrontier + (i.val + 1) * rowBudget := by
    rw [Nat.add_mul, Nat.one_mul]
    have hr := hRowBudget i
    omega
  obtain ⟨b, hb, hbRow, hbEnd, hbBits, hbMem, hbLoop, hbRegs⟩ :=
    hStages a i hIndex hBit hLow hHigh hMem hRegs (hEnd.trans hNext)
  refine ⟨b, hb, hbRow.symm.le, ?_, ?_, hbBits, ?_, hbLoop, ?_⟩
  · rw [hbRow, hbEnd]
  · exact hbEnd ▸ hEnd
  · intro addr ha
    apply hbMem
    · exact ha.imp id (fun h => (hEnd.trans hNext).trans ((Nat.le_add_right ..).trans ((hPairs i).trans h.1)))
    · exact ha.imp (fun h => h.trans_le ((Nat.le_add_right _ _).trans ((hEnd.trans hNext))))
        (fun h => (hPairs i).trans h.1)
    · exact Or.inl (ha.elim
        (fun h => h.trans_le (((Nat.le_add_right _ _).trans (hEnd.trans hNext)).trans (by
          unfold canonicalSelectorProviderBase; omega)))
        (fun h => h.2.trans_le hSummary))
  · intro q hq
    refine hbRegs q ?_ ?_ (fun k he => hWorkKeep i k (he.symm ▸ hq))
      (fun k he => hProviderKeep i k (he.symm ▸ hq)) (fun k he => hCopyKeep i k (he.symm ▸ hq))
    · rw [hLoops i]; exact fun he => hKeep 3 (he ▸ hq)
    · rw [hLoops i]; exact fun he => hKeep 7 (he ▸ hq)

/-- The task, component and accepted pair for one stage of a fixed answer path. -/
structure DecodingWeightStageEntry (n J jStar depth : ℕ) (cfg : Configuration jStar) where
  j : ℕ
  task : TaskAt n J jStar depth j
  cutoff : jStar < j
  component : task.I
  pair : TabulationPair task.Alphabet (cfg.stage j cutoff).labels

abbrev DecodingWeightStageEntry.rowLength {n J jStar depth : ℕ} {cfg : Configuration jStar}
    (entry : DecodingWeightStageEntry n J jStar depth cfg) : ℕ :=
  maskLength (targetLength J jStar depth) (selectorDegree jStar depth * lagrangeQueryCap entry.j)

noncomputable def DecodingWeightStageEntry.coefficients {n J jStar depth : ℕ} {cfg : Configuration jStar}
    (entry : DecodingWeightStageEntry n J jStar depth cfg) : Bits entry.rowLength :=
  decodingWeightStageCoefficients entry.task entry.cutoff entry.component entry.pair

private theorem stage_layout_of_reference {r H J jStar count slot : ℕ} {decoder : Fin 144 → Fin r}
    {reference a : Data r} (h : PrepComponentLayoutRegisters H J jStar count slot (reference.comap decoder))
    (hKeep : ∀ k, a.regs (decoder k) = reference.regs (decoder k)) :
    PrepComponentLayoutRegisters H J jStar count slot (a.comap decoder) := by
  exact ⟨(hKeep _).trans h.base, (hKeep _).trans h.stage, (hKeep _).trans h.index, (hKeep _).trans h.one,
    (hKeep _).trans h.preorderWords, (hKeep _).trans h.stackWords, (hKeep _).trans h.geometryWords,
    (hKeep _).trans h.stride, (hKeep _).trans h.pathBase, (hKeep _).trans h.headerBase,
    (hKeep _).trans h.descriptorBase, (hKeep _).trans h.moduliBase, (hKeep _).trans h.scalarBase⟩

private theorem stage_header_of_reference {r H J jStar span : ℕ} {header : Fin 7 → Fin r}
    {reference a : Data r} (h : LeafPreparationHeaderAt header J jStar H span reference)
    (hKeep : ∀ k, a.regs (header k) = reference.regs (header k)) :
    LeafPreparationHeaderAt header J jStar H span a :=
  ⟨(hKeep _).trans h.initialStage, (hKeep _).trans h.degree, (hKeep _).trans h.scratchBase,
    (hKeep _).trans h.sliceWidth, (hKeep _).trans h.componentBase, (hKeep _).trans h.stageModuliBase⟩

set_option maxHeartbeats 2600000 in
open Classical in
/-- The accepted ancestor entries and exact providers directly supply the framed decoding sweep. -/
theorem canonical_decoding_weight_stages_of_providers
    {r W L n J jStar count H span slot T left initialFrontier rowBudget summaryBase summaryWords : ℕ}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (entries : (i : Fin count) → DecodingWeightStageEntry n J jStar i.val (configuration tower trunc hStar))
    (decoder : Fin 144 → Fin r) (header : Fin 7 → Fin r) (loop : Fin 11 → Fin r) (hLoop : loop.Injective)
    (banks : (i : Fin count) → DecodingWeightStageBanks r i.val) (hBanks : ∀ i, (banks i).Separate)
    (hDecoders : ∀ i, (banks i).decoder = decoder) (hHeaders : ∀ i, (banks i).header = header)
    (hLoops : ∀ i, (banks i).loop = loop)
    (keep : Fin r → Prop) (hKeep : ∀ i, ¬keep (loop i)) (hDecoderKeep : ∀ k, keep (decoder k))
    (hHeaderKeep : ∀ k, keep (header k)) (hWorkKeep : ∀ i k, ¬keep ((banks i).work k))
    (hCopyKeep : ∀ i k, ¬keep ((banks i).copy k)) (hProviderKeep : ∀ i k, ¬keep ((banks i).provider k))
    {origin reference : Data r}
    (hPrepared : PrepComponentResult H J jStar count slot trunc hStar (origin.comap decoder) (reference.comap decoder))
    (hHeader : LeafPreparationHeaderAt header J jStar H span reference)
    (hOccupied : reference.regs (decoder 94) = 1)
    (hDigits : ∀ i : Fin count, ((configuration tower trunc hStar).pairCoord
      (entries i).cutoff (entries i).task.letterCoord (entries i).pair).val = componentPairDigit J jStar count slot i)
    (ready : (i : Fin count) → Data (recursiveSelectorRegisters 7 i.val) → Prop) (time : Fin count → ℕ)
    (hProviders : ∀ i : Fin count, let e := entries i
      ExactSelectorTableProvider (W := W) (L := L) (cost := time i)
        (base := canonicalSelectorProviderBase H span) (span := canonicalSelectorProviderSpan span i.val)
        e.task.task e.task.arity_le e.task.diamond e.component
        (TreeBuild.maskCoord e.task.targetCoord (selectorDegree jStar i.val) (lagrangeQueryCap e.j))
        e.task.letterCoord (decodingWeightProviderRegs i.val) (canonicalSelectorTableCode jStar count i.val) (ready i))
    (hReady : ∀ (i : Fin count) (a : Data r),
      (∀ addr < left, a.mem addr = reference.mem addr) →
      (∀ k, a.regs ((banks i).provider ((recursiveSelectorProviderSlots 7 i.val).global k)) = reference.regs (header k)) →
      ready i (a.comap (banks i).provider))
    (hW : 0 < W) (hFit : Fits W L) (hCount : Fits W count) (hLeft : left ≤ L) (hLeftScratch : left ≤ H + 7 * span)
    (hSpace : initialFrontier + count * rowBudget ≤ H + 7 * span) (hSummary : summaryBase + summaryWords ≤ canonicalSelectorProviderBase H span)
    (hSummaryBelow : summaryBase ≤ L)
    (hPre : ∀ i : Fin count, decodingWeightStagePreorderAddress (prepComponentPathBase H count)
      (prepComponentPathStride J jStar) i.val < left)
    (hDesc : ∀ i : Fin count, prepComponentDescriptorBase H count + 6 * i.val + 3 < left)
    (hCaps : ∀ i < count, Fits W ((selectorDegree jStar i + 2) * (J + 1) ^ 2))
    (hQuery : ∀ i < count, Fits W (targetLength J jStar (i + 1) * (targetLength J jStar i + 1)))
    (hConst : ∀ i : Fin count, Fits W (max 7 i.val))
    (hPairs : ∀ i : Fin count, H + 7 * span + 2 * lagrangeWidth (entries i).j ≤ summaryBase)
    (hWidth : ∀ i : Fin count, lagrangeWidth (entries i).j ≤ W)
    (hDigit : ∀ i : Fin count, Fits W (2 ^ (depirLevelBounds J jStar i.val).alphabetLog))
    (hWord : ∀ i : Fin count, (depirLevelBounds J jStar i.val).alphabetLog * lagrangeWidth (entries i).j ≤ W)
    (hRowBudget : ∀ i : Fin count, (entries i).rowLength ≤ rowBudget)
    (hTime : ∀ i : Fin count, decodingWeightStageSetupTime J jStar i.val (lagrangeWidth (entries i).j) +
      (8 + (time i + (7 * (entries i).rowLength + 10))) ≤ T) :
    TerminalQuerySizedRowCallbackFramed (W := W) (L := L) (d := count) (μ := 1) loop
      (canonicalDecodingWeightStagesCode jStar count loop banks) (3 * count + T) left initialFrontier rowBudget
      keep (fun addr => summaryBase ≤ addr ∧ addr < summaryBase + summaryWords) reference
      (rowLength := fun i _ => (entries i).rowLength) (fun i _ => (entries i).coefficients) := by
  have hPairs' (i : Fin count) : H + 7 * span + 2 * lagrangeWidth (J - i.val * jStar) ≤ summaryBase := by
    rw [← (entries i).task.stage_eq]
    exact hPairs i
  apply canonical_decoding_weight_stages_callback loop hLoop banks hLoops keep hKeep hWorkKeep hCopyKeep
    hProviderKeep reference hCount hSpace hSummary hPairs' (fun i => (entries i).rowLength)
    (fun i => (entries i).coefficients) hRowBudget
  intro a i _ _ _ _ haMem haRegs haSpace
  let e := entries i
  let b := banks i
  have haMemLow (addr : ℕ) (h : addr < left) : a.mem addr = reference.mem addr := haMem addr (Or.inl h)
  have haLayout : PrepComponentLayoutRegisters H J jStar count slot (a.comap b.decoder) := by
    rw [show b.decoder = decoder from hDecoders i]
    exact stage_layout_of_reference hPrepared.layout (fun k => haRegs _ (hDecoderKeep k))
  have haHeader : LeafPreparationHeaderAt b.header J jStar H span a := by
    rw [show b.header = header from hHeaders i]
    exact stage_header_of_reference hHeader (fun k => haRegs _ (hHeaderKeep k))
  have hSrc := hPrepared.decoding_weight_stage_source tower trunc hStar i e.task e.cutoff e.pair (hDigits i) hOccupied
  have hSrcNow := hSrc.frame_before (hPre i) (hDesc i) haMemLow
  have haReady (z : Data r) (hm : FrameWords a z (H + 7 * span) (2 * lagrangeWidth e.j))
      (hr : ∀ k, z.regs (b.provider ((recursiveSelectorProviderSlots 7 i.val).global k)) = a.regs (b.header k)) :
      ready i (z.comap b.provider) :=
    hReady i z (fun addr ha => (hm addr (Or.inl (ha.trans_le hLeftScratch))).trans (haMemLow addr ha))
      (fun k => (hr k).trans (by rw [show b.header = header from hHeaders i]; exact haRegs _ (hHeaderKeep k)))
  have haSpace' : a.regs (b.loop 3) + e.rowLength ≤ H + 7 * span := by
    rw [show b.loop = loop from hLoops i]
    exact haSpace
  obtain ⟨y, hy, hyRow, hyEnd, hyBits, hyMem, hyLoop, hyRegs⟩ :=
    canonical_decoding_weight_stage_execBounded e.task e.cutoff e.component e.pair b (hBanks i) (ready i)
      (hProviders i) haReady haLayout haHeader hSrcNow hW hFit (hConst i) ((hPre i).trans_le hLeft)
      ((hDesc i).trans_le hLeft) (fun k hk => hCaps k (hk.trans_lt i.isLt)) (fun k hk => hQuery k (hk.trans_lt i.isLt))
      ((hPairs i).trans hSummaryBelow) (hWidth i) (hDigit i) (hWord i) haSpace'
  have hLoopEq : b.loop = loop := hLoops i
  refine ⟨y, hy.mono (hTime i), ?_, ?_, ?_, ?_, ?_, hyRegs⟩
  · simpa only [hLoopEq] using hyRow
  · simpa only [hLoopEq] using hyEnd
  · simpa only [hLoopEq, DecodingWeightStageEntry.coefficients, e] using hyBits
  · rw [← e.task.stage_eq]
    simpa only [hLoopEq] using hyMem
  · simpa only [hLoopEq] using hyLoop

/-- The answer monomial has the same colex ordinal in the padded query row. -/
noncomputable def DecodingWeightStageEntry.ordinal {n J jStar depth : ℕ} {cfg : Configuration jStar}
    (entry : DecodingWeightStageEntry n J jStar depth cfg)
    (s : MaskCoordinate entry.task.X (selectorDegree jStar depth) entry.j) : Fin entry.rowLength :=
  TreeBuild.maskCoord entry.task.targetCoord (selectorDegree jStar depth) (lagrangeQueryCap entry.j)
    (answerMaskInQuery s)

open Classical in
private theorem DecodingWeightStageEntry.coefficient_at_ordinal {n J jStar depth : ℕ} {cfg : Configuration jStar}
    (entry : DecodingWeightStageEntry n J jStar depth cfg)
    (s : MaskCoordinate entry.task.X (selectorDegree jStar depth) entry.j) :
    entry.coefficients (entry.ordinal s) =
      bareDecodingWeight entry.task.task entry.task.arity_le entry.task.diamond entry.component
        (tabulationCoordinate (cfg.stage entry.j entry.cutoff).valid.labels_valid entry.pair) s.val :=
  (bare_decoding_weight_eq_row entry.task.task entry.task.arity_le entry.task.diamond entry.component
    (TreeBuild.maskCoord entry.task.targetCoord _ _)
    (answerTableInQuery (tabulationCoordinate (cfg.stage entry.j entry.cutoff).valid.labels_valid entry.pair))
    (answerMaskInQuery s)).symm

/-- An accepted ancestor entry together with the answer monomial's position in its padded row. -/
structure DecodingWeightStagePick (n J jStar depth : ℕ) (cfg : Configuration jStar) where
  entry : DecodingWeightStageEntry n J jStar depth cfg
  ordinal : Fin entry.rowLength

private noncomputable def decodingWeightPick {n J jStar depth j : ℕ} {cfg : Configuration jStar}
    (u : TaskAt n J jStar depth j) (hj : jStar < j) (κ : u.I)
    (p : TabulationPair u.Alphabet (cfg.stage j hj).labels)
    (s : MaskCoordinate u.X (selectorDegree jStar depth) j) : DecodingWeightStagePick n J jStar depth cfg :=
  let entry : DecodingWeightStageEntry n J jStar depth cfg := ⟨j, u, hj, κ, p⟩
  ⟨entry, entry.ordinal s⟩

private theorem decoding_weight_pick_ordinal {n J jStar depth j : ℕ} {cfg : Configuration jStar}
    (u : TaskAt n J jStar depth j) (hj : jStar < j) (κ : u.I)
    (p : TabulationPair u.Alphabet (cfg.stage j hj).labels)
    (s : MaskCoordinate u.X (selectorDegree jStar depth) j) :
    (decodingWeightPick u hj κ p s).ordinal.val =
      (TreeBuild.maskCoord u.targetCoord (selectorDegree jStar depth) j s).val :=
  answer_mask_in_query_val u.targetCoord s

open Classical in
private theorem decoding_weight_pick_coefficient {n J jStar depth j : ℕ} {cfg : Configuration jStar}
    (u : TaskAt n J jStar depth j) (hj : jStar < j) (κ : u.I)
    (p : TabulationPair u.Alphabet (cfg.stage j hj).labels)
    (s : MaskCoordinate u.X (selectorDegree jStar depth) j) :
    (decodingWeightPick u hj κ p s).entry.coefficients (decodingWeightPick u hj κ p s).ordinal =
      bareDecodingWeight u.task u.arity_le u.diamond κ (tabulationCoordinate (cfg.stage j hj).valid.labels_valid p) s.val :=
  DecodingWeightStageEntry.coefficient_at_ordinal ⟨j, u, hj, κ, p⟩ s

set_option maxHeartbeats 2200000 in
open Classical in
/-- Unroll the canonical coordinates and identify the preceding component digits of every picked stage. -/
theorem canonical_decoding_weight_stage_picks_with_prefix
    {n J jStar depth j : ℕ} {cfg : Configuration jStar} {u : TaskAt n J jStar depth j}
    (hu : CanonicalTaskAncestry cfg u) :
    ∀ (hj : jStar < j) (o : u.O) (κ : u.I) (p : TabulationPair u.Alphabet (cfg.stage j hj).labels)
      (s : MaskCoordinate u.X (selectorDegree jStar depth) j),
    ∃ picks : (i : Fin (depth + 1)) → DecodingWeightStagePick n J jStar i.val cfg,
      (∀ i, CanonicalTaskAncestry cfg (picks i).entry.task) ∧
      (∀ i, let e := (picks i).entry
        (cfg.pairCoord e.cutoff e.task.letterCoord e.pair).val =
          componentPairDigit J jStar (depth + 1) ((u.childComponentCoord cfg hj) (κ, p)).val i) ∧
      (∀ i, (picks i).ordinal.val = answerMonomialDigit J jStar (depth + 1) (u.answerCoord (o, s)).val i) ∧
      (List.ofFn (fun i => (picks i).entry.coefficients (picks i).ordinal) = canonicalLeafDecodingWeights u hj o κ p s.val) ∧
      (∀ (i : Fin (depth + 1)) (k : Fin i.val), let e := (picks i).entry
        componentPairDigit J jStar i.val (e.task.componentCoord e.component).val k =
          componentPairDigit J jStar (depth + 1) ((u.childComponentCoord cfg hj) (κ, p)).val
            ⟨k.val, k.isLt.trans i.isLt⟩) := by
  induction hu with
  | root =>
    intro hj o κ p s
    let u := TreeBuild.root n jStar
    let last := decodingWeightPick (cfg := cfg) u hj κ p s
    let picks (i : Fin (0 + 1)) : DecodingWeightStagePick n (firstTreeStage n) jStar i.val cfg :=
      Fin.lastCases (motive := fun k => DecodingWeightStagePick n (firstTreeStage n) jStar k.val cfg)
        last (fun k => Fin.elim0 k) i
    have hLast : picks (Fin.last 0) = last := Fin.lastCases_last
    refine ⟨picks, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun k => Fin.elim0 k) i
      exact hLast.symm ▸ (show CanonicalTaskAncestry cfg last.entry.task from .root)
    · intro i
      refine Fin.lastCases ?_ (fun k => Fin.elim0 k) i
      exact hLast.symm ▸ (show (cfg.pairCoord last.entry.cutoff last.entry.task.letterCoord last.entry.pair).val = _ from
        (componentPairDigit_used_last u cfg hj κ p).symm)
    · intro i
      refine Fin.lastCases ?_ (fun k => Fin.elim0 k) i
      exact hLast.symm ▸ ((decoding_weight_pick_ordinal u hj κ p s).trans (answer_monomial_digit_last u o s).symm)
    · rw [List.ofFn_succ_last]
      change [(picks (Fin.last 0)).entry.coefficients (picks (Fin.last 0)).ordinal] = _
      have he := congrArg (fun q => q.entry.coefficients q.ordinal) hLast
      rw [he, show last.entry.coefficients last.ordinal = _ from decoding_weight_pick_coefficient u hj κ p s]
      rfl
    · intro i k
      have hi := i.isLt
      have hk := k.isLt
      omega
  | @child J depth j u h hu ih =>
    intro hj o κ p s
    let v := u.child cfg h
    let component : u.I × TabulationPair u.Alphabet (cfg.stage j h).labels := κ
    let output : u.Output := o
    obtain ⟨prior, hAncestry, hPairs, hDigits, hWeights, hPrefix⟩ := ih h output.1 component.1 component.2 output.2
    let last := decodingWeightPick (cfg := cfg) v hj κ p s
    let picks (i : Fin ((depth + 1) + 1)) : DecodingWeightStagePick n J jStar i.val cfg :=
      Fin.lastCases (motive := fun k => DecodingWeightStagePick n J jStar k.val cfg) last prior i
    have hLast : picks (Fin.last (depth + 1)) = last := Fin.lastCases_last
    have hCast (k : Fin (depth + 1)) : picks k.castSucc = prior k := Fin.lastCases_castSucc k
    refine ⟨picks, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · exact hLast.symm ▸ (show CanonicalTaskAncestry cfg last.entry.task from .child h hu)
      · exact (hCast k).symm ▸ hAncestry k
    · intro i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · exact hLast.symm ▸ (show (cfg.pairCoord last.entry.cutoff last.entry.task.letterCoord last.entry.pair).val = _ from
          (componentPairDigit_used_last v cfg hj κ p).symm)
      · have hp := (hPairs k).trans (componentPairDigit_used_parent v cfg hj κ p k).symm
        exact (hCast k).symm ▸ hp
    · intro i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · exact hLast.symm ▸ ((decoding_weight_pick_ordinal v hj κ p s).trans (answer_monomial_digit_last v o s).symm)
      · have he : u.answerCoord (output.1, output.2) = v.outputCoord o := rfl
        have ho := (hDigits k).trans ((congrArg (fun answer => answerMonomialDigit J jStar (depth + 1) answer.val k) he).trans
          (answer_monomial_digit_parent v o s k).symm)
        exact (hCast k).symm ▸ ho
    · rw [List.ofFn_succ_last]
      have hHead : (List.ofFn fun k => (picks k.castSucc).entry.coefficients (picks k.castSucc).ordinal) =
          List.ofFn (fun k => (prior k).entry.coefficients (prior k).ordinal) := by
        apply congrArg List.ofFn
        funext k
        exact congrArg (fun q => q.entry.coefficients q.ordinal) (hCast k)
      have hTail := congrArg (fun q => q.entry.coefficients q.ordinal) hLast
      rw [hHead, hTail, hWeights, show last.entry.coefficients last.ordinal = _ from decoding_weight_pick_coefficient v hj κ p s]
      obtain ⟨weights, _, hw⟩ := canonical_ancestor_decoding_weights hu output.1 component.1
      have hDrop : 1 ≤ (ancestorDecodingWeights u.path output.1 component.1).length := by rw [hw]; simp
      unfold canonicalLeafDecodingWeights
      change (ancestorDecodingWeights u.path output.1 component.1).drop 1 ++ _ ++ _ = _
      rw [show ancestorDecodingWeights v.path o κ = ancestorDecodingWeights u.path output.1 component.1 ++
        [bareDecodingWeight u.task u.arity_le u.diamond component.1
          (tabulationCoordinate (cfg.stage j h).valid.labels_valid component.2) output.2.val] from rfl]
      rw [List.drop_append_of_le_length hDrop]
    · intro i
      refine Fin.lastCases ?_ (fun earlier => ?_) i
      · intro k
        exact hLast.symm ▸ (componentPairDigit_used_parent v cfg hj κ p k).symm
      · intro k
        let j : Fin (depth + 1) := ⟨k.val, k.isLt.trans earlier.isLt⟩
        exact (hCast earlier).symm ▸ ((hPrefix earlier k).trans (componentPairDigit_used_parent v cfg hj κ p j).symm)

open Classical in
/-- Unroll the canonical output and component coordinates in the order used by the weight sweep. -/
theorem canonical_decoding_weight_stage_picks
    {n J jStar depth j : ℕ} {cfg : Configuration jStar} {u : TaskAt n J jStar depth j}
    (hu : CanonicalTaskAncestry cfg u) :
    ∀ (hj : jStar < j) (o : u.O) (κ : u.I) (p : TabulationPair u.Alphabet (cfg.stage j hj).labels)
      (s : MaskCoordinate u.X (selectorDegree jStar depth) j),
    ∃ picks : (i : Fin (depth + 1)) → DecodingWeightStagePick n J jStar i.val cfg,
      (∀ i, CanonicalTaskAncestry cfg (picks i).entry.task) ∧
      (∀ i, let e := (picks i).entry
        (cfg.pairCoord e.cutoff e.task.letterCoord e.pair).val =
          componentPairDigit J jStar (depth + 1) ((u.childComponentCoord cfg hj) (κ, p)).val i) ∧
      (∀ i, (picks i).ordinal.val = answerMonomialDigit J jStar (depth + 1) (u.answerCoord (o, s)).val i) ∧
      List.ofFn (fun i => (picks i).entry.coefficients (picks i).ordinal) = canonicalLeafDecodingWeights u hj o κ p s.val := by
  intro hj o κ p s
  obtain ⟨picks, hAncestry, hPairs, hDigits, hWeights, _⟩ :=
    canonical_decoding_weight_stage_picks_with_prefix hu hj o κ p s
  exact ⟨picks, hAncestry, hPairs, hDigits, hWeights⟩

end DesignPIR.Lib.TreeServers
