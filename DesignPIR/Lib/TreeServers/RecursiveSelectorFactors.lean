import DesignPIR.Lib.TreeServers.CanonicalRecursiveSelector
import DesignPIR.Lib.TreeServers.NonrootTableFactors
import DesignPIR.Lib.TreeServers.RecursiveSelectorEntries

/-! Compose a genuine factor call from decoded geometry, record completion and matching terms. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM Finset RamKit Summaries SummariesAlt Tables TreeClient

set_option autoImplicit false

/-- These are the transient registers established after the compatible record
is completed and before the row writer starts its term loop. -/
structure RecursiveSelectorFactorEntryAt {parent : ℕ} (banks : RecursiveSelectorFactorBanks parent)
    (a b : Data banks.size) : Prop where
  record_eq : b.regs (recursiveSelectorRecordRegister banks) = a.regs (banks.completion 21)
  ordinal_eq : b.regs (recursiveSelectorEntryOrdinal banks) = a.regs banks.slots.position
  writer_eq : b.comap banks.writer = a.comap banks.writer
  memory_eq : b.mem = a.mem
  registers : ∀ k, k ≠ recursiveSelectorRecordRegister banks → k ≠ recursiveSelectorEntryOrdinal banks →
    b.regs k = a.regs k

private theorem recursive_selector_factor_entry_at {parent W L : ℕ}
    (banks : RecursiveSelectorFactorBanks parent) (x : Data banks.size)
    (hWriterRecord : ∀ i, banks.writer i ≠ recursiveSelectorRecordRegister banks)
    (hWriterOrdinal : ∀ i, banks.writer i ≠ recursiveSelectorEntryOrdinal banks)
    (hDistinct : recursiveSelectorRecordRegister banks ≠ recursiveSelectorEntryOrdinal banks)
    (hPosition : banks.slots.position ≠ recursiveSelectorRecordRegister banks) :
    ∃ y, ExecBounded W L (recursiveSelectorFactorEntryCode banks) x y 2 ∧
      RecursiveSelectorFactorEntryAt banks x y := by
  obtain ⟨y, hy, hr, ho, hw, hm, hk⟩ :=
    recursive_selector_factor_entry_execBounded (W := W) (L := L)
      banks x hWriterRecord hWriterOrdinal hDistinct hPosition
  exact ⟨y, hy, ⟨hr, ho, hw, hm, hk⟩⟩

/-- Frame containment for the three writes before and during a genuine row. -/
structure GenuineFactorFrame (pairBase pairWords maskBase maskWords workBase workWords outer span : ℕ) : Prop where
  pairs : outer ≤ pairBase ∧ pairBase + pairWords ≤ outer + span
  masks : outer ≤ maskBase ∧ maskBase + maskWords ≤ outer + span
  terms : outer ≤ workBase ∧ workBase + workWords ≤ outer + span

private theorem genuine_factor_outside {outer span base words a : ℕ}
    (h : outer ≤ base ∧ base + words ≤ outer + span) (ha : OutsideWords outer span a) :
    OutsideWords base words a :=
  ha.imp (fun hlt => hlt.trans_le h.1) (fun hge => h.2.trans hge)

noncomputable def recursiveGenuineSelectorFactorTime (j jStar N count prepareTime termTime : ℕ) : ℕ :=
  prepareTime + (5 + (1 + (1 + (terminalTermMasksTime jStar + 1)))) +
    (verifiedTerminalCompletionTime (lagrangeWidth jStar) (lagrangeWidth j) +
      (1 + (2 + selectorRowWriterTime jStar (maskLength N (2 ^ jStar)) count termTime)))

set_option maxHeartbeats 1000000 in
open Classical in
/-- Run a genuine selector factor, including the two per-factor inputs to the
entry generator, and preserve the outer ready state on both consistency branches. -/
theorem recursive_genuine_selector_factor_execBounded
    {DB Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
    {D e j jStar m parent N W L out src workspace span outer outerWords termTime pairBase
      geometryBase maskBase prepTime : ℕ} {labels : TruncationLabels j jStar}
    (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (hLabels : labels.Valid)
    (S : BlockSummaryFamily Alphabet labels) (layout : BlockSummaryLayout Alphabet jStar)
    (data : TruncationData labels) (κ : I) (p : TabulationPair Alphabet labels)
    (ν : Fin (truncationBlocks j jStar)) (σ : Fin (lagrangeWidth jStar) → Alphabet)
    (letter : Alphabet ≃ Fin (2 ^ m)) (position : SelectorTarget X e j ≃ Fin N)
    (construction : TruncationConstruction labels) (hValid : construction.Valid) (tower : Legacy.Statements.lem_tower)
    (banks : RecursiveSelectorFactorBanks parent) (place : RecursiveSelectorFactorPlacement banks)
    (provider : Code Basis.standard parent) (ready : Data banks.size → Prop)
    (prepared : Data banks.size → Data banks.size → Prop) {x : Data banks.size}
    {ζ : StageField jStar}
    (hW : 0 < W) (hParentWidth : lagrangeWidth j ≤ W) (hCutoffWidth : lagrangeWidth jStar ≤ W)
    (hPairsFit : Fits W (pairBase + 2 * (lagrangeWidth jStar + lagrangeWidth j)))
    (hPairsBound : pairBase + 2 * (lagrangeWidth jStar + lagrangeWidth j) ≤ L)
    (hLetter : m < W) (hTotalBits : m * max (lagrangeWidth jStar) (lagrangeWidth j) ≤ W)
    (hWriterRecord : ∀ i, banks.writer i ≠ recursiveSelectorRecordRegister banks)
    (hWriterOrdinal : ∀ i, banks.writer i ≠ recursiveSelectorEntryOrdinal banks)
    (hEntryDistinct : recursiveSelectorRecordRegister banks ≠ recursiveSelectorEntryOrdinal banks)
    (hPosition : banks.slots.position ≠ recursiveSelectorRecordRegister banks)
    (hStrideGeom : banks.stride ≠ banks.geometry 4 ∧ banks.stride ≠ banks.geometry 5)
    (hStridePos : banks.stride ≠ banks.completion 1)
    (hStrideEmitter : ∀ i, banks.emitter i ≠ banks.stride)
    (hStrideCount : banks.stride ≠ banks.writer 26)
    (hζ : data.functional p.1 ν = (stageProjection jStar).comp (LinearMap.mulLeft F2 ζ))
    (hEval : ∀ h, (S p ν).evaluate h σ =
      if wordConsistent ((labels.path p.1).terminalEmbedding ν) p.2 σ then
        data.functional p.1 ν ((lagrangeTower jStar).evalAnswerCoefficient
          ((labels.path p.1).terminalAnswerSet ν) (layout.entries h σ))
      else 0) :
    let answer := (labels.path p.1).terminalAnswerSet ν
    let count := terminalMatchingTermCount jStar answer
    let terms := terminalMatchingTermEquiv jStar answer
    let geom := terminalSelectorPositionBase geometryBase j jStar ν.val
    let term := recursiveMatchingTermCode banks provider
    let frame := GenuineFactorFrame pairBase (2 * (lagrangeWidth jStar + lagrangeWidth j))
      maskBase (count * 2 ^ jStar) workspace span outer outerWords
    frame →
    Fits W (geometryBase + truncationBlocks j jStar + truncationBlocks j jStar * lagrangeWidth jStar) →
    geometryBase + truncationBlocks j jStar + truncationBlocks j jStar * lagrangeWidth jStar ≤ L →
    Fits W (maskBase + count * 2 ^ jStar) → maskBase + count * 2 ^ jStar ≤ L →
    DisjointWords maskBase (count * 2 ^ jStar) geom (lagrangeWidth jStar) →
    DisjointWords geom (lagrangeWidth jStar) pairBase (2 * (lagrangeWidth jStar + lagrangeWidth j)) →
    (∃ a, ExecBounded W L banks.prepare x a prepTime ∧ a.mem = x.mem ∧
      a.regs (banks.geometry 0) = geometryBase ∧ a.regs (banks.geometry 1) = ν.val ∧
      a.regs (banks.geometry 2) = truncationBlocks j jStar ∧ a.regs (banks.geometry 3) = lagrangeWidth jStar ∧
      a.regs (banks.emitter 1) = maskBase ∧ a.regs banks.stride = 2 ^ jStar ∧
      a.regs (banks.completion 0) = pairBase ∧ a.regs (banks.completion 2) = lagrangeWidth jStar ∧
      a.regs (banks.completion 3) = lagrangeWidth j ∧ a.regs (banks.completion 4) = m ∧
      a.regs (banks.completion 5) = (recordCode letter σ).val ∧
      a.regs (banks.completion 6) = recordPositionMask (labels.path p.1).sharedPositions ∧
      a.regs (banks.completion 7) = (packedSharedCode letter (labels.path p.1).sharedPositions p.2).val ∧
      Block.HoldsList geometryBase
        ((decodedPathOfTrace (j - jStar) (construction.label p.1).val).geometryWords jStar) a.mem ∧
      (∀ v, ExecBounded W L
          (nonrootGeometryMasksCode jStar banks.geometry (banks.completion 1) banks.emitter banks.writer) a v
          (5 + (1 + (1 + (terminalTermMasksTime jStar + 1)))) →
        v.regs (banks.writer 26) = count →
        v.regs (banks.emitter 1) = maskBase → v.regs banks.stride = 2 ^ jStar →
        Block.HoldsList maskBase (terminalTermMaskWords jStar answer) v.mem →
        FrameWords a v maskBase (count * 2 ^ jStar) →
        (∀ k, k ≠ banks.geometry 4 → k ≠ banks.geometry 5 → k ≠ banks.completion 1 →
          (∀ i, banks.emitter i ≠ k) → k ≠ banks.writer 26 → v.regs k = a.regs k) →
        let completed := fun b flag =>
          CompletedSelectorInput letter p ν σ banks.completion banks.writer pairBase v b flag
        (∀ b c flag, completed b flag → RecursiveSelectorFactorEntryAt banks b c →
          SelectorWriterInput W L jStar (maskLength N (2 ^ jStar)) count out src workspace span
            flag ζ (c.comap banks.writer)) ∧
        (∀ b c, completed b true → RecursiveSelectorFactorEntryAt banks b c →
          prepared c c ∧ WideSelectorTermCallback banks.writer W L src workspace span termTime
            (fun i => selectorTermRow position
              (fun u q => maskedSelectorEntryLinear task hD diamond S layout κ p ν σ u q) (terms i))
            (prepared c) c term) ∧
        (∀ b c y, completed b false → RecursiveSelectorFactorEntryAt banks b c →
          FrameWords c y out (maskLength N (2 ^ jStar)) →
          (∀ k, (∀ i, banks.writer i ≠ k) → y.regs k = c.regs k) →
          (∀ k, SelectorWriterRegister k → y.regs (banks.writer k) = c.regs (banks.writer k)) → ready y))) →
    (∀ b, WideSelectorPreparedStable banks.writer out (maskLength N (2 ^ jStar)) (prepared b)) →
    (∀ b y, prepared b y →
      (∀ k, SelectorWriterRegister k → y.regs (banks.writer k) = b.regs (banks.writer k)) → ready y) →
    ∃ y, ExecBounded W L (recursiveGenuineSelectorFactorCode jStar banks provider) x y
        (recursiveGenuineSelectorFactorTime j jStar N count prepTime termTime) ∧
      ready y ∧
      BitsAt out y.mem (fun t => cubeCoeff
        (fun q => (TreeTasks.maskedChild task hD diamond hLabels S).selectors q (κ, p) ν σ)
          (((selectorOrdinal position (2 ^ jStar)).symm t).val)) ∧
      ∀ addr, OutsideWords out (maskLength N (2 ^ jStar)) addr →
        OutsideWords outer outerWords addr → y.mem addr = x.mem addr := by
  intro answer count terms geom term frame hFrame hGeomFit hGeomBound hMaskFit hMaskBound hGeomMask hGeomPairs
    hPrepare hStable hReady
  obtain ⟨a, ha, haMem, haGeom, haOrdinal, haCount, haWidth, haMask, haStride,
    haPair, haTerminalCount, haParentWidth, haLetterBits, haWord, haSharedMask, haShared, haGeometry, haAfter⟩ :=
    hPrepare
  have hOne := fits_one hW.ne'
  obtain ⟨v, hv, hvPosition, hvGeomFit, hvGeomBound, hvGeometry, hvCount, hvMask, hvStride, hvTermMask,
    hvFrame, hvRegs⟩ :=
    nonroot_geometry_masks_execBounded construction hValid p.1 ν banks.geometry (banks.completion 1)
      banks.emitter banks.writer banks.stride place.geometry place.emitter place.writer ((fun i k => (place.emitter_writer k i).symm))
      (place.geometry_completion 5 1).symm (fun k => place.emitter_completion k 1)
      (place.completion_writer 1 26) hStrideEmitter hStrideCount haGeom haOrdinal haCount haWidth
      haGeometry hGeomFit hGeomBound haMask haStride
      ⟨(place.geometry_emitter 4 1).symm, (place.geometry_emitter 5 1).symm⟩
      ⟨hStrideGeom.1, hStrideGeom.2, hStridePos⟩ tower hOne hCutoffWidth hMaskFit hMaskBound hGeomMask
  have hvCompletion (i : Fin 52) (hi : i ≠ 1) : v.regs (banks.completion i) = a.regs (banks.completion i) :=
    hvRegs _ (place.geometry_completion 4 i).symm (place.geometry_completion 5 i).symm
      (place.completion.ne hi) (fun k => place.emitter_completion k i) (place.completion_writer i 26)
  let positions (i : ℕ) : ℕ :=
    if hi : i < lagrangeWidth jStar then ((labels.path p.1).terminalEmbedding ν ⟨i, hi⟩).val else 0
  have hPositions (i : Fin (lagrangeWidth jStar)) :
      positions i.val = ((labels.path p.1).terminalEmbedding ν i).val := by
    simp [positions, i.isLt]
  have hWidthFit : Fits W (lagrangeWidth j) := hParentWidth.trans_lt Nat.lt_two_pow_self
  have hCompletion : RegionAssignmentsCall W pairBase geom (lagrangeWidth jStar) (lagrangeWidth j) m
      (recordCode letter σ).val (recordPositionMask (labels.path p.1).sharedPositions)
      (packedSharedCode letter (labels.path p.1).sharedPositions p.2).val positions
      ((v.comap banks.completion).comap terminalCompletionInputBank) := by
    apply terminal_region_assignments_call letter p ν σ positions
      ((hvCompletion 0 (by decide)).trans haPair) hvPosition
      ((hvCompletion 2 (by decide)).trans haTerminalCount) ((hvCompletion 3 (by decide)).trans haParentWidth)
      ((hvCompletion 4 (by decide)).trans haLetterBits) ((hvCompletion 5 (by decide)).trans haWord)
      ((hvCompletion 6 (by decide)).trans haSharedMask) ((hvCompletion 7 (by decide)).trans haShared)
      hvGeometry hPositions hvGeomFit hPairsFit hLetter hParentWidth hTotalBits hGeomPairs
  obtain ⟨hWriter, hTerms, hSkip⟩ := haAfter v hv hvCount hvMask hvStride hvTermMask hvFrame hvRegs
  obtain ⟨y, hy, hyRow, hyFrame, hyReady⟩ :=
    nonroot_selector_row_prepared_execBounded task hD diamond hLabels S layout data κ p ν σ
      position terms letter positions banks.completion place.completion banks.writer place.writer
      (place.completion_writer 21 27).symm hPositions hW hWidthFit hvGeomBound hPairsBound hCompletion
      hζ hEval ready prepared (RecursiveSelectorFactorEntryAt banks) (fun b _ _ => by
        obtain ⟨c, hc, hAt⟩ := recursive_selector_factor_entry_at (W := W) (L := L) banks b
          hWriterRecord hWriterOrdinal hEntryDistinct hPosition
        exact ⟨c, hc, hAt, hAt.memory_eq⟩)
      hStable hWriter (fun b c flag hf hAt hc => hTerms b c (hc ▸ hf) hAt) hReady hSkip
  refine ⟨y, (ha.seq (hv.seq hy)).mono ?_, hyReady, hyRow, ?_⟩
  · simp only [recursiveGenuineSelectorFactorTime, count, Nat.add_assoc, le_refl]
  · intro addr ho hf
    exact (hyFrame addr (genuine_factor_outside hFrame.pairs hf) ho (genuine_factor_outside hFrame.terms hf)).trans
      ((hvFrame addr (genuine_factor_outside hFrame.masks hf)).trans (congrFun haMem addr))

end DesignPIR.Lib.TreeServers
