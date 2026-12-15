import DesignPIR.Lib.RTreeTime.DirectFinalSummary
import DesignPIR.Lib.RTreeTime.DirectNonrootCoordinate

/-! Fill the nonroot terminal summaries using a completed array of field letters. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit Summaries SummariesAlt Tables TreeServers
open private finalTerminalBranchZero from DesignPIR.Lib.TreeServers.FinalTerminalSummaryPreparation

/-- Run the shared summary loop with the array-based nonroot completion. -/
noncomputable def directNonrootPackedSummaryCode {r : ℕ} (jStar m depth : ℕ)
    (evaluate : Code Basis.standard (r + 170)) : Code Basis.standard (r + 180) :=
  finalTerminalSummaryPreparationCode
    ((directNonrootCoordinatePrepareCode jStar m depth).rename (finalTerminalPrepareBank r))
    evaluate (finalTerminalPackedSummarySlots r) (finalTerminalPrepareBank r 67) (finalTerminalBranchZero r)

/-- Connect one coordinate and its completed record array to the field interpreter. -/
theorem direct_nonroot_packed_coordinate_call
    {Alphabet : Type} [Fintype Alphabet]
    {r W L j jStar m depth base scratch scratchWords geom records evalTime : ℕ}
    {labels : TruncationLabels j jStar}
    (construction : TruncationConstruction labels) (hValid : construction.Valid)
    (p : TabulationPair Alphabet labels) (evaluate : Code Basis.standard (r + 170))
    (letter : Alphabet ≃ Fin (2 ^ m)) (diamond : Alphabet) (data : TruncationData labels)
    (Y : TableFamily Alphabet (lagrangeQueryDictionary j)) (ready : Data (r + 170) → Prop)
    (hGeomFit : Fits W (geom + truncationBlocks j jStar + truncationBlocks j jStar * lagrangeWidth jStar))
    (hGeomBound : geom + truncationBlocks j jStar + truncationBlocks j jStar * lagrangeWidth jStar ≤ L)
    (hRecordFit : Fits W (records + lagrangeWidth j))
    (hRecordBound : records + lagrangeWidth j ≤ L)
    (hSep : ∀ ν : Fin (truncationBlocks j jStar),
      DisjointWords records (lagrangeWidth j)
        (terminalSelectorPositionBase geom j jStar ν.val) (lagrangeWidth jStar))
    (hDegree : Fits W (stageFieldDegree jStar)) (hDepth : Fits W (2 ^ depth))
    (hWidth : lagrangeWidth jStar ≤ W) (hParent : lagrangeWidth j ≤ W)
    (hBits : m < W) (hCutBits : m * lagrangeWidth jStar ≤ W)
    (hSharedFit : Fits W (packedSharedCode letter (labels.path p.1).sharedPositions p.2).val)
    (hWithin : scratch ≤ records ∧ records + lagrangeWidth j ≤ scratch + scratchWords) :
    let hCard : Fintype.card Alphabet = 2 ^ m := (Fintype.card_congr letter).trans (Fintype.card_fin _)
    let coord := TwoBuild.tableCoord (lagrangeQueryDictionary jStar) (letter.trans (finCongr hCard.symm))
    let prep := finalTerminalPrepareBank r
    let zero := finalTerminalBranchZero r
    let slots := finalTerminalPackedSummarySlots r
    let At := DirectNonrootCoordinatePrepareAt j jStar m geom records
      (recordPositionMask (labels.path p.1).sharedPositions)
      (packedSharedCode letter (labels.path p.1).sharedPositions p.2).val
    (∀ x, ready x →
      Block.HoldsList geom ((decodedPathOfTrace (j - jStar) (construction.label p.1).val).geometryWords jStar) x.mem) →
    (∀ x, ready x → ∀ u v, At (((x.set slots.terminal u).set slots.coordinate v).comap prep)) →
    (∀ x a, ready x → At (a.comap prep) →
      FrameWords x a records (lagrangeWidth j) →
      (∀ k, a.regs (finalTerminalEntryBank r k) = x.regs (finalTerminalEntryBank r k)) → ready a) →
    (∀ x, ready x → ready (x.set zero 0) ∧ ready ((x.set zero 0).set slots.result 0)) →
    (∀ i : Fin (Fintype.card (TableCoordinate Alphabet (lagrangeQueryDictionary jStar))),
      stageFieldDegree jStar * i.val < 2 ^ depth) →
    (∀ x (ν : Fin (truncationBlocks j jStar))
      (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar)) (z : Fin (lagrangeWidth j) → Alphabet),
      ready x → x.regs (prep 1) = ν.val → x.regs (prep 13) = entryMask c.1.val →
      x.regs (prep 56) = records →
      (∀ i, x.mem (records + i.val) = (letter (z i)).val) →
      (fun i : (labels.path p.1).sharedPositions => z i) = p.2 →
      (fun i : c.1.val => z ((labels.path p.1).terminalEmbedding ν i)) = c.2 →
      ∃ y, ExecBounded W L evaluate x y evalTime ∧
        y.regs slots.result = stageWord jStar (summaryEntry diamond data p ν c Y) ∧
        ready y ∧ FrameWords x y scratch scratchWords) →
    (∀ x {a v : ℕ}, ready x → base ≤ a → a < base + truncationBlocks j jStar →
      Fits W v → ready (x.write a v)) →
    FinalTerminalCoordinateCall (W := W) (L := L) (base := base) (scratch := scratch)
      (scratchWords := scratchWords) (prepTime := directNonrootCoordinatePrepareTime j jStar depth)
      (evalTime := evalTime) p ((directNonrootCoordinatePrepareCode jStar m depth).rename prep)
      evaluate slots (prep 67) zero coord diamond data Y ready := by
  dsimp only
  intro hGeometry hAt hReadyPrep hReadyZero hRange hEval hStore
  let prep := finalTerminalPrepareBank r
  let zero := finalTerminalBranchZero r
  let slots := finalTerminalPackedSummarySlots r
  have hPrepInj : prep.Injective := by
    intro a b h
    have hv := congrArg Fin.val h
    change r + 82 + a.val = r + 82 + b.val at hv
    exact Fin.ext (by omega)
  have hEntry (k : Fin (r + 82)) (i : Fin 87) : prep i ≠ finalTerminalEntryBank r k := by
    intro h
    have hval := congrArg Fin.val h
    change r + 82 + i.val = k.val at hval
    have := k.isLt
    omega
  have hZero (i : Fin 87) : prep i ≠ zero := by
    intro h
    have hval := congrArg Fin.val h
    change r + 82 + i.val = r + 169 at hval
    have := i.isLt
    omega
  refine ⟨hZero 67, ?_, hStore⟩
  intro x ν i hx
  let start := (x.set slots.terminal ν.val).set slots.coordinate i.val
  have startν : start.regs (prep 1) = ν.val :=
    (Data.set_regs_of_ne slots.arguments_distinct _).trans (Data.set_regs_self ..)
  have startI : start.regs (prep 17) = i.val := Data.set_regs_self ..
  have hCoord := (TwoBuild.tableCoord (lagrangeQueryDictionary jStar)
    (letter.trans (finCongr ((Fintype.card_congr letter).trans (Fintype.card_fin _)).symm))).apply_symm_apply i
  let c := (TwoBuild.tableCoord (lagrangeQueryDictionary jStar)
    (letter.trans (finCongr ((Fintype.card_congr letter).trans (Fintype.card_fin _)).symm))).symm i
  have startCoord : start.regs (prep 17) = (TwoBuild.tableCoord (lagrangeQueryDictionary jStar)
      (letter.trans (finCongr ((Fintype.card_congr letter).trans (Fintype.card_fin _)).symm)) c).val :=
    startI.trans (congrArg Fin.val hCoord).symm
  obtain ⟨a, ha, ⟨haν, haMask, haBase, haFlag, haRecord, haRange, haAt, _⟩, haRegs⟩ :=
    TreeMain.execBounded_rename_post (x := start) hPrepInj
      (direct_nonroot_coordinate_prepare_execBounded letter construction hValid p ν c
        (x := start.comap prep) (hAt x hx ν.val i.val) startν (hGeometry x hx)
        hGeomFit hGeomBound hRecordFit hRecordBound (hSep ν) hDegree hDepth hWidth hParent hBits hCutBits
        hSharedFit startCoord ((congrArg Fin.val hCoord).symm ▸ hRange i))
  have haReady : ready a := hReadyPrep x a hx haAt haRange fun k =>
    (haRegs _ (fun i' => hEntry k i')).trans
      ((Data.set_regs_of_ne (hEntry k 17).symm _).trans (Data.set_regs_of_ne (hEntry k 1).symm _))
  refine ⟨a, ha, fun q hq => haRange q (hq.imp (fun h => h.trans_le hWithin.1)
    (fun h => hWithin.2.trans h)), haFlag, fun _ => (hReadyZero a haReady).2, ?_⟩
  intro hNonzero
  obtain ⟨z, hz, hzShared, hzActive⟩ := haRecord hNonzero
  have hzAt := hEval (a.set zero 0) ν c z (hReadyZero a haReady).1
    ((Data.set_regs_of_ne (hZero 1) _).trans haν)
    ((Data.set_regs_of_ne (hZero 13) _).trans haMask)
    ((Data.set_regs_of_ne (hZero 56) _).trans haBase)
    (fun i => by
      have hi := hz i
      change a.mem (a.regs (prep 56) + i.val) = _ at hi
      have hAddress : a.regs (prep 56) = records := haBase
      simpa only [Data.set, hAddress] using hi) hzShared hzActive
  exact hzAt



/-- The direct nonroot callback yields the exact summary array using the canonical
ordinal layout and the same frame as the shared summary writer. -/
theorem direct_nonroot_packed_summary_execBounded {Alphabet : Type} [Fintype Alphabet]
    {r W L j jStar m depth base scratch scratchWords evalTime : ℕ}
    {labels : TruncationLabels j jStar} {x : Data (r + 180)}
    (p : TabulationPair Alphabet labels) (letter : Alphabet ≃ Fin (2 ^ m)) (diamond : Alphabet) (evaluate : Code Basis.standard (r + 170))
    {data : TruncationData labels} {S : BlockSummaryFamily Alphabet labels}
    (Y : TableFamily Alphabet (lagrangeQueryDictionary j)) (ready : Data (r + 170) → Prop) :
    let hCard : Fintype.card Alphabet = 2 ^ m := (Fintype.card_congr letter).trans (Fintype.card_fin _)
    let typed := letter.trans (finCongr hCard.symm)
    let hPos : 1 ≤ Fintype.card Alphabet := hCard.symm ▸ Nat.one_le_two_pow
    let coord := TwoBuild.tableCoord (lagrangeQueryDictionary jStar) typed
    let prepTime := directNonrootCoordinatePrepareTime j jStar depth
    IsSummaryLayout data S (TwoBuild.summaryLayout jStar typed hPos) →
    FinalTerminalCoordinateCall (W := W) (L := L) (base := base) (scratch := scratch)
      (scratchWords := scratchWords) (prepTime := prepTime) (evalTime := evalTime)
      p ((directNonrootCoordinatePrepareCode jStar m depth).rename (finalTerminalPrepareBank r))
      evaluate (finalTerminalPackedSummarySlots r) (finalTerminalPrepareBank r 67) (finalTerminalBranchZero r)
      coord diamond data Y ready →
    0 < W → summaryLength jStar (Fintype.card Alphabet) ≤ W →
    Fits W (base + truncationBlocks j jStar) → base + truncationBlocks j jStar ≤ L →
    DisjointWords scratch scratchWords base (truncationBlocks j jStar) →
    x.regs 0 = base → x.regs 1 = truncationBlocks j jStar → x.regs 2 = Fintype.card
      (TableCoordinate Alphabet (lagrangeQueryDictionary jStar)) → x.regs 3 = stageFieldDegree jStar →
    ready (x.comap (summaryWordsBank (r + 170))) →
    ∃ y, ExecBounded W L (directNonrootPackedSummaryCode jStar m depth evaluate) x y
        (summaryWordsTime (truncationBlocks j jStar) (Fintype.card
          (TableCoordinate Alphabet (lagrangeQueryDictionary jStar))) (prepTime + evalTime + 4)) ∧
      (∀ ν : Fin (truncationBlocks j jStar), y.mem (base + ν.val) = wordOfBits ((S p ν).summarize Y)) ∧
      SummaryWordsFrame x y base (truncationBlocks j jStar) scratch scratchWords ∧
      ready (y.comap (summaryWordsBank (r + 170))) ∧
      y.regs 0 = base ∧ y.regs 1 = truncationBlocks j jStar ∧
      y.regs 2 = Fintype.card (TableCoordinate Alphabet (lagrangeQueryDictionary jStar)) ∧ y.regs 3 = stageFieldDegree jStar := by
  dsimp only
  intro hs hCallback hW hWidth hFit hBound hSep hBase hCount hCoord hDegree hReady
  exact final_terminal_summary_preparation_execBounded p _ _ _ _ _ _ diamond hs
    (fun c b => TwoBuild.summaryLayout_val jStar _ _ c b) Y ready hCallback
    hW hWidth hFit hBound hSep hBase hCount hCoord hDegree hReady

end DesignPIR.Lib.RTreeTime
