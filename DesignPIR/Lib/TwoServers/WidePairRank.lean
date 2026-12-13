import DesignPIR.Lib.TwoServers.WidePairDecode

/-! # Rank the answer coordinate of an accepted two-server pair -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM Summaries

/-- The ranked pair keeps all the decoded arrays and replaces the compact word
with its expansion in the original stage positions. -/
structure WideRankedPairData {J jStar : ℕ} (H : ℕ) (T : TwoBuild.Truncation J jStar)
    (p : TabulationPair F2 T.labels) (x : Data 160) : Prop where
  coordinate : x.regs 3 = (TwoBuild.answerCoord J (tabulationCoordinate T.dataValid.labels_valid p)).val
  path : x.regs 30 = twoPathRoot H
  pathSpan : x.regs 31 = nodeWorkspaceWords jStar (J - jStar)
  preorder : Block.HoldsList (twoPathRoot H)
    (decodedPathOfTrace (J - jStar) (T.construction.label p.1).val).workspaceWords x.mem
  geometry : x.regs 23 = twoPrepGeometryBase H J jStar
  positions : x.regs 24 = twoPrepGeometryBase H J jStar + truncationBlocks J jStar
  geometryWords : Block.HoldsList (twoPrepGeometryBase H J jStar)
    ((decodedPathOfTrace (J - jStar) (T.construction.label p.1).val).geometryWords jStar) x.mem
  sharedMask : x.regs 26 = finsetPositionMask (T.labels.path p.1).sharedPositions
  sharedWord : x.regs 27 = expandedSharedWord (x.regs 26)
    (TwoBuild.wordCode TwoBuild.binaryLetter (T.labels.path p.1).sharedPositions p.2).val (lagrangeWidth J)
  answerMask : x.regs 28 = finsetPositionMask (T.labels.path p.1).answerSet

/-- A rejected code emits at the fixed fallback coordinate. A valid code expands
the compact word and ranks the projected answer coordinate. -/
def widePairRankCode (jStar : ℕ) : Code Basis.standard 160 :=
  .seq (widePairDecodeCode jStar) <|
    .branch (.eq 4 5) (pairCoordinateCode.rename twoServerBank) (.op (.const 3 0))

def widePairRankSteps (J jStar : ℕ) : ℕ :=
  widePairDecodeSteps J jStar + (pairCoordinateSteps J + 3)

set_option maxHeartbeats 1200000 in
theorem widePairRankCode_execBounded {W L H J jStar : ℕ} {x : Data 160}
    (hjStar : 1 ≤ jStar) (hj : jStar < J) (T : TwoBuild.Truncation J jStar)
    (k : Fin (scannedPairs J jStar))
    (hfield : 2 * J + 2 < W) (hposition : lagrangeWidth J < W)
    (hscan : Fits W (scannedPairs J jStar))
    (hCoord : Fits W (2 * (lagrangeWidth J + 1) * TwoClient.tableLength (lagrangeWidth J) J))
    (hEnd : Fits W (twoPrepGeometryEnd H J jStar)) (hL : twoPrepGeometryEnd H J jStar ≤ L)
    (hi : x.regs 0 = k.val) (hH : x.regs 20 = H)
    (hJ : x.regs 11 = J) (hOne : x.regs 5 = 1) (hD : x.regs 14 = truncationBlocks J jStar)
    (hShared : x.regs 16 = (2 * jStar + 3) * truncationBlocks J jStar) :
    ∃ y, ExecBounded W L (widePairRankCode jStar) x y (widePairRankSteps J jStar) ∧
      (∀ a < H, y.mem a = x.mem a) ∧
      (∀ r : Fin 160, r.val ≤ 22 → r ≠ 3 → r ≠ 4 → y.regs r = x.regs r) ∧
      match pairAt (canonicalPairIndex hjStar hj T) k with
      | none => y.regs 4 = 0 ∧ y.regs 3 = (emptyAnswerCoord J).val
      | some p => y.regs 4 = 1 ∧ WideRankedPairData H T p y := by
  obtain ⟨a, ha, haMem, haReg, haReady⟩ :=
    widePairDecodeCode_execBounded hjStar hj T k hfield hposition hscan hEnd hL hi hH hJ hOne hD hShared
  have haOne := (haReg 5 (by decide) (by decide)).trans hOne
  cases hpair : pairAt (canonicalPairIndex hjStar hj T) k with
  | none =>
    rw [hpair] at haReady
    have hBad : ¬ (Cond.eq (4 : Fin 160) 5).Holds a := by rw [Cond.holds_eq, haReady, haOne]; decide
    let y := a.set 3 0
    have hSet : ExecBounded W L (.op (.const 3 0) : Code Basis.standard 160) a y 1 :=
      ExecBounded.const (Nat.two_pow_pos _)
    refine ⟨y, ?_, haMem, ?_, ?_⟩
    · exact (ha.seq (ExecBounded.branch_neg hBad hSet)).mono <|
        Nat.add_le_add_left (show 1 + 2 ≤ pairCoordinateSteps J + 3 by omega) _
    · intro r hr h3 h4
      exact (Data.set_regs_of_ne h3 _).trans (haReg r hr h4)
    · exact ⟨(Data.set_regs_of_ne (show (4 : Fin 160) ≠ 3 by decide) _).trans haReady,
        (emptyAnswerCoord_val J).symm⟩
  | some p =>
    rw [hpair] at haReady
    obtain ⟨hFlag, hData⟩ := haReady
    have hGood : (Cond.eq (4 : Fin 160) 5).Holds a := by rw [Cond.holds_eq, hFlag, haOne]
    obtain ⟨hA, hS, _⟩ := canonicalCandidateGeometry T p.1
    obtain ⟨hAv, hSv, _⟩ := decodedPathOfLabel_geometry T.construction T.valid p.1
    have hAns : IsPositionMask (a.regs 28) (T.labels.path p.1).answerSet :=
      (hData.answerMask.trans hAv.symm).symm ▸ hA
    have hShr : IsPositionMask (a.regs 26) (T.labels.path p.1).sharedPositions :=
      (hData.sharedMask.trans hSv.symm).symm ▸ hS
    have hFits {s : Finset (Fin (lagrangeWidth J))} : Fits W (finsetPositionMask s) :=
      (finsetPositionMask_fits s).trans_le (Nat.pow_le_pow_right two_pos hposition.le)
    obtain ⟨y, hy, ⟨hyCoord, hyExpanded, hyMem, hyReg⟩, _⟩ :=
      ExecWithin.rename_post (x := a) twoServerBank_inj
        (pairCoordinateCode_exec T.dataValid.labels_valid p (a.comap twoServerBank)
          (by omega : 1 ≤ J) ((haReg 11 (by decide) (by decide)).trans hJ) haOne
          hposition.le hCoord hShr hAns (hData.sharedMask.symm ▸ hFits)
          (hData.answerMask.symm ▸ hFits) hData.sharedFits hData.sharedWord)
    have hOnly : IsRegOnlyCode (pairCoordinateCode.rename twoServerBank) := by decide
    change y.mem = a.mem at hyMem
    have hLow (r : Fin 160) (hr : r.val < 32) (h3 : r ≠ 3) (h27 : r ≠ 27) : y.regs r = a.regs r :=
      hyReg ⟨r.val, by omega⟩ hr
        (fun h => h3 (Fin.ext (congrArg (fun z : Fin 64 => z.val) h)))
        (fun h => h27 (Fin.ext (congrArg (fun z : Fin 64 => z.val) h)))
    refine ⟨y, ?_, fun addr haddr => (congrFun hyMem addr).trans (haMem addr haddr), ?_, ?_⟩
    · exact (ha.seq (ExecBounded.branch_pos hGood (ExecBounded.of_execWithin_regOnly hOnly hy))).mono <|
        Nat.add_le_add_left (show pairCoordinateSteps J + 1 ≤ pairCoordinateSteps J + 3 by omega) _
    · intro r hr h3 h4
      exact (hLow r (by omega) h3 (by rintro rfl; omega)).trans (haReg r hr h4)
    · refine ⟨(hLow 4 (by decide) (by decide) (by decide)).trans hFlag,
        hyCoord, (hLow 30 (by decide) (by decide) (by decide)).trans hData.path,
        (hLow 31 (by decide) (by decide) (by decide)).trans hData.pathSpan,
        hyMem.symm ▸ hData.preorder,
        (hLow 23 (by decide) (by decide) (by decide)).trans hData.geometry,
        (hLow 24 (by decide) (by decide) (by decide)).trans hData.positions,
        hyMem.symm ▸ hData.geometryWords,
        (hLow 26 (by decide) (by decide) (by decide)).trans hData.sharedMask,
        ?_, (hLow 28 (by decide) (by decide) (by decide)).trans hData.answerMask⟩
      change y.regs 27 = expandedSharedWord (a.regs 26) (a.regs 27) (lagrangeWidth J) at hyExpanded
      rw [hLow 26 (by decide) (by decide) (by decide), ← shared_pair_word_eq, ← hData.sharedWord]
      exact hyExpanded

end DesignPIR.Lib.TwoServers
