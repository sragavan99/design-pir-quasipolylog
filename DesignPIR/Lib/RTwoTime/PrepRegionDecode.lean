import DesignPIR.Lib.TwoServers.CanonicalWideRegion
import DesignPIR.Lib.RTwoTime.PaddedWidths
import DesignPIR.Lib.RAddr.Core

/-! The shared two-server preprocessing decoder with an explicit frontier. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM DesignPIR.WordRAM TwoServers Summaries SummariesAlt

/-- The region decoder may keep private parser and field arithmetic registers.
The table generator sees the decoded geometry and weights in its original bank. -/
def WideRegionDecodeSpecBounded {r n jStar : ℕ} (bank : Fin 64 → Fin r)
    (W L time : ℕ) (hjStar : 1 ≤ jStar) (hJ : jStar < firstTreeStage n)
    (T : TwoBuild.Truncation (firstTreeStage n) jStar) (db : Bits n)
    (input : List ℕ) (decode : Code Basis.standard r) : Prop :=
  let N := scannedPairs (firstTreeStage n) jStar
  let base := prepOutputBase W n
  ∀ (k : Fin N) (s : Data r), ContributionRegs k.val N base (s.comap bank) →
    PrepInputInvariant W n jStar input (s.comap bank) →
    Block.HoldsList base (pack W (canonicalStoragePrefix hjStar hJ T db k.val)) s.mem →
    ∃ x, ExecBounded W L decode s x time ∧ ContributionRegs k.val N base (x.comap bank) ∧
      PrepInputInvariant W n jStar input (x.comap bank) ∧
      Block.HoldsList base (pack W (canonicalStoragePrefix hjStar hJ T db k.val)) x.mem ∧
      match pairAt (canonicalPairIndex hjStar hJ T) k with
      | none => x.regs (bank 4) = 0
      | some p => x.regs (bank 4) = 1 ∧ DecodedRegionData T W p (x.comap bank)

theorem twoTerminalWeightsEnd_le_array {n jStar W : ℕ} (hj : jStar ≤ firstTreeStage n)
    (h : twoPrepGeometryEnd (prepScratchBase W n jStar) (firstTreeStage n) jStar +
      (20 * (2 ^ jStar) ^ 2) * truncationBlocks (firstTreeStage n) jStar ^ 2 ≤
      prepRegionArrayBase W n jStar) :
    twoTerminalWeightsEnd (prepScratchBase W n jStar) (firstTreeStage n) jStar ≤
      prepRegionArrayBase W n jStar := by
  have hw := twoPrepTerminalWords_le (firstTreeStage n) jStar hj
  unfold twoTerminalWeightsEnd twoTerminalWeightsBase twoTerminalModulusBase
  omega

private theorem widePrepDecode_steps_le (n jStar : ℕ) :
    widePairDecodeSteps (firstTreeStage n) jStar + (wideTerminalWeightsSteps (firstTreeStage n) jStar + 1) ≤
      wideRegionDecodeSteps n jStar := by
  have h : pairSharedCheckSteps (firstTreeStage n) ≤ pairCoordinateSteps (firstTreeStage n) := by
    unfold pairSharedCheckSteps pairCoordinateSteps
    omega
  unfold widePairDecodeSteps widePathDecodeSteps widePathGeometrySteps
    wideTerminalWeightsSteps wideRegionDecodeSteps
  dsimp only
  omega

set_option maxHeartbeats 1800000 in
theorem wideRegionDecodeCode_bounded {W L n jStar : ℕ} (hjStar : 1 ≤ jStar)
    (hj : jStar < firstTreeStage n) (T : TwoBuild.Truncation (firstTreeStage n) jStar)
    (b : Fin 2) (db : Bits n)
    (hwidth : lagrangeWidth (firstTreeStage n) < W) (hdegree : stageFieldDegree (firstTreeStage n) < W)
    (hscan : Fits W (scannedPairs (firstTreeStage n) jStar))
    (hw : RegionWorkspace W n jStar) (hFrontier : prepRegionWorkspaceEnd W n jStar ≤ L)
    (hLayout : twoTerminalWeightsEnd (prepScratchBase W n jStar) (firstTreeStage n) jStar ≤
      prepRegionArrayBase W n jStar) :
    WideRegionDecodeSpecBounded twoServerBank W L (wideRegionDecodeSteps n jStar) hjStar hj T db
      ([n, b.val] ++ pack W db) (wideRegionDecodeCode jStar) := by
  intro k x hx hInput hPrefix
  let J := firstTreeStage n
  let H := prepScratchBase W n jStar
  let g := twoPrepGeometryBase H J jStar
  let out := twoTerminalWeightsBase H J jStar
  let e := twoTerminalWeightsEnd H J jStar
  let mod := twoTerminalModulusBase H J jStar
  have hW : 0 < W := by omega
  have hField : 2 * J + 2 < W := by unfold stageFieldDegree at hdegree; dsimp [J]; omega
  have he : Fits W e := hw.workspace_fits.of_le (hLayout.trans RegionWorkspace.array_base_le_end)
  have hModOut : mod ≤ out :=
    (Nat.le_add_right mod (stageFieldDegree J)).trans (Nat.le_succ _)
  have hOutE : out + truncationBlocks J jStar ≤ e :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hModE : mod ≤ e := hModOut.trans ((Nat.le_add_right _ _).trans hOutE)
  have heL : e ≤ L := hLayout.trans (RegionWorkspace.array_base_le_end.trans hFrontier)
  have hHMod : H ≤ mod := by
    have hHg : H ≤ g := (Nat.le_succ H).trans ((Nat.le_add_right (twoPathRoot H) _).trans (Nat.le_add_right _ _))
    exact hHg.trans ((Nat.le_add_right g _).trans (Nat.le_add_right _ _))
  have hHeader : prepOutputHeader W n ≤ H :=
    (Nat.le_succ _).trans (Nat.le_add_right (prepOutputBase W n) _)
  have hFrame {y : Data 160}
      (hm : ∀ a < H, y.mem a = x.mem a) (hr : ∀ r : Fin 160, r.val ≤ 22 → r ≠ 4 → y.regs r = x.regs r) :
      ContributionRegs k.val (scannedPairs J jStar) (prepOutputBase W n) (y.comap twoServerBank) ∧
        PrepInputInvariant W n jStar ([n, b.val] ++ pack W db) (y.comap twoServerBank) ∧
        Block.HoldsList (prepOutputBase W n) (pack W (canonicalStoragePrefix hjStar hj T db k.val)) y.mem := by
    have hR (r : Fin 64) (hle : r.val ≤ 22) (h4 : r ≠ 4) :
        (y.comap twoServerBank).regs r = (x.comap twoServerBank).regs r :=
      hr (twoServerBank r) hle (by rintro heq; exact h4 (Fin.ext (congrArg (fun z : Fin 160 => z.val) heq)))
    refine ⟨⟨(hR 0 (by decide) (by decide)).trans hx.index_eq,
      (hR 1 (by decide) (by decide)).trans hx.limit_eq,
      (hR 2 (by decide) (by decide)).trans hx.base_eq,
      (hR 5 (by decide) (by decide)).trans hx.increment_eq⟩, ?_, ?_⟩
    · refine ⟨hInput.saved.of_frame (fun r hr hle => hR r hle (by rintro rfl; omega)), ?_⟩
      intro a ha
      exact (hm a (ha.trans_le hHeader)).trans (hInput.readOnly a ha)
    · intro i
      change y.mem (prepOutputBase W n + i.val) = _
      rw [hm]
      · exact hPrefix i
      · have hi : i.val < (pack W (canonicalStoragePrefix hjStar hj T db k.val)).length := i.isLt
        have hLen : (pack W (canonicalStoragePrefix hjStar hj T db k.val)).length =
            RamKit.packedWordCount W (payloadLength false n jStar) := by
          rw [RamKit.length_pack hW, prepPayloadLength_eq_padded n jStar]
        exact Nat.add_lt_add_left (hi.trans_le (le_of_eq hLen)) _
  obtain ⟨a, ha, haMem, haRegs, haReady⟩ :=
    widePairDecodeCode_execBounded (L := L) hjStar hj T k hField hwidth hscan (he.of_le hModE) (hModE.trans heL)
      hx.index_eq hInput.saved.scratch_eq hInput.saved.stage_eq hx.increment_eq hInput.saved.blocks_eq
      hInput.saved.shared_eq
  have haOne : a.regs 5 = 1 := (haRegs 5 (by decide) (by decide)).trans hx.increment_eq
  cases hp : pairAt (canonicalPairIndex hjStar hj T) k with
  | none =>
    rw [hp] at haReady
    have hbad : ¬ (Cond.eq (4 : Fin 160) 5).Holds a := by
      rw [Cond.holds_eq, haReady, haOne]
      decide
    have hSkip : ExecBounded W L (.op (.copy 4 4) : Code Basis.standard 160) a a 1 := by
      have hh : a.set 4 (a.regs 4) = a := by ext i <;> simp [Data.set]
      simpa only [hh] using (ExecBounded.copy (w := W) (L := L) (B := Basis.standard) (d := 4) (s := 4) (x := a))
    obtain ⟨haR, haI, hP⟩ := hFrame haMem haRegs
    refine ⟨a, ?_, haR, haI, hP, ?_⟩
    · exact (ha.seq (ExecBounded.branch_neg hbad hSkip)).mono <|
        (Nat.add_le_add_left (by unfold wideTerminalWeightsSteps; omega) _).trans (widePrepDecode_steps_le n jStar)
    · exact haReady
  | some p =>
    rw [hp] at haReady
    obtain ⟨hFlag, hData⟩ := haReady
    have hGood : (Cond.eq (4 : Fin 160) 5).Holds a := by rw [Cond.holds_eq, hFlag, haOne]
    let path := (T.construction.label p.1).val
    have hShape := geometryWorkspace_decodedPathOfTrace T.valid.1 path (T.construction.label p.1).property
    obtain ⟨y, hy, hy25, hWeights, hyMem, hyRegs⟩ :=
      wideTerminalWeightsCode_execBounded T.valid.1 T.usesNodes path hj.le hwidth.le hdegree he heL
        haOne ((haRegs 11 (by decide) (by decide)).trans hInput.saved.stage_eq)
        ((haRegs 14 (by decide) (by decide)).trans hInput.saved.blocks_eq)
        hData.geometry hData.path hData.pathSpan hData.preorder hShape
    obtain ⟨hyR, hyI, hyP⟩ := hFrame
      (fun m hm => (hyMem m (hm.trans_le hHMod)).trans (haMem m hm))
      (fun r hr h4 => (hyRegs r (by omega) (by rintro rfl; omega)).trans (haRegs r hr h4))
    refine ⟨y, (ha.seq (ExecBounded.branch_pos hGood hy)).mono
      (widePrepDecode_steps_le n jStar), hyR, hyI, hyP, ?_⟩
    refine ⟨(hyRegs 4 (by decide) (by decide)).trans hFlag, ?_⟩
    have hy23 : y.regs 23 = g := (hyRegs 23 (by decide) (by decide)).trans hData.geometry
    have hy26 : y.regs 26 = finsetPositionMask (T.labels.path p.1).sharedPositions :=
      (hyRegs 26 (by decide) (by decide)).trans hData.sharedMask
    have hy27 := hyRegs 27 (by decide) (by decide)
    have hGeomEnd : g + emitPathGeometryWords jStar (J - jStar) ≤ mod := Nat.le_add_right _ _
    have hGeom : Block.HoldsList g ((decodedPathOfTrace (J - jStar) path).geometryWords jStar) y.mem := by
      intro i
      have hi : i.val < ((decodedPathOfTrace (J - jStar) path).geometryWords jStar).length := i.isLt
      have hLen := hShape.geometry_length
      have hi' := hi.trans_le (le_of_eq hLen)
      change y.mem (g + i.val) = _
      rw [hyMem _ ((Nat.add_lt_add_left hi' _).trans_le hGeomEnd)]
      exact hData.geometryWords i
    have hWorkspace : DecodedRegionWorkspace W n jStar ((y.comap twoServerBank).regs 23)
        ((y.comap twoServerBank).regs 25) := by
      change DecodedRegionWorkspace W n jStar (y.regs 23) (y.regs 25)
      rw [hy23, hy25]
      refine ⟨?_, ?_, hHMod.trans hModOut, hOutE.trans hLayout⟩
      · exact (Nat.le_succ H).trans ((Nat.le_add_right (twoPathRoot H) _).trans (Nat.le_add_right _ _))
      · simpa only [emitPathGeometryWords, truncationBlocks, Nat.add_assoc] using
          hGeomEnd.trans (hModE.trans hLayout)
    obtain ⟨hArray, hMasks⟩ := prepRegionArrayGeometry_of_decoded (x := y.comap twoServerBank) T p hWorkspace
      (hy27.symm ▸ hData.sharedFits) (hy27.trans hData.sharedWord)
      (hy26.trans (decodedPathOfLabel_geometry T.construction T.valid p.1).2.1.symm)
      (hy23.symm ▸ hGeom)
    let weight := fun i => terminalWeightFormula (J - jStar) path i 1
    refine ⟨hArray, weight, ⟨hMasks, ?_⟩, canonicalTerminalMultiplier T p.1⟩
    intro i
    change y.mem (y.regs 25 + i.val) = _
    rw [hy25]
    exact hWeights i

/-- All preprocessing buffers fit within a fixed multiple of the input and padded output. -/
theorem prepRegionWorkspaceEnd_le {W n jStar : ℕ} (hW : 0 < W) (hn : 2 ≤ n) :
    prepRegionWorkspaceEnd W n jStar ≤
      10 * (n + TwoBuild.paddedLength (firstTreeStage n) jStar) := by
  let D := payloadLength false n jStar
  have hdb := RamKit.packed_word_count_le hW n
  have hout := RamKit.packed_word_count_le hW D
  have hregion : prepRegionBits n jStar ≤ D := prepRegionBits_le_payload n jStar
  rw [← prepPayloadLength_eq_padded]
  change 3 + RamKit.packedWordCount W n + 1 + RamKit.packedWordCount W D +
    6 * prepRegionBits n jStar ≤ 10 * (n + D)
  omega

/-- Address admission fits the decoder and the entire workspace at the actual padded size. -/
theorem eventually_prepRegionWorkspace_bounded (jStar : ℕ) (hjStar : 1 ≤ jStar) :
    ∃ N, 2 ≤ N ∧ ∀ n ≥ N, ∀ W L,
      10 * (n + TwoBuild.paddedLength (firstTreeStage n) jStar) ≤ L →
      n + L ≤ 2 ^ W →
      RegionWorkspace W n jStar ∧ prepRegionWorkspaceEnd W n jStar ≤ L ∧
      stageFieldDegree (firstTreeStage n) < W ∧ lagrangeWidth (firstTreeStage n) < W ∧
      Fits W (scannedPairs (firstTreeStage n) jStar) ∧
      twoTerminalWeightsEnd (prepScratchBase W n jStar) (firstTreeStage n) jStar ≤
        prepRegionArrayBase W n jStar := by
  obtain ⟨Nstage, hStage⟩ := Filter.eventually_atTop.mp
    (DepirT.tendsto_firstTreeStage.eventually_ge_atTop (jStar + 2))
  obtain ⟨Ndecoder, hDecoder⟩ := Filter.eventually_atTop.mp
    (eventually_twoPrepDecoder_before_array jStar (20 * (2 ^ jStar) ^ 2) 2)
  let N := max (max 2 (2 ^ terminalTableSize jStar)) (max Nstage Ndecoder)
  refine ⟨N, by dsimp [N]; omega, ?_⟩
  intro n hn W L haddr hadmit
  have hn2 : 2 ≤ n := by dsimp [N] at hn; omega
  have hroot : jStar + 2 ≤ firstTreeStage n := hStage n (by dsimp [N] at hn; omega)
  have hW : 0 < W := by
    by_contra! h
    have hzero : W = 0 := by omega
    rw [hzero, pow_zero] at hadmit
    omega
  let D := payloadLength false n jStar
  have hDL : D ≤ L := by
    rw [← prepPayloadLength_eq_padded] at haddr
    change 10 * (n + D) ≤ L at haddr
    omega
  have hD : Fits W D := RAddr.fits_of_address_admission hadmit (by omega)
  have hWidth := logWidth_five_le_of_padded_length_fits hn2 hjStar (by omega) hD
  obtain ⟨hdegree, hposition⟩ := prepDecoder_width hn2 hWidth
  have hConst : terminalTableSize jStar ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by decide) (by dsimp [N] at hn; omega)
  have hTable : terminalTableSize jStar ≤ W := by unfold logWidth at hWidth; omega
  have hEnd : prepRegionWorkspaceEnd W n jStar ≤ L :=
    (prepRegionWorkspaceEnd_le hW hn2).trans haddr
  have hScan : Fits W (scannedPairs (firstTreeStage n) jStar) := by
    apply hD.of_le
    change scannedPairs (firstTreeStage n) jStar ≤ payloadLength false n jStar
    rw [prepPayloadLength_eq_padded]
    exact (Nat.le_mul_of_pos_right _ (regionBits_pos _ _)).trans (scannedPairs_mul_regionBits_le _ _)
  have hLayout := twoTerminalWeightsEnd_le_array (show jStar ≤ firstTreeStage n by omega)
    (hDecoder n (by dsimp [N] at hn; omega) W)
  refine ⟨⟨by unfold logWidth at hWidth; omega, hposition.le, hTable, ?_, hD,
    RAddr.fits_of_address_admission hadmit (by omega)⟩, hEnd, hdegree, hposition, hScan, hLayout⟩
  exact Nat.pow_le_pow_right two_pos (by omega : 2 ≤ firstTreeStage n - jStar)

end DesignPIR.Lib.RTwoTime
