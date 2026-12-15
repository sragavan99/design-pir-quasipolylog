import DesignPIR.Lib.TwoServers.WidePairDecode
import DesignPIR.Lib.TwoServers.WideTerminalWeights
import DesignPIR.Lib.TwoServers.WideDecodedRegion
import DesignPIR.Lib.TwoServers.PrepTerminalBounds

/-! # Decode each canonical two-server preprocessing candidate -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM Summaries SummariesAlt

/-- Invalid pair codes are left zero. A valid pair supplies the geometry, compact
shared word and every terminal multiplier needed by the table builders. -/
def wideRegionDecodeCode (jStar : ℕ) : Code Basis.standard 160 :=
  .seq (widePairDecodeCode jStar) <|
    .branch (.eq 4 5) (wideTerminalWeightsCode jStar) (.op (.copy 4 4))

def wideRegionDecodeSteps (n jStar : ℕ) : ℕ :=
  let J := firstTreeStage n
  let depth := J - jStar
  readPathBudget jStar depth + emitPathGeometryBudget jStar depth +
    (modulusTableTime (stageFieldDegree J) + terminalWeightArrayBudget jStar depth +
      pairCoordinateSteps J + 500)

private theorem cast_stageProjection {j k : ℕ} (h : j = k) :
    cast (congrArg (fun m => StageField m →ₗ[F2] F2) h) (stageProjection j) =
      stageProjection k := by subst k; rfl

/-- In each block the arithmetic multiplier is for the original path's canonical functional. -/
theorem canonicalTerminalMultiplier {J jStar : ℕ} (T : TwoBuild.Truncation J jStar)
    (η : Fin T.labels.count) (i : Fin (truncationBlocks J jStar)) (v : StageField jStar) :
    T.data.functional η i v = stageProjection jStar
      (terminalWeightFormula (J - jStar) (T.construction.label η).val i 1 * v) := by
  have hm := (T.matchesData η i).1
  have hc := cast_stageProjection T.construction.stage_eq.symm
  rw [hc] at hm
  have h := terminalWeightFormula_eq (J - jStar) T.valid.1 (T.construction.label η).val i
    (1 : StageField (jStar + (J - jStar)))
  have hOne : (stageProjection (jStar + (J - jStar))).comp (LinearMap.mulLeft F2 (1 :
      StageField (jStar + (J - jStar)))) = stageProjection (jStar + (J - jStar)) := by
    ext q
    simp
  rw [hOne] at h
  exact congrArg (fun (f : StageField jStar →ₗ[F2] F2) => f v) (hm.trans h.symm)

private theorem twoTerminalWeightsEnd_le_array {n jStar W : ℕ} (hj : jStar ≤ firstTreeStage n)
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
theorem wideRegionDecodeCode_spec {W n jStar : ℕ} (hjStar : 1 ≤ jStar)
    (hj : jStar < firstTreeStage n) (T : TwoBuild.Truncation (firstTreeStage n) jStar)
    (b : Fin 2) (db : Bits n)
    (hwidth : lagrangeWidth (firstTreeStage n) < W) (hdegree : stageFieldDegree (firstTreeStage n) < W)
    (hscan : Fits W (scannedPairs (firstTreeStage n) jStar))
    (hw : RegionWorkspace W n jStar)
    (hLayout : twoTerminalWeightsEnd (prepScratchBase W n jStar) (firstTreeStage n) jStar ≤
      prepRegionArrayBase W n jStar) :
    WideRegionDecodeSpec twoServerBank W (wideRegionDecodeSteps n jStar) hjStar hj T db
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
    widePairDecodeCode_execBounded hjStar hj T k hField hwidth hscan (he.of_le hModE) hModE
      hx.index_eq hInput.saved.scratch_eq hInput.saved.stage_eq hx.increment_eq hInput.saved.blocks_eq
      hInput.saved.shared_eq
  have haOne : a.regs 5 = 1 := (haRegs 5 (by decide) (by decide)).trans hx.increment_eq
  cases hp : pairAt (canonicalPairIndex hjStar hj T) k with
  | none =>
    rw [hp] at haReady
    have hbad : ¬ (Cond.eq (4 : Fin 160) 5).Holds a := by
      rw [Cond.holds_eq, haReady, haOne]
      decide
    have hSkip : ExecWithin W (.op (.copy 4 4) : Code Basis.standard 160) a a 1 := by
      have hh : a.set 4 (a.regs 4) = a := by ext i <;> simp [Data.set]
      simpa only [hh] using (Exec.copy (w := W) (B := Basis.standard) (d := 4) (s := 4) (x := a)).within
    obtain ⟨haR, haI, hP⟩ := hFrame haMem haRegs
    refine ⟨a, ?_, haR, haI, hP, ?_⟩
    · exact (ha.toExecWithin.seq (ExecWithin.branch_neg hbad hSkip)).mono <|
        (Nat.add_le_add_left (by unfold wideTerminalWeightsSteps; omega) _).trans (widePrepDecode_steps_le n jStar)
    · exact haReady
  | some p =>
    rw [hp] at haReady
    obtain ⟨hFlag, hData⟩ := haReady
    have hGood : (Cond.eq (4 : Fin 160) 5).Holds a := by rw [Cond.holds_eq, hFlag, haOne]
    let path := (T.construction.label p.1).val
    have hShape := geometryWorkspace_decodedPathOfTrace T.valid.1 path (T.construction.label p.1).property
    obtain ⟨y, hy, hy25, hWeights, hyMem, hyRegs⟩ :=
      wideTerminalWeightsCode_execWithin T.valid.1 T.usesNodes path hj.le hwidth.le hdegree he
        haOne ((haRegs 11 (by decide) (by decide)).trans hInput.saved.stage_eq)
        ((haRegs 14 (by decide) (by decide)).trans hInput.saved.blocks_eq)
        hData.geometry hData.path hData.pathSpan hData.preorder hShape
    obtain ⟨hyR, hyI, hyP⟩ := hFrame
      (fun m hm => (hyMem m (hm.trans_le hHMod)).trans (haMem m hm))
      (fun r hr h4 => (hyRegs r (by omega) (by rintro rfl; omega)).trans (haRegs r hr h4))
    refine ⟨y, (ha.toExecWithin.seq (ExecWithin.branch_pos hGood hy)).mono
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

/-- A single 160-register decoder runs at every admitted word width and eventually fits
its entire workspace in the region allocation. -/
theorem canonicalWideRegionDecode (truncation : Legacy.Statements.prop_truncation)
    (jStar : ℕ) (hjStar : 1 ≤ jStar) :
    ∃ n₀, CanonicalWideRegionDecode twoServerBank truncation jStar hjStar
      (wideRegionDecodeCode jStar) (fun n => wideRegionDecodeSteps n jStar) (prepRegionWidth jStar) n₀ := by
  obtain ⟨N, _, hN⟩ := eventually_prepDecoderWorkspace jStar (20 * (2 ^ jStar) ^ 2) 2 hjStar
  refine ⟨N, fun n hn hj W hW b db => ?_⟩
  obtain ⟨_, _, hscan, hw, hdegree, hwidth, hLayout⟩ := hN n hn hW
  exact wideRegionDecodeCode_spec hjStar hj _ b db hwidth hdegree (hscan.of_le (le_max_right _ _)) hw
    (twoTerminalWeightsEnd_le_array hj.le hLayout)

end DesignPIR.Lib.TwoServers
