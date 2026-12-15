import DesignPIR.Lib.TwoServers.PrepDecodedRegion
import DesignPIR.Lib.RTwoTime.PrepRegionArray
import DesignPIR.Lib.RTwoTime.PrepRegionFactors
import CslibFrontier.Computability.WordRAM.BoundedExec

/-! Build the two canonical preprocessing tables with address certificates. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM DesignPIR.WordRAM TwoServers Tables RamKit

private theorem prepInput_database_holds {W n jStar : ℕ} {b : Fin 2} {db : Bits n} {x : Data 64}
    (hW : 0 < W) (hI : PrepInputInvariant W n jStar ([n, b.val] ++ pack W db) x) :
    Block.HoldsList 3 (pack W db) x.mem := by
  have hpack := Data.init_realizes_append (r := 64) [n, b.val] (pack W db) []
  rw [List.append_nil] at hpack
  intro i
  change x.mem (3 + i.val) = _
  rw [hI.readOnly (3 + i.val) ?_]
  · exact hpack i
  · unfold prepOutputHeader
    apply Nat.add_lt_add_left
    exact (RamKit.length_pack hW db) ▸ i.isLt

set_option maxHeartbeats 1000000 in
/-- The mathematical geometry and weight data suffice for the checked table generators
and the exact argument layout consumed by partial summation. -/
theorem prepDecodedTablesCode_bounded {W L n jStar : ℕ}
    (hjStar : 1 ≤ jStar) (hJ : jStar < firstTreeStage n)
    (T : TwoBuild.Truncation (firstTreeStage n) jStar)
    (db : Bits n) (b : Fin 2) (hw : RegionWorkspace W n jStar) (hn : Fits W n)
    (hL : prepRegionWorkspaceEnd W n jStar ≤ L)
    (k : Fin (scannedPairs (firstTreeStage n) jStar)) (x : Data 64)
    (hx : ContributionRegs k.val (scannedPairs (firstTreeStage n) jStar) (prepOutputBase W n) x)
    (hxI : PrepInputInvariant W n jStar ([n, b.val] ++ pack W db) x)
    (hxp : Block.HoldsList (prepOutputBase W n) (pack W (canonicalStoragePrefix hjStar hJ T db k.val)) x.mem)
    (hready : match pairAt (canonicalPairIndex hjStar hJ T) k with
      | none => x.regs 4 = 0
      | some p => x.regs 4 = 1 ∧ DecodedRegionData T W p x) :
    ∃ y, ExecBounded W L (prepDecodedTablesCode jStar) x y (prepDecodedRegionSteps n jStar 0) ∧
      ContributionRegs k.val (scannedPairs (firstTreeStage n) jStar) (prepOutputBase W n) y ∧
      PrepInputInvariant W n jStar ([n, b.val] ++ pack W db) y ∧
      Block.HoldsList (prepOutputBase W n) (pack W (canonicalStoragePrefix hjStar hJ T db k.val)) y.mem ∧
      match pairAt (canonicalPairIndex hjStar hJ T) k with
      | none => y.regs 4 = 0
      | some p => y.regs 4 = 1 ∧ PreparedTables W hjStar hJ T db k p y ∧
          RegionTabulateRegisters W n jStar (y.comap prepTabulateBank) := by
  have hW : 0 < W := by have := hw.width_ge; omega
  cases hpair : pairAt (canonicalPairIndex hjStar hJ T) k with
  | none =>
    rw [hpair] at hready
    have hbad : ¬ (Cond.eq (4 : Fin 64) 5).Holds x := by
      simp [Cond.holds_eq, hready, hx.increment_eq]
    have hskip : Exec W (.op (.copy 4 4) : Code Basis.standard 64) x x 1 := by
      have h : x.set 4 (x.regs 4) = x := by ext i <;> simp [Data.set]
      simpa only [h] using (Exec.copy (w := W) (B := Basis.standard) (d := 4) (s := 4) (x := x))
    have hSkipBound := ExecBoundedExact.of_exec_regOnly (L := L) (by decide) hskip
    exact ⟨x, (ExecBounded.branch_neg hbad hSkipBound.within).mono (by
      unfold prepDecodedRegionSteps
      omega), hx, hxI, hxp, hready⟩
  | some p =>
    rw [hpair] at hready
    obtain ⟨hflag, hGeom, ζ, hData, hζ⟩ := hready
    have hgood : (Cond.eq (4 : Fin 64) 5).Holds x := by
      rw [Cond.holds_eq, hflag, hx.increment_eq]
    obtain ⟨a, ha, haTable, haFrame, haMem⟩ :=
      prepRegionArrayCode_execBounded T db p hw hxI.saved hn (prepInput_database_holds hW hxI) hGeom hL
    have haS : PrepRegisters W n jStar a := hxI.saved.of_frame fun r _ hr => haFrame r (by omega)
    have haBefore (z : ℕ) (hz : z < prepRegionArrayBase W n jStar) : a.mem z = x.mem z :=
      haMem z (fun ho => (not_lt_of_ge ho.1) hz)
    have ha23 := haFrame 23 (by decide)
    have ha25 := haFrame 25 (by decide)
    have haSpace : DecodedRegionWorkspace W n jStar (a.regs 23) (a.regs 25) := by
      rw [ha23, ha25]; exact hGeom.workspace
    have haData : PrepTerminalData jStar _ ζ (T.labels.path p.1).terminalAnswerSet a := by
      constructor
      · intro ν
        rw [ha23, haBefore _ ?_, hData.masksAt]
        exact (Nat.add_lt_add_left ν.isLt _).trans_le
          ((Nat.le_add_right _ _).trans hGeom.workspace.geometry_end)
      · intro ν
        rw [ha25, haBefore _ ?_, hData.weightsAt]
        exact (Nat.add_lt_add_left ν.isLt _).trans_le hGeom.workspace.weights_end
    obtain ⟨f, hf, hfTable, hfFrame, hfMem⟩ := prepRegionFactorsCode_execBounded hw haS haSpace haData hL
    have hfS : PrepRegisters W n jStar f := haS.of_frame fun r _ hr => hfFrame r (by omega)
    have hfIndex : f.regs 0 = k.val :=
      (hfFrame 0 (by decide)).trans ((haFrame 0 (by decide)).trans hx.index_eq)
    obtain ⟨y, hy, hyRegs, hyIndex, hyMem, hyFrame⟩ := prepTableLayoutCode_exec k.isLt hfIndex hfS hw
    have hregs (r : Fin 64) (hr : r.val < 32) (h24 : r ≠ 24) : y.regs r = x.regs r :=
      (hyFrame r hr h24).trans ((hfFrame r hr).trans (haFrame r hr))
    have hbase : y.regs 2 = prepOutputBase W n := (hregs 2 (by decide) (by decide)).trans hx.base_eq
    have hbelow (z : ℕ) (hz : z < prepRegionArrayBase W n jStar) : y.mem z = x.mem z := by
      rw [hyMem, hfMem _ ?_, haBefore _ hz]
      exact hz.trans_le (by unfold prepRegionArrayBase prepRegionFactorBase; omega)
    have hprefix : Block.HoldsList (prepOutputBase W n)
        (pack W (canonicalStoragePrefix hjStar hJ T db k.val)) y.mem := by
      intro i
      have hi : i.val < RamKit.packedWordCount W (payloadLength false n jStar) := by
        have hLen := RamKit.length_pack hW (canonicalStoragePrefix hjStar hJ T db k.val)
        have hit : i.val < (pack W (canonicalStoragePrefix hjStar hJ T db k.val)).length := i.isLt
        exact hit.trans_le (le_of_eq (hLen.trans (congrArg _
          (prepPayloadLength_eq_padded n jStar).symm)))
      change y.mem (prepOutputBase W n + i.val) = _
      rw [hbelow _ ?_]
      · exact hxp i
      · unfold prepRegionArrayBase prepScratchBase
        omega
    have haTable' : PackedTableAt W (y.comap prepTabulateBank) (prepRegionArrayBase W n jStar)
        (regionTablesHigh (TwoBuild.summaries T) p (DepirTwo.extendDatabase (TwoBuild.record n) db)
          TwoBuild.bitCode).1 := by
      intro i hi
      rw [RamKit.length_pack hW] at hi
      have hcap := (RamKit.packed_word_count_le hW _).trans (prepRegion_arrayBits_le n jStar)
      change y.mem (prepRegionArrayBase W n jStar + i) = _
      rw [hyMem, hfMem _ ?_]
      · exact haTable i (by rwa [RamKit.length_pack hW])
      · unfold prepRegionArrayBase prepRegionFactorBase
        omega
    have hfTable' := fun ν => hfTable ν
    let A := (regionTablesHigh (TwoBuild.summaries T) p (DepirTwo.extendDatabase (TwoBuild.record n) db)
      TwoBuild.bitCode).1
    let Φ := terminalFactorTables jStar ζ (T.labels.path p.1).terminalAnswerSet
    have hphi : ∀ ν, PackedTableAt W (y.comap prepTabulateBank)
        (prepRegionFactorBase W n jStar + ν.val * tableWords W
          (2 ^ summaryLength jStar 2 * 2 ^ lagrangeWidth jStar)) (Φ ν) := by
      intro ν i hi
      change y.mem _ = _
      rw [hyMem]
      exact hfTable' ν i hi
    have htab := hw.tabulateCall (tables := (A, Φ)) hyRegs haTable' hphi
    have hdst := hw.regionTabulateDestination k.isLt hprefix
    have hAfter : prepScratchBase W n jStar ≤ prepRegionArrayBase W n jStar := Nat.le_add_right _ _
    refine ⟨y, ?_, ⟨(hregs 0 (by decide) (by decide)).trans hx.index_eq,
      (hregs 1 (by decide) (by decide)).trans hx.limit_eq, hbase,
      (hregs 5 (by decide) (by decide)).trans hx.increment_eq⟩, ?_, hprefix,
      (hregs 4 (by decide) (by decide)).trans hflag, ?_, hyRegs⟩
    · have ha' : ExecBounded W L (prepRegionArrayCode jStar) x a (prepRegionArrayUniformSteps n jStar) :=
        ha.mono (prepRegionArraySteps_le_uniform hW)
      have hLayout := ExecBoundedExact.of_exec_regOnly (L := L) (by unfold prepTableLayoutCode; trivial) hy
      apply (ExecBounded.branch_pos hgood (ha'.seq (hf.seq hLayout.within))).mono
      unfold prepDecodedRegionSteps
      omega
    · refine ⟨hxI.saved.of_frame (fun r _ hr => hregs r (by omega) (by rintro rfl; omega)), ?_⟩
      intro z hz
      rw [hbelow _ ?_]
      · exact hxI.readOnly z hz
      · exact hz.trans_le ((Nat.le_succ _).trans ((Nat.le_add_right _ _).trans hAfter))
    · refine ⟨prepRegionArrayBase W n jStar, prepRegionFactorBase W n jStar,
        prepRegionTemporary W n jStar, prepRegionTabulateScratch W n jStar, (A, Φ),
        hyIndex, Nat.le_add_right _ _, Nat.le_add_right _ _, htab, ?_,
        factorTables_eq_canonicalRegion T db p ζ hζ⟩
      rw [hbase, hyIndex]
      exact hdst

end DesignPIR.Lib.RTwoTime
