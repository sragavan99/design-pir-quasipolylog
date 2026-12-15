import DesignPIR.Lib.RTables.Segments
import DesignPIR.Lib.TreeMain.BoundedCalls
import DesignPIR.Lib.TwoServers.PrepRegionArray

/-! # Bounded execution of the packed region input builder -/

namespace DesignPIR.Lib.RTwoTime

set_option autoImplicit false

open Cslib.WordRAM DesignPIR.WordRAM RamKit Summaries Tables TwoServers

open private regionArrayScanCode regionArrayStartScanCode regionArrayReadCode regionArrayWriteCode
  regionArrayScanAllCode regionArrayEntryCode regionArrayClearSetupCode regionArrayPrepareCode
  regionArrayClearCode regionArrayReadBank regionArrayWriteBank regionArraySetupCode
  regionArrayDepositBank regionArrayPrepare_preserves
  ScanPreserved RegionLoopPreserves regionArrayScan_preserves regionArrayStartScan_preserves
  regionArrayRead_preserves regionArrayEntry_preserves regionArrayClear_preserves
  from DesignPIR.Lib.TwoServers.RegionArray

open private readBitCore writeBitCore from DesignPIR.Lib.RamKit.Packed

attribute [local simp] RTables.segmentAddresses RTables.segmentData RTables.stepData_bin
  RTables.stepData_const RTables.stepData_copy RTables.stepData_load RTables.stepData_store
  RTables.stepData_width RTables.boundedAccess_bin RTables.boundedAccess_const
  RTables.boundedAccess_copy RTables.boundedAccess_load RTables.boundedAccess_store
  RTables.boundedAccess_width Data.set_regs_self Data.set_regs_of_ne

private theorem packedWordIndex_lt {W length i : ℕ} (hW : 0 < W) (hi : i < length) :
    i / W < packedWordCount W length :=
  (div_lt_pack_length hW (0 : Bits length) ⟨i, hi⟩).trans_le (length_pack hW _).le

private theorem scanAddresses {W L : ℕ} {x : Data 32} (h : x.regs 18 + x.regs 14 ≤ L) :
    RTables.Checks W L regionArrayScanAllCode x
      (fun y => ∀ j, ScanPreserved j → y.regs j = x.regs j) := by
  unfold regionArrayScanAllCode
  have hs : RTables.Checks W L regionArrayStartScanCode x
      (fun y => ∀ j, ScanPreserved j → y.regs j = x.regs j) := by
    intro y m he
    exact ⟨.of_exec_regOnly (by decide) he,
      fun _ hj => he.regs_eq (regionArrayStartScan_preserves hj)⟩
  refine hs.seq fun y hy => RTables.Checks.loop (P := fun z =>
    ∀ j, ScanPreserved j → z.regs j = x.regs j) ?_ hy
  intro z hz hk w m he
  have hk' : z.regs 15 < z.regs 14 := hk
  have ha : z.regs 18 + z.regs 15 < L := by
    have hle := Nat.add_lt_add_left hk' (z.regs 18)
    rw [hz 18 (by decide), hz 14 (by decide)] at hle
    rw [hz 18 (by decide)]
    exact hle.trans_le h
  have hb : ExecBoundedExact W L regionArrayScanCode z w m := by
    unfold regionArrayScanCode at he ⊢
    cases he with
    | @seq _ _ _ mid _ _ _ hadd hrest =>
      obtain ⟨hadd', hmid⟩ := (RTables.Checks.segment_state (W := W) (L := L)
        (c := .op (.bin .add 20 18 15)) (x := z) (by trivial)) _ _ hadd
      cases hrest with
      | seq hload hfinish =>
        have hl : (Op.load (B := Basis.standard) 21 20).BoundedAccess L mid := by
          rw [hmid]
          simpa [BinOp.eval] using ha
        cases hload with
        | op ho => exact .seq hadd' (.seq (.op hl ho) (.of_exec_regOnly (by decide) hfinish))
  exact ⟨hb,
    fun j hj => (he.regs_eq (regionArrayScan_preserves hj)).trans (hz j hj)⟩

private theorem readAddresses {W L : ℕ} {x : Data 32} (hW : 0 < W)
    (hend : x.regs 0 + packedWordCount W (x.regs 6) ≤ L) :
    RTables.segmentAddresses W L regionArrayReadCode x := by
  simp only [regionArrayReadCode, RTables.segmentAddresses]
  split
  · split
    · rename_i hi
      have ha : x.regs 0 + x.regs 11 / W < L :=
        (Nat.add_lt_add_left (packedWordIndex_lt hW (Cond.holds_lt.mp hi)) _).trans_le hend
      simp only [regionArrayReadBank, readBitCode, readBitCore, Code.rename, Op.rename_width,
        Op.rename_bin]
      simpa (disch := decide) [Op.rename, BinOp.eval] using ha
    · trivial
  · trivial

private theorem writeAddresses {W L : ℕ} {x : Data 32} (ha : x.regs 8 + x.regs 10 / W < L) :
    RTables.segmentAddresses W L regionArrayWriteCode x := by
  simp only [regionArrayWriteCode, regionArrayWriteBank, writeBitCode, writeBitCore,
    Code.rename, Op.rename_width, Op.rename_bin]
  simpa (disch := decide) [Op.rename, BinOp.eval] using ha

private structure ArrayAddresses (W L : ℕ) (x : Data 32) : Prop where
  database : x.regs 0 + packedWordCount W (x.regs 6) ≤ L
  geometry : x.regs 18 + x.regs 14 ≤ L
  output : x.regs 8 + packedWordCount W (x.regs 9) ≤ L

private theorem entryAddresses {W L : ℕ} {x : Data 32} (hW : 0 < W)
    (h : ArrayAddresses W L x) (hi : x.regs 10 < x.regs 9) :
    RTables.Checks W L regionArrayEntryCode x (ArrayAddresses W L) := by
  have hs : RTables.Checks W L regionArrayEntryCode x (fun _ => True) := by
    unfold regionArrayEntryCode
    refine (scanAddresses h.geometry).seq fun s hs => ?_
    have hdb : s.regs 0 + packedWordCount W (s.regs 6) ≤ L := by
      rw [hs 0 (by decide), hs 6 (by decide)]
      exact h.database
    refine (RTables.Checks.segment (Q := fun _ => True) (readAddresses hW hdb) trivial).frame.seq
      fun t ht => ?_
    have ha : t.regs 8 + t.regs 10 / W < L := by
      rw [ht.2 8 (regionArrayRead_preserves (by decide)), hs 8 (by decide),
        ht.2 10 (regionArrayRead_preserves (by decide)), hs 10 (by decide)]
      exact (Nat.add_lt_add_left (packedWordIndex_lt hW hi) _).trans_le h.output
    refine (RTables.Checks.segment (Q := fun _ => True) (writeAddresses ha) trivial).seq
      fun _ _ => RTables.Checks.segment (by trivial) trivial
  refine hs.frame.mono fun y hy => ⟨?_, ?_, ?_⟩
  · rw [hy.2 0 (regionArrayEntry_preserves (by decide)), hy.2 6 (regionArrayEntry_preserves (by decide))]
    exact h.database
  · rw [hy.2 18 (regionArrayEntry_preserves (by decide)), hy.2 14 (regionArrayEntry_preserves (by decide))]
    exact h.geometry
  · rw [hy.2 8 (regionArrayEntry_preserves (by decide)), hy.2 9 (regionArrayEntry_preserves (by decide))]
    exact h.output

private theorem clearAddresses {W L : ℕ} {x : Data 32} (hW : 0 < W)
    (hcount : Fits W (x.regs 9)) (hend : x.regs 8 + packedWordCount W (x.regs 9) ≤ L) :
    RTables.Checks W L regionArrayClearCode x
      (fun z => ∀ j, ScanPreserved j → z.regs j = x.regs j) := by
  obtain ⟨s, hs, hs20, _, _, hsregs⟩ :=
    packed_word_count_code_exec_within (dst := 20) (len := 9) (width := 21) (rem := 22)
      (scratch := 23) (by decide) hW hcount
  have hs8 := hsregs 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hc : RTables.Checks W L regionArrayClearCode x (fun _ => True) := by
    unfold regionArrayClearCode regionArrayClearSetupCode
    have hsetup : RTables.Checks W L (Code.seq
        (packedWordCountCode 20 9 21 22 23)
        (.seq (.op (.bin .add 20 8 20)) (.op (.copy 21 8)))) x (fun z => z.regs 20 ≤ L) := by
      refine (RTables.Checks.of_bounded (ExecBounded.of_execWithin_regOnly (by decide) hs)
        (show s = s from rfl)).seq fun t ht => ?_
      subst t
      refine RTables.Checks.segment (by trivial) ?_
      simpa (disch := decide) [BinOp.eval, hs8, hs20] using hend
    refine hsetup.seq fun t ht => ?_
    unfold zeroFill
    exact (RTables.Checks.loop (P := fun z => z.regs 20 ≤ L)
      (fun y hy hi => RTables.Checks.segment (by simpa using (Cond.holds_lt.mp hi).trans_le hy)
        (by simpa (disch := decide) using hy)) ht).mono (fun _ _ => trivial)
  exact hc.frame.mono (fun _ hz _ hj => hz.2 _ (regionArrayClear_preserves hj))

private theorem prepareAddresses {W L : ℕ} {x : Data 32} :
    RTables.Checks W L regionArrayPrepareCode x (fun z =>
      z.regs 18 = x.regs 3 + x.regs 4 ∧ z.regs 14 = x.regs 4 * x.regs 5 ∧
      ∀ j : Fin 32, j.val ≤ 9 → z.regs j = x.regs j) := by
  have hp : RTables.Checks W L regionArrayPrepareCode x (fun z =>
      z.regs 18 = x.regs 3 + x.regs 4 ∧ z.regs 14 = x.regs 4 * x.regs 5) := by
    unfold regionArrayPrepareCode
    have hd : RTables.Checks W L (depositMaskCode.rename regionArrayDepositBank) x
        (fun z => z.regs 3 = x.regs 3 ∧ z.regs 4 = x.regs 4 ∧ z.regs 5 = x.regs 5) := by
      intro z m he
      exact ⟨.of_exec_regOnly (by decide) he, he.regs_eq (by decide),
        he.regs_eq (by decide), he.regs_eq (by decide)⟩
    refine hd.seq fun z hz => RTables.Checks.segment (by trivial) ?_
    simp (disch := decide) [regionArraySetupCode, BinOp.eval, hz.1, hz.2.1, hz.2.2]
  exact hp.frame.mono fun _ hy => ⟨hy.1.1, hy.1.2,
    fun _ hj => hy.2 _ (regionArrayPrepare_preserves hj)⟩

private theorem regionArrayCode_addresses {W L : ℕ} {x : Data 32}
    (hW : 0 < W) (hcount : Fits W (x.regs 9))
    (hdb : x.regs 0 + packedWordCount W (x.regs 6) ≤ L)
    (hgeom : x.regs 3 + x.regs 4 + x.regs 4 * x.regs 5 ≤ L)
    (hout : x.regs 8 + packedWordCount W (x.regs 9) ≤ L) :
    RTables.Checks W L regionArrayCode x (fun _ => True) := by
  unfold regionArrayCode
  refine prepareAddresses.seq fun z ⟨hz18, hz14, hzregs⟩ => ?_
  have hout' : z.regs 8 + packedWordCount W (z.regs 9) ≤ L := by
    rw [hzregs 8 (by decide), hzregs 9 (by decide)]
    exact hout
  refine (clearAddresses hW (by rwa [hzregs 9 (by decide)]) hout').seq fun t ht => ?_
  have hstart : ArrayAddresses W L t := by
    constructor
    · rw [ht 0 (by decide), ht 6 (by decide), hzregs 0 (by decide), hzregs 6 (by decide)]
      exact hdb
    · rwa [ht 18 (by decide), ht 14 (by decide), hz18, hz14]
    · rwa [ht 8 (by decide), ht 9 (by decide)]
  exact (RTables.Checks.loop (fun _ ha hi => entryAddresses hW ha (Cond.holds_lt.mp hi))
    hstart).mono (fun _ _ => trivial)

/-- The array builder stays below the given database, geometry, and output frontier. -/
theorem regionArrayCode_execBounded {W L : ℕ} {x : Data 32} {database : Bits (x.regs 6)}
    (h : RegionArrayBounds W x) (hdb : Block.HoldsList (x.regs 0) (pack W database) x.mem)
    (hdbEnd : x.regs 0 + packedWordCount W (x.regs 6) ≤ L)
    (hgeometryEnd : x.regs 3 + x.regs 4 + x.regs 4 * x.regs 5 ≤ L)
    (houtputEnd : x.regs 8 + packedWordCount W (x.regs 9) ≤ L) :
    ∃ y, ExecBounded W L regionArrayCode x y
        (12 * x.regs 7 + 4 * packedWordCount W (x.regs 9) +
          x.regs 9 * (26 * (x.regs 4 * x.regs 5) + 31) + 27) ∧
      Block.HoldsList (x.regs 8) (pack W (regionArrayBits x database)) y.mem ∧
      (∀ a, ¬(Block.mk (x.regs 8) (packedWordCount W (x.regs 9))).Owns a → y.mem a = x.mem a) ∧
      ∀ j : Fin 32, j.val ≤ 9 → y.regs j = x.regs j := by
  obtain ⟨y, he, hpost⟩ := regionArrayCode_execWithin h hdb
  exact ⟨y, (regionArrayCode_addresses h.wordWidth h.entryCountFit hdbEnd hgeometryEnd houtputEnd).at_execWithin he, hpost⟩

open private prepRegionArraySetupCode prepRegionArraySetupCode_exec prepRegionArrayLocal_execWithin
  prepRegionArrayBank_injective from DesignPIR.Lib.TwoServers.PrepRegionArray

/-- Prepare the canonical packed array using only addresses below the region workspace endpoint. -/
theorem prepRegionArrayCode_execBounded {W L n jStar : ℕ} {x : Data 64}
    (T : TwoBuild.Truncation (firstTreeStage n) jStar)
    (db : Bits n) (p : TabulationPair F2 T.labels)
    (h : RegionWorkspace W n jStar) (hr : PrepRegisters W n jStar x) (hn : Fits W n)
    (hdb : Block.HoldsList 3 (pack W db) x.mem) (hg : PrepRegionArrayGeometry W x p)
    (hL : prepRegionWorkspaceEnd W n jStar ≤ L) :
    ∃ y, ExecBounded W L (prepRegionArrayCode jStar) x y (prepRegionArraySteps W n jStar) ∧
      PackedTableAt W y (prepRegionArrayBase W n jStar)
        (regionTablesHigh (TwoBuild.summaries T) p (DepirTwo.extendDatabase (TwoBuild.record n) db)
          TwoBuild.bitCode).1 ∧
      (∀ r : Fin 64, r.val < 32 → y.regs r = x.regs r) ∧
      (∀ a, ¬(Block.mk (prepRegionArrayBase W n jStar)
        (packedWordCount W ((2 ^ lagrangeWidth jStar) ^ truncationBlocks (firstTreeStage n) jStar))).Owns a →
          y.mem a = x.mem a) := by
  obtain ⟨z, hz, hzRegs, hzFrame⟩ := prepRegionArraySetupCode_exec h hr
  have hW : 0 < W := Nat.zero_lt_of_lt h.width_ge
  let B := prepRegionBits n jStar
  let count := (2 ^ lagrangeWidth jStar) ^ truncationBlocks (firstTreeStage n) jStar
  have hcount : count ≤ B := prepRegion_arrayBits_le n jStar
  have hwords : packedWordCount W count ≤ count := packed_word_count_le hW count
  have hdbEnd : 3 + packedWordCount W n ≤ prepScratchBase W n jStar := by
    change _ ≤ 3 + packedWordCount W n + 1 + packedWordCount W (payloadLength false n jStar)
    omega
  have harrayEnd : prepRegionArrayBase W n jStar + packedWordCount W count ≤
      prepRegionWorkspaceEnd W n jStar := by
    change prepScratchBase W n jStar + B + packedWordCount W count ≤
      prepScratchBase W n jStar + 6 * B
    omega
  have hcountFit : Fits W count :=
    h.padded_fits.of_le (hcount.trans (prepRegionBits_le_payload n jStar))
  obtain ⟨u, hu, huPost⟩ := prepRegionArrayLocal_execWithin T db p h hn hdb hg hzRegs
  obtain ⟨hzDbBase, _, _, hzGeo, hzBlocks, hzWidth, hzDbLength, _, hzOut, hzCount, _⟩ := hzRegs
  have huBound : ExecBounded W L regionArrayCode (z.comap prepRegionArrayBank) u
      (prepRegionArraySteps W n jStar - 14) := by
    refine (regionArrayCode_addresses hW ?_ ?_ ?_ ?_).at_execWithin hu
    · rwa [hzCount]
    · rw [hzDbBase, hzDbLength]
      exact hdbEnd.trans ((Nat.le_add_right _ _).trans (RegionWorkspace.array_base_le_end.trans hL))
    · rw [hzGeo, hzBlocks, hzWidth]
      exact hg.workspace.geometry_end.trans (RegionWorkspace.array_base_le_end.trans hL)
    · rw [hzOut, hzCount]
      exact harrayEnd.trans hL
  obtain ⟨y, he, ⟨hy, hm⟩, hyFrame⟩ := TreeMain.execBounded_rename_post
    (x := z) (Q := fun v => PackedTableAt W v (prepRegionArrayBase W n jStar)
      (regionTablesHigh (TwoBuild.summaries T) p (DepirTwo.extendDatabase (TwoBuild.record n) db)
        TwoBuild.bitCode).1 ∧
      ∀ a, ¬(Block.mk (prepRegionArrayBase W n jStar) (packedWordCount W count)).Owns a →
        v.mem a = x.mem a)
    prepRegionArrayBank_injective ⟨u, huBound, huPost⟩
  have hzBound : ExecBounded W L (prepRegionArraySetupCode jStar) x z 14 :=
    ExecBounded.of_execWithin_regOnly
      (by simp [prepRegionArraySetupCode, IsRegOnlyCode, IsRegOnlyOp, Op.bin]) hz.within
  refine ⟨y, (hzBound.seq he).mono ?_, hy, ?_, hm⟩
  · dsimp only [prepRegionArraySteps]
    omega
  · intro r hlow
    exact (hyFrame r (fun k hk => by
      have heq := congrArg Fin.val hk
      change 32 + k.val = r.val at heq
      omega)).trans (hzFrame r hlow)

end DesignPIR.Lib.RTwoTime
