import DesignPIR.Defs.TimingLayouts
import DesignPIR.Lib.TreeServers.OnlineProbe
import DesignPIR.Lib.TwoServers.SummaryOffset

/-! Read a leaf bit from the packed common database without word alignment. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit TreeBuild TreeServers

private def commonStoredOffsetCode : Code Basis.standard 11 :=
  .seq (.op (.bin .mul 6 1 2)) <|
  .seq (.op (.bin .add 6 6 3)) (.op (.bin .add 6 6 5))

private def storedReadBank : Fin 9 → Fin 11 := ![0, 1, 2, 6, 3, 4, 7, 8, 9]

/-- Registers 0–3 hold the packed table base, the component slot, the region size and the
summary index. Register 5 holds the leaf's bit offset in the common string, which can fall at
any bit of a word. Register 10 is the decoding coefficient and register 4 returns the weighted bit. -/
def commonStoredWeightedProbeCode : Code Basis.standard 11 :=
  .seq commonStoredOffsetCode <|
  .seq ((readBitCode 5 0 3 6 7 8 : Code Basis.standard 9).rename storedReadBank)
    (.op (.bin .mul 4 4 10))

private theorem common_stored_offset_exec {W L C R start : ℕ} {x : Data 11} (slot : Fin C) (offset : Fin R)
    (hslot : x.regs 1 = slot.val) (hsize : x.regs 2 = R) (hoff : x.regs 3 = offset.val)
    (hstart : x.regs 5 = start)
    (hfit : Fits W (start + (finProdFinEquiv (slot, offset)).val)) :
    ∃ y, ExecBounded W L commonStoredOffsetCode x y 3 ∧
      y.regs 6 = start + (finProdFinEquiv (slot, offset)).val ∧
      y.regs 0 = x.regs 0 ∧ y.regs 10 = x.regs 10 ∧ y.mem = x.mem := by
  have hval : (finProdFinEquiv (slot, offset)).val = slot.val * R + offset.val := by
    change offset.val + R * slot.val = _
    ac_rfl
  have hlocal := hfit.of_le (Nat.le_add_left (finProdFinEquiv (slot, offset)).val start)
  have hmul := hlocal.of_le (show slot.val * R ≤ _ by rw [hval]; exact Nat.le_add_right _ _)
  have hoffset := hfit.of_le (show slot.val * R + offset.val + start ≤ _ by rw [hval, Nat.add_comm])
  obtain ⟨y, he, hpost⟩ : ∃ y, Exec W commonStoredOffsetCode x y 3 ∧
      y.regs 6 = start + (finProdFinEquiv (slot, offset)).val ∧
      y.regs 0 = x.regs 0 ∧ y.regs 10 = x.regs 10 ∧ y.mem = x.mem := by
    unfold commonStoredOffsetCode
    wram_exec [hslot, hsize, hoff, hstart, hval, hmul, hlocal, hoffset]
    wram_simp [hslot, hsize, hoff, hstart, hval, Nat.add_comm start]
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by decide) he.within, hpost⟩

private theorem f2_val_mul : ∀ a b : F2, (a * b).val = a.val * b.val := by decide

/-- An in-range leaf component and summary select one bit of the packed common string.
The machine reads the word containing that bit and preserves the input memory. -/
theorem common_stored_weighted_probe_execBounded {W L C R base start total : ℕ} {x : Data 11}
    (slot : Fin C) (offset : Fin R) (stored : Bits total) (weight : F2)
    (hIndex : start + (finProdFinEquiv (slot, offset)).val < total)
    (hW : 0 < W) (hbase : x.regs 0 = base) (hslot : x.regs 1 = slot.val)
    (hsize : x.regs 2 = R) (hoff : x.regs 3 = offset.val) (hweight : x.regs 10 = weight.val)
    (hstart : x.regs 5 = start) (hFit : Fits W total)
    (hAddr : Fits W (base + packedWordCount W total))
    (hL : base + packedWordCount W total ≤ L)
    (hmem : Block.HoldsList base (pack W stored) x.mem) :
    ∃ y, ExecBounded W L commonStoredWeightedProbeCode x y 12 ∧
      y.regs 4 = (weight * stored ⟨start + (finProdFinEquiv (slot, offset)).val, hIndex⟩).val ∧ y.mem = x.mem := by
  let i : Fin total := ⟨start + (finProdFinEquiv (slot, offset)).val, hIndex⟩
  have hif := hFit.of_le i.isLt.le
  obtain ⟨u, hu, huIdx, huBase, huWeight, huMem⟩ := common_stored_offset_exec (L := L) slot offset hslot hsize hoff hstart hif
  let t := u.comap storedReadBank
  have hi : t.regs 3 = i.val := huIdx
  have hb : t.regs 0 = base := huBase.trans hbase
  have hp : Block.HoldsList (t.regs 0) (pack W stored) t.mem := by
    rw [hb]
    exact huMem.symm ▸ hmem
  have hdiv := div_lt_pack_length hW stored i
  have hdiv' : i.val / W < packedWordCount W total := by
    simpa only [length_pack hW] using hdiv
  have hreadFit : Fits W (t.regs 0 + i.val / W) := by rw [hb]; exact hAddr.of_le (by omega)
  have hbelow : t.regs 0 + t.regs 3 / W < L := by rw [hb, hi]; omega
  have hw : Fits W (t.mem (t.regs 0 + t.regs 3 / W)) := by
    rw [hi, hp.get _ hdiv]
    exact pack_fits _ (List.getElem_mem hdiv)
  obtain ⟨z, hz, hzVal, _, _, hzMem, _⟩ := read_bit_code_exec_of_pack (x := t)
    (dst := 5) (base := 0) (index := 3) (width := 6) (addr := 7) (offset := 8)
    (by decide) hW i hi hif hp hreadFit
  obtain ⟨y', _, _, hy'⟩ := readBit9_execBounded t hW (hi.symm ▸ hif)
    (by rwa [hi]) hw hbelow
  obtain ⟨rfl, rfl⟩ := hz.unique hy'.toExec
  obtain ⟨v, hv, ⟨hvBit, hvMem⟩, hvFrame⟩ :=
    TreeMain.execBounded_rename_post (show storedReadBank.Injective by decide)
      (Q := fun s => s.regs 5 = (stored i).val ∧ s.mem = t.mem)
      ⟨z, hy'.within, hzVal, hzMem⟩
  have hvWeight : v.regs 10 = weight.val :=
    (hvFrame 10 (by decide)).trans (huWeight.trans hweight)
  change v.regs 4 = (stored i).val at hvBit
  let y := v.set 4 (weight * stored i).val
  have hm : BinOp.mul.eval (v.regs 4) (v.regs 10) = (weight * stored i).val := by
    rw [hvBit, hvWeight, f2_val_mul, Nat.mul_comm]; rfl
  have hvFit : Fits W ((weight * stored i).val) := (fits_one hW.ne').of_le
    (Nat.le_of_lt_succ (ZMod.val_lt _))
  have hlast : ExecBounded W L (.op (.bin .mul 4 4 10)) v y 1 := by
    dsimp only [y]
    rw [← hm]
    exact ExecBounded.bin (hm.symm ▸ hvFit)
  exact ⟨y, hu.seq (hv.seq hlast), by simp [y, Data.set, i], hvMem.trans huMem⟩

private def commonOnlineReaderBank : Fin 11 → Fin 18 := Fin.castAdd 7
private def highSummaryBank : Fin 9 → Fin 18 := ![11, 12, 13, 3, 14, 15, 16, 17, 9]

/-- Run the high-first summary scan, then read the leaf bit at its offset in the packed common
database. The leaf bit offset in register 5 is independent of word alignment. -/
def commonPackedOnlineProbeCode : Code Basis.standard 18 :=
  .seq (TwoServers.summaryOffsetCode.rename highSummaryBank)
    (commonStoredWeightedProbeCode.rename commonOnlineReaderBank)

/-- The summary fold and translated read together return the weighted bit of the specified leaf.
The only accesses are to the summary words and the packed word containing the selected bit. -/
theorem common_packed_online_probe_execBounded {W L C d μ base summaryBase start total : ℕ}
    {x : Data 18} (slot : Fin C) (h : Fin d → Bits μ) (stored : Bits total) (weight : F2)
    (hIndex : start + timingTabulationIndex slot.val h < total)
    (hW : 0 < W) (hd : 0 < d) (hbase : x.regs 0 = base) (hslot : x.regs 1 = slot.val)
    (hsize : x.regs 2 = 2 ^ (d * μ)) (hstart : x.regs 5 = start)
    (hweight : x.regs 10 = weight.val)
    (hSummaryBase : x.regs 11 = summaryBase) (hCount : x.regs 12 = d) (hWidth : x.regs 13 = μ)
    (hFit : Fits W total) (hRegion : Fits W (2 ^ (d * μ)))
    (hAddr : Fits W (base + packedWordCount W total)) (hL : base + packedWordCount W total ≤ L)
    (hSummaryFit : Fits W (summaryBase + d)) (hSummaryL : summaryBase + d ≤ L)
    (hmem : Block.HoldsList base (pack W stored) x.mem)
    (hsummary : ∀ ν : Fin d, x.mem (summaryBase + ν.val) = (leafSummaryCode (h ν)).val) :
    ∃ y, ExecBounded W L commonPackedOnlineProbeCode x y (9 * d + 19) ∧
      y.regs 4 = (weight * stored ⟨start + timingTabulationIndex slot.val h, hIndex⟩).val ∧
      y.mem = x.mem := by
  let offset := TwoBuild.summaryTupleCode d μ h
  have hOffset : offset.val = timingSummaryOffset h := by
    rw [TwoBuild.summaryTupleCode_val, timingSummaryOffset]
    apply Finset.sum_congr rfl
    intro ν _
    rw [TwoBuild.bitCode_val, timingBitValue]
  have hAddressVal : start + (finProdFinEquiv (slot, offset)).val =
      start + timingTabulationIndex slot.val h := by
    change start + (offset.val + 2 ^ (d * μ) * slot.val) =
      start + (slot.val * 2 ^ (d * μ) + timingSummaryOffset h)
    rw [hOffset]
    ac_rfl
  have hIndex' : start + (finProdFinEquiv (slot, offset)).val < total := hAddressVal.symm ▸ hIndex
  have hAddress : (⟨start + (finProdFinEquiv (slot, offset)).val, hIndex'⟩ : Fin total) =
      ⟨start + timingTabulationIndex slot.val h, hIndex⟩ := Fin.ext hAddressVal
  have hWords (ν : Fin d) : x.mem (summaryBase + ν.val) = (TwoBuild.bitCode (h ν)).val := by
    rw [hsummary, leafSummaryCode_val, TwoBuild.bitCode_val]
  obtain ⟨a, ha, ⟨haOffset, haMem⟩, haFrame⟩ :=
    TreeMain.execBounded_rename_post (x := x) (show highSummaryBank.Injective by decide)
      (Q := fun s : Data 9 => s.regs 3 = offset.val ∧ s.mem = x.mem)
      (TwoServers.summaryOffsetCode_execBounded hW hd hSummaryFit hSummaryL hRegion
        hSummaryBase hCount hWidth h (show ∀ ν : Fin d,
          (x.comap highSummaryBank).mem (summaryBase + ν.val) = (TwoBuild.bitCode (h ν)).val from hWords))
  have haBase : a.regs 0 = base := (haFrame 0 (by decide)).trans hbase
  have haSlot : a.regs 1 = slot.val := (haFrame 1 (by decide)).trans hslot
  have haSize : a.regs 2 = 2 ^ (d * μ) := (haFrame 2 (by decide)).trans hsize
  have haStart : a.regs 5 = start := (haFrame 5 (by decide)).trans hstart
  have haWeight : a.regs 10 = weight.val := (haFrame 10 (by decide)).trans hweight
  have haPack : Block.HoldsList base (pack W stored) (a.comap commonOnlineReaderBank).mem :=
    haMem.symm ▸ hmem
  obtain ⟨y, hy, ⟨hyBit, hyMem⟩, _⟩ := TreeMain.execBounded_rename_post (x := a)
    (Fin.castAdd_injective 11 7)
    (Q := fun s : Data 11 => s.regs 4 = (weight * stored
      ⟨start + (finProdFinEquiv (slot, offset)).val, hIndex'⟩).val ∧ s.mem = a.mem)
    (common_stored_weighted_probe_execBounded slot offset stored weight hIndex' hW
      haBase haSlot haSize haOffset haWeight haStart hFit hAddr hL haPack)
  rw [hAddress] at hyBit
  exact ⟨y, (ha.seq hy).mono (by omega), hyBit, hyMem.trans haMem⟩

end DesignPIR.Lib.RTreeTime
