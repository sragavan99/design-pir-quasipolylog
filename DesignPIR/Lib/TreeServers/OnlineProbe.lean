import DesignPIR.Lib.TreeBuild.Leaf
import DesignPIR.Lib.TreeMain.BoundedCalls
import DesignPIR.Lib.TreeServers.RecordScan
import DesignPIR.Lib.TreeServers.RecordEncoding

/-! Read the frozen stored table with a least-significant-first summary tuple. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM RamKit TreeBuild

/-- The summary offset supplied by the online decoder is the packed tuple of blocks. -/
theorem packed_summary_offset {d μ : ℕ} (h : Fin d → Bits μ) :
    (recordCode leafSummaryCode h).val = (leafSummaryTupleCode h).val := by
  rw [record_code_val, leafSummaryTupleCode_val]
  simp only [← pow_mul]

private def storedOffsetCode : Code Basis.standard 11 :=
  .seq (.op (.bin .mul 6 1 2)) (.op (.bin .add 6 6 3))

private def storedReadBank : Fin 9 → Fin 11 := ![0, 1, 2, 6, 3, 4, 7, 8, 9]

/-- Registers 0–3 are the packed table base, component slot, region size and summary
offset. Slot 10 is the decoding coefficient. Slot 4 returns the weighted table bit. -/
def storedWeightedProbeCode : Code Basis.standard 11 :=
  .seq storedOffsetCode <|
  .seq ((readBitCode 5 0 3 6 7 8 : Code Basis.standard 9).rename storedReadBank)
    (.op (.bin .mul 4 4 10))

private theorem stored_offset_exec {W L C R : ℕ} {x : Data 11} (slot : Fin C) (offset : Fin R)
    (hslot : x.regs 1 = slot.val) (hsize : x.regs 2 = R) (hoff : x.regs 3 = offset.val)
    (hfit : Fits W ((finProdFinEquiv (slot, offset)).val)) :
    ∃ y, ExecBounded W L storedOffsetCode x y 2 ∧
      y.regs 6 = (finProdFinEquiv (slot, offset)).val ∧
      y.regs 0 = x.regs 0 ∧ y.regs 10 = x.regs 10 ∧ y.mem = x.mem := by
  have hval : (finProdFinEquiv (slot, offset)).val = slot.val * R + offset.val := by
    change offset.val + R * slot.val = _
    ac_rfl
  have hmul := hfit.of_le (show slot.val * R ≤ _ by rw [hval]; exact Nat.le_add_right _ _)
  obtain ⟨y, he, hpost⟩ : ∃ y, Exec W storedOffsetCode x y 2 ∧
      y.regs 6 = (finProdFinEquiv (slot, offset)).val ∧
      y.regs 0 = x.regs 0 ∧ y.regs 10 = x.regs 10 ∧ y.mem = x.mem := by
    unfold storedOffsetCode
    wram_exec [hslot, hsize, hoff, hval, hmul, hfit]
    wram_simp [hslot, hsize, hoff, hval]
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by decide) he.within, hpost⟩

private theorem f2_val_mul : ∀ a b : F2, (a * b).val = a.val * b.val := by decide

/-- Check the weighted probe at an in-range leaf component and summary offset.
The machine reads one packed stored word and preserves the whole memory. -/
theorem stored_weighted_probe_execBounded {W L C R base : ℕ} {x : Data 11}
    (slot : Fin C) (offset : Fin R) (stored : Bits (C * R)) (weight : F2)
    (hW : 0 < W) (hbase : x.regs 0 = base) (hslot : x.regs 1 = slot.val)
    (hsize : x.regs 2 = R) (hoff : x.regs 3 = offset.val) (hweight : x.regs 10 = weight.val)
    (hFit : Fits W (C * R)) (hAddr : Fits W (base + packedWordCount W (C * R)))
    (hL : base + packedWordCount W (C * R) ≤ L)
    (hmem : Block.HoldsList base (pack W stored) x.mem) :
    ∃ y, ExecBounded W L storedWeightedProbeCode x y 11 ∧
      y.regs 4 = (weight * stored (finProdFinEquiv (slot, offset))).val ∧ y.mem = x.mem := by
  let i := finProdFinEquiv (slot, offset)
  have hif := hFit.of_le i.isLt.le
  obtain ⟨u, hu, huIdx, huBase, huWeight, huMem⟩ := stored_offset_exec (L := L) slot offset hslot hsize hoff hif
  let t := u.comap storedReadBank
  have hi : t.regs 3 = i.val := huIdx
  have hb : t.regs 0 = base := huBase.trans hbase
  have hp : Block.HoldsList (t.regs 0) (pack W stored) t.mem := by
    rw [hb]
    exact huMem.symm ▸ hmem
  have hdiv := div_lt_pack_length hW stored i
  have hdiv' : i.val / W < packedWordCount W (C * R) := by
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

/-- At a used component, the offset arithmetic agrees with the canonical leaf address. -/
theorem stored_weighted_probe_exec_leaf {Alphabet X I O : Type} [Fintype Alphabet]
    {W L j jStar e q a C base : ℕ} {stage : DepirStageData j jStar} {x : Data 11}
    (layout : LeafLayout Alphabet X I O e q a C stage)
    (p : I × TabulationPair Alphabet stage.labels)
    (h : Fin (truncationBlocks j jStar) → Bits (summaryLength jStar (Fintype.card Alphabet)))
    (stored : Bits (C * 2 ^ (truncationBlocks j jStar * summaryLength jStar (Fintype.card Alphabet))))
    (weight : F2) (hW : 0 < W) (hbase : x.regs 0 = base)
    (hslot : x.regs 1 = (layout.componentCoord p).val)
    (hsize : x.regs 2 = 2 ^ (truncationBlocks j jStar * summaryLength jStar (Fintype.card Alphabet)))
    (hoff : x.regs 3 = (recordCode leafSummaryCode h).val) (hweight : x.regs 10 = weight.val)
    (hFit : Fits W (C * 2 ^ (truncationBlocks j jStar * summaryLength jStar (Fintype.card Alphabet))))
    (hAddr : Fits W (base + packedWordCount W
      (C * 2 ^ (truncationBlocks j jStar * summaryLength jStar (Fintype.card Alphabet)))))
    (hL : base + packedWordCount W
      (C * 2 ^ (truncationBlocks j jStar * summaryLength jStar (Fintype.card Alphabet))) ≤ L)
    (hmem : Block.HoldsList base (pack W stored) x.mem) :
    ∃ y, ExecBounded W L storedWeightedProbeCode x y 11 ∧
      y.regs 4 = (weight * stored (leafAddress layout (p.1, p.2, h))).val ∧ y.mem = x.mem := by
  rw [leafAddress_apply]
  exact stored_weighted_probe_execBounded (layout.componentCoord p) (leafSummaryTupleCode h) stored weight
    hW hbase hslot hsize (hoff.trans (packed_summary_offset h)) hweight hFit hAddr hL hmem

end DesignPIR.Lib.TreeServers
