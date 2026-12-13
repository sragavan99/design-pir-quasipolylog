import DesignPIR.Lib.TwoServers.CanonicalRegions
import DesignPIR.Lib.RamKit.PackedLayout
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! # Read a bit from the region selected by the current pair code -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM

private def storedIndexCode (jStar : ℕ) : Code Basis.standard 9 :=
  .seq (.op (.const 5 (summaryLength jStar 2))) <|
  .seq (.op (Op.bin .mul 5 1 5)) <|
  .seq (.op (.const 6 1)) <|
  .seq (.op (Op.bin .shiftLeft 5 6 5)) <|
  .seq (.op (Op.bin .mul 5 0 5)) <|
  .op (Op.bin .add 5 5 2)

/-- Slots 0–3 are pair code, terminal block count, summary offset, and stored-string base.
Slot 4 returns the stored bit. Slots 5–8 are scratch. -/
def storedReadCode (jStar : ℕ) : Code Basis.standard 9 :=
  .seq (storedIndexCode jStar) (RamKit.readBitCode 4 3 5 6 7 8)

/-- Multiplication by the logical region length followed by a packed read takes fourteen
steps, independently of the machine word width. -/
theorem storedReadCode_execBounded {W L jStar len : ℕ} {x : Data 9} {stored : Bits len}
    (hW : 0 < W) (hd : 1 ≤ x.regs 1)
    (hcount : Fits W (2 ^ (x.regs 1 * summaryLength jStar 2)))
    (hlen : Fits W len) (hbase : Fits W (x.regs 3 + RamKit.packedWordCount W len))
    (hpack : Block.HoldsList (x.regs 3) (pack W stored) x.mem)
    (i : Fin len) (hi : i.val = x.regs 0 * 2 ^ (x.regs 1 * summaryLength jStar 2) + x.regs 2)
    (hbelow : x.regs 3 + RamKit.packedWordCount W len ≤ L) :
    ∃ y, ExecBounded W L (storedReadCode jStar) x y 14 ∧ y.regs 4 = (stored i).val ∧
      y.mem = x.mem ∧ ∀ r : Fin 9, r.val < 4 → y.regs r = x.regs r := by
  let exponent := x.regs 1 * summaryLength jStar 2
  let count := 2 ^ exponent
  have he : Fits W exponent := hcount.of_le Nat.lt_two_pow_self.le
  have hmu : Fits W (summaryLength jStar 2) :=
    he.of_le (Nat.le_mul_of_pos_left _ (by omega))
  have h1 : Fits W 1 := fits_one hW.ne'
  have hist : Fits W i.val := hlen.of_le i.isLt.le
  have hprod : Fits W (x.regs 0 * count) := hist.of_le (by rw [hi]; exact Nat.le_add_right _ _)
  have hiword := RamKit.div_lt_pack_length hW stored i
  rw [RamKit.length_pack hW] at hiword
  have haddress : Fits W (x.regs 3 + i.val / W) := hbase.of_le (by omega)
  have hprep : ∃ z, Exec W (storedIndexCode jStar) x z 6 ∧ z.regs 5 = i.val ∧
      z.mem = x.mem ∧ ∀ r : Fin 9, r.val < 4 → z.regs r = x.regs r := by
    have ht : Fits W (x.regs 0 * count + x.regs 2) := hi ▸ hist
    unfold storedIndexCode
    wram_exec [h1, hmu, he, hcount, hprod, ht, Nat.shiftLeft_eq, one_mul]
    refine ⟨?_, rfl, ?_⟩
    · simpa [Data.set, count, exponent] using hi.symm
    · intro r h
      have h5 : r ≠ 5 := by rintro rfl; contradiction
      have h6 : r ≠ 6 := by rintro rfl; contradiction
      simp [Data.set, h5, h6]
  obtain ⟨z, hz, hi', hmem, hf⟩ := hprep
  have hzbase := hf 3 (by decide)
  obtain ⟨y, hy, hout, hybase, _, hymem, hyf⟩ := RamKit.read_bit_code_execBounded_of_pack
    (L := L) (x := z) (dst := 4) (base := 3) (index := 5) (width := 6) (addr := 7) (offset := 8)
    (by decide) hW i hi' hist (by rwa [hzbase, hmem]) (by rwa [hzbase])
    (by rw [hzbase]; omega)
  have hz' : ExecBounded W L (storedIndexCode jStar) x z 6 :=
    ExecBounded.of_execWithin_regOnly (by simp [storedIndexCode, IsRegOnlyCode, IsRegOnlyOp, Op.bin]) hz.within
  refine ⟨y, hz'.seq hy, hout, hymem.trans hmem, fun r hr => ?_⟩
  by_cases hr3 : r = 3
  · subst r
    exact hybase.trans hzbase
  · have hne (s : Fin 9) (hs : 4 ≤ s.val) : r ≠ s := by rintro rfl; omega
    exact (hyf r (hne _ (by decide)) hr3 (hne _ (by decide)) (hne _ (by decide))
      (hne _ (by decide)) (hne _ (by decide))).trans (hf r hr)

/-- Multiplication by the logical region length followed by a packed read takes fourteen
steps, independently of the machine word width. -/
theorem storedReadCode_exec {W jStar len : ℕ} {x : Data 9} {stored : Bits len}
    (hW : 0 < W) (hd : 1 ≤ x.regs 1)
    (hcount : Fits W (2 ^ (x.regs 1 * summaryLength jStar 2)))
    (hlen : Fits W len) (hbase : Fits W (x.regs 3 + RamKit.packedWordCount W len))
    (hpack : Block.HoldsList (x.regs 3) (pack W stored) x.mem)
    (i : Fin len) (hi : i.val = x.regs 0 * 2 ^ (x.regs 1 * summaryLength jStar 2) + x.regs 2) :
    ∃ y, Exec W (storedReadCode jStar) x y 14 ∧ y.regs 4 = (stored i).val ∧
      y.mem = x.mem ∧ ∀ r : Fin 9, r.val < 4 → y.regs r = x.regs r := by
  let exponent := x.regs 1 * summaryLength jStar 2
  let count := 2 ^ exponent
  have he : Fits W exponent := hcount.of_le Nat.lt_two_pow_self.le
  have hmu : Fits W (summaryLength jStar 2) :=
    he.of_le (Nat.le_mul_of_pos_left _ (by omega))
  have h1 : Fits W 1 := fits_one hW.ne'
  have hist : Fits W i.val := hlen.of_le i.isLt.le
  have hprod : Fits W (x.regs 0 * count) := hist.of_le (by rw [hi]; exact Nat.le_add_right _ _)
  have haddress : Fits W (x.regs 3 + i.val / W) := by
    have h := RamKit.div_lt_pack_length hW stored i
    rw [RamKit.length_pack hW] at h
    exact hbase.of_le (by omega)
  have hprep : ∃ z, Exec W (storedIndexCode jStar) x z 6 ∧ z.regs 5 = i.val ∧
      z.mem = x.mem ∧ ∀ r : Fin 9, r.val < 4 → z.regs r = x.regs r := by
    have ht : Fits W (x.regs 0 * count + x.regs 2) := hi ▸ hist
    unfold storedIndexCode
    wram_exec [h1, hmu, he, hcount, hprod, ht, Nat.shiftLeft_eq, one_mul]
    refine ⟨?_, rfl, ?_⟩
    · simpa [Data.set, count, exponent] using hi.symm
    · intro r h
      have h5 : r ≠ 5 := by rintro rfl; contradiction
      have h6 : r ≠ 6 := by rintro rfl; contradiction
      simp [Data.set, h5, h6]
  obtain ⟨z, hz, hi', hmem, hf⟩ := hprep
  have hzbase := hf 3 (by decide)
  obtain ⟨y, hy, hout, hybase, _, hymem, hyf⟩ := RamKit.read_bit_code_exec_of_pack
    (x := z) (dst := 4) (base := 3) (index := 5) (width := 6) (addr := 7) (offset := 8)
    (by decide) hW i hi' hist (by rwa [hzbase, hmem]) (by rwa [hzbase])
  refine ⟨y, hz.seq hy, hout, hymem.trans hmem, fun r hr => ?_⟩
  by_cases hr3 : r = 3
  · subst r
    exact hybase.trans hzbase
  · have hne (s : Fin 9) (hs : 4 ≤ s.val) : r ≠ s := by rintro rfl; omega
    exact (hyf r (hne _ (by decide)) hr3 (hne _ (by decide)) (hne _ (by decide))
      (hne _ (by decide)) (hne _ (by decide))).trans (hf r hr)

end DesignPIR.Lib.TwoServers
