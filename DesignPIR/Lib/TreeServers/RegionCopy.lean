import DesignPIR.Lib.RamKit.PackedUpdate
import CslibFrontier.Computability.WordRAM.CountingLoop

/-! Copy a word-aligned packed tabulation into a region of a packed stored string. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM
open RamKit

/-- The machine bounds and separate source and destination footprints for a packed copy. -/
structure PackedRegionBounds (W srcBase dstBase dstBitOffset bitCount : ℕ)
    (mem : ℕ → ℕ) : Prop where
  countFits : Fits W bitCount
  indexFits : ∀ i < bitCount, Fits W (dstBitOffset + i)
  srcAddressFits : ∀ i < bitCount, Fits W (srcBase + i / W)
  dstAddressFits : ∀ i < bitCount, Fits W (dstBase + (dstBitOffset + i) / W)
  srcWordFits : ∀ i < bitCount, Fits W (mem (srcBase + i / W))
  dstWordFits : ∀ i < bitCount, Fits W (mem (dstBase + (dstBitOffset + i) / W))
  disjoint : ∀ i < bitCount, ∀ j < bitCount, srcBase + i / W ≠ dstBase + (dstBitOffset + j) / W

/-- The copy installs the source bits at the destination offset, with both bit and word frames. -/
structure PackedRegionCopied (W srcBase dstBase dstBitOffset bitCount : ℕ)
    (before after : ℕ → ℕ) : Prop where
  copied : ∀ i < bitCount,
    readBit W dstBase (dstBitOffset + i) after = readBit W srcBase i before
  bitsOutside : ∀ i, ¬ (dstBitOffset ≤ i ∧ i < dstBitOffset + bitCount) →
    readBit W dstBase i after = readBit W dstBase i before
  wordsOutside : ∀ a, (∀ i < bitCount, a ≠ dstBase + (dstBitOffset + i) / W) →
    after a = before a
  wordFits : ∀ a, Fits W (before a) → Fits W (after a)

/-- Replace the destination bits in the selected interval by the source bits. -/
def overwritePackedRegion {length bitCount : ℕ} (dst : Bits length) (dstBitOffset : ℕ)
    (src : Bits bitCount) : Bits length := fun i =>
  if hi : dstBitOffset ≤ i.val ∧ i.val < dstBitOffset + bitCount then
    src ⟨i.val - dstBitOffset, by omega⟩
  else dst i

/-- Decode a logical bit of the destination after copying a packed source string. -/
theorem PackedRegionCopied.read_of_pack {W srcBase dstBase dstBitOffset length bitCount : ℕ}
    {before after : ℕ → ℕ} {src : Bits bitCount} {dst : Bits length}
    (hW : 0 < W) (h : PackedRegionCopied W srcBase dstBase dstBitOffset bitCount before after)
    (hsrc : Block.HoldsList srcBase (pack W src) before)
    (hdst : Block.HoldsList dstBase (pack W dst) before) (i : Fin length) :
    readBit W dstBase i.val after = (overwritePackedRegion dst dstBitOffset src i).val := by
  unfold overwritePackedRegion
  split_ifs with hi
  · have hidx : dstBitOffset + (i.val - dstBitOffset) = i.val := by omega
    have hb := h.copied (i.val - dstBitOffset) (by omega)
    rw [hidx] at hb
    exact hb.trans (read_bit_of_pack hW hsrc ⟨i.val - dstBitOffset, by omega⟩)
  · exact (h.bitsOutside i.val hi).trans (read_bit_of_pack hW hdst i)

/-- Copying a packed source into a contained region gives the packed replacement string.
The destination's final partial word keeps its zero padding. -/
theorem PackedRegionCopied.holds_pack {W srcBase dstBase dstBitOffset length bitCount : ℕ}
    {before after : ℕ → ℕ} {src : Bits bitCount} {dst : Bits length}
    (hW : 0 < W) (h : PackedRegionCopied W srcBase dstBase dstBitOffset bitCount before after)
    (hsrc : Block.HoldsList srcBase (pack W src) before)
    (hdst : Block.HoldsList dstBase (pack W dst) before)
    (hlen : dstBitOffset + bitCount ≤ length) :
    Block.HoldsList dstBase (pack W (overwritePackedRegion dst dstBitOffset src)) after := by
  have hpacklen : (pack W (overwritePackedRegion dst dstBitOffset src)).length =
      (pack W dst).length := by rw [length_pack hW, length_pack hW]
  apply holds_pack_of_read_bit hW
  · intro k hk
    rw [hpacklen] at hk
    apply h.wordFits
    rw [hdst.get k hk]
    exact pack_fits dst (List.getElem_mem hk)
  · exact h.read_of_pack hW hsrc hdst
  · intro k hk j hj hpad
    rw [hpacklen] at hk
    rw [h.bitsOutside (k * W + j) (by omega)]
    exact read_bit_padding_of_pack hW hdst k j hk hj hpad

private def copyBitBody : Code Basis.standard 13 :=
  .seq (.op (.bin .add 6 2 4)) <|
  .seq (readBitCode 7 0 4 8 9 10) <|
  .seq (writeBitCode 1 6 7 8 9 10 11 12) <|
  .op (.bin .add 4 4 5)

private def copyPackedRegionCore : Code Basis.standard 13 :=
  .seq (.op (.const 4 0)) <|
  .seq (.op (.const 5 1)) <|
  .loop (.lt 4 3) copyBitBody

/-- Copy a packed region using an injectively renamed register bank. The first four
slots are the source base, destination base, destination bit offset and number of bits. -/
def copyPackedRegionCode {r : ℕ} (bank : Fin 13 → Fin r) : Code Basis.standard r :=
  copyPackedRegionCore.rename bank

private theorem PackedRegionCopied.zero (W srcBase dstBase dstBitOffset : ℕ) (mem : ℕ → ℕ) :
    PackedRegionCopied W srcBase dstBase dstBitOffset 0 mem mem :=
  ⟨fun i hi => (Nat.not_lt_zero i hi).elim, fun _ _ => rfl, fun _ _ => rfl, fun _ h => h⟩

private theorem PackedRegionCopied.step {W srcBase dstBase dstBitOffset i : ℕ}
    {before mem : ℕ → ℕ} (hW : 0 < W)
    (h : PackedRegionCopied W srcBase dstBase dstBitOffset i before mem) :
    PackedRegionCopied W srcBase dstBase dstBitOffset (i + 1) before
      (writeBit W dstBase (dstBitOffset + i) mem (readBit W srcBase i before)) := by
  have hbit := read_bit_lt W srcBase i before
  constructor
  · intro k hk
    by_cases hki : k = i
    · subst k
      exact read_bit_write_bit_same mem hbit
    · rw [read_bit_write_bit_other mem (by omega : dstBitOffset + i ≠ dstBitOffset + k) hbit]
      exact h.copied k (by omega)
  · intro k hk
    rw [read_bit_write_bit_other mem (by omega : dstBitOffset + i ≠ k) hbit]
    exact h.bitsOutside k (by omega)
  · intro a ha
    rw [write_bit_outside_word mem (ha i (Nat.lt_succ_self i))]
    exact h.wordsOutside a (fun j hj => ha j (by omega))
  · intro a ha
    exact write_bit_fits_at mem hW (h.wordFits a ha) hbit

private structure CopyInvariant (W : ℕ) (x : Data 13) (i : ℕ) (y : Data 13) : Prop where
  srcReg : y.regs 0 = x.regs 0
  dstReg : y.regs 1 = x.regs 1
  offsetReg : y.regs 2 = x.regs 2
  limitReg : y.regs 3 = x.regs 3
  oneReg : y.regs 5 = 1
  copied : PackedRegionCopied W (x.regs 0) (x.regs 1) (x.regs 2) i x.mem y.mem

private theorem copyBitBody_exec {W : ℕ} {x y : Data 13} (hW : 0 < W)
    (bounds : PackedRegionBounds W (x.regs 0) (x.regs 1) (x.regs 2) (x.regs 3) x.mem)
    (hy : CopyInvariant W x (y.regs 4) y) (hi : y.regs 4 < x.regs 3) :
    ∃ z, ExecWithin W copyBitBody y z 22 ∧
      CopyInvariant W x (y.regs 4 + 1) z ∧ z.regs 4 = y.regs 4 + 1 := by
  let i := y.regs 4
  have hiFit : Fits W i := bounds.countFits.of_le (Nat.le_of_lt hi)
  have hiNext : Fits W (i + 1) := bounds.countFits.of_le hi
  have hsrcMem : y.mem (x.regs 0 + i / W) = x.mem (x.regs 0 + i / W) :=
    hy.copied.wordsOutside _ (fun j hj => bounds.disjoint i hi j (hj.trans hi))
  let a := y.set 6 (y.regs 2 + i)
  have hadd : Exec W (.op (.bin .add 6 2 4)) y a 1 := Exec.bin (by
    change Fits W (y.regs 2 + i)
    rw [hy.offsetReg]
    exact bounds.indexFits i hi)
  have ha0 : a.regs 0 = x.regs 0 := by wram_simp [a, hy.srcReg]
  have ha4 : a.regs 4 = i := by wram_simp [a, i]
  have ha6 : a.regs 6 = x.regs 2 + i := by wram_simp [a, hy.offsetReg]
  obtain ⟨b, hread, hb7, hb0, hb4, hbmem, hbframe⟩ :=
    read_bit_code_exec (x := a) (dst := 7) (base := 0) (index := 4)
      (width := 8) (addr := 9) (offset := 10) (by decide) hW
      (ha4.symm ▸ hiFit)
      (by rw [ha0, ha4]; exact bounds.srcAddressFits i hi)
      (by rw [ha0, ha4, show a.mem = y.mem from rfl, hsrcMem]; exact bounds.srcWordFits i hi)
  have hb1 : b.regs 1 = x.regs 1 := by
    rw [hbframe 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    wram_simp [a, hy.dstReg]
  have hb6 : b.regs 6 = x.regs 2 + i := by
    rw [hbframe 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ha6]
  have hbmem' : b.mem = y.mem := hbmem
  have hbbit : b.regs 7 = readBit W (x.regs 0) i x.mem := by
    rw [hb7, ha0, ha4]
    change readBit W (x.regs 0) i y.mem = _
    unfold readBit
    rw [hsrcMem]
  have hbit : b.regs 7 < 2 := hbbit ▸ read_bit_lt W (x.regs 0) i x.mem
  obtain ⟨c, hwrite, hcmem, hc1, _, _, hcframe⟩ :=
    write_bit_code_exec (x := b) (base := 1) (index := 6) (src := 7)
      (width := 8) (addr := 9) (offset := 10) (mask := 11) (word := 12) (by decide) hW
      (by rw [hb6]; exact bounds.indexFits i hi)
      (by rw [hb1, hb6]; exact bounds.dstAddressFits i hi)
      (by
        rw [hbmem', hb1, hb6]
        exact hy.copied.wordFits _ (bounds.dstWordFits i hi)) hbit
  have hc0 : c.regs 0 = x.regs 0 := by
    rw [hcframe 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hb0, ha0]
  have hc2 : c.regs 2 = x.regs 2 := by
    rw [hcframe 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide),
      hbframe 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    wram_simp [a, hy.offsetReg]
  have hc3 : c.regs 3 = x.regs 3 := by
    rw [hcframe 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide),
      hbframe 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    wram_simp [a, hy.limitReg]
  have hc4 : c.regs 4 = i := by
    rw [hcframe 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hb4, ha4]
  have hc5 : c.regs 5 = 1 := by
    rw [hcframe 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide),
      hbframe 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    wram_simp [a, hy.oneReg]
  let z := c.set 4 (c.regs 4 + c.regs 5)
  have hinc : Exec W (.op (.bin .add 4 4 5)) c z 1 := Exec.bin (by
    change Fits W (c.regs 4 + c.regs 5)
    rwa [hc4, hc5])
  refine ⟨z, (hadd.seq (hread.seq (hwrite.seq hinc))).within, ?_, ?_⟩
  · have hm : z.mem =
      writeBit W (x.regs 1) (x.regs 2 + i) y.mem (readBit W (x.regs 0) i x.mem) := by
      change c.mem = _
      rw [hcmem, hb1, hb6, hbmem', hbbit]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp [z, hc0]
    · wram_simp [z, hc1, hb1]
    · wram_simp [z, hc2]
    · wram_simp [z, hc3]
    · wram_simp [z, hc5]
    · rw [hm]
      exact hy.copied.step hW
  · wram_simp [z, hc4, hc5, i]

private theorem copyPackedRegionCore_execWithin {W : ℕ} {x : Data 13} (hW : 0 < W)
    (bounds : PackedRegionBounds W (x.regs 0) (x.regs 1) (x.regs 2) (x.regs 3) x.mem) :
    ∃ y, ExecWithin W copyPackedRegionCore x y (24 * x.regs 3 + 4) ∧
      PackedRegionCopied W (x.regs 0) (x.regs 1) (x.regs 2) (x.regs 3) x.mem y.mem ∧
      ∀ i : Fin 4, y.regs (i.castLE (by decide)) = x.regs (i.castLE (by decide)) := by
  let a := (x.set 4 0).set 5 1
  have ha4 : a.regs 4 = 0 := by wram_simp [a]
  have ha : CopyInvariant W x (a.regs 4) a := by
    rw [ha4]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp [a]
    · wram_simp [a]
    · wram_simp [a]
    · wram_simp [a]
    · wram_simp [a]
    · exact PackedRegionCopied.zero W (x.regs 0) (x.regs 1) (x.regs 2) x.mem
  obtain ⟨y, hy, hI, _⟩ := ExecWithin.loop_count (body := copyBitBody) (index := 4) (limit := 3)
    (T := 22) (CopyInvariant W x) (fun _ h => h.limitReg)
    (fun _ h => copyBitBody_exec hW bounds h) (x := a) (by rw [ha4]; exact Nat.zero_le _) ha
  have h0 : Exec (B := Basis.standard) W (.op (.const 4 0)) x (x.set 4 0) 1 := Exec.const (fits_zero W)
  have h1 : Exec (B := Basis.standard) W (.op (.const 5 1)) (x.set 4 0) a 1 := Exec.const (fits_one hW.ne')
  refine ⟨y, (h0.within.seq (h1.within.seq hy)).mono (by rw [ha4]; omega), hI.copied, ?_⟩
  intro i
  fin_cases i
  · exact hI.srcReg
  · exact hI.dstReg
  · exact hI.offsetReg
  · exact hI.limitReg

/-- Copy a region in time linear in its logical bit count, at every positive word length. -/
theorem copyPackedRegionCode_execWithin {W r : ℕ} {x : Data r} (bank : Fin 13 → Fin r)
    (hbank : Function.Injective bank) (hW : 0 < W)
    (bounds : PackedRegionBounds W (x.regs (bank 0)) (x.regs (bank 1))
      (x.regs (bank 2)) (x.regs (bank 3)) x.mem) :
    ∃ y, ExecWithin W (copyPackedRegionCode bank) x y (24 * x.regs (bank 3) + 4) ∧
      PackedRegionCopied W (x.regs (bank 0)) (x.regs (bank 1))
        (x.regs (bank 2)) (x.regs (bank 3)) x.mem y.mem ∧
      (∀ i : Fin 4, y.regs (bank (i.castLE (by decide))) = x.regs (bank (i.castLE (by decide)))) ∧
      ∀ i, (∀ j, bank j ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, he, ⟨hcopy, hregs⟩, hframe⟩ :=
    ExecWithin.rename_post hbank (copyPackedRegionCore_execWithin (x := x.comap bank) hW bounds)
  exact ⟨y, he, hcopy, hregs, hframe⟩

end DesignPIR.Lib.TreeServers
