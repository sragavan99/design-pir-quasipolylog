import DesignPIR.Defs.WordRAM
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArray

/-!
# Packed words and bit access

Bit positions are zero-based and a base address points to the first payload word. A bit
access divides the logical index by the physical word width and uses the remainder to select
the bit. The routines touch a single word, including at the end of a packed string.
-/

namespace DesignPIR.Lib.RamKit

open Cslib.WordRAM
variable {r : ℕ}

/-- The addressed bit, as a word equal to 0 or 1. -/
def readBit (W base index : ℕ) (mem : ℕ → ℕ) : ℕ :=
  (mem (base + index / W) >>> (index % W)) &&& 1

/-- Replace one bit in the addressed word, keeping the other bits. -/
def writeBit (W base index : ℕ) (mem : ℕ → ℕ) (bit : ℕ) : ℕ → ℕ :=
  let a := base + index / W
  Function.update mem a (mem a ^^^ ((readBit W base index mem ^^^ bit) <<< (index % W)))

private theorem and_one_eq_mod_two (x : ℕ) : x &&& 1 = x % 2 :=
  Nat.and_two_pow_sub_one_eq_mod x 1

private theorem and_one_lt_two (x : ℕ) : x &&& 1 < 2 := by
  rw [and_one_eq_mod_two]
  exact Nat.mod_lt _ (by decide)

theorem read_bit_lt (W base index : ℕ) (mem : ℕ → ℕ) : readBit W base index mem < 2 :=
  and_one_lt_two _

theorem read_bit_write_bit_same {W base index bit : ℕ} (mem : ℕ → ℕ) (hbit : bit < 2) :
    readBit W base index (writeBit W base index mem bit) = bit := by
  unfold writeBit
  conv_lhs => unfold readBit
  rw [Function.update_self]
  exact Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.extract_xor_shiftLeft_self
    (mem (base + index / W)) (index % W) 1 (by simpa using hbit)

theorem write_bit_outside_word {W base index bit a : ℕ} (mem : ℕ → ℕ)
    (ha : a ≠ base + index / W) : writeBit W base index mem bit a = mem a :=
  Function.update_of_ne ha _ _

private def readBitCore : Code Basis.standard 6 :=
  .seq (.op (.width 3)) <|
  .seq (.op (Op.bin .div 4 2 3)) <|
  .seq (.op (Op.bin .mod 5 2 3)) <|
  .seq (.op (Op.bin .add 4 1 4)) <|
  .seq (.op (.load 0 4)) <|
  .seq (.op (Op.bin .shiftRight 0 0 5)) <|
  .seq (.op (.const 3 1)) (.op (Op.bin .and 0 0 3))

private theorem read_bit_core_exec {W : ℕ} {x : Data 6} (hW : 0 < W)
    (hi : Fits W (x.regs 2)) (ha : Fits W (x.regs 1 + x.regs 2 / W))
    (hm : Fits W (x.mem (x.regs 1 + x.regs 2 / W))) :
    ∃ y, Exec W readBitCore x y 8 ∧
      y.regs 0 = readBit W (x.regs 1) (x.regs 2) x.mem ∧
      y.regs 1 = x.regs 1 ∧ y.regs 2 = x.regs 2 ∧ y.mem = x.mem := by
  have h1 : Fits W 1 := Nat.one_lt_two_pow (by omega)
  have hd := hi.of_le (Nat.div_le_self (x.regs 2) W)
  have hr := hi.of_le (Nat.mod_le (x.regs 2) W)
  have hs := hm.of_le (Nat.shiftRight_le (x.mem (x.regs 1 + x.regs 2 / W)) (x.regs 2 % W))
  have hb : Fits W (readBit W (x.regs 1) (x.regs 2) x.mem) :=
    h1.of_le (by have := read_bit_lt W (x.regs 1) (x.regs 2) x.mem; omega)
  unfold readBit at hb
  unfold readBitCore
  wram_exec [hd, hr, ha, hs, hb, h1]
  wram_simp [readBit]

/-- Read a bit in eight steps. The six registers form a bank with result, base, index and
three scratch registers, in that order. -/
def readBitCode (dst base index width addr offset : Fin r) : Code Basis.standard r :=
  readBitCore.rename ![dst, base, index, width, addr, offset]

theorem read_bit_code_exec {W r : ℕ} {x : Data r} {dst base index width addr offset : Fin r}
    (hregs : Function.Injective ![dst, base, index, width, addr, offset]) (hW : 0 < W)
    (hi : Fits W (x.regs index)) (ha : Fits W (x.regs base + x.regs index / W))
    (hm : Fits W (x.mem (x.regs base + x.regs index / W))) :
    ∃ y, Exec W (readBitCode dst base index width addr offset) x y 8 ∧
      y.regs dst = readBit W (x.regs base) (x.regs index) x.mem ∧
      y.regs base = x.regs base ∧ y.regs index = x.regs index ∧ y.mem = x.mem ∧
      ∀ i, i ≠ dst → i ≠ base → i ≠ index → i ≠ width → i ≠ addr → i ≠ offset →
        y.regs i = x.regs i := by
  obtain ⟨y, he, hy, hf⟩ := Exec.rename_post hregs
    (read_bit_core_exec (x := x.comap ![dst, base, index, width, addr, offset]) hW hi ha hm)
  refine ⟨y, he, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2, ?_⟩
  intro i hd hb hi hw ha ho
  apply hf
  intro j
  fin_cases j
  · exact Ne.symm hd
  · exact Ne.symm hb
  · exact Ne.symm hi
  · exact Ne.symm hw
  · exact Ne.symm ha
  · exact Ne.symm ho

private def writeBitCore : Code Basis.standard 8 :=
  .seq (.op (.width 3)) <|
  .seq (.op (Op.bin .div 4 1 3)) <|
  .seq (.op (Op.bin .mod 5 1 3)) <|
  .seq (.op (Op.bin .add 4 0 4)) <|
  .seq (.op (.load 7 4)) <|
  .seq (.op (Op.bin .shiftRight 3 7 5)) <|
  .seq (.op (.const 6 1)) <|
  .seq (.op (Op.bin .and 3 3 6)) <|
  .seq (.op (Op.bin .xor 3 3 2)) <|
  .seq (.op (Op.bin .shiftLeft 3 3 5)) <|
  .seq (.op (Op.bin .xor 7 7 3)) (.op (.store 4 7))

private theorem write_bit_core_exec {W : ℕ} {x : Data 8} (hW : 0 < W)
    (hi : Fits W (x.regs 1)) (ha : Fits W (x.regs 0 + x.regs 1 / W))
    (hm : Fits W (x.mem (x.regs 0 + x.regs 1 / W))) (hb : x.regs 2 < 2) :
    ∃ y, Exec W writeBitCore x y 12 ∧
      y.mem = writeBit W (x.regs 0) (x.regs 1) x.mem (x.regs 2) ∧
      y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧ y.regs 2 = x.regs 2 := by
  have hoff : x.regs 1 % W < W := Nat.mod_lt _ hW
  have h1 : Fits W 1 := Nat.one_lt_two_pow (by omega)
  have hd := hi.of_le (Nat.div_le_self (x.regs 1) W)
  have hr := hi.of_le (Nat.mod_le (x.regs 1) W)
  have hs := hm.of_le (Nat.shiftRight_le (x.mem (x.regs 0 + x.regs 1 / W)) (x.regs 1 % W))
  have hread := read_bit_lt W (x.regs 0) (x.regs 1) x.mem
  have hreadFit : Fits W (readBit W (x.regs 0) (x.regs 1) x.mem) :=
    h1.of_le (by omega)
  have hdelta : readBit W (x.regs 0) (x.regs 1) x.mem ^^^ x.regs 2 < 2 :=
    Nat.xor_lt_two_pow (n := 1) hread hb
  have hdeltaFit : Fits W (readBit W (x.regs 0) (x.regs 1) x.mem ^^^ x.regs 2) :=
    h1.of_le (by omega)
  have hshiftFit : Fits W ((readBit W (x.regs 0) (x.regs 1) x.mem ^^^ x.regs 2)
      <<< (x.regs 1 % W)) := by
    rw [Fits, Nat.shiftLeft_eq]
    calc
      _ < 2 * 2 ^ (x.regs 1 % W) := Nat.mul_lt_mul_of_pos_right hdelta (Nat.two_pow_pos _)
      _ = 2 ^ (x.regs 1 % W + 1) := by rw [pow_succ']
      _ ≤ 2 ^ W := Nat.pow_le_pow_right two_pos hoff
  have hwordFit : Fits W (x.mem (x.regs 0 + x.regs 1 / W) ^^^
      ((readBit W (x.regs 0) (x.regs 1) x.mem ^^^ x.regs 2) <<< (x.regs 1 % W))) :=
    Nat.xor_lt_two_pow hm hshiftFit
  unfold readBit at hreadFit hdeltaFit hshiftFit hwordFit
  unfold writeBitCore
  wram_exec [hd, hr, ha, hs, h1, hreadFit, hdeltaFit, hshiftFit, hwordFit]
  wram_simp [writeBit, readBit, Data.write_mem]

/-- Replace a bit in twelve steps. The first three registers contain the base, index and
new bit. The remaining five registers are scratch. -/
def writeBitCode (base index src width addr offset mask word : Fin r) : Code Basis.standard r :=
  writeBitCore.rename ![base, index, src, width, addr, offset, mask, word]

theorem write_bit_code_exec {W r : ℕ} {x : Data r}
    {base index src width addr offset mask word : Fin r}
    (hregs : Function.Injective ![base, index, src, width, addr, offset, mask, word]) (hW : 0 < W)
    (hi : Fits W (x.regs index)) (ha : Fits W (x.regs base + x.regs index / W))
    (hm : Fits W (x.mem (x.regs base + x.regs index / W))) (hb : x.regs src < 2) :
    ∃ y, Exec W (writeBitCode base index src width addr offset mask word) x y 12 ∧
      y.mem = writeBit W (x.regs base) (x.regs index) x.mem (x.regs src) ∧
      y.regs base = x.regs base ∧ y.regs index = x.regs index ∧ y.regs src = x.regs src ∧
      ∀ i, i ≠ base → i ≠ index → i ≠ src → i ≠ width → i ≠ addr → i ≠ offset →
        i ≠ mask → i ≠ word → y.regs i = x.regs i := by
  obtain ⟨y, he, hy, hf⟩ := Exec.rename_post hregs
    (write_bit_core_exec (x := x.comap ![base, index, src, width, addr, offset, mask, word])
      hW hi ha hm hb)
  refine ⟨y, he, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2, ?_⟩
  intro i hb hi hs hw ha ho hm hd
  apply hf
  intro j
  fin_cases j
  · exact Ne.symm hb
  · exact Ne.symm hi
  · exact Ne.symm hs
  · exact Ne.symm hw
  · exact Ne.symm ha
  · exact Ne.symm ho
  · exact Ne.symm hm
  · exact Ne.symm hd

end DesignPIR.Lib.RamKit
