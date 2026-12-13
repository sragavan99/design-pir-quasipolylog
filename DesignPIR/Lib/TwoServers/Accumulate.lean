import DesignPIR.Lib.RamKit.PackedUpdate
import CslibFrontier.Computability.WordRAM.BoundedExec

/-! # Adding a contribution to a packed two-server answer -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM

/-- Add a binary contribution at the given coordinate of a packed string. -/
def xorPackedBit (W base index bit : ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  let addr := base + index / W
  Function.update mem addr (mem addr ^^^ (bit <<< (index % W)))

/-- XOR updates are equivalent to writing the sum of the current bit and the contribution. -/
theorem xorPackedBit_eq_writeBit (W base index bit : ℕ) (mem : ℕ → ℕ) :
    xorPackedBit W base index bit mem =
      RamKit.writeBit W base index mem (RamKit.readBit W base index mem ^^^ bit) := by
  simp only [xorPackedBit, RamKit.writeBit, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-- The packed update adds exactly at `index` and preserves every other bit, including padding. -/
theorem read_bit_xorPackedBit {W base index bit : ℕ} (mem : ℕ → ℕ) (hbit : bit < 2) (target : ℕ) :
    RamKit.readBit W base target (xorPackedBit W base index bit mem) =
      RamKit.readBit W base target mem ^^^ if target = index then bit else 0 := by
  rw [xorPackedBit_eq_writeBit]
  have hx : RamKit.readBit W base index mem ^^^ bit < 2 :=
    Nat.xor_lt_two_pow (n := 1) (RamKit.read_bit_lt ..) hbit
  by_cases hi : target = index
  · subst target
    rw [RamKit.read_bit_write_bit_same mem hx, ite_eq_left rfl]
  · rw [RamKit.read_bit_write_bit_other mem (Ne.symm hi) hx, ite_eq_right hi, Nat.xor_zero]

/-- Addresses outside the updated cell retain their contents. -/
theorem xorPackedBit_outside_word {W base index bit a : ℕ} (mem : ℕ → ℕ)
    (ha : a ≠ base + index / W) : xorPackedBit W base index bit mem a = mem a :=
  Function.update_of_ne ha _ _

private theorem add_val_eq_xor : ∀ a b : F2, (a + b).val = a.val ^^^ b.val := by decide

/-- The update implements addition in `F₂` without changing the packed representation. -/
theorem holds_pack_xorPackedBit {W length base : ℕ} {mem : ℕ → ℕ} {xs : Bits length}
    (hW : 0 < W) (hpack : Block.HoldsList base (WordRAM.pack W xs) mem)
    (i : Fin length) (bit : F2) :
    Block.HoldsList base (WordRAM.pack W (Function.update xs i (xs i + bit)))
      (xorPackedBit W base i.val bit.val mem) := by
  rw [xorPackedBit_eq_writeBit, RamKit.read_bit_of_pack hW hpack, ← add_val_eq_xor]
  exact RamKit.holds_pack_write_bit hW hpack i (xs i + bit)

/-- The update reads and writes the addressed word only. Registers 0–2 are the base address,
bit index and binary contribution. Registers 3–6 are scratch. -/
def xorPackedBitCode : Code Basis.standard 7 :=
  .seq (.op (.width 3)) <|
  .seq (.op (Op.bin .div 4 1 3)) <|
  .seq (.op (Op.bin .mod 5 1 3)) <|
  .seq (.op (Op.bin .add 4 0 4)) <|
  .seq (.op (.load 6 4)) <|
  .seq (.op (Op.bin .shiftLeft 3 2 5)) <|
  .seq (.op (Op.bin .xor 6 6 3))
       (.op (.store 4 6))

/-- The packed update takes eight instructions at every fitting width. -/
theorem xorPackedBitCode_exec {W : ℕ} {x : Data 7} (hW : 0 < W) (hi : Fits W (x.regs 1))
    (ha : Fits W (x.regs 0 + x.regs 1 / W)) (hm : Fits W (x.mem (x.regs 0 + x.regs 1 / W)))
    (hbit : x.regs 2 < 2) :
    ∃ y, Exec W xorPackedBitCode x y 8 ∧
      y.mem = xorPackedBit W (x.regs 0) (x.regs 1) (x.regs 2) x.mem ∧
      y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧ y.regs 2 = x.regs 2 := by
  have hd := hi.of_le (Nat.div_le_self (x.regs 1) W)
  have hr := hi.of_le (Nat.mod_le (x.regs 1) W)
  have hmask : Fits W (x.regs 2 <<< (x.regs 1 % W)) := by
    rw [Fits, Nat.shiftLeft_eq]
    calc
      _ < 2 * 2 ^ (x.regs 1 % W) := Nat.mul_lt_mul_of_pos_right hbit (Nat.two_pow_pos _)
      _ = 2 ^ (x.regs 1 % W + 1) := by rw [pow_succ']
      _ ≤ 2 ^ W := Nat.pow_le_pow_right two_pos (Nat.mod_lt _ hW)
  have hout := Nat.xor_lt_two_pow hm hmask
  unfold xorPackedBitCode
  wram_exec [hd, hr, ha, hm, hmask, hout]
  wram_simp [xorPackedBit, Data.write_mem]

end DesignPIR.Lib.TwoServers
