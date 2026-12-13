import DesignPIR.Lib.RamKit.PackedLayout

/-! # Read and write laws for packed strings, including their padding -/

namespace DesignPIR.Lib.RamKit

open Cslib.WordRAM DesignPIR.WordRAM
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
  (extract_xor_shiftLeft_of_disjoint)

private theorem read_bit_word_grid {W : ℕ} (hW : 0 < W) (base k j : ℕ) (hj : j < W)
    (mem : ℕ → ℕ) :
    readBit W base (k * W + j) mem = wordBit (mem (base + k)) j := by
  rw [readBit, wordBit, Nat.add_comm (k * W) j, Nat.add_mul_div_right _ _ hW,
    Nat.div_eq_of_lt hj, zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

theorem read_bit_padding_of_pack {W length base : ℕ} {mem : ℕ → ℕ} {xs : Bits length}
    (hW : 0 < W) (hpack : Block.HoldsList base (pack W xs) mem) (k j : ℕ)
    (hk : k < (pack W xs).length) (hj : j < W) (hpad : length ≤ k * W + j) :
    readBit W base (k * W + j) mem = 0 := by
  rw [read_bit_word_grid hW base k j hj, hpack.get k hk, get_elem_pack xs k hk,
    word_bit_word_of_bits, dite_eq_left hj]
  simp only [chunkBits, dite_eq_right (Nat.not_lt.2 hpad), ZMod.val_zero]

/-- A region of fitting words holds the frozen packed string if every data bit has the
prescribed value and the bits of its last word beyond the string are zero. -/
theorem holds_pack_of_read_bit {W length base : ℕ} {mem : ℕ → ℕ} {xs : Bits length}
    (hW : 0 < W) (hfit : ∀ k < (pack W xs).length, Fits W (mem (base + k)))
    (hbits : ∀ i : Fin length, readBit W base i.val mem = (xs i).val)
    (hpad : ∀ k < (pack W xs).length, ∀ j < W, length ≤ k * W + j →
      readBit W base (k * W + j) mem = 0) :
    Block.HoldsList base (pack W xs) mem := by
  intro k
  change mem (base + k.val) = (pack W xs)[k.val]
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < W
  · rw [test_bit_eq_decide_word_bit, test_bit_eq_decide_word_bit, ← read_bit_word_grid hW _ _ _ hj,
      get_elem_pack xs _ k.isLt, word_bit_word_of_bits, dite_eq_left hj]
    by_cases h : k.val * W + j < length
    · rw [hbits ⟨_, h⟩]
      simp only [chunkBits, dite_eq_left h]
    · rw [hpad k.val k.isLt j hj (Nat.le_of_not_gt h)]
      simp only [chunkBits, dite_eq_right h, ZMod.val_zero]
  · apply Eq.trans (Nat.testBit_eq_false_of_lt ((hfit k.val k.isLt).trans_le
      (Nat.pow_le_pow_right two_pos (Nat.le_of_not_gt hj))))
    exact (Nat.testBit_eq_false_of_lt ((pack_fits xs (List.getElem_mem k.isLt)).trans_le
      (Nat.pow_le_pow_right two_pos (Nat.le_of_not_gt hj)))).symm

theorem read_bit_write_bit_other {W base i j bit : ℕ} (mem : ℕ → ℕ) (hij : i ≠ j)
    (hbit : bit < 2) :
    readBit W base j (writeBit W base i mem bit) = readBit W base j mem := by
  by_cases hq : j / W = i / W
  · have hne : i % W ≠ j % W := by
      intro h
      have hi := Nat.div_add_mod i W
      have hj := Nat.div_add_mod j W
      rw [h, ← hq] at hi
      exact hij (hi.symm.trans hj)
    have hdisj : i % W + 1 ≤ j % W ∨ j % W + 1 ≤ i % W := by omega
    have hdelta : readBit W base i mem ^^^ bit < 2 ^ 1 :=
      Nat.xor_lt_two_pow (read_bit_lt W base i mem) hbit
    unfold readBit writeBit
    rw [hq, Function.update_self]
    exact extract_xor_shiftLeft_of_disjoint _ hdelta hdisj
  · have hne : base + j / W ≠ base + i / W := fun h => hq (Nat.add_left_cancel h)
    unfold readBit writeBit
    rw [Function.update_of_ne hne]

theorem write_bit_fits_at {W base i bit a : ℕ} (mem : ℕ → ℕ)
    (hW : 0 < W) (hfit : Fits W (mem a)) (hbit : bit < 2) :
    Fits W (writeBit W base i mem bit a) := by
  by_cases ha : a = base + i / W
  · subst a
    have hdelta : readBit W base i mem ^^^ bit < 2 :=
      Nat.xor_lt_two_pow (n := 1) (read_bit_lt W base i mem) hbit
    have hshift : Fits W ((readBit W base i mem ^^^ bit) <<< (i % W)) := by
      rw [Fits, Nat.shiftLeft_eq]
      calc
        _ < 2 * 2 ^ (i % W) := Nat.mul_lt_mul_of_pos_right hdelta (Nat.two_pow_pos _)
        _ = 2 ^ (i % W + 1) := (pow_succ' _ _).symm
        _ ≤ 2 ^ W := Nat.pow_le_pow_right two_pos (Nat.mod_lt _ hW)
    unfold writeBit
    rw [Function.update_self]
    exact Nat.xor_lt_two_pow hfit hshift
  · rwa [write_bit_outside_word mem ha]

/-- A write to a valid logical position gives exactly the packed representation of the
updated bit string, preserving the zero padding. -/
theorem holds_pack_write_bit {W length base : ℕ} {mem : ℕ → ℕ} {xs : Bits length}
    (hW : 0 < W) (hpack : Block.HoldsList base (pack W xs) mem) (i : Fin length) (b : F2) :
    Block.HoldsList base (pack W (Function.update xs i b)) (writeBit W base i.val mem b.val) := by
  have hbit : b.val < 2 := ZMod.val_lt b
  apply holds_pack_of_read_bit hW
  · intro k hk
    have hk' : k < (pack W xs).length := by
      simpa only [pack, List.length_ofFn] using hk
    apply write_bit_fits_at mem hW _ hbit
    rw [hpack.get k hk']
    exact pack_fits xs (List.getElem_mem hk')
  · intro j
    by_cases h : j = i
    · subst j
      rw [Function.update_self, read_bit_write_bit_same mem hbit]
    · rw [Function.update_of_ne h, read_bit_write_bit_other mem (Ne.symm (Fin.val_ne_of_ne h)) hbit]
      exact read_bit_of_pack hW hpack j
  · intro k hk j hj hp
    have hk' : k < (pack W xs).length := by simpa only [pack, List.length_ofFn] using hk
    have hi := i.isLt
    rw [read_bit_write_bit_other mem (by omega) hbit]
    exact read_bit_padding_of_pack hW hpack k j hk' hj hp

end DesignPIR.Lib.RamKit
