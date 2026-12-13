import DesignPIR.Lib.RamKit.Packed
import DesignPIR.Lib.RamKit.Encoding
import CslibFrontier.Computability.WordRAM.CountingLoop

/-! Read fixed-width fields of path labels directly from packed memory. -/

namespace DesignPIR.Lib.Summaries

open Cslib.WordRAM
open RamKit

/-- Read `count` little-endian bits starting at an arbitrary bit offset. -/
def readField (W base start count : ℕ) (mem : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range count, readBit W base (start + i) mem * 2 ^ i

/-- Packing the selected bits always fits in the requested field width. -/
theorem readField_lt (W base start count : ℕ) (mem : ℕ → ℕ) :
    readField W base start count mem < 2 ^ count := by
  unfold readField
  have hsum : ∑ i ∈ Finset.range count, (2 : ℕ) ^ i < 2 ^ count := by
    have := Nat.geomSum_eq (le_refl 2) count
    have := Nat.one_le_two_pow (n := count)
    omega
  refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => ?_) hsum
  have h := Nat.le_of_lt_succ (read_bit_lt W base (start + i) mem)
  simpa only [one_mul] using Nat.mul_le_mul_right (2 ^ i) h

/-- The field's bits are the bits at the corresponding packed addresses. -/
theorem wordBit_readField (W base start count : ℕ) (mem : ℕ → ℕ) (i : ℕ) :
    wordBit (readField W base start count mem) i =
      if i < count then readBit W base (start + i) mem else 0 := by
  rw [word_bit_eq_div_mod, readField, sum_bits_div_mod]
  intro j
  exact read_bit_lt W base (start + j) mem

def readFieldBody : Code Basis.standard 11 :=
  .seq (.op (Op.bin .add 6 2 4)) <|
  .seq (readBitCode 7 1 6 8 9 10) <|
  .seq (.op (Op.bin .shiftLeft 7 7 4)) <|
  .seq (.op (Op.bin .add 0 0 7)) (.op (Op.bin .add 4 4 5))

/-- Inputs in registers `1`, `2`, `3` are the base word address, initial bit offset
and field width. Register `0` receives the value. Other registers are scratch. -/
def readFieldCode : Code Basis.standard 11 :=
  .seq (.op (.const 0 0)) <|
  .seq (.op (.const 4 0)) <|
  .seq (.op (.const 5 1)) <|
  .loop (.lt 4 3) readFieldBody

/-- Fixed-width field extraction uses twelve instructions per bit plus the loop tests
and setup. The width is a logical field width, and the surrounding memory is preserved. -/
theorem readFieldCode_exec {W : ℕ} (hW : 0 < W) (x : Data 11)
    (hwidth : x.regs 3 ≤ W) (hoff : Fits W (x.regs 2 + x.regs 3))
    (hmem : ∀ i < x.regs 3, Fits W (x.regs 1 + (x.regs 2 + i) / W) ∧
      Fits W (x.mem (x.regs 1 + (x.regs 2 + i) / W))) :
    ∃ y, ExecWithin W readFieldCode x y (14 * x.regs 3 + 5) ∧
      y.regs 0 = readField W (x.regs 1) (x.regs 2) (x.regs 3) x.mem ∧
      y.regs 1 = x.regs 1 ∧ y.regs 2 = x.regs 2 ∧ y.regs 3 = x.regs 3 ∧ y.mem = x.mem := by
  let P (i : ℕ) (y : Data 11) := y.regs 0 = readField W (x.regs 1) (x.regs 2) i x.mem ∧
    y.regs 1 = x.regs 1 ∧ y.regs 2 = x.regs 2 ∧
    y.regs 3 = x.regs 3 ∧ y.regs 5 = 1 ∧ y.mem = x.mem
  have hbody (y : Data 11) (hy : P (y.regs 4) y) (hi : y.regs 4 < x.regs 3) :
      ∃ z, ExecWithin W readFieldBody y z 12 ∧ P (y.regs 4 + 1) z ∧
        z.regs 4 = y.regs 4 + 1 := by
    obtain ⟨hy0, hy1, hy2, hy3, hy5, hym⟩ := hy
    let offset := y.regs 2 + y.regs 4
    have hoff' : Fits W offset := hoff.of_le (by unfold offset; omega)
    let a := y.set 6 offset
    have ha : Exec W (.op (Op.bin .add 6 2 4)) y a 1 := Exec.bin hoff'
    have hregs : Function.Injective (![7, 1, 6, 8, 9, 10] : Fin 6 → Fin 11) := by decide
    have hm := hmem (y.regs 4) hi
    have hm' : Fits W (a.regs 1 + a.regs 6 / W) ∧ Fits W (a.mem (a.regs 1 + a.regs 6 / W)) := by
      simpa [a, Data.set_regs, offset, hy1, hy2, hym] using hm
    obtain ⟨b, hb, hb7, hb1, _, hbm, hframe⟩ := read_bit_code_exec (x := a) hregs hW
      (by simpa [a, Data.set_regs] using hoff') hm'.1 hm'.2
    have b0 := hframe 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b2 := hframe 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b3 := hframe 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b4 := hframe 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b5 := hframe 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [a, Data.set_regs, Data.set_mem, Function.update_self] at hb7 hb1 hbm b0 b2 b3 b4 b5
    norm_num at hb7 hb1 b0 b2 b3 b4 b5
    simp only [offset, hy1, hy2, hym] at hb7
    have hbit := read_bit_lt W (x.regs 1) (x.regs 2 + y.regs 4) x.mem
    have hs : Fits W (b.regs 7 <<< b.regs 4) := by
      rw [hb7, b4, Nat.shiftLeft_eq, Fits]
      calc
        _ < 2 * 2 ^ y.regs 4 := Nat.mul_lt_mul_of_pos_right hbit (Nat.two_pow_pos _)
        _ = 2 ^ (y.regs 4 + 1) := by rw [pow_succ']
        _ ≤ 2 ^ W := Nat.pow_le_pow_right two_pos (by omega)
    let c := b.set 7 (b.regs 7 <<< b.regs 4)
    have hc : Exec W (.op (Op.bin .shiftLeft 7 7 4)) b c 1 := Exec.bin hs
    have hac : c.regs 0 + c.regs 7 = readField W (x.regs 1) (x.regs 2) (y.regs 4 + 1) x.mem := by
      simp [c, Data.set_regs, b0, hb7, b4, Nat.shiftLeft_eq, hy0, readField, Finset.sum_range_succ]
    have haccfit : Fits W (c.regs 0 + c.regs 7) := by
      rw [hac]
      exact (readField_lt _ _ _ _ _).trans_le (Nat.pow_le_pow_right two_pos (by omega))
    let d := c.set 0 (c.regs 0 + c.regs 7)
    have hd : Exec W (.op (Op.bin .add 0 0 7)) c d 1 := Exec.bin haccfit
    have hinc : d.regs 4 + d.regs 5 = y.regs 4 + 1 := by simp [d, c, Data.set_regs, b4, b5, hy5]
    have hincfit : Fits W (d.regs 4 + d.regs 5) := by rw [hinc]; exact hoff.of_le (by omega)
    let e := d.set 4 (d.regs 4 + d.regs 5)
    have he : Exec W (.op (Op.bin .add 4 4 5)) d e 1 := Exec.bin hincfit
    refine ⟨e, (ha.seq (hb.seq (hc.seq (hd.seq he)))).within, ?_, ?_⟩
    · have he0 : e.regs 0 = c.regs 0 + c.regs 7 := by simp [e, d, Data.set_regs]
      refine ⟨he0.trans hac, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [e, d, c, Data.set_regs, hb1, b2, b3, b5, hbm, hy1, hy2, hy3, hy5, hym]
    · simp [e, Data.set_regs, hinc]
  have h0 : Fits W 0 := Nat.two_pow_pos _
  have h1 : Fits W 1 := Nat.one_lt_two_pow (by omega)
  let a := x.set 0 0
  let b := a.set 4 0
  let c := b.set 5 1
  have ha : Exec (B := Basis.standard) W (.op (.const 0 0)) x a 1 := Exec.const h0
  have hb : Exec (B := Basis.standard) W (.op (.const 4 0)) a b 1 := Exec.const h0
  have hc : Exec (B := Basis.standard) W (.op (.const 5 1)) b c 1 := Exec.const h1
  have hcidx : c.regs 4 = 0 := by simp [c, b, a, Data.set_regs]
  have hcP : P (c.regs 4) c := by simp [hcidx, P, c, b, a, Data.set_regs, readField]
  obtain ⟨y, hloop, hpost, _⟩ := ExecWithin.loop_count (B := Basis.standard) (limit := 3) P
    (fun _ h => h.2.2.2.1) hbody (x := c) (by rw [hcidx]; exact Nat.zero_le _) hcP
  refine ⟨y, ?_, hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2.1, hpost.2.2.2.2.2⟩
  exact (ha.within.seq (hb.within.seq (hc.within.seq hloop))).mono (by rw [hcidx]; omega)

end DesignPIR.Lib.Summaries
