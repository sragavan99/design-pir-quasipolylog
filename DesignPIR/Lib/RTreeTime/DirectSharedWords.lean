import DesignPIR.Lib.TreeServers.RecordProject
import DesignPIR.Lib.TreeMain.BoundedCalls

/-! Expand a compact record to one word per letter in a bounded direct scratch array. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM TreeServers

private def expandRecordInit : Code Basis.standard 10 :=
  .seq (.op (.const 4 1)) <|
  .seq (.op (.bin .shiftLeft 5 4 1)) <|
  .seq (.op (.bin .sub 5 5 4)) <|
  .seq (.op (.const 6 0)) (.op (.copy 7 0))

private def expandRecordBody : Code Basis.standard 10 :=
  .seq (.op (.bin .and 8 7 5)) <|
  .seq (.op (.bin .add 9 3 6)) <|
  .seq (.op (.store 9 8)) <|
  .seq (.op (.bin .shiftRight 7 7 1)) (.op (.bin .add 6 6 4))

/-- Register 0 carries the compact record, 1 its letter width, 2 the number of letters,
and 3 the output array base. Only registers 4 through 9 are written. -/
def expandRecordWordsCode : Code Basis.standard 10 :=
  .seq expandRecordInit (.loop (.lt 6 2) expandRecordBody)

private structure ExpandRecordInvariant (origin : Data 10)
    (record m count base i : ℕ) (x : Data 10) : Prop where
  original : x.regs 0 = record
  width : x.regs 1 = m
  count_eq : x.regs 2 = count
  base_eq : x.regs 3 = base
  one : x.regs 4 = 1
  mask : x.regs 5 = 2 ^ m - 1
  index : x.regs 6 = i
  tail : x.regs 7 = record >>> (m * i)
  digits : ∀ j < i, x.mem (base + j) = recordDigit record m j
  frame : ∀ a, a < base ∨ base + i ≤ a → x.mem a = origin.mem a

private theorem expand_record_init_exec {W L record m count base : ℕ} {x : Data 10}
    (hRecord : x.regs 0 = record) (hM : x.regs 1 = m)
    (hCount : x.regs 2 = count) (hBase : x.regs 3 = base)
    (hRadix : Fits W (2 ^ m)) :
    ∃ y, ExecBounded W L expandRecordInit x y 5 ∧
      ExpandRecordInvariant x record m count base 0 y := by
  have hOne : Fits W 1 := hRadix.of_le Nat.one_le_two_pow
  have hMask : Fits W (2 ^ m - 1) := hRadix.of_le (Nat.sub_le ..)
  have hZero := fits_zero W
  have hRun : ∃ y, Exec W expandRecordInit x y 5 ∧
      ExpandRecordInvariant x record m count base 0 y := by
    unfold expandRecordInit
    wram_exec (disch := assumption) [hM, hRecord, Nat.shiftLeft_eq, Nat.one_mul]
    constructor
    all_goals wram_simp [hRecord, hM, hCount, hBase, Nat.shiftLeft_eq, Nat.mul_zero, Nat.shiftRight_zero]
    · intro j hj
      contradiction
    · intro _ _; trivial
  obtain ⟨y, he, hi⟩ := hRun
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by decide) he.within, hi⟩

set_option maxHeartbeats 750000 in
private theorem expand_record_body_exec {W L record m count base i : ℕ} {origin x : Data 10}
    (hx : ExpandRecordInvariant origin record m count base i x) (hi : i < count)
    (hRecord : Fits W record) (hRadix : Fits W (2 ^ m))
    (hFit : Fits W (base + count)) (hEnd : base + count ≤ L) :
    ∃ y, ExecBounded W L expandRecordBody x y 5 ∧
      ExpandRecordInvariant origin record m count base (i + 1) y ∧ y.regs 6 = x.regs 6 + 1 := by
  let digit := recordDigit record m i
  let a := x.set 8 digit
  let b := a.set 9 (base + i)
  let c := b.write (base + i) digit
  let d := c.set 7 (record >>> (m * (i + 1)))
  let y := d.set 6 (i + 1)
  have hDigit : Fits W digit := (record_digit_lt ..).trans hRadix
  have hAddrFit : Fits W (base + i) := hFit.of_le (Nat.add_le_add_left hi.le _)
  have hAddr : base + i < L := (Nat.add_lt_add_left hi _).trans_le hEnd
  have hTailFit : Fits W (record >>> (m * (i + 1))) :=
    hRecord.of_le (Nat.shiftRight_le ..)
  have hIdxFit : Fits W (i + 1) := hFit.of_le (by omega)
  have ha : ExecBounded W L (.op (.bin .and 8 7 5)) x a 1 := by
    simpa only [a, digit, BinOp.eval, hx.tail, hx.mask, recordDigit] using
      (ExecBounded.bin (w := W) (L := L) (x := x) (d := 8) (i := 7) (j := 5) (f := .and)
        (by simpa only [digit, recordDigit, BinOp.eval, hx.tail, hx.mask] using hDigit))
  have hb : ExecBounded W L (.op (.bin .add 9 3 6)) a b 1 := by
    simpa +decide [a, b, Data.set, BinOp.eval, hx.base_eq, hx.index] using
      (ExecBounded.bin (w := W) (L := L) (x := a) (d := 9) (i := 3) (j := 6) (f := .add)
        (by simpa +decide [BinOp.eval, a, Data.set, hx.base_eq, hx.index] using hAddrFit))
  have hc : ExecBounded (B := Basis.standard) W L (.op (.store 9 8)) b c 1 := by
    simpa +decide [a, b, c, Data.set] using
      (ExecBounded.store (B := Basis.standard) (w := W) (L := L) (x := b) (a := 9) (s := 8)
        (by simpa [b, Data.set] using hAddr))
  have hShift : (record >>> (m * i)) >>> m = record >>> (m * (i + 1)) := by
    rw [Nat.mul_succ, Nat.shiftRight_add]
  have hd : ExecBounded W L (.op (.bin .shiftRight 7 7 1)) c d 1 := by
    simpa +decide [d, c, b, a, Data.set, BinOp.eval, hx.tail, hx.width, hShift] using
      (ExecBounded.bin (w := W) (L := L) (x := c) (d := 7) (i := 7) (j := 1) (f := .shiftRight)
        (by simpa +decide [c, b, a, Data.set, BinOp.eval, hx.tail, hx.width, hShift] using hTailFit))
  have hy : ExecBounded W L (.op (.bin .add 6 6 4)) d y 1 := by
    simpa +decide [y, d, c, b, a, Data.set, BinOp.eval, hx.index, hx.one] using
      (ExecBounded.bin (w := W) (L := L) (x := d) (d := 6) (i := 6) (j := 4) (f := .add)
        (by simpa +decide [d, c, b, a, Data.set, BinOp.eval, hx.index, hx.one] using hIdxFit))
  refine ⟨y, ha.seq (hb.seq (hc.seq (hd.seq hy))), ?_, by simp [y, hx.index, Data.set]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp +decide [y, d, c, b, a, Data.set, hx.original, hx.width, hx.count_eq, hx.base_eq, hx.one, hx.mask]
  · intro j hj
    by_cases he : j = i
    · subst j
      simp [digit]
    · have hne : base + j ≠ base + i := by omega
      change Function.update x.mem (base + i) digit (base + j) = recordDigit record m j
      rw [Function.update_of_ne hne]
      exact hx.digits j (by omega)
  · intro addr hAddr'
    have hne : addr ≠ base + i := by omega
    simpa [y, d, c, b, a, Data.write, hne] using hx.frame addr (by omega)

private theorem expand_record_words_exec {W L record m count base : ℕ} {x : Data 10}
    (hRecord : x.regs 0 = record) (hM : x.regs 1 = m)
    (hCount : x.regs 2 = count) (hBase : x.regs 3 = base)
    (hRecordFit : Fits W record) (hRadix : Fits W (2 ^ m))
    (hFit : Fits W (base + count)) (hEnd : base + count ≤ L) :
    ∃ y, ExecBounded W L expandRecordWordsCode x y (7 * count + 7) ∧
      (∀ i < count, y.mem (base + i) = recordDigit record m i) ∧
      (∀ a, a < base ∨ base + count ≤ a → y.mem a = x.mem a) := by
  obtain ⟨z, hz, hInv⟩ := expand_record_init_exec (L := L) hRecord hM hCount hBase hRadix
  let I := ExpandRecordInvariant x record m count base
  have hInv' : I (z.regs 6) z := by rw [hInv.index]; exact hInv
  obtain ⟨y, hy, hyInv, _⟩ := TreeMain.execBounded_loop_count (index := 6) (limit := 2)
    I (fun _ h => h.count_eq) (fun s hs hi => expand_record_body_exec hs hi hRecordFit hRadix hFit hEnd)
    (by rw [hInv.index]; exact Nat.zero_le _) hInv'
  exact ⟨y, (hz.seq hy).mono (by rw [hInv.index, Nat.sub_zero]; omega), hyInv.digits, hyInv.frame⟩

/-- Install the designated prefix of a compact record as a read-only letter array. The
frame preserves the packed database and the other components' geometry. -/
theorem expand_record_words_execBounded {r W L record m count base : ℕ} {x : Data r}
    (bank : Fin 10 → Fin r) (hBank : bank.Injective)
    (hRecord : x.regs (bank 0) = record) (hM : x.regs (bank 1) = m)
    (hCount : x.regs (bank 2) = count) (hBase : x.regs (bank 3) = base)
    (hRecordFit : Fits W record) (hRadix : Fits W (2 ^ m))
    (hFit : Fits W (base + count)) (hEnd : base + count ≤ L) :
    ∃ y, ExecBounded W L (expandRecordWordsCode.rename bank) x y (7 * count + 7) ∧
      (∀ i < count, y.mem (base + i) = recordDigit record m i) ∧
      (∀ a, a < base ∨ base + count ≤ a → y.mem a = x.mem a) ∧
      ∀ i, (∀ j, bank j ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨hWords, hFrame⟩, hRegs⟩ := TreeMain.execBounded_rename_post hBank
    (expand_record_words_exec (x := x.comap bank) hRecord hM hCount hBase hRecordFit hRadix hFit hEnd)
  exact ⟨y, hy, hWords, hFrame, hRegs⟩

end DesignPIR.Lib.RTreeTime
