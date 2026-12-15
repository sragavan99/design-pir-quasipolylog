import DesignPIR.Lib.RamKit.Encoding
import DesignPIR.Lib.TwoClient.Stage
import DesignPIR.Lib.Summaries.RotateMask
import CslibFrontier.Computability.WordRAM.BoundedExec

/-! Register-only operations on two-word position masks. -/

namespace DesignPIR.Lib.RAddr

open Cslib.WordRAM RamKit

/-- A natural number represented by two physical RAM words, low word first. -/
def twoWordValue (W lo hi : ℕ) : ℕ :=
  lo ||| (hi <<< W)

theorem twoWordValue_eq_add {W lo hi : ℕ} (hlo : Fits W lo) :
    twoWordValue W lo hi = lo + hi * 2 ^ W := by
  unfold twoWordValue
  rw [Nat.shiftLeft_eq, Nat.or_comm, Nat.mul_comm hi, ← Nat.two_pow_add_eq_or_of_lt hlo,
    Nat.add_comm, Nat.mul_comm]

theorem twoWordValue_lt {W lo hi : ℕ} (hlo : Fits W lo) (hhi : Fits W hi) :
    twoWordValue W lo hi < 2 ^ (2 * W) := by
  rw [twoWordValue_eq_add hlo, two_mul, pow_add]
  change lo < 2 ^ W at hlo
  change hi < 2 ^ W at hhi
  have h := Nat.mul_le_mul_right (2 ^ W) (Nat.succ_le_of_lt hhi)
  rw [Nat.succ_mul] at h
  omega

theorem twoWordValue_testBit {W lo hi i : ℕ} (hlo : Fits W lo) :
    (twoWordValue W lo hi).testBit i = if i < W then lo.testBit i else hi.testBit (i - W) := by
  unfold twoWordValue
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h : i < W
  · simp [h, Nat.not_le_of_lt h]
  · have hi : Fits i lo := hlo.mono (Nat.le_of_not_gt h)
    simp [h, Nat.le_of_not_gt h, Nat.testBit_lt_two_pow hi]

theorem twoWordValue_wordBit {W lo hi i : ℕ} (hlo : Fits W lo) :
    wordBit (twoWordValue W lo hi) i = if i < W then wordBit lo i else wordBit hi (i - W) := by
  simp only [word_bit_eq_div_mod, ← Nat.toNat_testBit, twoWordValue_testBit hlo]
  split <;> rfl

private theorem bit_shift_fit {W b i : ℕ} (hb : b < 2) (hi : i < W) : Fits W (b <<< i) := by
  rw [Fits, Nat.shiftLeft_eq]
  calc
    b * 2 ^ i < 2 * 2 ^ i := Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos _)
    _ = 2 ^ (i + 1) := (pow_succ' 2 i).symm
    _ ≤ 2 ^ W := Nat.pow_le_pow_right two_pos (Nat.succ_le_of_lt hi)

private theorem twoWordValue_insertLow (W lo hi b i : ℕ) :
    twoWordValue W (lo ||| (b <<< i)) hi = twoWordValue W lo hi ||| (b <<< i) := by
  simp only [twoWordValue]
  ac_rfl

private theorem twoWordValue_insertHigh {W lo hi b i : ℕ} (hp : W ≤ i) :
    twoWordValue W lo (hi ||| (b <<< (i - W))) = twoWordValue W lo hi ||| (b <<< i) := by
  have hs : (b <<< (i - W)) <<< W = b <<< i := by
    rw [← Nat.shiftLeft_add, Nat.sub_add_cancel hp]
  simp only [twoWordValue, Nat.shiftLeft_or_distrib, hs, Nat.or_assoc]

/-- Read bit r3 of the mask in r1 and r2, with the physical width already in r4.
The result is in r0 and r5–r6 are scratch. -/
def readTwoWordBitCode : Code Basis.standard 7 :=
  .seq (.op (.const 6 1)) <|
  .seq (.branch (.lt 3 4) (.op (.bin .shiftRight 5 1 3))
    (.seq (.op (.bin .sub 5 3 4)) (.op (.bin .shiftRight 5 2 5))))
    (.op (.bin .and 0 5 6))

theorem readTwoWordBitCode_isRegOnly : IsRegOnlyCode readTwoWordBitCode := by decide

theorem read_two_word_bit_code_exec {W : ℕ} (x : Data 7)
    (hw : 0 < W) (hW : x.regs 4 = W)
    (hlo : Fits W (x.regs 1)) (hhi : Fits W (x.regs 2)) (hp : Fits W (x.regs 3)) :
    ∃ y, ExecWithin W readTwoWordBitCode x y 6 ∧
      y.regs 0 = wordBit (twoWordValue W (x.regs 1) (x.regs 2)) (x.regs 3) ∧
      (∀ i : Fin 7, i ≠ 0 → i ≠ 5 → i ≠ 6 → y.regs i = x.regs i) ∧ y.mem = x.mem := by
  let a := x.set 6 1
  have hone : Fits W 1 := fits_one hw.ne'
  have ha : ExecWithin W (.op (.const 6 1) : Code Basis.standard 7) x a 1 := ExecWithin.const hone
  have hSmall : a.regs 3 < a.regs 4 ↔ x.regs 3 < W := by simp [a, Data.set, hW]
  let c := Cond.lt (3 : Fin 7) 4
  let yes : Code Basis.standard 7 := .op (.bin .shiftRight 5 1 3)
  let no : Code Basis.standard 7 :=
    .seq (.op (.bin .sub 5 3 4)) (.op (.bin .shiftRight 5 2 5))
  let q := if x.regs 3 < W then x.regs 1 >>> x.regs 3 else x.regs 2 >>> (x.regs 3 - W)
  have hbranch : ExecWithin W (.branch c yes no) a (a.set 5 q) 4 := by
    by_cases h : x.regs 3 < W
    · have hc : c.Holds a := hSmall.mpr h
      have hf := hlo.of_le (Nat.shiftRight_le (x.regs 1) (x.regs 3))
      have he : ExecWithin W yes a (a.set 5 q) 1 := by
        simpa [yes, q, h, a, Data.set, BinOp.eval] using
          (ExecWithin.bin (f := .shiftRight) (x := a) (d := 5) (i := 1) (j := 3)
            (by simpa [a, Data.set, BinOp.eval] using hf))
      exact (ExecWithin.branch_pos hc he).mono (by decide)
    · have hc : ¬ c.Holds a := fun hh => h (hSmall.mp hh)
      let b := a.set 5 (x.regs 3 - W)
      have hf := hp.of_le (Nat.sub_le (x.regs 3) W)
      have hs : ExecWithin W (.op (.bin .sub 5 3 4)) a b 1 := by
        simpa [b, a, Data.set, hW, BinOp.eval] using
          (ExecWithin.bin (f := .sub) (x := a) (d := 5) (i := 3) (j := 4)
            (by simpa [a, Data.set, hW, BinOp.eval] using hf))
      have hq := hhi.of_le (Nat.shiftRight_le (x.regs 2) (x.regs 3 - W))
      have he : ExecWithin W (.op (.bin .shiftRight 5 2 5)) b (a.set 5 q) 1 := by
        simpa [b, q, h, a, Data.set, BinOp.eval, Function.update_idem] using
          (ExecWithin.bin (f := .shiftRight) (x := b) (d := 5) (i := 2) (j := 5)
            (by simpa [b, a, Data.set, BinOp.eval] using hq))
      exact ExecWithin.branch_neg hc (hs.seq he)
  let b := a.set 5 q
  let y := b.set 0 (q &&& 1)
  have hf : Fits W (q &&& 1) := hone.of_le (by rw [Nat.and_one_is_mod]; exact Nat.le_of_lt_succ (Nat.mod_lt q (by decide)))
  have hlast : ExecWithin W (.op (.bin .and 0 5 6)) b y 1 := by
    simpa [y, b, a, Data.set, BinOp.eval] using
      (ExecWithin.bin (f := .and) (x := b) (d := 0) (i := 5) (j := 6)
        (by simpa [b, a, Data.set, BinOp.eval] using hf))
  refine ⟨y, ha.seq (hbranch.seq hlast), ?_, ?_, rfl⟩
  · rw [twoWordValue_wordBit hlo]
    by_cases h : x.regs 3 < W <;> simp [y, Data.set, q, wordBit, h]
  · intro i h0 h5 h6
    simp [y, b, a, Data.set, h0, h5, h6]

/-- OR the bit in r0 into the mask in r1 and r2 at position r3.
The physical width is in r4 and r5 is scratch. -/
def insertTwoWordBitCode : Code Basis.standard 7 :=
  .branch (.lt 3 4)
    (.seq (.op (.bin .shiftLeft 5 0 3)) (.op (.bin .or 1 1 5)))
    (.seq (.op (.bin .sub 5 3 4)) <|
     .seq (.op (.bin .shiftLeft 5 0 5)) (.op (.bin .or 2 2 5)))

theorem insertTwoWordBitCode_isRegOnly : IsRegOnlyCode insertTwoWordBitCode := by decide

theorem insert_two_word_bit_code_exec {W : ℕ} (x : Data 7)
    (hW : x.regs 4 = W) (hlo : Fits W (x.regs 1)) (hhi : Fits W (x.regs 2))
    (hb : x.regs 0 < 2) (hp : x.regs 3 < 2 * W) :
    ∃ y, ExecWithin W insertTwoWordBitCode x y 5 ∧
      Fits W (y.regs 1) ∧ Fits W (y.regs 2) ∧
      twoWordValue W (y.regs 1) (y.regs 2) =
        twoWordValue W (x.regs 1) (x.regs 2) ||| (x.regs 0 <<< x.regs 3) ∧
      (∀ i : Fin 7, i ≠ 1 → i ≠ 2 → i ≠ 5 → y.regs i = x.regs i) ∧ y.mem = x.mem := by
  unfold insertTwoWordBitCode
  by_cases h : x.regs 3 < W
  · have hc : (Cond.lt (3 : Fin 7) 4).Holds x := by simpa [Cond.Holds, hW]
    let bit := x.regs 0 <<< x.regs 3
    let z := x.set 5 bit
    let y := z.set 1 (x.regs 1 ||| bit)
    have hf : Fits W bit := bit_shift_fit hb h
    have hl : Fits W (x.regs 1 ||| bit) := Nat.or_lt_two_pow hlo hf
    have hs : ExecWithin W (.op (.bin .shiftLeft 5 0 3)) x z 1 := ExecWithin.bin hf
    have he : ExecWithin W (.op (.bin .or 1 1 5)) z y 1 := by
      simpa [z, y, Data.set, BinOp.eval] using
        (ExecWithin.bin (f := .or) (x := z) (d := 1) (i := 1) (j := 5)
          (by simpa [z, Data.set, BinOp.eval] using hl))
    refine ⟨y, (ExecWithin.branch_pos hc (hs.seq he)).mono (by decide), ?_, ?_, ?_, ?_, rfl⟩
    · simpa [y, Data.set] using hl
    · simpa [y, z, Data.set] using hhi
    · simpa [y, z, Data.set, bit] using (twoWordValue_insertLow W (x.regs 1) (x.regs 2) (x.regs 0) (x.regs 3))
    · intro i h1 h2 h5
      simp [y, z, Data.set, h1, h5]
  · have hc : ¬ (Cond.lt (3 : Fin 7) 4).Holds x := by simpa only [Cond.holds_lt, hW] using h
    have hoff : x.regs 3 - W < W := by omega
    let z := x.set 5 (x.regs 3 - W)
    let bit := x.regs 0 <<< (x.regs 3 - W)
    let a := z.set 5 bit
    let y := a.set 2 (x.regs 2 ||| bit)
    have hs : ExecWithin W (.op (.bin .sub 5 3 4)) x z 1 := by
      simpa [z, hW, BinOp.eval] using
        (ExecWithin.bin (f := .sub) (x := x) (d := 5) (i := 3) (j := 4)
          (by simpa [hW, BinOp.eval] using (fits_self W).of_le hoff.le))
    have hf := bit_shift_fit hb hoff
    have hshift : ExecWithin W (.op (.bin .shiftLeft 5 0 5)) z a 1 := by
      simpa [z, a, bit, Data.set, BinOp.eval] using
        (ExecWithin.bin (f := .shiftLeft) (x := z) (d := 5) (i := 0) (j := 5)
          (by simpa [z, Data.set, BinOp.eval] using hf))
    have hh : Fits W (x.regs 2 ||| bit) := Nat.or_lt_two_pow hhi hf
    have he : ExecWithin W (.op (.bin .or 2 2 5)) a y 1 := by
      simpa [y, a, z, Data.set, BinOp.eval] using
        (ExecWithin.bin (f := .or) (x := a) (d := 2) (i := 2) (j := 5)
          (by simpa [a, z, Data.set, BinOp.eval] using hh))
    refine ⟨y, ExecWithin.branch_neg hc (hs.seq (hshift.seq he)), ?_, ?_, ?_, ?_, rfl⟩
    · simpa [y, a, z, Data.set] using hlo
    · simpa [y, Data.set] using hh
    · simpa [y, a, z, Data.set, bit] using
        (twoWordValue_insertHigh (lo := x.regs 1) (hi := x.regs 2) (b := x.regs 0)
          (Nat.le_of_not_gt h))
    · intro i h1 h2 h5
      simp [y, a, z, Data.set, h2, h5]

/-- Every logical position of the first stage fits in two physical words on admitted inputs. -/
theorem lagrangeWidth_first_stage_lt_twice {n W : ℕ} (hn : 2 ≤ n) (hfit : Fits W n) :
    lagrangeWidth (firstTreeStage n) < 2 * W := by
  have hcpos : Nat.clog 2 n ≠ 0 := (Nat.clog_pos (by decide) (by omega)).ne'
  have hlog : 2 ^ firstTreeStage n ≤ Nat.clog 2 n := by
    rw [TwoClient.first_tree_stage_eq_log_clog hn]
    exact Nat.pow_log_le_self 2 hcpos
  have hc := Nat.clog_le_of_le_pow (show n ≤ 2 ^ W from hfit.le)
  unfold lagrangeWidth
  rw [pow_succ]
  have := Nat.two_pow_pos (firstTreeStage n)
  omega

end DesignPIR.Lib.RAddr
