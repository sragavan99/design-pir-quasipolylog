import DesignPIR.Lib.RAddr.WideLoweringStores
import DesignPIR.Lib.Summaries.LoweringCheck
import DesignPIR.Lib.TreeServers.DirectPath
import DesignPIR.Lib.TwoServers.SharedCode

/-! Check and project a binary root record at the physical word width. -/

namespace DesignPIR.Lib.RAddr

open Cslib.WordRAM RamKit Summaries TreeServers
open scoped Classical

/-- A fitting database index has no high bits selected by a two-word mask. -/
theorem and_twoWordValue_of_fits {W record lo hi : ℕ}
    (hrecord : Fits W record) (hlo : Fits W lo) :
    record &&& twoWordValue W lo hi = record &&& lo := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, twoWordValue_testBit hlo]
  by_cases h : i < W
  · simp [h]
  · rw [Nat.testBit_lt_two_pow (hrecord.mono (Nat.le_of_not_gt h))]
    rfl

/-- Compare a narrow index with a two-word expanded shared restriction. -/
theorem masked_root_record_eq_iff {W record maskLow maskHigh sharedLow sharedHigh : ℕ}
    (hrecord : Fits W record) (hMaskLow : Fits W maskLow) (hSharedLow : Fits W sharedLow) :
    (record &&& twoWordValue W maskLow maskHigh) = twoWordValue W sharedLow sharedHigh ↔
      record &&& maskLow = sharedLow ∧ sharedHigh = 0 := by
  rw [and_twoWordValue_of_fits hrecord hMaskLow]
  have hf : Fits W (record &&& maskLow) := hrecord.of_le Nat.and_le_left
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hh := congrArg (· % 2 ^ W) h
      rwa [Nat.mod_eq_of_lt hf, twoWordValue_low hSharedLow] at hh
    · have hh := congrArg (· / 2 ^ W) h
      rwa [Nat.div_eq_of_lt hf, twoWordValue_high hSharedLow, eq_comm] at hh
  · rintro ⟨h, rfl⟩
    simpa [twoWordValue] using h

private def binaryRootTests : List (Cond 7 × Bool) :=
  [(.eq 5 2, true), (.eq 3 6, true)]

/-- With the record in r0, the low mask in r1 and the expanded shared word in r2 and
r3, return the compatibility flag in r4. Registers r5 and r6 are scratch. -/
def binaryRootMatchCode : Code Basis.standard 7 :=
  .seq (.op (.bin .and 5 0 1)) <|
  .seq (.op (.const 6 0)) (registerTestsCode 4 binaryRootTests)

theorem binaryRootMatchCode_bounded {W L : ℕ} (x : Data 7)
    (hW : 0 < W) (hrecord : Fits W (x.regs 0)) (hMaskLow : Fits W (x.regs 1))
    (hSharedLow : Fits W (x.regs 2)) (maskHigh : ℕ) :
    ∃ y, ExecBounded W L binaryRootMatchCode x y 7 ∧ y.regs 4 < 2 ∧
      (y.regs 4 = 1 ↔ x.regs 0 &&& twoWordValue W (x.regs 1) maskHigh =
        twoWordValue W (x.regs 2) (x.regs 3)) ∧ y.mem = x.mem := by
  let a := x.set 5 (x.regs 0 &&& x.regs 1)
  let b := a.set 6 0
  have ha : ExecWithin W (.op (.bin .and 5 0 1)) x a 1 :=
    ExecWithin.bin (hrecord.of_le Nat.and_le_left)
  have hb : ExecWithin (B := Basis.standard) W (.op (.const 6 0)) a b 1 := ExecWithin.const (fits_zero W)
  let y := b.set 4 (if RegisterTestsHold b binaryRootTests then 1 else 0)
  have hdone : ExecWithin W binaryRootMatchCode x y 7 :=
    ha.seq (hb.seq (registerTestsCode_exec hW 4 b binaryRootTests))
  refine ⟨y, ExecBounded.of_execWithin_regOnly (by decide) hdone, ?_, ?_, rfl⟩
  · dsimp only [y]
    rw [Data.set_regs_self]
    split <;> decide
  · rw [masked_root_record_eq_iff hrecord hMaskLow hSharedLow]
    simp [a, b, y, Data.set_regs, RegisterTestsHold, RegisterTestHolds, binaryRootTests, Cond.holds_eq]

private def binaryProjectInsertBank : Fin 7 → Fin 12 := ![8, 3, 4, 5, 6, 9, 11]

private def binaryProjectRead : Code Basis.standard 12 :=
  .seq (.op (.bin .add 8 1 5)) <|
  .seq (.op (.load 8 8)) <|
  .seq (.op (.bin .shiftRight 8 0 8)) (.op (.bin .and 8 8 7))

private def binaryProjectBody : Code Basis.standard 12 :=
  .seq binaryProjectRead <|
  .seq (insertTwoWordBitCode.rename binaryProjectInsertBank) (.op (.bin .add 5 5 7))

private def binaryProjectInit : Code Basis.standard 12 :=
  .seq (.op (.const 3 0)) <|
  .seq (.op (.const 4 0)) <|
  .seq (.op (.const 5 0)) <|
  .seq (.op (.width 6)) (.op (.const 7 1))

/-- Project a database index (r0) at the positions stored at r1 with length r2.
The low and high words of the projected binary record are r3 and r4. -/
def binaryRootProjectCode : Code Basis.standard 12 :=
  .seq binaryProjectInit (.loop (.lt 5 2) binaryProjectBody)

/-- Bounds for a binary root projection and its immutable position row. -/
structure BinaryRootProjectCall (W L : ℕ) (x : Data 12) (positions : ℕ → ℕ) : Prop where
  width_pos : 0 < W
  record_fits : Fits W (x.regs 0)
  count_fits : Fits W (x.regs 2)
  count_width : x.regs 2 ≤ 2 * W
  address_fits : Fits W (x.regs 1 + x.regs 2)
  address_bound : x.regs 1 + x.regs 2 ≤ L
  geometry : ∀ i < x.regs 2, x.mem (x.regs 1 + i) = positions i

private structure BinaryProjectInvariant (W : ℕ) (x : Data 12) (positions : ℕ → ℕ)
    (i : ℕ) (z : Data 12) : Prop where
  cursor : z.regs 5 = i
  record : z.regs 0 = x.regs 0
  base : z.regs 1 = x.regs 1
  limit : z.regs 2 = x.regs 2
  width : z.regs 6 = W
  one : z.regs 7 = 1
  lowFit : Fits W (z.regs 3)
  highFit : Fits W (z.regs 4)
  result : twoWordValue W (z.regs 3) (z.regs 4) = projectRecord (x.regs 0) 1 positions i
  memory : z.mem = x.mem

private theorem binaryProjectRead_exec {W L : ℕ} {x a : Data 12} {positions : ℕ → ℕ} {i : ℕ}
    (call : BinaryRootProjectCall W L x positions)
    (hI : BinaryProjectInvariant W x positions i a) (hi : i < x.regs 2) :
    ∃ b, ExecBounded W L binaryProjectRead a b 4 ∧
      b.regs 8 = wordBit (x.regs 0) (positions i) ∧ b.mem = a.mem := by
  let addr := x.regs 1 + i
  let p := a.set 8 addr
  let q := a.set 8 (positions i)
  let temp := x.regs 0 >>> positions i
  let r := a.set 8 temp
  let b := a.set 8 (wordBit (x.regs 0) (positions i))
  have haddrFit : Fits W addr := call.address_fits.of_le (by dsimp [addr]; omega)
  have haddrBound : addr < L := by have := call.address_bound; dsimp [addr]; omega
  have hp : ExecBounded W L (.op (.bin .add 8 1 5)) a p 1 := by
    simpa only [p, addr, BinOp.eval, hI.base, hI.cursor] using
      (ExecBounded.bin (f := .add) (w := W) (L := L) (x := a) (d := 8) (i := 1) (j := 5)
        (by simpa only [addr, BinOp.eval, hI.base, hI.cursor] using haddrFit))
  have hword : a.mem addr = positions i := hI.memory ▸ call.geometry i hi
  have hq : ExecBounded (B := Basis.standard) W L (.op (.load 8 8)) p q 1 := by
    have hp8 : p.regs 8 = addr := by simp [p, Data.set_regs]
    simpa [p, q, hp8, hword, Data.set_set] using
      (ExecBounded.load (B := Basis.standard) (w := W) (d := 8) (x := p) (a := 8)
        (hp8.symm ▸ haddrBound))
  have htemp : Fits W temp := call.record_fits.of_le (Nat.shiftRight_le ..)
  have hq0 : q.regs 0 = x.regs 0 := by simpa [q, Data.set_regs] using hI.record
  have hq8 : q.regs 8 = positions i := by simp [q, Data.set_regs]
  have hr : ExecBounded W L (.op (.bin .shiftRight 8 0 8)) q r 1 := by
    simpa [q, r, hq0, hq8, temp, BinOp.eval, Data.set_set] using
      (ExecBounded.bin (f := .shiftRight) (w := W) (L := L) (x := q) (d := 8) (i := 0) (j := 8)
        (by simpa only [temp, BinOp.eval, hq0, hq8] using htemp))
  have hbit : Fits W (wordBit (x.regs 0) (positions i)) :=
    (fits_one call.width_pos.ne').of_le (Nat.le_of_lt_succ (word_bit_lt ..))
  have hr8 : r.regs 8 = temp := by simp [r, Data.set_regs]
  have hr7 : r.regs 7 = 1 := by simpa [r, Data.set_regs] using hI.one
  have hb : ExecBounded W L (.op (.bin .and 8 8 7)) r b 1 := by
    simpa [r, b, hr8, hr7, wordBit, temp, BinOp.eval, Data.set_set] using
      (ExecBounded.bin (f := .and) (w := W) (L := L) (x := r) (d := 8) (i := 8) (j := 7)
        (by simpa only [wordBit, temp, BinOp.eval, hr8, hr7] using hbit))
  exact ⟨b, hp.seq (hq.seq (hr.seq hb)), by simp [b, Data.set_regs], rfl⟩

private theorem wordBit_eq_binaryDigit (record i : ℕ) :
    wordBit record i = recordDigit record 1 i := by
  simp only [word_bit_eq_div_mod, record_digit_eq_div_mod, pow_one]

private theorem binaryProjectBody_exec {W L : ℕ} {x a : Data 12} {positions : ℕ → ℕ} {i : ℕ}
    (call : BinaryRootProjectCall W L x positions)
    (hI : BinaryProjectInvariant W x positions i a) (hi : i < x.regs 2) :
    ∃ y, ExecBounded W L binaryProjectBody a y 10 ∧
      BinaryProjectInvariant W x positions (i + 1) y := by
  obtain ⟨b, hb, hb8, hbm⟩ := binaryProjectRead_exec call hI hi
  have hkeep : ∀ k ∈ ([3, 4, 5, 6] : List (Fin 12)), binaryProjectRead.Preserves k := by decide
  have hb3 := hb.regs_eq (hkeep 3 (by decide))
  have hb4 := hb.regs_eq (hkeep 4 (by decide))
  have hb5 := (hb.regs_eq (hkeep 5 (by decide))).trans hI.cursor
  have hb6 := (hb.regs_eq (hkeep 6 (by decide))).trans hI.width
  have hiW : b.regs 5 < 2 * W := by rw [hb5]; exact hi.trans_le call.count_width
  obtain ⟨c, hc, ⟨hc3, hc4, hcode, _, hcm⟩, _⟩ :=
    ExecWithin.rename_post (by decide : binaryProjectInsertBank.Injective)
      (insert_two_word_bit_code_exec (b.comap binaryProjectInsertBank) hb6
        (show Fits W (b.regs 3) by rw [hb3]; exact hI.lowFit)
        (show Fits W (b.regs 4) by rw [hb4]; exact hI.highFit)
        (show b.regs 8 < 2 by rw [hb8]; exact word_bit_lt ..) hiW)
  change Fits W (c.regs 3) at hc3
  change Fits W (c.regs 4) at hc4
  change twoWordValue W (c.regs 3) (c.regs 4) =
    twoWordValue W (b.regs 3) (b.regs 4) ||| (b.regs 8 <<< b.regs 5) at hcode
  rw [hb3, hb4, hI.result, hb8, hb5, wordBit_eq_binaryDigit] at hcode
  have hproj : twoWordValue W (c.regs 3) (c.regs 4) = projectRecord (x.regs 0) 1 positions (i + 1) := by
    rw [hcode, Nat.shiftLeft_eq, Nat.or_comm, Nat.mul_comm]
    have hlt : projectRecord (x.regs 0) 1 positions i < 2 ^ i := by
      simpa only [Nat.one_mul] using project_record_lt (x.regs 0) 1 positions i
    rw [← Nat.two_pow_add_eq_or_of_lt hlt]
    simp only [projectRecord, Finset.sum_range_succ, Nat.one_mul]
    ac_rfl
  have hpre : ∀ k ∈ ([0, 1, 2, 5, 6, 7] : List (Fin 12)),
      (binaryProjectRead.seq (insertTwoWordBitCode.rename binaryProjectInsertBank)).Preserves k := by decide
  have hcRun : ExecBounded W L (binaryProjectRead.seq (insertTwoWordBitCode.rename binaryProjectInsertBank))
      a c 9 := hb.seq (ExecBounded.of_execWithin_regOnly (by decide) hc)
  have hcReg (k : Fin 12) (hk : k ∈ _) := hcRun.regs_eq (hpre k hk)
  have hc5 := (hcReg 5 (by decide)).trans hI.cursor
  have hc7 := (hcReg 7 (by decide)).trans hI.one
  let y := c.set 5 (i + 1)
  have hf : Fits W (i + 1) := call.count_fits.of_le hi
  have hy : ExecBounded W L (.op (.bin .add 5 5 7)) c y 1 := by
    simpa only [y, BinOp.eval, hc5, hc7] using
      (ExecBounded.bin (f := .add) (w := W) (L := L) (x := c) (d := 5) (i := 5) (j := 7)
        (by simpa only [BinOp.eval, hc5, hc7] using hf))
  refine ⟨y, hb.seq ((ExecBounded.of_execWithin_regOnly (by decide) hc).seq hy), ?_⟩
  refine ⟨by simp [y, Data.set_regs], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcm.trans (hbm.trans hI.memory)⟩
  · simpa [y, Data.set_regs] using (hcReg 0 (by decide)).trans hI.record
  · simpa [y, Data.set_regs] using (hcReg 1 (by decide)).trans hI.base
  · simpa [y, Data.set_regs] using (hcReg 2 (by decide)).trans hI.limit
  · simpa [y, Data.set_regs] using (hcReg 6 (by decide)).trans hI.width
  · simpa [y, Data.set_regs] using hc7
  · simpa [y, Data.set_regs] using hc3
  · simpa [y, Data.set_regs] using hc4
  · simpa [y, Data.set_regs] using hproj

/-- The projection reads only the input position row and agrees with the existing
logical record projection for one-bit letters. -/
theorem binaryRootProjectCode_bounded {W L : ℕ} {x : Data 12} {positions : ℕ → ℕ}
    (call : BinaryRootProjectCall W L x positions) :
    ∃ y, ExecBounded W L binaryRootProjectCode x y (12 * x.regs 2 + 7) ∧
      twoWordValue W (y.regs 3) (y.regs 4) = projectRecord (x.regs 0) 1 positions (x.regs 2) ∧
      Fits W (y.regs 3) ∧ Fits W (y.regs 4) ∧ y.mem = x.mem := by
  let a := ((((x.set 3 0).set 4 0).set 5 0).set 6 W).set 7 1
  have ha : ExecBounded W L binaryProjectInit x a 5 := by
    unfold binaryProjectInit
    exact (ExecBounded.const (fits_zero W)).seq
      ((ExecBounded.const (fits_zero W)).seq ((ExecBounded.const (fits_zero W)).seq
        (ExecBounded.width.seq (ExecBounded.const (fits_one call.width_pos.ne')))))
  have ha5 : a.regs 5 = 0 := by simp [a, Data.set_regs]
  let P := BinaryProjectInvariant W x positions
  have haI : P 0 a := by
    constructor <;> simp [a, Data.set_regs, twoWordValue, projectRecord, fits_zero]
  have hstep (b : Data 12) (hb : P (b.regs 5) b) (hi : b.regs 5 < x.regs 2) :
      ∃ y, ExecBounded W L binaryProjectBody b y 10 ∧ P (b.regs 5 + 1) y ∧
        y.regs 5 = b.regs 5 + 1 := by
    obtain ⟨y, hy, hpost⟩ := binaryProjectBody_exec call hb hi
    exact ⟨y, hy, hpost, hpost.cursor⟩
  have hinit : P (a.regs 5) a := ha5.symm ▸ haI
  obtain ⟨y, hy, hyI, _⟩ := TreeMain.execBounded_loop_count (index := 5) (limit := 2)
    P (fun _ h => h.limit) hstep (by omega) hinit
  refine ⟨y, ?_, hyI.result, hyI.lowFit, hyI.highFit, hyI.memory⟩
  unfold binaryRootProjectCode
  rw [ha5, Nat.sub_zero] at hy
  exact (ha.seq hy).mono (by omega)

private def binaryForwardMatchBank : Fin 7 → Fin 17 := ![0, 1, 2, 3, 6, 11, 12]
/-- Registers of the projection routine in the root transition bank. -/
def binaryForwardProjectBank : Fin 12 → Fin 17 := ![0, 4, 5, 16, 7, 8, 9, 10, 11, 12, 13, 14]

private def binaryForwardOnMatch : Code Basis.standard 17 :=
  .seq (binaryRootProjectCode.rename binaryForwardProjectBank) (.op (.copy 0 16))

private def binaryForwardOnMismatch : Code Basis.standard 17 :=
  .seq (.op (.const 0 0)) (.op (.const 7 0))

/-- Use a normalized, expanded bit restriction at the root. Input slots 0–5 hold
the index, shared mask low word, expanded shared low word, expanded shared high
word, position base and position count. Slot 6 returns the match bit and slots 0
and 7 return the projected record, low word first. -/
def binaryRootForwardCode : Code Basis.standard 17 :=
  .seq (binaryRootMatchCode.rename binaryForwardMatchBank) <|
  .seq (.op (.const 15 1)) <|
  .branch (.eq 6 15) binaryForwardOnMatch binaryForwardOnMismatch

private theorem depositMask_count_eq_sharedRank (mask compact i : ℕ) :
    (depositMask mask compact i).2 = sharedRank mask i := by
  induction i with
  | zero => simp [depositMask, sharedRank]
  | succ i ih =>
    rw [shared_rank_succ]
    unfold depositMask
    rw [show wordBit mask i = (mask.testBit i).toNat from by
      rw [word_bit_eq_div_mod, Nat.toNat_testBit]]
    cases h : mask.testBit i <;> simp [ih]

private theorem sharedPrefixCount_eq_sharedRank (mask i : ℕ) :
    TwoServers.sharedPrefixCount mask i = sharedRank mask i := by
  induction i with
  | zero => simp [sharedRank, TwoServers.sharedPrefixCount]
  | succ i ih =>
    rw [TwoServers.sharedPrefixCount, shared_rank_succ, ih, word_bit_eq_div_mod, Nat.toNat_testBit]

private theorem expandedSharedWord_eq_depositMask (mask compact width : ℕ) :
    TwoServers.expandedSharedWord mask compact width = (depositMask mask compact width).1 := by
  induction width with
  | zero => rfl
  | succ i ih =>
    rw [TwoServers.expandedSharedWord, ih, TwoServers.sharedDigit, sharedPrefixCount_eq_sharedRank,
      ← depositMask_count_eq_sharedRank mask compact i]
    rw [depositMask.eq_2]
    by_cases h : wordBit mask i = 0
    · simp [h]
    · have hbit : wordBit mask i = 1 := by have := word_bit_lt mask i; omega
      have hlt := depositMask_mask_lt mask compact i
      rw [ite_eq_right h, hbit]
      change _ + wordBit compact (depositMask mask compact i).2 * 2 ^ i =
        _ ||| (wordBit compact (depositMask mask compact i).2 <<< i)
      rw [Nat.shiftLeft_eq, Nat.or_comm, Nat.mul_comm (wordBit compact _),
        ← Nat.two_pow_add_eq_or_of_lt hlt, Nat.add_comm]

open private depositMask_testBit from DesignPIR.Lib.SummariesAlt.TraceDecodeAgreement

/-- In the binary root, the normalized expanded match implements the compact record
descriptor exactly, even when the position mask exceeds the physical word width. -/
theorem record_mask_eq_expanded_iff_binary {record mask compact width : ℕ}
    (hmask : mask < 2 ^ width) :
    record &&& mask = TwoServers.expandedSharedWord mask compact width ↔
      recordSharedMatches record mask compact 1 width := by
  have hword (v i : ℕ) : wordBit v i = (v.testBit i).toNat := by
    rw [word_bit_eq_div_mod, Nat.toNat_testBit]
  rw [expandedSharedWord_eq_depositMask]
  constructor
  · intro h i hi hm
    have hb := congrArg (fun v : ℕ => v.testBit i) h
    rw [Nat.testBit_and, hm, Bool.and_true, depositMask_testBit,
      ite_eq_left ⟨hi, by simp [hword, hm]⟩, depositMask_count_eq_sharedRank] at hb
    rw [← wordBit_eq_binaryDigit, ← wordBit_eq_binaryDigit, hword, hword, hb]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, depositMask_testBit, depositMask_count_eq_sharedRank]
    by_cases hi : i < width
    · cases hm : mask.testBit i
      · simp [hword, hi, hm]
      · have he := h i hi hm
        rw [← wordBit_eq_binaryDigit, ← wordBit_eq_binaryDigit, hword, hword] at he
        have hb : record.testBit i = compact.testBit (sharedRank mask i) := by
          cases hr : record.testBit i <;> cases hc : compact.testBit (sharedRank mask i) <;>
            simp_all
        simp [hword, hi, hm, hb]
    · rw [Nat.testBit_lt_two_pow (hmask.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_of_not_gt hi)))]
      simp [hi]

/-- A root descriptor carries the logical masks through their two physical cells.
The position row is unchanged from the narrow descriptor representation. -/
structure BinaryRootForwardCall (W L : ℕ) (x : Data 17) (step : ForwardRecordStep) : Prop where
  binary : step.descriptor.letterBits = 1
  mask_width : step.descriptor.sharedMask < 2 ^ step.descriptor.recordWidth
  mask_low : x.regs 1 = step.descriptor.sharedMask % 2 ^ W
  shared_words : twoWordValue W (x.regs 2) (x.regs 3) =
    TwoServers.expandedSharedWord step.descriptor.sharedMask step.descriptor.sharedWord
      step.descriptor.recordWidth
  shared_low_fit : Fits W (x.regs 2)
  geom : x.regs 4 = step.descriptor.geometry
  count : x.regs 5 = step.descriptor.positionCount
  project : BinaryRootProjectCall W L (x.comap binaryForwardProjectBank) step.positions

/-- Follow the canonical binary root and return the exact logical child record in two
words. The original position row and all caller memory are preserved. -/
theorem binaryRootForwardCode_bounded {W L : ℕ} {x : Data 17} {step : ForwardRecordStep}
    (call : BinaryRootForwardCall W L x step) :
    ∃ y, ExecBounded W L binaryRootForwardCode x y (12 * step.descriptor.positionCount + 19) ∧
      y.regs 6 = (step.apply (some (x.regs 0))).isSome.toNat ∧
      (∀ record, step.apply (some (x.regs 0)) = some record →
        twoWordValue W (y.regs 0) (y.regs 7) = record ∧ Fits W (y.regs 0) ∧ Fits W (y.regs 7)) ∧
      y.mem = x.mem := by
  let high := step.descriptor.sharedMask / 2 ^ W
  have hmaskLow : Fits W (x.regs 1) := by rw [call.mask_low]; exact Nat.mod_lt _ (Nat.two_pow_pos W)
  have hmaskVal : twoWordValue W (x.regs 1) high = step.descriptor.sharedMask := by
    dsimp only [high]
    rw [call.mask_low, twoWordValue_split]
  have hx0 : Fits W (x.regs 0) := call.project.record_fits
  obtain ⟨a, ha, ⟨ha6, haMatch, ham⟩, _⟩ :=
    TreeMain.execBounded_rename_post (by decide : binaryForwardMatchBank.Injective)
      (binaryRootMatchCode_bounded (L := L) (x.comap binaryForwardMatchBank)
        call.project.width_pos hx0 hmaskLow call.shared_low_fit high)
  change a.regs 6 < 2 at ha6
  change a.regs 6 = 1 ↔ x.regs 0 &&& twoWordValue W (x.regs 1) high =
    twoWordValue W (x.regs 2) (x.regs 3) at haMatch
  rw [hmaskVal, call.shared_words, record_mask_eq_expanded_iff_binary call.mask_width] at haMatch
  change a.mem = x.mem at ham
  let b := a.set 15 1
  have hb : ExecBounded (B := Basis.standard) W L (.op (.const 15 1)) a b 1 :=
    ExecBounded.const (fits_one call.project.width_pos.ne')
  have hb15 : b.regs 15 = 1 := by simp [b, Data.set_regs]
  have hb6 : b.regs 6 = a.regs 6 := by simp [b, Data.set_regs]
  have hbranch : (Cond.eq (6 : Fin 17) 15).Holds b ↔ a.regs 6 = 1 := by
    rw [Cond.holds_eq, hb15, hb6]
  have happly : step.apply (some (x.regs 0)) =
    if a.regs 6 = 1 then some (projectRecord (x.regs 0) 1 step.positions step.descriptor.positionCount)
    else none := by
    unfold ForwardRecordStep.apply
    rw [Option.bind_some]
    dsimp only
    rw [call.binary, ← haMatch]
    by_cases hm : a.regs 6 = 1 <;> simp [hm]
  by_cases h : a.regs 6 = 1
  · have hkeep : ∀ k ∈ ([0, 4, 5] : List (Fin 17)),
        (binaryRootMatchCode.rename binaryForwardMatchBank).Preserves k := by decide
    have hb0 : b.regs 0 = x.regs 0 := by
      simpa [b, Data.set_regs] using ha.regs_eq (hkeep 0 (by decide))
    have hb4 : b.regs 4 = x.regs 4 := by
      simpa [b, Data.set_regs] using ha.regs_eq (hkeep 4 (by decide))
    have hb5 : b.regs 5 = x.regs 5 := by
      simpa [b, Data.set_regs] using ha.regs_eq (hkeep 5 (by decide))
    have hp : BinaryRootProjectCall W L (b.comap binaryForwardProjectBank) step.positions := by
      refine ⟨call.project.width_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change Fits W (b.regs 0); rwa [hb0]
      · change Fits W (b.regs 5); rw [hb5]; exact call.project.count_fits
      · change b.regs 5 ≤ 2 * W; rw [hb5]; exact call.project.count_width
      · change Fits W (b.regs 4 + b.regs 5); rw [hb4, hb5]; exact call.project.address_fits
      · change b.regs 4 + b.regs 5 ≤ L; rw [hb4, hb5]; exact call.project.address_bound
      · intro i hi
        change i < b.regs 5 at hi
        change a.mem (b.regs 4 + i) = _
        rw [hb4, ham]
        exact call.project.geometry i (hb5 ▸ hi)
    obtain ⟨c, hc, ⟨hcRecord, hc16, hc7, hcm⟩, hcf⟩ :=
      TreeMain.execBounded_rename_post (by decide : binaryForwardProjectBank.Injective)
        (binaryRootProjectCode_bounded hp)
    change twoWordValue W (c.regs 16) (c.regs 7) = projectRecord (b.regs 0) 1 step.positions (b.regs 5)
      at hcRecord
    rw [hb0, hb5, call.count] at hcRecord
    change Fits W (c.regs 16) at hc16
    change Fits W (c.regs 7) at hc7
    let y := c.set 0 (c.regs 16)
    have hy : ExecBounded (B := Basis.standard) W L (.op (.copy 0 16)) c y 1 := ExecBounded.copy
    have hy6 : y.regs 6 = 1 := by
      simp [y, Data.set_regs, hcf 6 (by decide), hb6, h]
    refine ⟨y, ?_, ?_, ?_, hcm.trans ham⟩
    · unfold binaryRootForwardCode binaryForwardOnMatch
      refine (ha.seq (hb.seq ((hc.seq hy).branch_pos (hbranch.mpr h)))).mono ?_
      change 7 + (1 + (12 * b.regs 5 + 7 + 1 + 1)) ≤ _
      rw [hb5, call.count]
      omega
    · simpa [happly, h] using hy6
    · intro record hr
      simp only [happly, h, ite_true, Option.some.injEq] at hr
      subst record
      exact ⟨by simpa [y, Data.set_regs] using hcRecord,
        by simpa [y, Data.set_regs] using hc16,
        by simpa [y, Data.set_regs] using hc7⟩
  · have hzero : a.regs 6 = 0 := by omega
    let y := (b.set 0 0).set 7 0
    have hy : ExecBounded W L binaryForwardOnMismatch b y 2 :=
      (ExecBounded.const (fits_zero W)).seq (ExecBounded.const (fits_zero W))
    refine ⟨y, ?_, ?_, ?_, ham⟩
    · unfold binaryRootForwardCode
      exact (ha.seq (hb.seq (hy.branch_neg (fun hv => h (hbranch.mp hv))))).mono (by omega)
    · simp [happly, y, Data.set_regs, hb6, hzero]
    · intro record hr
      simp [happly, h] at hr

/-- If the projected binary record fits one word, the direct child routine can
read that low word and the high word is zero. -/
theorem binaryRootForward_fitting_child {W lo hi record : ℕ} (hlo : Fits W lo)
    (hvalue : twoWordValue W lo hi = record) (hfit : Fits W record) :
    lo = record ∧ hi = 0 := by
  have hl := twoWordValue_low (hi := hi) hlo
  have hh := twoWordValue_high (hi := hi) hlo
  rw [hvalue, Nat.mod_eq_of_lt hfit] at hl
  rw [hvalue, Nat.div_eq_of_lt hfit] at hh
  exact ⟨hl.symm, hh.symm⟩

end DesignPIR.Lib.RAddr
