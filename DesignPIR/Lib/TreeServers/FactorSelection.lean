import DesignPIR.Lib.TreeServers.SharedEncoding
import CslibFrontier.Computability.WordRAM.BoundedExec

/-! The selected positions of a record and their letter codes in increasing order. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM RamKit

/-- Consecutive words give a selected position and its numeral-encoded letter. -/
def selectedFactorWords (record mask bits : ℕ) : ℕ → List ℕ
  | 0 => []
  | i + 1 => selectedFactorWords record mask bits i ++
      if mask.testBit i then [i, recordDigit record bits i] else []

/-- The number of emitted words is twice the number of selected positions. -/
theorem selected_factor_words_length (record mask bits i : ℕ) :
    (selectedFactorWords record mask bits i).length = 2 * sharedRank mask i := by
  induction i with
  | zero => simp [selectedFactorWords, sharedRank]
  | succ i ih =>
    rw [selectedFactorWords, List.length_append, shared_rank_succ, ih]
    cases mask.testBit i <;> simp [Nat.mul_add]

/-- With the frozen record and set encodings, each emitted row names a selected position
and carries the code of its actual letter. -/
theorem selected_factor_words_eq_record {Alphabet : Type} {w m : ℕ}
    (letter : Alphabet ≃ Fin (2 ^ m)) (z : Fin w → Alphabet) (S : Finset (Fin w)) :
    selectedFactorWords (recordCode letter z).val (recordPositionMask S) m w =
      (List.range w).flatMap fun i =>
        if hi : i < w then
          if (⟨i, hi⟩ : Fin w) ∈ S then [i, (letter (z ⟨i, hi⟩)).val] else []
        else [] := by
  have hprefix (k : ℕ) (hk : k ≤ w) :
      selectedFactorWords (recordCode letter z).val (recordPositionMask S) m k =
        (List.range k).flatMap fun i =>
          if hi : i < w then
            if (⟨i, hi⟩ : Fin w) ∈ S then [i, (letter (z ⟨i, hi⟩)).val] else []
          else [] := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hkw : k < w := by omega
      rw [selectedFactorWords, List.range_succ, List.flatMap_append, ih (by omega),
        List.flatMap_cons, List.flatMap_nil, List.append_nil, dite_eq_left hkw]
      by_cases hmem : (⟨k, hkw⟩ : Fin w) ∈ S
      · have hbit := (record_position_mask_testBit S ⟨k, hkw⟩).mpr hmem
        simp only [hbit, ite_true, hmem, record_digit_code letter z ⟨k, hkw⟩]
      · have hbit := Bool.eq_false_iff.mpr (fun h => hmem ((record_position_mask_testBit S ⟨k, hkw⟩).mp h))
        simp [hbit, hmem]
  exact hprefix w le_rfl

private theorem selected_factor_words_length_le (record mask bits i : ℕ) :
    (selectedFactorWords record mask bits i).length ≤ 2 * i := by
  induction i with
  | zero => simp [selectedFactorWords]
  | succ i ih =>
    rw [selectedFactorWords, List.length_append]
    split <;> simp only [List.length_cons, List.length_nil] <;> omega

private def factorSelectionSetup : Code Basis.standard 12 :=
  .seq (.op (.const 5 0)) <|
  .seq (.op (.const 6 1)) <|
  .seq (.op (.const 7 0)) <|
  .seq (.op (.bin .shiftLeft 8 6 3)) (.op (.bin .sub 8 8 6))

private def factorSelectionTest : Code Basis.standard 12 :=
  .seq (.op (.bin .shiftRight 9 1 5)) (.op (.bin .and 9 9 6))

private def factorSelectionDigit : Code Basis.standard 12 :=
  .seq (.op (.bin .mul 10 3 5)) <|
  .seq (.op (.bin .shiftRight 11 0 10)) (.op (.bin .and 11 11 8))

private def factorSelectionAppend : Code Basis.standard 12 :=
  .seq factorSelectionDigit <|
  .seq (.op (.store 4 5)) <|
  .seq (.op (.bin .add 4 4 6)) <|
  .seq (.op (.store 4 11)) (.op (.bin .add 4 4 6))

private def factorSelectionBody : Code Basis.standard 12 :=
  .seq factorSelectionTest <|
  .seq (.branch (.eq 9 7) (.op (.copy 4 4)) factorSelectionAppend)
    (.op (.bin .add 5 5 6))

/-- Scan the logical record width in register 2, extracting the letters at the positions
selected by register 1. Registers 0 and 3 give the packed record and bits per letter.
Register 4 advances from the destination base to the first word after the emitted rows. -/
def factorSelectionCode : Code Basis.standard 12 :=
  .seq factorSelectionSetup (.loop (.lt 5 2) factorSelectionBody)

private structure SelectionRegs (record mask width bits output i : ℕ) (x : Data 12) : Prop where
  record_reg : x.regs 0 = record
  mask_reg : x.regs 1 = mask
  width_reg : x.regs 2 = width
  bits_reg : x.regs 3 = bits
  output_reg : x.regs 4 = output
  cursor_reg : x.regs 5 = i
  one_reg : x.regs 6 = 1
  zero_reg : x.regs 7 = 0
  digit_mask : x.regs 8 = 2 ^ bits - 1

private theorem selection_setup_exec {W L record mask width bits base : ℕ} {x : Data 12}
    (hW : 0 < W) (hFit : Fits W (2 ^ bits))
    (hr : x.regs 0 = record) (hm : x.regs 1 = mask) (hw : x.regs 2 = width)
    (hb : x.regs 3 = bits) (hd : x.regs 4 = base) :
    ∃ y, ExecBounded W L factorSelectionSetup x y 5 ∧
      SelectionRegs record mask width bits base 0 y ∧ y.mem = x.mem := by
  have hzero := fits_zero W
  have hone := fits_one hW.ne'
  have hmask := hFit.of_le (Nat.sub_le _ 1)
  obtain ⟨y, hy, hr'⟩ : ∃ y, Exec W factorSelectionSetup x y 5 ∧
      SelectionRegs record mask width bits base 0 y ∧ y.mem = x.mem := by
    unfold factorSelectionSetup
    wram_exec (disch := assumption) [hb, Nat.shiftLeft_eq, one_mul]
    refine ⟨?_, rfl⟩
    constructor <;> wram_simp [hr, hm, hw, hb, hd, Nat.shiftLeft_eq, one_mul]
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by decide) hy.within, hr'⟩

private theorem selection_test_exec {W L record mask width bits dest i : ℕ} {x : Data 12}
    (h : SelectionRegs record mask width bits dest i x) (hf : Fits W mask) :
    ∃ y, ExecBounded W L factorSelectionTest x y 2 ∧ y.regs 9 = wordBit mask i ∧
      SelectionRegs record mask width bits dest i y ∧ y.mem = x.mem := by
  have hshift := hf.of_le (Nat.shiftRight_le mask i)
  have hbit : Fits W ((mask >>> i) &&& 1) := hshift.of_le Nat.and_le_left
  obtain ⟨y, hy, hp⟩ : ∃ y, Exec W factorSelectionTest x y 2 ∧ y.regs 9 = wordBit mask i ∧
      SelectionRegs record mask width bits dest i y ∧ y.mem = x.mem := by
    unfold factorSelectionTest
    wram_exec (disch := assumption) [h.mask_reg, h.cursor_reg, h.one_reg]
    refine ⟨?_, ?_, rfl⟩
    · wram_simp [h.mask_reg, h.cursor_reg, h.one_reg, wordBit]
    · constructor <;> wram_simp [h.record_reg, h.mask_reg, h.width_reg, h.bits_reg, h.output_reg,
        h.cursor_reg, h.one_reg, h.zero_reg, h.digit_mask]
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by decide) hy.within, hp⟩

private theorem selection_digit_exec {W L record mask width bits dest i : ℕ} {x : Data 12}
    (h : SelectionRegs record mask width bits dest i x) (hrecord : Fits W record)
    (hshift : Fits W (bits * i)) :
    ∃ y, ExecBounded W L factorSelectionDigit x y 3 ∧
      y.regs 11 = recordDigit record bits i ∧ SelectionRegs record mask width bits dest i y ∧ y.mem = x.mem := by
  have hword := hrecord.of_le (Nat.shiftRight_le record (bits * i))
  have hdigit : Fits W ((record >>> (bits * i)) &&& (2 ^ bits - 1)) := hword.of_le Nat.and_le_left
  obtain ⟨y, hy, hp⟩ : ∃ y, Exec W factorSelectionDigit x y 3 ∧ y.regs 11 = recordDigit record bits i ∧
      SelectionRegs record mask width bits dest i y ∧ y.mem = x.mem := by
    unfold factorSelectionDigit
    wram_exec (disch := assumption) [h.bits_reg, h.cursor_reg, h.record_reg, h.digit_mask]
    refine ⟨?_, ?_, rfl⟩
    · wram_simp [h.bits_reg, h.cursor_reg, h.record_reg, h.digit_mask, recordDigit]
    · constructor <;> wram_simp [h.record_reg, h.mask_reg, h.width_reg, h.bits_reg, h.output_reg,
        h.cursor_reg, h.one_reg, h.zero_reg, h.digit_mask]
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by decide) hy.within, hp⟩

private theorem selection_append_exec {W L record mask width bits dest i : ℕ} {x : Data 12}
    (h : SelectionRegs record mask width bits dest i x) (hrecord : Fits W record)
    (hshift : Fits W (bits * i)) (hAddr : Fits W (dest + 2)) (hBound : dest + 2 ≤ L) :
    ∃ y, ExecBounded W L factorSelectionAppend x y 7 ∧ SelectionRegs record mask width bits (dest + 2) i y ∧
      y.mem = Function.update (Function.update x.mem dest i) (dest + 1) (recordDigit record bits i) := by
  obtain ⟨a, ha, haDigit, haRegs, haMem⟩ := selection_digit_exec (L := L) h hrecord hshift
  let b := a.write dest i
  let c := b.set 4 (dest + 1)
  let d := c.write (dest + 1) (recordDigit record bits i)
  let y := d.set 4 (dest + 2)
  have hb : ExecBounded (B := Basis.standard) W L (.op (.store 4 5)) a b 1 := by
    simpa only [b, haRegs.output_reg, haRegs.cursor_reg] using
      (ExecBounded.store (B := Basis.standard) (w := W) (x := a) (a := 4) (s := 5)
        (haRegs.output_reg.symm ▸ (by omega : dest < L)))
  have hc : ExecBounded W L (.op (.bin .add 4 4 6)) b c 1 := by
    have he : BinOp.add.eval (b.regs 4) (b.regs 6) = dest + 1 := by
      simp [b, Data.write, haRegs.output_reg, haRegs.one_reg, BinOp.eval]
    dsimp only [c]
    rw [← he]
    exact ExecBounded.bin (he.symm ▸ hAddr.of_le (by omega))
  have hd : ExecBounded (B := Basis.standard) W L (.op (.store 4 11)) c d 1 := by
    have hcAddr : c.regs 4 = dest + 1 := by simp [c, Data.set]
    have hcDigit : c.regs 11 = recordDigit record bits i := by simp [c, b, Data.write, Data.set, haDigit]
    simpa only [d, hcAddr, hcDigit] using
      (ExecBounded.store (B := Basis.standard) (w := W) (x := c) (a := 4) (s := 11)
        (hcAddr.symm ▸ (by omega : dest + 1 < L)))
  have hy : ExecBounded W L (.op (.bin .add 4 4 6)) d y 1 := by
    have he : BinOp.add.eval (d.regs 4) (d.regs 6) = dest + 2 := by
      simp [d, c, b, Data.set, Data.write, haRegs.one_reg, BinOp.eval]
    dsimp only [y]
    rw [← he]
    exact ExecBounded.bin (he.symm ▸ hAddr)
  refine ⟨y, ha.seq (hb.seq (hc.seq (hd.seq hy))), ?_, ?_⟩
  · constructor <;> simp [y, d, c, b, Data.set, Data.write, haRegs.record_reg, haRegs.mask_reg,
      haRegs.width_reg, haRegs.bits_reg, haRegs.cursor_reg, haRegs.one_reg, haRegs.zero_reg, haRegs.digit_mask]
  · simp [y, d, c, b, Data.set, Data.write, haMem]

private theorem selection_advance_exec {W L record mask width bits dest i : ℕ} {x : Data 12}
    (h : SelectionRegs record mask width bits dest i x) (hf : Fits W (i + 1)) :
    ∃ y, ExecBounded W L (.op (.bin .add 5 5 6)) x y 1 ∧
      SelectionRegs record mask width bits dest (i + 1) y ∧ y.mem = x.mem := by
  let y := x.set 5 (i + 1)
  have he : BinOp.add.eval (x.regs 5) (x.regs 6) = i + 1 := by
    rw [h.cursor_reg, h.one_reg]
    rfl
  have hy : ExecBounded W L (.op (.bin .add 5 5 6)) x y 1 := by
    dsimp only [y]
    rw [← he]
    exact ExecBounded.bin (he.symm ▸ hf)
  exact ⟨y, hy, by constructor <;> simp [y, Data.set, h.record_reg, h.mask_reg, h.width_reg,
    h.bits_reg, h.output_reg, h.one_reg, h.zero_reg, h.digit_mask], rfl⟩

private theorem selection_body_exec {W L record mask width bits dest i : ℕ} {x : Data 12}
    (h : SelectionRegs record mask width bits dest i x) (hm : Fits W mask) (hr : Fits W record)
    (hi : Fits W (i + 1)) (hshift : Fits W (bits * i)) (hf : Fits W (dest + 2)) (hL : dest + 2 ≤ L) :
    let extra := if mask.testBit i then 2 else 0
    ∃ y, ExecBounded W L factorSelectionBody x y 12 ∧
      SelectionRegs record mask width bits (dest + extra) (i + 1) y ∧
      y.mem = if mask.testBit i then
        Function.update (Function.update x.mem dest i) (dest + 1) (recordDigit record bits i) else x.mem := by
  obtain ⟨a, ha, haTest, haRegs, haMem⟩ := selection_test_exec (L := L) h hm
  have haE : (Cond.eq (9 : Fin 12) 7).Holds a ↔ mask.testBit i = false := by
    rw [Cond.holds_eq, haTest, haRegs.zero_reg, test_bit_eq_decide_word_bit]
    have hbit := word_bit_lt mask i
    rcases (show wordBit mask i = 0 ∨ wordBit mask i = 1 by omega) with hb | hb <;> simp [hb]
  by_cases hs : mask.testBit i = true
  · obtain ⟨b, hb, hbRegs, hbMem⟩ := selection_append_exec haRegs hr hshift hf hL
    obtain ⟨y, hy, hyRegs, hyMem⟩ := selection_advance_exec (L := L) hbRegs hi
    have hbranch : ¬ (Cond.eq (9 : Fin 12) 7).Holds a := by simp [haE, hs]
    exact ⟨y, ha.seq ((hb.branch_neg hbranch).seq hy) |>.mono (by decide),
      by simpa only [hs, ite_true] using hyRegs, by simp only [hyMem, hbMem, haMem, hs, ite_true]⟩
  · have hs' : mask.testBit i = false := Bool.eq_false_iff.mpr hs
    have hcopy : ExecBounded (B := Basis.standard) W L (.op (.copy 4 4)) a a 1 := by
      simpa [Data.set] using (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := a) (d := 4) (s := 4))
    obtain ⟨y, hy, hyRegs, hyMem⟩ := selection_advance_exec (L := L) haRegs hi
    exact ⟨y, (ha.seq ((hcopy.branch_pos (haE.mpr hs')).seq hy)).mono (by decide),
      by simpa [hs'] using hyRegs, by simp [hyMem, haMem, hs']⟩

/-- The selected-factor routine writes the exact ordered list with a bounded address
frontier. All memory before or after the emitted words retains its original value. -/
theorem factor_selection_code_execBounded {W L record mask width bits base : ℕ} {x : Data 12}
    (hW : 0 < W) (hr : x.regs 0 = record) (hm : x.regs 1 = mask) (hw : x.regs 2 = width)
    (hb : x.regs 3 = bits) (hd : x.regs 4 = base)
    (hFitRecord : Fits W record) (hFitMask : Fits W mask) (hFitBits : Fits W (2 ^ bits))
    (hFitShift : Fits W (bits * width)) (hFitOutput : Fits W (base + 2 * width))
    (hBound : base + 2 * width ≤ L) :
    ∃ y, ExecBounded W L factorSelectionCode x y (14 * width + 7) ∧
      let row := selectedFactorWords record mask bits width
      y.regs 4 = base + row.length ∧ Block.HoldsList base row y.mem ∧
      ∀ k, k < base ∨ base + row.length ≤ k → y.mem k = x.mem k := by
  obtain ⟨a, ha, haRegs, haMem⟩ := selection_setup_exec (L := L) hW hFitBits hr hm hw hb hd
  let rows := selectedFactorWords record mask bits
  let P (i : ℕ) (s : Data 12) :=
    SelectionRegs record mask width bits (base + (rows i).length) i s ∧
    Block.HoldsList base (rows i) s.mem ∧
    ∀ k, k < base ∨ base + (rows i).length ≤ k → s.mem k = x.mem k
  have hstart : P 0 a := by
    exact ⟨by simpa [rows, selectedFactorWords] using haRegs, Block.holdsList_nil base a.mem,
      fun k _ => congrFun haMem k⟩
  have hstep (i : ℕ) (s : Data 12) (hs : P i s) (hi : i < width) :
      ∃ y, ExecBounded W L factorSelectionBody s y 12 ∧ P (i + 1) y := by
    let dest := base + (rows i).length
    have hlen := selected_factor_words_length_le record mask bits i
    have hle : dest + 2 ≤ base + 2 * width := by dsimp [dest, rows]; omega
    obtain ⟨y, hy, hyRegs, hyMem⟩ := selection_body_exec hs.1 hFitMask hFitRecord
      (hFitOutput.of_le (by omega)) (hFitShift.of_le (Nat.mul_le_mul_left _ hi.le))
      (hFitOutput.of_le hle) (hle.trans hBound)
    refine ⟨y, hy, ?_⟩
    have hrows : rows (i + 1) = rows i ++ if mask.testBit i then [i, recordDigit record bits i] else [] := rfl
    cases ht : mask.testBit i with
    | false =>
      simp only [ht, Bool.false_eq_true, ite_false, List.append_nil] at hrows hyRegs hyMem
      exact ⟨by simpa [hrows] using hyRegs, hrows.symm ▸ hyMem.symm ▸ hs.2.1,
        fun k hk => (congrFun hyMem k).trans (hs.2.2 k (by simpa [hrows] using hk))⟩
    | true =>
      simp only [ht, ite_true] at hrows hyRegs hyMem
      refine ⟨by simpa only [hrows, List.length_append, List.length_cons, List.length_nil, Nat.add_assoc] using hyRegs,
        ?_, ?_⟩
      · rw [hrows, Block.holdsList_append_iff]
        refine ⟨?_, ?_⟩
        · intro p
          apply Eq.trans _ (hs.2.1 p)
          change y.mem (base + p.val) = s.mem (base + p.val)
          have hp : p.val < (rows i).length := p.isLt
          rw [hyMem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        · intro p
          fin_cases p <;> simp [hyMem, Block.read]
      · intro k hk
        have hlength : (rows (i + 1)).length = (rows i).length + 2 := by simp [hrows]
        rw [hlength] at hk
        rw [hyMem, Function.update_of_ne (by rcases hk with h | h <;> omega),
          Function.update_of_ne (by rcases hk with h | h <;> omega)]
        exact hs.2.2 k (hk.imp id (by omega))
  let I (remaining : ℕ) (_ : Unit) (s : Data 12) := remaining ≤ width ∧ P (width - remaining) s
  have hI : I width () a := ⟨le_rfl, by simpa using hstart⟩
  obtain ⟨y, hy, hyI⟩ := ExecBounded.loop_invariant_state_additive
    (cond := .lt 5 2) (code := factorSelectionBody) (C := 0) (D := 12) I id (fun _ => 0)
    (by intro s z hz; simp [Cond.holds_lt, hz.2.1.cursor_reg, hz.2.1.width_reg])
    (by
      intro rem s z hz
      have hrem := hz.1
      have hi : width - (rem + 1) < width := by omega
      refine ⟨Cond.holds_lt.mpr (by rw [hz.2.1.cursor_reg, hz.2.1.width_reg]; exact hi), ?_⟩
      obtain ⟨u, hu, huI⟩ := hstep _ _ hz.2 hi
      exact ⟨u, by simpa using hu, ⟨by omega, by simpa only
        [show width - (rem + 1) + 1 = width - rem by omega] using huI⟩⟩)
    (s := ()) hI
  have hfinal : P width y := by simpa only [Nat.sub_zero] using hyI.2
  refine ⟨y, (ha.seq hy).mono (by simp; omega), hfinal.1.output_reg, hfinal.2⟩

end DesignPIR.Lib.TreeServers
