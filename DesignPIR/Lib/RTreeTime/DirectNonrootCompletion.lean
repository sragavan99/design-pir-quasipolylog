import DesignPIR.Lib.TreeServers.FinalTerminalSummaryPreparation
import DesignPIR.Lib.TreeServers.SharedCompletion

/-! Complete a nonroot coordinate in a one-letter-per-word array. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit SummariesAlt Tables TreeMain TreeServers

private def completionInit : Code Basis.standard 20 :=
  .seq (.op (.const 10 0)) <|
  .seq (.op (.const 11 0)) <|
  .seq (.op (.const 12 1)) <|
  .seq (.op (.const 9 1)) <|
  .seq (.op (.bin .shiftLeft 13 12 2)) <|
  .seq (.op (.bin .sub 13 13 12)) (.op (.copy 14 4))

private def completionTest (mask index : Fin 20) : Code Basis.standard 20 :=
  .seq (.op (.bin .shiftRight 15 mask index)) (.op (.bin .and 15 15 12))

private def completionAdvance : Code Basis.standard 20 :=
  .seq (.op (.bin .shiftRight 14 14 2)) (.op (.bin .add 10 10 12))

private def completionSharedRead : Code Basis.standard 20 :=
  .seq (.op (.bin .and 17 14 13)) (.op (.bin .shiftRight 14 14 2))

private def completionSharedWrite : Code Basis.standard 20 :=
  .seq (.op (.bin .add 16 0 10)) <|
  .seq (.op (.store 16 17)) (.op (.bin .add 10 10 12))

private def completionSharedBody : Code Basis.standard 20 :=
  .seq (completionTest 3 10) <|
  .seq (.branch (.eq 15 11) (.op (.const 17 0)) completionSharedRead) completionSharedWrite

private def completionTerminalInit : Code Basis.standard 20 :=
  .seq (.op (.const 10 0)) (.op (.copy 14 8))

private def completionTerminalAddress : Code Basis.standard 20 :=
  .seq (.op (.bin .add 16 5 10)) <|
  .seq (.op (.load 18 16)) <|
  .seq (.op (.bin .add 16 0 18)) (.op (.bin .and 17 14 13))

private def completionCompare : Code Basis.standard 20 :=
  .seq (.op (.load 19 16)) <|
  .branch (.eq 17 19) (.op (.copy 9 9)) (.op (.const 9 0))

private def completionTerminalStore : Code Basis.standard 20 :=
  .seq completionTerminalAddress <|
  .seq (completionTest 3 18) <|
  .seq (.branch (.eq 15 11) (.op (.copy 9 9)) completionCompare) (.op (.store 16 17))

private def completionTerminalBody : Code Basis.standard 20 :=
  .seq (completionTest 7 10) <|
  .seq (.branch (.eq 15 11) (.op (.copy 9 9)) completionTerminalStore) completionAdvance

/-- Registers 0–8 hold the destination base, parent width, letter width, shared
mask, compact shared letters, terminal position row, cutoff width, selected
cutoff mask and dense cutoff letters. Register 9 returns the consistency flag. -/
def directNonrootCompletionCode : Code Basis.standard 20 :=
  .seq completionInit <|
  .seq (.loop (.lt 10 1) completionSharedBody) <|
  .seq completionTerminalInit (.loop (.lt 10 6) completionTerminalBody)

/-- Time for initialization, the shared scan and the selected-cutoff scan. -/
def directNonrootCompletionTime (parent cutoff : ℕ) : ℕ := 12 * parent + 22 * cutoff + 13

/-- Numeric inputs and layout of the one-letter-per-word completion. -/
structure DirectNonrootCompletionAt (W L base width bits mask shared geom count selected dense : ℕ)
    (position : Fin count ↪ Fin width) (x : Data 20) : Prop where
  base_reg : x.regs 0 = base
  width_reg : x.regs 1 = width
  bits_reg : x.regs 2 = bits
  mask_reg : x.regs 3 = mask
  shared_reg : x.regs 4 = shared
  geom_reg : x.regs 5 = geom
  count_reg : x.regs 6 = count
  selected_reg : x.regs 7 = selected
  dense_reg : x.regs 8 = dense
  mask_fit : Fits W mask
  shared_fit : Fits W shared
  selected_fit : Fits W selected
  dense_fit : Fits W dense
  power_fit : Fits W (2 ^ bits)
  record_fit : Fits W (base + width)
  geometry_fit : Fits W (geom + count)
  record_bound : base + width ≤ L
  geometry_bound : geom + count ≤ L
  disjoint : DisjointWords base width geom count
  geometry : ∀ i : Fin count, x.mem (geom + i.val) = (position i).val

private structure CompletionRegs (x y : Data 20) (bits i : ℕ) : Prop where
  inputs : ∀ r : Fin 20, r.val < 9 → y.regs r = x.regs r
  cursor : y.regs 10 = i
  zero_reg : y.regs 11 = 0
  one_reg : y.regs 12 = 1
  digit_mask : y.regs 13 = 2 ^ bits - 1

private theorem CompletionRegs.of_preserve {x y z : Data 20} {bits i : ℕ}
    (h : CompletionRegs x y bits i)
    (hp : ∀ r : Fin 20, r.val < 9 ∨ 10 ≤ r.val ∧ r.val ≤ 13 → z.regs r = y.regs r) :
    CompletionRegs x z bits i :=
  ⟨fun r hr => (hp r (Or.inl hr)).trans (h.inputs r hr),
    (hp 10 (by decide)).trans h.cursor, (hp 11 (by decide)).trans h.zero_reg,
    (hp 12 (by decide)).trans h.one_reg, (hp 13 (by decide)).trans h.digit_mask⟩

private theorem shift_stream_succ (packed bits i : ℕ) :
    (packed >>> (bits * i)) >>> bits = packed >>> (bits * (i + 1)) := by
  rw [Nat.mul_succ, ← Nat.shiftRight_add]

private theorem test_is_zero (mask i : ℕ) : wordBit mask i = 0 ↔ mask.testBit i = false := by
  rw [test_bit_eq_decide_word_bit, decide_eq_false_iff_not]
  have := word_bit_lt mask i
  omega

private theorem completion_test_exec {W L : ℕ} (mask index : Fin 20) {a : Data 20}
    (hmask : Fits W (a.regs mask)) (hone : a.regs 12 = 1) :
    ∃ b, ExecBounded W L (completionTest mask index) a b 2 ∧
      b.regs 15 = wordBit (a.regs mask) (a.regs index) ∧ b.mem = a.mem ∧
      ∀ r, r ≠ 15 → b.regs r = a.regs r := by
  let u := a.set 15 (a.regs mask >>> a.regs index)
  let b := u.set 15 (wordBit (a.regs mask) (a.regs index))
  have hu : ExecBounded W L (.op (.bin .shiftRight 15 mask index)) a u 1 :=
    ExecBounded.bin (hmask.of_le (Nat.shiftRight_le ..))
  have hWord : Fits W (wordBit (a.regs mask) (a.regs index)) := hmask.of_le
    (Nat.and_le_left.trans (Nat.shiftRight_le ..))
  have hb : ExecBounded W L (.op (.bin .and 15 15 12)) u b 1 := by
    have he : BinOp.and.eval (u.regs 15) (u.regs 12) = wordBit (a.regs mask) (a.regs index) := by
      simp [u, Data.set_regs, BinOp.eval, wordBit, hone]
    rw [show b = u.set 15 (BinOp.and.eval (u.regs 15) (u.regs 12)) from congrArg (u.set 15) he.symm]
    exact ExecBounded.bin (he.symm ▸ hWord)
  exact ⟨b, hu.seq hb, Data.set_regs_self .., rfl,
    fun _ hr => (Data.set_regs_of_ne hr _).trans (Data.set_regs_of_ne hr _)⟩

private theorem completion_init_exec {W L bits : ℕ} (x : Data 20)
    (hbits : x.regs 2 = bits) (hpower : Fits W (2 ^ bits)) :
    ∃ y, ExecBounded W L completionInit x y 7 ∧ CompletionRegs x y bits 0 ∧
      y.regs 14 = x.regs 4 ∧ y.regs 9 = 1 ∧ y.mem = x.mem := by
  have hzero := fits_zero W
  have hone := hpower.of_le Nat.one_le_two_pow
  have hmask := hpower.of_le (Nat.sub_le (2 ^ bits) 1)
  obtain ⟨y, hy, hs⟩ : ∃ y, ExecWithin W completionInit x y 7 ∧
      CompletionRegs x y bits 0 ∧ y.regs 14 = x.regs 4 ∧ y.regs 9 = 1 ∧ y.mem = x.mem := by
    unfold completionInit
    wram_exec [hbits, Nat.shiftLeft_eq, one_mul]
    refine ⟨⟨?_, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    intro r hr
    have hn (k : Fin 20) (hk : 9 ≤ k.val) : r ≠ k := by rintro rfl; omega
    simp only [Data.set_regs_of_ne (hn 9 (by decide)), Data.set_regs_of_ne (hn 10 (by decide)),
      Data.set_regs_of_ne (hn 11 (by decide)), Data.set_regs_of_ne (hn 12 (by decide)),
      Data.set_regs_of_ne (hn 13 (by decide)), Data.set_regs_of_ne (hn 14 (by decide))]
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by decide) hy, hs⟩

private def sharedRecordValue (bits mask shared p : ℕ) : ℕ :=
  if mask.testBit p then recordDigit shared bits (sharedRank mask p) else 0

private theorem completion_shared_read_exec {W L bits packed rank : ℕ} {a : Data 20}
    (hb : a.regs 2 = bits) (hd : a.regs 13 = 2 ^ bits - 1) (hp : a.regs 14 = packed >>> (bits * rank))
    (hpower : Fits W (2 ^ bits)) (hpacked : Fits W packed) :
    ∃ b, ExecBounded W L completionSharedRead a b 2 ∧
      b.regs 17 = recordDigit packed bits rank ∧
      b.regs 14 = packed >>> (bits * (rank + 1)) ∧ b.mem = a.mem ∧
      ∀ r, r ≠ 14 → r ≠ 17 → b.regs r = a.regs r := by
  have hDigit := hpower.of_le (record_digit_lt packed bits rank).le
  unfold recordDigit at hDigit
  have hShift := hpacked.of_le (Nat.shiftRight_le packed (bits * (rank + 1)))
  obtain ⟨b, hbExec, hrest⟩ : ∃ b, ExecWithin W completionSharedRead a b 2 ∧
      b.regs 17 = recordDigit packed bits rank ∧ b.regs 14 = packed >>> (bits * (rank + 1)) ∧
      b.mem = a.mem ∧ ∀ r, r ≠ 14 → r ≠ 17 → b.regs r = a.regs r := by
    unfold completionSharedRead
    wram_exec [hb, hd, hp, shift_stream_succ]
    exact ⟨rfl, rfl, rfl, fun _ h14 h17 =>
      (Data.set_regs_of_ne h14 _).trans (Data.set_regs_of_ne h17 _)⟩
  exact ⟨b, ExecBounded.of_execWithin_regOnly (by decide) hbExec, hrest⟩

private theorem completion_shared_write_exec {W L base i v : ℕ} {a : Data 20}
    (ha0 : a.regs 0 = base) (ha10 : a.regs 10 = i) (ha12 : a.regs 12 = 1) (ha17 : a.regs 17 = v)
    (hFit : Fits W (base + i)) (hBound : base + i < L) (hNext : Fits W (i + 1)) :
    ∃ b, ExecBounded W L completionSharedWrite a b 3 ∧ b.regs 10 = i + 1 ∧
      b.mem = Function.update a.mem (base + i) v ∧
      ∀ r, r ≠ 10 → r ≠ 16 → b.regs r = a.regs r := by
  let s := a.set 16 (base + i)
  let t := s.write (base + i) v
  let b := t.set 10 (i + 1)
  have hs : ExecBounded W L (.op (.bin .add 16 0 10)) a s 1 := by
    simpa [s, BinOp.eval, ha0, ha10] using
      (ExecBounded.bin (x := a) (L := L) (f := .add) (d := 16) (i := 0) (j := 10)
        (by simpa [BinOp.eval, ha0, ha10] using hFit))
  have ht : ExecBounded (B := Basis.standard) W L (.op (.store 16 17)) s t 1 := by
    simpa [s, t, Data.set_regs, ha17] using
      (ExecBounded.store (B := Basis.standard) (w := W) (L := L) (x := s) (a := 16) (s := 17)
        (by simpa [s, Data.set_regs] using hBound))
  have hb : ExecBounded W L (.op (.bin .add 10 10 12)) t b 1 := by
    simpa [b, t, s, Data.set_regs, BinOp.eval, ha10, ha12] using
      (ExecBounded.bin (x := t) (L := L) (f := .add) (d := 10) (i := 10) (j := 12)
        (by simpa [t, s, Data.set_regs, BinOp.eval, ha10, ha12] using hNext))
  exact ⟨b, hs.seq (ht.seq hb), Data.set_regs_self .., rfl,
    fun _ h10 h16 => (Data.set_regs_of_ne h10 _).trans (Data.set_regs_of_ne h16 _)⟩

private structure SharedCompletionState (x y : Data 20) (base bits mask shared i : ℕ) : Prop where
  regs : CompletionRegs x y bits i
  stream : y.regs 14 = shared >>> (bits * sharedRank mask i)
  flag : y.regs 9 = 1
  prefix_values : ∀ p < i, y.mem (base + p) = sharedRecordValue bits mask shared p
  frame : FrameWords x y base i

private theorem completion_shared_body_exec {W L base width bits mask shared geom count selected dense i : ℕ}
    {φ : Fin count ↪ Fin width} {x a : Data 20}
    (call : DirectNonrootCompletionAt W L base width bits mask shared geom count selected dense φ x)
    (h : SharedCompletionState x a base bits mask shared i) (hi : i < width) :
    ∃ y, ExecBounded W L completionSharedBody a y 9 ∧
      SharedCompletionState x y base bits mask shared (i + 1) ∧ y.regs 10 = a.regs 10 + 1 := by
  have ha3 := (h.regs.inputs 3 (by decide)).trans call.mask_reg
  obtain ⟨b, hb, hbBit, hbMem, hbRegs⟩ :=
    completion_test_exec (L := L) 3 10 (ha3.symm ▸ call.mask_fit) h.regs.one_reg
  rw [ha3, h.regs.cursor] at hbBit
  have hbZero := (hbRegs 11 (by decide)).trans h.regs.zero_reg
  have hb14 := (hbRegs 14 (by decide)).trans h.stream
  have hOut : ∃ c,
      ExecBounded W L (.branch (.eq 15 11) (.op (.const 17 0)) completionSharedRead) b c 4 ∧
      c.regs 17 = sharedRecordValue bits mask shared i ∧
      c.regs 14 = shared >>> (bits * sharedRank mask (i + 1)) ∧ c.mem = b.mem ∧
      ∀ r, r ≠ 14 → r ≠ 17 → c.regs r = b.regs r := by
    by_cases hbit : mask.testBit i = true
    · have hcond : ¬ (Cond.eq 15 11).Holds b := by
        rw [Cond.holds_eq, hbBit, hbZero, test_is_zero, hbit]
        decide
      obtain ⟨c, hc, hcDigit, hcShift, hcMem, hcKeep⟩ :=
        completion_shared_read_exec (L := L)
          ((hbRegs 2 (by decide)).trans ((h.regs.inputs 2 (by decide)).trans call.bits_reg))
          ((hbRegs 13 (by decide)).trans h.regs.digit_mask) hb14 call.power_fit call.shared_fit
      refine ⟨c, hc.branch_neg hcond, ?_, ?_, hcMem, hcKeep⟩
      · simpa [sharedRecordValue, hbit] using hcDigit
      · simpa [shared_rank_succ, hbit] using hcShift
    · have hfalse := Bool.eq_false_iff.mpr hbit
      have hcond : (Cond.eq 15 11).Holds b := by rw [Cond.holds_eq, hbBit, hbZero, test_is_zero, hfalse]
      let c := b.set 17 0
      have hc : ExecBounded (B := Basis.standard) W L (.op (.const 17 0)) b c 1 := ExecBounded.const (fits_zero W)
      refine ⟨c, (hc.branch_pos hcond).mono (by decide), ?_, ?_, rfl,
        fun _ _ h17 => Data.set_regs_of_ne h17 _⟩
      · simp [c, Data.set_regs, sharedRecordValue, hfalse]
      · simp [c, Data.set_regs, shared_rank_succ, hfalse, hb14]
  obtain ⟨c, hc, hcDigit, hcStream, hcMem, hcRegs⟩ := hOut
  have hcKeep (r : Fin 20) (h14 : r ≠ 14) (h17 : r ≠ 17) (h15 : r ≠ 15) :
      c.regs r = a.regs r := (hcRegs r h14 h17).trans (hbRegs r h15)
  obtain ⟨y, hy, hyIndex, hyMem, hyRegs⟩ := completion_shared_write_exec (L := L)
    ((hcKeep 0 (by decide) (by decide) (by decide)).trans ((h.regs.inputs 0 (by decide)).trans call.base_reg))
    ((hcKeep 10 (by decide) (by decide) (by decide)).trans h.regs.cursor)
    ((hcKeep 12 (by decide) (by decide) (by decide)).trans h.regs.one_reg)
    hcDigit (call.record_fit.of_le (by omega)) (by have := call.record_bound; omega)
    (call.record_fit.of_le (by omega))
  have hMem : y.mem = Function.update a.mem (base + i) (sharedRecordValue bits mask shared i) := by
    rw [hyMem, hcMem, hbMem]
  have hKeep (r : Fin 20) (hr : r.val < 10 ∨ 11 ≤ r.val ∧ r.val ≤ 13) : y.regs r = a.regs r := by
    have hn (q : Fin 20) (hlo : 14 ≤ q.val) : r ≠ q := by rintro rfl; omega
    exact (hyRegs r (by rintro rfl; omega) (hn 16 (by decide))).trans
      (hcKeep r (hn 14 (by decide)) (hn 17 (by decide)) (hn 15 (by decide)))
  refine ⟨y, hb.seq (hc.seq hy), ⟨⟨?_, hyIndex, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro r hr
    exact (hKeep r (Or.inl (by omega))).trans (h.regs.inputs r hr)
  · exact (hKeep 11 (by decide)).trans h.regs.zero_reg
  · exact (hKeep 12 (by decide)).trans h.regs.one_reg
  · exact (hKeep 13 (by decide)).trans h.regs.digit_mask
  · exact (hyRegs 14 (by decide) (by decide)).trans hcStream
  · exact (hKeep 9 (by decide)).trans h.flag
  · intro p hp
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hp) with hlt | rfl
    · rw [hMem, Function.update_of_ne (by omega), h.prefix_values p hlt]
    · rw [hMem, Function.update_self]
  · intro p hp
    rw [hMem, Function.update_of_ne (by unfold OutsideWords at hp; omega)]
    exact h.frame p (by unfold OutsideWords at *; omega)
  · rw [hyIndex, h.regs.cursor]

private theorem completion_terminal_address_exec {W L base geom i p m packed : ℕ} {a : Data 20}
    (h0 : a.regs 0 = base) (h5 : a.regs 5 = geom) (h10 : a.regs 10 = i)
    (h13 : a.regs 13 = 2 ^ m - 1) (h14 : a.regs 14 = packed >>> (m * i))
    (hGeom : a.mem (geom + i) = p) (hGeomFit : Fits W (geom + i)) (hGeomBound : geom + i < L)
    (hOutFit : Fits W (base + p)) (hPower : Fits W (2 ^ m)) :
    ∃ b, ExecBounded W L completionTerminalAddress a b 4 ∧
      b.regs 18 = p ∧ b.regs 16 = base + p ∧ b.regs 17 = recordDigit packed m i ∧ b.mem = a.mem := by
  let t := a.set 16 (geom + i)
  let u := t.set 18 p
  let v := u.set 16 (base + p)
  let b := v.set 17 (recordDigit packed m i)
  have ht : ExecBounded W L (.op (.bin .add 16 5 10)) a t 1 := by
    simpa [t, BinOp.eval, h5, h10] using
      (ExecBounded.bin (x := a) (L := L) (f := .add) (d := 16) (i := 5) (j := 10)
        (by simpa [BinOp.eval, h5, h10] using hGeomFit))
  have hu : ExecBounded (B := Basis.standard) W L (.op (.load 18 16)) t u 1 := by
    simpa [t, u, Data.set_regs, hGeom] using
      (ExecBounded.load (B := Basis.standard) (w := W) (L := L) (x := t) (a := 16) (d := 18)
        (by simpa [t, Data.set_regs] using hGeomBound))
  have hv : ExecBounded W L (.op (.bin .add 16 0 18)) u v 1 := by
    simpa [v, u, t, BinOp.eval, Data.set_regs, h0] using
      (ExecBounded.bin (x := u) (L := L) (f := .add) (d := 16) (i := 0) (j := 18)
        (by simpa [u, t, BinOp.eval, Data.set_regs, h0] using hOutFit))
  have hb : ExecBounded W L (.op (.bin .and 17 14 13)) v b 1 := by
    have hfit := hPower.of_le (record_digit_lt packed m i).le
    simpa [b, v, u, t, BinOp.eval, Data.set_regs, h13, h14, recordDigit] using
      (ExecBounded.bin (x := v) (L := L) (f := .and) (d := 17) (i := 14) (j := 13)
        (by simpa [v, u, t, BinOp.eval, Data.set_regs, h13, h14, recordDigit] using hfit))
  exact ⟨b, ht.seq (hu.seq (hv.seq hb)), by simp [b, v, u, Data.set_regs],
    by simp [b, v, Data.set_regs], Data.set_regs_self .., rfl⟩

private theorem completion_compare_exec {W L address digit : ℕ} {a : Data 20}
    (h16 : a.regs 16 = address) (h17 : a.regs 17 = digit) (hBound : address < L) :
    ∃ b, ExecBounded W L completionCompare a b 4 ∧
      b.regs 9 = (if a.mem address = digit then a.regs 9 else 0) ∧ b.mem = a.mem := by
  let u := a.set 19 (a.mem address)
  have hu : ExecBounded (B := Basis.standard) W L (.op (.load 19 16)) a u 1 := by
    simpa [u, h16] using
      (ExecBounded.load (B := Basis.standard) (w := W) (L := L) (x := a) (a := 16) (d := 19)
        (h16.symm ▸ hBound))
  have huCond : (Cond.eq 17 19).Holds u ↔ digit = a.mem address := by simp [Cond.holds_eq, u, Data.set_regs, h17]
  by_cases he : a.mem address = digit
  · have hcopy : ExecBounded (B := Basis.standard) W L (.op (.copy 9 9)) u u 1 := by
      have hh : u.set 9 (u.regs 9) = u :=
        Data.ext (by rw [Data.set_regs, Function.update_eq_self]) rfl
      simpa only [hh] using
        (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := u) (d := 9) (s := 9))
    exact ⟨u, (hu.seq (hcopy.branch_pos (huCond.mpr he.symm))).mono (by decide),
      by simp [u, Data.set_regs, he], rfl⟩
  · let b := u.set 9 0
    have hb : ExecBounded (B := Basis.standard) W L (.op (.const 9 0)) u b 1 := ExecBounded.const (fits_zero W)
    exact ⟨b, hu.seq (hb.branch_neg fun h => he (huCond.mp h).symm),
      by simp [b, Data.set_regs, he], rfl⟩

private theorem completion_copy_flag {W L : ℕ} (x : Data 20) :
    ExecBounded (B := Basis.standard) W L (.op (.copy 9 9)) x x 1 := by
  have h : x.set 9 (x.regs 9) = x := Data.ext (by rw [Data.set_regs, Function.update_eq_self]) rfl
  simpa only [h] using
    (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := x) (d := 9) (s := 9))

private theorem completion_terminal_store_exec
    {W L base width bits mask shared geom count selected dense i : ℕ}
    {φ : Fin count ↪ Fin width} {x a : Data 20}
    (call : DirectNonrootCompletionAt W L base width bits mask shared geom count selected dense φ x)
    (h : CompletionRegs x a bits i) (hi : i < count) (h14 : a.regs 14 = dense >>> (bits * i))
    (hFrame : FrameWords x a base width) :
    let p := (φ ⟨i, hi⟩).val
    let digit := recordDigit dense bits i
    ∃ b, ExecBounded W L completionTerminalStore a b 13 ∧
      b.regs 9 = (if mask.testBit p ∧ a.mem (base + p) ≠ digit then 0 else a.regs 9) ∧
      b.mem = Function.update a.mem (base + p) digit := by
  intro p digit
  have hp : p < width := (φ ⟨i, hi⟩).isLt
  have hgeom : a.mem (geom + i) = p :=
    (hFrame _ (outside_words_of_disjoint call.disjoint hi)).trans (call.geometry ⟨i, hi⟩)
  have hOutBound : base + p < L := (Nat.add_lt_add_left hp _).trans_le call.record_bound
  obtain ⟨b, hb, hb18, hb16, hb17, hbMem⟩ := completion_terminal_address_exec (L := L)
    ((h.inputs 0 (by decide)).trans call.base_reg) ((h.inputs 5 (by decide)).trans call.geom_reg)
    h.cursor h.digit_mask h14 hgeom (call.geometry_fit.of_le (by omega))
    ((Nat.add_lt_add_left hi _).trans_le call.geometry_bound)
    (call.record_fit.of_le (by omega)) call.power_fit
  have hb3 := (hb.regs_eq (by decide : completionTerminalAddress.Preserves 3)).trans
    ((h.inputs 3 (by decide)).trans call.mask_reg)
  obtain ⟨c, hc, hcBit, hcMem, hcRegs⟩ := completion_test_exec (L := L) 3 18
    (hb3.symm ▸ call.mask_fit)
    ((hb.regs_eq (by decide : completionTerminalAddress.Preserves 12)).trans h.one_reg)
  rw [hb3, hb18] at hcBit
  have hc16 := (hcRegs 16 (by decide)).trans hb16
  have hc17 := (hcRegs 17 (by decide)).trans hb17
  have hc9 := (hcRegs 9 (by decide)).trans (hb.regs_eq (by decide : completionTerminalAddress.Preserves 9))
  have hc11 := (hcRegs 11 (by decide)).trans
    ((hb.regs_eq (by decide : completionTerminalAddress.Preserves 11)).trans h.zero_reg)
  have hcond : (Cond.eq 15 11).Holds c ↔ mask.testBit p = false := by
    rw [Cond.holds_eq, hcBit, hc11, test_is_zero]
  have hCheck : ∃ s, ExecBounded W L
      (.branch (.eq 15 11) (.op (.copy 9 9)) completionCompare) c s 6 ∧
      s.regs 9 = (if mask.testBit p ∧ a.mem (base + p) ≠ digit then 0 else a.regs 9) ∧
      s.mem = a.mem := by
    by_cases hs : mask.testBit p = true
    · obtain ⟨s, hsCode, hsFlag, hsMem⟩ := completion_compare_exec (L := L) hc16 hc17 hOutBound
      refine ⟨s, hsCode.branch_neg (fun ht => by rw [hcond, hs] at ht; contradiction), ?_,
        hsMem.trans (hcMem.trans hbMem)⟩
      rw [hsFlag, hc9, hcMem, hbMem]
      by_cases he : a.mem (base + p) = digit <;> simp [hs, digit, he]
    · have hfalse := Bool.eq_false_iff.mpr hs
      exact ⟨c, ((completion_copy_flag c).branch_pos (hcond.mpr hfalse)).mono (by decide),
        by simp [hfalse, hc9], hcMem.trans hbMem⟩
  obtain ⟨s, hs, hsFlag, hsMem⟩ := hCheck
  have hs16 : s.regs 16 = base + p := (hs.regs_eq (by decide)).trans hc16
  have hs17 : s.regs 17 = digit := (hs.regs_eq (by decide)).trans hc17
  let y := s.write (base + p) digit
  have hy : ExecBounded (B := Basis.standard) W L (.op (.store 16 17)) s y 1 := by
    simpa [y, hs16, hs17] using
      (ExecBounded.store (B := Basis.standard) (w := W) (L := L) (x := s) (a := 16) (s := 17)
        (hs16.symm ▸ hOutBound))
  exact ⟨y, hb.seq (hc.seq (hs.seq hy)), hsFlag, by simp [y, Data.write, hsMem]⟩

private theorem completion_advance_exec {W L bits packed i : ℕ} {a : Data 20}
    (h2 : a.regs 2 = bits) (h10 : a.regs 10 = i) (h12 : a.regs 12 = 1)
    (h14 : a.regs 14 = packed >>> (bits * i)) (hPacked : Fits W packed)
    (hIndex : Fits W (i + 1)) :
    ∃ b, ExecBounded W L completionAdvance a b 2 ∧ b.regs 10 = i + 1 ∧
      b.regs 14 = packed >>> (bits * (i + 1)) ∧ b.mem = a.mem := by
  have hShift := hPacked.of_le (Nat.shiftRight_le packed (bits * (i + 1)))
  obtain ⟨b, hb, hrest⟩ : ∃ b, ExecWithin W completionAdvance a b 2 ∧ b.regs 10 = i + 1 ∧
      b.regs 14 = packed >>> (bits * (i + 1)) ∧ b.mem = a.mem := by
    unfold completionAdvance
    wram_exec [h2, h10, h12, h14, shift_stream_succ]
    exact ⟨rfl, rfl, rfl⟩
  exact ⟨b, ExecBounded.of_execWithin_regOnly (by decide) hb, hrest⟩

private def completionMatches {count width : ℕ} (φ : Fin count ↪ Fin width)
    (bits mask shared selected dense i : ℕ) : Prop :=
  ∀ k : Fin count, k.val < i → selected.testBit k.val = true → mask.testBit (φ k).val = true →
    recordDigit dense bits k.val = recordDigit shared bits (sharedRank mask (φ k).val)

private structure TerminalCompletionState {count width : ℕ} (φ : Fin count ↪ Fin width)
    (x y : Data 20) (base bits mask shared selected dense i : ℕ) : Prop where
  regs : CompletionRegs x y bits i
  stream : y.regs 14 = dense >>> (bits * i)
  flag_bit : y.regs 9 < 2
  consistent : y.regs 9 = 1 ↔ completionMatches φ bits mask shared selected dense i
  assigned : ∀ k : Fin count, k.val < i → selected.testBit k.val = true →
    y.mem (base + (φ k).val) = recordDigit dense bits k.val
  untouched : ∀ p : Fin width,
    (∀ k : Fin count, k.val < i → selected.testBit k.val = true → φ k ≠ p) →
    y.mem (base + p.val) = sharedRecordValue bits mask shared p.val
  frame : FrameWords x y base width

private theorem completion_matches_succ {count width bits mask shared selected dense i : ℕ}
    (φ : Fin count ↪ Fin width) (hi : i < count) :
    completionMatches φ bits mask shared selected dense (i + 1) ↔
      completionMatches φ bits mask shared selected dense i ∧
      (selected.testBit i = true → mask.testBit (φ ⟨i, hi⟩).val = true →
        recordDigit dense bits i = recordDigit shared bits (sharedRank mask (φ ⟨i, hi⟩).val)) := by
  constructor
  · intro h
    exact ⟨fun k hk => h k (Nat.lt_succ_of_lt hk), h ⟨i, hi⟩ (Nat.lt_succ_self _)⟩
  · rintro ⟨h, hNow⟩ k hk hkSel hkMask
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | he
    · exact h k hlt hkSel hkMask
    · have he' : k = ⟨i, hi⟩ := Fin.ext he
      subst k
      exact hNow hkSel hkMask

private theorem completion_terminal_body_exec
    {W L base width bits mask shared geom count selected dense i : ℕ}
    {φ : Fin count ↪ Fin width} {x a : Data 20}
    (call : DirectNonrootCompletionAt W L base width bits mask shared geom count selected dense φ x)
    (h : TerminalCompletionState φ x a base bits mask shared selected dense i) (hi : i < count) :
    ∃ y, ExecBounded W L completionTerminalBody a y 19 ∧
      TerminalCompletionState φ x y base bits mask shared selected dense (i + 1) ∧
      y.regs 10 = a.regs 10 + 1 := by
  let k : Fin count := ⟨i, hi⟩
  let p := φ k
  let digit := recordDigit dense bits i
  have ha7 := (h.regs.inputs 7 (by decide)).trans call.selected_reg
  obtain ⟨b, hb, hbBit, hbMem, hbRegs⟩ :=
    completion_test_exec (L := L) 7 10 (ha7.symm ▸ call.selected_fit) h.regs.one_reg
  rw [ha7, h.regs.cursor] at hbBit
  have hb0 := h.regs.of_preserve (fun r hr => hbRegs r (by rintro rfl; norm_num at hr))
  have hb14 := (hbRegs 14 (by decide)).trans h.stream
  have hb9 := hbRegs 9 (by decide)
  have hcond : (Cond.eq 15 11).Holds b ↔ selected.testBit i = false := by
    rw [Cond.holds_eq, hbBit, hb0.zero_reg, test_is_zero]
  have hUnchanged : a.mem (base + p.val) = sharedRecordValue bits mask shared p.val := by
    apply h.untouched p
    intro t ht _ he
    have eq := congrArg Fin.val (φ.injective (show φ t = φ k from he))
    change t.val = i at eq
    omega
  let bad := mask.testBit p.val = true ∧ sharedRecordValue bits mask shared p.val ≠ digit
  have hPatch : ∃ c, ExecBounded W L
      (.branch (.eq 15 11) (.op (.copy 9 9)) completionTerminalStore) b c 15 ∧
      c.regs 9 = (if selected.testBit i = true ∧ bad then 0 else a.regs 9) ∧
      c.mem = (if selected.testBit i then Function.update a.mem (base + p.val) digit else a.mem) := by
    by_cases hSel : selected.testBit i = true
    · obtain ⟨c, hc, hcFlag, hcMem⟩ := completion_terminal_store_exec (L := L)
        call hb0 hi hb14 (fun addr ha => (congrFun hbMem addr).trans (h.frame addr ha))
      have hn : ¬ (Cond.eq 15 11).Holds b := by rw [hcond, hSel]; decide
      refine ⟨c, hc.branch_neg hn, ?_, ?_⟩
      · simpa [bad, p, k, digit, hSel, hbMem, hUnchanged, hb9] using hcFlag
      · simpa [p, k, digit, hSel, hbMem] using hcMem
    · have hFalse := Bool.eq_false_iff.mpr hSel
      exact ⟨b, ((completion_copy_flag b).branch_pos (hcond.mpr hFalse)).mono (by decide),
        by simp [hFalse, hb9], by simpa [hFalse] using hbMem⟩
  obtain ⟨c, hc, hcFlag, hcMem⟩ := hPatch
  have hcPres (r : Fin 20) (hr : r.val < 9 ∨ 10 ≤ r.val ∧ r.val ≤ 14) :
      c.regs r = b.regs r := hc.regs_eq
    ((by decide : ∀ r : Fin 20, r.val < 9 ∨ 10 ≤ r.val ∧ r.val ≤ 14 →
      (Code.branch (.eq 15 11) (.op (.copy 9 9)) completionTerminalStore).Preserves r) r hr)
  have hc0 := hb0.of_preserve (fun r hr => hcPres r (hr.imp id fun h => ⟨h.1, by omega⟩))
  obtain ⟨y, hy, hy10, hy14, hyMem⟩ := completion_advance_exec (L := L)
    ((hc0.inputs 2 (by decide)).trans call.bits_reg) hc0.cursor hc0.one_reg
    ((hcPres 14 (by decide)).trans hb14) call.dense_fit (call.geometry_fit.of_le (by omega))
  have hyPres (r : Fin 20) (hr : r ≠ 10) (hr' : r ≠ 14) : y.regs r = c.regs r :=
    hy.regs_eq ((by decide : ∀ r : Fin 20, r ≠ 10 → r ≠ 14 → completionAdvance.Preserves r) r hr hr')
  have hyFlag := (hyPres 9 (by decide) (by decide)).trans hcFlag
  have hMem := hyMem.trans hcMem
  refine ⟨y, hb.seq (hc.seq hy), ⟨⟨?_, hy10, ?_, ?_, ?_⟩, hy14, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro r hr
    exact (hyPres r (by rintro rfl; omega) (by rintro rfl; omega)).trans (hc0.inputs r hr)
  · exact (hyPres 11 (by decide) (by decide)).trans hc0.zero_reg
  · exact (hyPres 12 (by decide) (by decide)).trans hc0.one_reg
  · exact (hyPres 13 (by decide) (by decide)).trans hc0.digit_mask
  · rw [hyFlag]
    split
    · decide
    · exact h.flag_bit
  · have hStep : (¬ (selected.testBit i = true ∧ bad)) ↔
        (selected.testBit i = true → mask.testBit p.val = true →
          digit = recordDigit shared bits (sharedRank mask p.val)) := by
      unfold bad
      constructor
      · intro hn hs hm
        by_contra he
        exact hn ⟨hs, hm, by simpa [sharedRecordValue, hm, ne_comm] using he⟩
      · intro hh hs
        exact hs.2.2 (by simpa [sharedRecordValue, hs.2.1] using (hh hs.1 hs.2.1).symm)
    rw [hyFlag, completion_matches_succ φ hi]
    by_cases hf : selected.testBit i = true ∧ bad
    · have hbad : ¬ (selected.testBit i = true → mask.testBit p.val = true →
          digit = recordDigit shared bits (sharedRank mask p.val)) := fun hgood => (hStep.mpr hgood) hf
      rw [ite_eq_left hf]
      constructor
      · intro hz
        exact (by decide : (0 : ℕ) ≠ 1) hz |>.elim
      · intro hh
        exact (hbad hh.2).elim
    · rw [ite_eq_right hf, h.consistent]
      exact (and_iff_left (hStep.mp hf)).symm
  · intro t ht htSel
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ ht) with hlt | he
    · rw [hMem]
      by_cases hs : selected.testBit i = true
      · have hne : base + (φ t).val ≠ base + p.val := by
          intro heq
          have hj := congrArg Fin.val (φ.injective (Fin.ext (by omega : (φ t).val = p.val)))
          change t.val = i at hj
          omega
        rw [ite_eq_left hs, Function.update_of_ne hne]
        exact h.assigned t hlt htSel
      · rw [ite_eq_right hs]
        exact h.assigned t hlt htSel
    · have he' : t = k := Fin.ext he
      subst t
      rw [hMem, ite_eq_left htSel, Function.update_self]
  · intro t ht
    rw [hMem]
    by_cases hs : selected.testBit i = true
    · have hd : p ≠ t := ht k (Nat.lt_succ_self _) hs
      have hne : base + p.val ≠ base + t.val := by
        intro he
        exact hd (Fin.ext (by omega))
      rw [ite_eq_left hs, Function.update_of_ne hne.symm]
      exact h.untouched t fun u hu => ht u (Nat.lt_succ_of_lt hu)
    · rw [ite_eq_right hs]
      exact h.untouched t fun u hu => ht u (Nat.lt_succ_of_lt hu)
  · intro addr ha
    rw [hMem]
    by_cases hs : selected.testBit i = true
    · rw [ite_eq_left hs, Function.update_of_ne (by
        have := p.isLt
        unfold OutsideWords at ha
        omega)]
      exact h.frame addr ha
    · rw [ite_eq_right hs]
      exact h.frame addr ha
  · rw [hy10, h.regs.cursor]

private theorem completion_terminal_init_exec {W L : ℕ} (b : Data 20) :
    ∃ c, ExecBounded W L completionTerminalInit b c 2 ∧
      c.regs 10 = 0 ∧ c.regs 14 = b.regs 8 ∧ c.mem = b.mem ∧
      ∀ r, r ≠ 10 → r ≠ 14 → c.regs r = b.regs r := by
  let u := b.set 10 0
  let c := u.set 14 (b.regs 8)
  have hu : ExecBounded (B := Basis.standard) W L (.op (.const 10 0)) b u 1 :=
    ExecBounded.const (fits_zero W)
  have hc : ExecBounded (B := Basis.standard) W L (.op (.copy 14 8)) u c 1 := by
    simpa [c, u, Data.set_regs] using
      (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := u) (d := 14) (s := 8))
  exact ⟨c, hu.seq hc, by simp [c, u, Data.set_regs], Data.set_regs_self .., rfl,
    fun _ h10 h14 => (Data.set_regs_of_ne h14 _).trans (Data.set_regs_of_ne h10 _)⟩

private theorem direct_nonroot_completion_numeric_execBounded
    {W L base width bits mask shared geom count selected dense : ℕ}
    {φ : Fin count ↪ Fin width} {x : Data 20}
    (call : DirectNonrootCompletionAt W L base width bits mask shared geom count selected dense φ x) :
    ∃ y, ExecBounded W L directNonrootCompletionCode x y (directNonrootCompletionTime width count) ∧
      TerminalCompletionState φ x y base bits mask shared selected dense count := by
  obtain ⟨a, ha, haRegs, ha14, ha9, haMem⟩ := completion_init_exec (L := L) x call.bits_reg call.power_fit
  let S := fun i y => SharedCompletionState x y base bits mask shared i
  have haS : S 0 a := by
    refine ⟨haRegs, ?_, ha9, fun p hp => (Nat.not_lt_zero _ hp).elim, fun addr _ => congrFun haMem addr⟩
    have hRank : sharedRank mask 0 = 0 := by simp [sharedRank]
    rw [ha14, call.shared_reg, hRank, Nat.mul_zero, Nat.shiftRight_zero]
  have haS' : S (a.regs 10) a := haRegs.cursor.symm ▸ haS
  obtain ⟨b, hb, hbS, _⟩ := execBounded_loop_count (index := 10) (limit := 1) S
    (fun y h => (h.regs.inputs 1 (by decide)).trans call.width_reg)
    (fun y h hi => completion_shared_body_exec call h hi)
    (by rw [haRegs.cursor]; exact Nat.zero_le _) haS'
  obtain ⟨c, hc, hc10, hc14, hcMem, hcRegs⟩ := completion_terminal_init_exec (L := L) b
  let T := fun i y => TerminalCompletionState φ x y base bits mask shared selected dense i
  have hcFlag : c.regs 9 = 1 := (hcRegs 9 (by decide) (by decide)).trans hbS.flag
  have hcT : T 0 c := by
    refine ⟨⟨?_, hc10, ?_, ?_, ?_⟩, ?_, by rw [hcFlag]; decide, ?_, ?_, ?_, ?_⟩
    · intro r hr
      exact (hcRegs r (by rintro rfl; omega) (by rintro rfl; omega)).trans (hbS.regs.inputs r hr)
    · exact (hcRegs 11 (by decide) (by decide)).trans hbS.regs.zero_reg
    · exact (hcRegs 12 (by decide) (by decide)).trans hbS.regs.one_reg
    · exact (hcRegs 13 (by decide) (by decide)).trans hbS.regs.digit_mask
    · rw [hc14, hbS.regs.inputs 8 (by decide), call.dense_reg, Nat.mul_zero, Nat.shiftRight_zero]
    · simp [hcFlag, completionMatches]
    · intro k hk
      exact (Nat.not_lt_zero _ hk).elim
    · intro p _
      rw [hcMem, hbS.prefix_values _ p.isLt]
    · intro addr ha
      rw [hcMem, hbS.frame addr ha]
  have hcT' : T (c.regs 10) c := hc10.symm ▸ hcT
  obtain ⟨y, hy, hyT, _⟩ := execBounded_loop_count (index := 10) (limit := 6) T
    (fun z h => (h.regs.inputs 6 (by decide)).trans call.count_reg)
    (fun z h hi => completion_terminal_body_exec call h hi)
    (by rw [hc10]; exact Nat.zero_le _) hcT'
  refine ⟨y, (ha.seq (hb.seq (hc.seq hy))).mono ?_, hyT⟩
  rw [haRegs.cursor, hc10, Nat.sub_zero, Nat.sub_zero, directNonrootCompletionTime]
  omega

private theorem direct_nonroot_completion_of_letters_execBounded
    {Alphabet : Type} {width count m W L base geom selected dense : ℕ}
    (letter : Alphabet ≃ Fin (2 ^ m)) (φ : Fin count ↪ Fin width)
    (shared : Finset (Fin width)) (γ : shared → Alphabet)
    (u : Finset (Fin count)) (σ : u → Alphabet) {x : Data 20}
    (hSel : ∀ i : Fin count, selected.testBit i.val = true ↔ i ∈ u)
    (hDense : ∀ (k : Fin count) (hk : k ∈ u),
      recordDigit dense m k.val = (letter (σ ⟨k, hk⟩)).val)
    (call : DirectNonrootCompletionAt W L base width m (recordPositionMask shared)
      (packedSharedCode letter shared γ).val geom count selected dense φ x) :
    let active := (Function.Embedding.subtype fun i => i ∈ u).trans φ
    ∃ y, ExecBounded W L directNonrootCompletionCode x y (directNonrootCompletionTime width count) ∧
      (y.regs 9 ≠ 0 ↔ wordConsistent active γ σ) ∧
      (y.regs 9 ≠ 0 → ∃ z : Fin width → Alphabet,
        (fun i : shared => z i) = γ ∧ (fun i : u => z (φ i)) = σ ∧
        ∀ i, y.mem (base + i.val) = (letter (z i)).val) ∧
      FrameWords x y base width ∧ (∀ r : Fin 20, r.val < 9 → y.regs r = x.regs r) := by
  classical
  dsimp only
  let mask := recordPositionMask shared
  let compact := (packedSharedCode letter shared γ).val
  have hShared (p : shared) : recordDigit compact m (sharedRank mask p.val.val) = (letter (γ p)).val := by
    unfold compact mask
    rw [shared_rank_position_mask, packedSharedCode, record_digit_code]
    simp
  obtain ⟨y, hy, hyState⟩ := direct_nonroot_completion_numeric_execBounded call
  have hyFlag : y.regs 9 ≠ 0 ↔ y.regs 9 = 1 := by have := hyState.flag_bit; omega
  have hyConsistent : y.regs 9 ≠ 0 ↔
      wordConsistent ((Function.Embedding.subtype fun i => i ∈ u).trans φ) γ σ := by
    rw [hyFlag, hyState.consistent]
    constructor
    · intro hn k hk
      have hv := hn k.val k.val.isLt ((hSel k.val).mpr k.property)
        ((record_position_mask_testBit shared (φ k.val)).mpr hk)
      rw [hDense k.val k.property, hShared ⟨φ k.val, hk⟩] at hv
      exact letter.injective (Fin.ext hv)
    · intro hTyped k _ hsel hmask
      have hk : k ∈ u := (hSel k).mp hsel
      have hp : φ k ∈ shared := (record_position_mask_testBit shared (φ k)).mp hmask
      change recordDigit dense m k.val = recordDigit compact m (sharedRank mask (φ k).val)
      rw [hDense k hk, hShared ⟨φ k, hp⟩]
      exact congrArg (fun a => (letter a).val) (hTyped ⟨k, hk⟩ hp)
  have hDigits (p : Fin width) : y.mem (base + p.val) < 2 ^ m := by
    by_cases hx : ∃ k : Fin count, selected.testBit k.val = true ∧ φ k = p
    · obtain ⟨k, hk, hkφ⟩ := hx
      rw [← hkφ, hyState.assigned k k.isLt hk]
      exact record_digit_lt ..
    · rw [hyState.untouched p (fun k _ hk he => hx ⟨k, hk, he⟩)]
      unfold sharedRecordValue
      split
      · exact record_digit_lt ..
      · exact Nat.two_pow_pos _
  refine ⟨y, hy, hyConsistent, ?_, hyState.frame, hyState.regs.inputs⟩
  intro hFlag
  let z (p : Fin width) : Alphabet := letter.symm ⟨y.mem (base + p.val), hDigits p⟩
  have hz (p : Fin width) : y.mem (base + p.val) = (letter (z p)).val := by simp [z]
  refine ⟨z, ?_, ?_, hz⟩
  · funext p
    apply letter.injective
    apply Fin.ext
    rw [← hz]
    have hp := (record_position_mask_testBit shared p.val).mpr p.property
    by_cases hx : ∃ k : Fin count, selected.testBit k.val = true ∧ φ k = p.val
    · obtain ⟨k, hk, hφ⟩ := hx
      have hs := (hyState.consistent.mp (hyFlag.mp hFlag)) k k.isLt hk (hφ.symm ▸ hp)
      rw [← hφ, hyState.assigned k k.isLt hk, hs, hφ]
      exact hShared p
    · rw [hyState.untouched p.val (fun k _ hk he => hx ⟨k, hk, he⟩)]
      simpa [sharedRecordValue, hp] using hShared p
  · funext k
    apply letter.injective
    apply Fin.ext
    rw [← hz, hyState.assigned k.val k.val.isLt ((hSel k.val).mpr k.property)]
    exact hDense k.val k.property


/-- Decode the native packed inputs and produce a record array for the selected
terminal coordinate. Register 9 is nonzero exactly when the active terminal letters
agree with the shared assignment. Registers 0–8 and all memory outside the destination
array are preserved. -/
theorem direct_nonroot_completion_execBounded
    {Alphabet : Type} [Fintype Alphabet] {j jStar m W L base geom : ℕ}
    (letter : Alphabet ≃ Fin (2 ^ m)) (φ : Fin (lagrangeWidth jStar) ↪ Fin (lagrangeWidth j))
    (shared : Finset (Fin (lagrangeWidth j))) (γ : shared → Alphabet)
    (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar)) {x : Data 20}
    (call :
      let hCard : Fintype.card Alphabet = 2 ^ m := (Fintype.card_congr letter).trans (Fintype.card_fin _)
      DirectNonrootCompletionAt W L base (lagrangeWidth j) m (recordPositionMask shared)
        (packedSharedCode letter shared γ).val geom (lagrangeWidth jStar) (entryMask c.1.val)
        (terminalSummaryDenseLetters (letter.trans (finCongr hCard.symm)) c) φ x) :
    let active := (Function.Embedding.subtype fun i => i ∈ c.1.val).trans φ
    ∃ y, ExecBounded W L directNonrootCompletionCode x y
        (directNonrootCompletionTime (lagrangeWidth j) (lagrangeWidth jStar)) ∧
      (y.regs 9 ≠ 0 ↔ wordConsistent active γ c.2) ∧
      (y.regs 9 ≠ 0 → ∃ z : Fin (lagrangeWidth j) → Alphabet,
        (fun i : shared => z i) = γ ∧ (fun i : c.1.val => z (φ i)) = c.2 ∧
        ∀ i, y.mem (base + i.val) = (letter (z i)).val) ∧
      FrameWords x y base (lagrangeWidth j) ∧ (∀ r : Fin 20, r.val < 9 → y.regs r = x.regs r) := by
  classical
  dsimp only
  let selected := entryMask c.1.val
  let hCard : Fintype.card Alphabet = 2 ^ m := (Fintype.card_congr letter).trans (Fintype.card_fin _)
  let dense := terminalSummaryDenseLetters (letter.trans (finCongr hCard.symm)) c
  have hSel (i : Fin (lagrangeWidth jStar)) : selected.testBit i.val = true ↔ i ∈ c.1.val := by
    unfold selected
    rw [entry_mask_eq_finset_position_mask, finset_position_mask_eq_record_position_mask]
    exact record_position_mask_testBit _ _
  have hDense (k : Fin (lagrangeWidth jStar)) (hk : k ∈ c.1.val) :
      recordDigit dense m k.val = (letter (c.2 ⟨k, hk⟩)).val := by
    unfold dense
    rw [terminal_summary_dense_letters_eq_record_code letter c, record_digit_code]
    simp [hk]
  exact direct_nonroot_completion_of_letters_execBounded letter φ shared γ c.1.val c.2 hSel hDense call

/-- Complete a full terminal word through the same geometry. All cutoff positions
are selected, so the typed record restricts to the entire terminal word. -/
theorem direct_nonroot_full_completion_execBounded
    {Alphabet : Type} {width count m W L base geom : ℕ}
    (letter : Alphabet ≃ Fin (2 ^ m)) (φ : Fin count ↪ Fin width)
    (shared : Finset (Fin width)) (γ : shared → Alphabet)
    (σ : Fin count → Alphabet) {x : Data 20}
    (call : DirectNonrootCompletionAt W L base width m (recordPositionMask shared)
      (packedSharedCode letter shared γ).val geom count (2 ^ count - 1) (recordCode letter σ).val φ x) :
    ∃ y, ExecBounded W L directNonrootCompletionCode x y (directNonrootCompletionTime width count) ∧
      (y.regs 9 ≠ 0 ↔ wordConsistent φ γ σ) ∧
      (y.regs 9 ≠ 0 → ∃ z : Fin width → Alphabet,
        (fun i : shared => z i) = γ ∧ z ∘ φ = σ ∧
        ∀ i, y.mem (base + i.val) = (letter (z i)).val) ∧
      FrameWords x y base width ∧ (∀ r : Fin 20, r.val < 9 → y.regs r = x.regs r) := by
  classical
  let u : Finset (Fin count) := Finset.univ
  let active := (Function.Embedding.subtype fun i => i ∈ u).trans φ
  let τ (k : u) := σ k.val
  have hSel (k : Fin count) : (2 ^ count - 1).testBit k.val = true ↔ k ∈ u := by
    simp [u, Nat.testBit_two_pow_sub_one, k.isLt]
  obtain ⟨y, hy, hyFlag, hyWord, hyFrame, hyRegs⟩ :=
    direct_nonroot_completion_of_letters_execBounded letter φ shared γ u τ hSel
      (fun k _ => record_digit_code letter σ k) call
  have hEquiv : wordConsistent active γ τ ↔ wordConsistent φ γ σ := by
    constructor
    · intro h k hk
      exact h ⟨k, Finset.mem_univ k⟩ hk
    · intro h k hk
      exact h k.val hk
  refine ⟨y, hy, hyFlag.trans hEquiv, ?_, hyFrame, hyRegs⟩
  intro h
  obtain ⟨z, hzShared, hzCutoff, hzMem⟩ := hyWord h
  refine ⟨z, hzShared, ?_, hzMem⟩
  funext k
  exact congrFun hzCutoff ⟨k, Finset.mem_univ k⟩

end DesignPIR.Lib.RTreeTime
