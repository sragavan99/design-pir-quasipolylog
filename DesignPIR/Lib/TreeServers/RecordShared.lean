import DesignPIR.Lib.TreeServers.RecordProject
import CslibFrontier.Computability.WordRAM.CountingLoop

/-! Check the sorted shared-letter restriction of a packed record. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM RamKit Finset

/-- Rank of a position among the selected positions strictly preceding it. -/
def sharedRank (mask position : ℕ) : ℕ :=
  ((range position).filter fun p => mask.testBit p).card

theorem shared_rank_le (mask position : ℕ) : sharedRank mask position ≤ position := by
  simpa only [sharedRank, card_range] using card_filter_le (s := range position) (fun p => mask.testBit p)

theorem shared_rank_succ (mask position : ℕ) :
    sharedRank mask (position + 1) = sharedRank mask position + (mask.testBit position).toNat := by
  by_cases h : mask.testBit position
  · simp [sharedRank, Finset.range_add_one, filter_insert, h, card_insert_of_notMem,
      notMem_mono (filter_subset _ _) (notMem_range_self)]
  · simp [sharedRank, Finset.range_add_one, filter_insert, h]

/-- A sorted shared word agrees with the record at every selected position. -/
def recordSharedMatches (record mask shared letterBits width : ℕ) : Prop :=
  ∀ p < width, mask.testBit p = true →
    recordDigit record letterBits p = recordDigit shared letterBits (sharedRank mask p)

private theorem shared_matches_succ (record mask shared letterBits i : ℕ) :
    recordSharedMatches record mask shared letterBits (i + 1) ↔
      recordSharedMatches record mask shared letterBits i ∧
      (mask.testBit i = true →
        recordDigit record letterBits i = recordDigit shared letterBits (sharedRank mask i)) := by
  constructor
  · intro h
    exact ⟨fun p hp => h p (Nat.lt_succ_of_lt hp), h i (Nat.lt_succ_self _)⟩
  · rintro ⟨h, hi⟩ p hp hw
    by_cases he : p = i
    · simpa only [he] using hi (he ▸ hw)
    · exact h p (by omega) hw

private def sharedBitCode : Code Basis.standard 14 :=
  .seq (.op (.bin .shiftRight 11 1 6))
       (.op (.bin .and 11 11 8))

private def sharedParseCode : Code Basis.standard 14 :=
  .seq (.op (.bin .mul 12 4 6)) <|
  .seq (.op (.bin .shiftRight 12 0 12)) <|
  .seq (.op (.bin .and 12 12 10)) <|
  .seq (.op (.bin .mul 13 4 7)) <|
  .seq (.op (.bin .shiftRight 13 2 13)) <|
       (.op (.bin .and 13 13 10))

private def sharedCompareCode : Code Basis.standard 14 :=
  .seq sharedParseCode <|
  .seq (.branch (.eq 12 13) (.op (.copy 5 5)) (.op (.const 5 0))) <|
       (.op (.bin .add 7 7 8))

private def sharedMatchStep : Code Basis.standard 14 :=
  .seq sharedBitCode <|
  .seq (.branch (.eq 11 9) (.op (.copy 5 5)) sharedCompareCode) <|
       (.op (.bin .add 6 6 8))

private def sharedMatchSetup : Code Basis.standard 14 :=
  .seq (.op (.const 8 1)) <|
  .seq (.op (.const 9 0)) <|
  .seq (.op (.const 6 0)) <|
  .seq (.op (.const 7 0)) <|
  .seq (.op (.const 5 1)) <|
  .seq (.op (.bin .shiftLeft 10 8 4)) <|
       (.op (.bin .sub 10 10 8))

/-- Compare the shared restriction of the record to its packed shared word.
Registers 0–4 contain the record, shared mask, shared word, position count, and
bits per letter. The result flag is in register 5. -/
def recordSharedCode : Code Basis.standard 14 :=
  .seq sharedMatchSetup (.loop (.lt 6 3) sharedMatchStep)

structure RecordSharedCall (W record mask shared width letterBits : ℕ) (x : Data 14) : Prop where
  record_reg : x.regs 0 = record
  mask_reg : x.regs 1 = mask
  shared_reg : x.regs 2 = shared
  width_reg : x.regs 3 = width
  letterBits_reg : x.regs 4 = letterBits
  record_fits : Fits W record
  mask_fits : Fits W mask
  shared_fits : Fits W shared
  width_fits : Fits W width
  digit_fits : Fits W (2 ^ letterBits)
  full_width : letterBits * width ≤ W

private structure MatchInvariant (record mask shared width letterBits i : ℕ) (x : Data 14) : Prop where
  record_reg : x.regs 0 = record
  mask_reg : x.regs 1 = mask
  shared_reg : x.regs 2 = shared
  width_reg : x.regs 3 = width
  letterBits_reg : x.regs 4 = letterBits
  flag_bit : x.regs 5 < 2
  flag_matches : x.regs 5 = 1 ↔ recordSharedMatches record mask shared letterBits i
  cursor_reg : x.regs 6 = i
  rank_reg : x.regs 7 = sharedRank mask i
  one_reg : x.regs 8 = 1
  zero_reg : x.regs 9 = 0
  digitMask_reg : x.regs 10 = 2 ^ letterBits - 1

private theorem shared_setup_exec {W record mask shared width letterBits : ℕ} {x : Data 14}
    (call : RecordSharedCall W record mask shared width letterBits x) :
    ∃ y, Exec W sharedMatchSetup x y 7 ∧
      MatchInvariant record mask shared width letterBits 0 y ∧ y.mem = x.mem := by
  have hzero := fits_zero W
  have hone : Fits W 1 := call.digit_fits.of_le Nat.one_le_two_pow
  have hpow := call.digit_fits
  have hmask : Fits W (2 ^ letterBits - 1) := hpow.of_le (Nat.sub_le ..)
  unfold sharedMatchSetup
  wram_exec (disch := assumption) [call.letterBits_reg, Nat.shiftLeft_eq, one_mul]
  refine ⟨?_, rfl⟩
  constructor <;>
    wram_simp [call.record_reg, call.mask_reg, call.shared_reg, call.width_reg,
      call.letterBits_reg, Nat.shiftLeft_eq, one_mul]
  · simp [recordSharedMatches]
  · simp [sharedRank]

private theorem shared_read_bit_exec {W record mask shared width letterBits i : ℕ} {x : Data 14}
    (hmask : Fits W mask) (hone : Fits W 1)
    (hx : MatchInvariant record mask shared width letterBits i x) :
    Exec W sharedBitCode x ((x.set 11 (mask >>> i)).set 11 (wordBit mask i)) 2 := by
  have hs : BinOp.shiftRight.eval (x.regs 1) (x.regs 6) = mask >>> i :=
    by rw [hx.mask_reg, hx.cursor_reg]; rfl
  have hf : Fits W (mask >>> i) := hmask.of_le (Nat.shiftRight_le ..)
  have ha : Exec W (.op (.bin .shiftRight 11 1 6)) x (x.set 11 (mask >>> i)) 1 := by
    rw [← hs] at hf ⊢
    exact Exec.bin hf
  have hv : BinOp.and.eval ((x.set 11 (mask >>> i)).regs 11) ((x.set 11 (mask >>> i)).regs 8) =
      wordBit mask i := by simp [wordBit, BinOp.eval, Data.set, hx.one_reg]
  have hbit : Fits W (wordBit mask i) := hone.of_le (Nat.le_of_lt_succ (word_bit_lt ..))
  have hb : Exec W (.op (.bin .and 11 11 8)) (x.set 11 (mask >>> i))
      ((x.set 11 (mask >>> i)).set 11 (wordBit mask i)) 1 := by
    rw [← hv] at hbit ⊢
    exact Exec.bin hbit
  exact ha.seq hb

private def comparedFlag (record shared letterBits i rank flag : ℕ) : ℕ :=
  if recordDigit record letterBits i = recordDigit shared letterBits rank then flag else 0

private theorem shared_compare_exec {W record mask shared width letterBits i : ℕ}
    {input x : Data 14} (call : RecordSharedCall W record mask shared width letterBits input)
    (hx : MatchInvariant record mask shared width letterBits i x) (hi : i < width) :
    ∃ y, ExecWithin W sharedCompareCode x y 10 ∧
      (∀ p : Fin 5, y.regs (p.castLE (by decide)) = x.regs (p.castLE (by decide))) ∧
      y.regs 5 = comparedFlag record shared letterBits i (sharedRank mask i) (x.regs 5) ∧
      y.regs 6 = i ∧ y.regs 7 = sharedRank mask i + 1 ∧
      y.regs 8 = 1 ∧ y.regs 9 = 0 ∧ y.regs 10 = 2 ^ letterBits - 1 ∧ y.mem = x.mem := by
  let rank := sharedRank mask i
  let lhs := recordDigit record letterBits i
  let rhs := recordDigit shared letterBits rank
  have hc := shared_rank_le mask i
  have hw : Fits W W := Nat.lt_two_pow_self
  have bound (p : ℕ) (h : p ≤ width) : Fits W (letterBits * p) :=
    hw.of_le ((Nat.mul_le_mul_left _ h).trans call.full_width)
  have hp := bound i hi.le
  have hq := bound rank (hc.trans hi.le)
  have h₁ : Fits W (record >>> (letterBits * i)) := call.record_fits.of_le (Nat.shiftRight_le ..)
  have h₂ : Fits W (shared >>> (letterBits * rank)) := call.shared_fits.of_le (Nat.shiftRight_le ..)
  have h₃ : Fits W lhs := (record_digit_lt ..).trans call.digit_fits
  have h₄ : Fits W rhs := (record_digit_lt ..).trans call.digit_fits
  change Fits W ((record >>> (letterBits * i)) &&& (2 ^ letterBits - 1)) at h₃
  change Fits W ((shared >>> (letterBits * rank)) &&& (2 ^ letterBits - 1)) at h₄
  obtain ⟨b, hb, hbL, hbR, hbframe, hbmem⟩ :
      ∃ b, Exec W sharedParseCode x b 6 ∧ b.regs 12 = lhs ∧ b.regs 13 = rhs ∧
        (∀ r : Fin 12, b.regs (r.castLE (by decide)) = x.regs (r.castLE (by decide))) ∧
        b.mem = x.mem := by
    unfold sharedParseCode
    wram_exec (disch := assumption) [hx.record_reg, hx.shared_reg, hx.letterBits_reg,
      hx.cursor_reg, hx.rank_reg, hx.digitMask_reg]
    refine ⟨?_, ?_, ?_, rfl⟩
    · rfl
    · rfl
    · intro r
      fin_cases r <;> rfl
  let c := b.set 5 (comparedFlag record shared letterBits i rank (x.regs 5))
  have hflag : ExecWithin (B := Basis.standard) W (.branch (.eq 12 13) (.op (.copy 5 5)) (.op (.const 5 0))) b c 3 := by
    by_cases h : lhs = rhs
    · have hh : (Cond.eq 12 13).Holds b := by rwa [Cond.holds_eq, hbL, hbR]
      have he : c = b.set 5 (b.regs 5) := by
        change b.set 5 (if lhs = rhs then x.regs 5 else 0) = b.set 5 (b.regs 5)
        rw [ite_eq_left h]
        congr 1
        exact (hbframe 5).symm
      rw [he]
      exact (ExecWithin.copy.branch_pos hh).mono (by decide)
    · have hh : ¬(Cond.eq 12 13).Holds b := by rwa [Cond.holds_eq, hbL, hbR]
      have he : c = b.set 5 0 := by dsimp only [c, comparedFlag]; rw [ite_eq_right h]
      rw [he]
      exact (ExecWithin.const (fits_zero W)).branch_neg hh
  have hc7 : c.regs 7 = rank := by simpa [c, Data.set] using (hbframe 7).trans hx.rank_reg
  have hc8 : c.regs 8 = 1 := by simpa [c, Data.set] using (hbframe 8).trans hx.one_reg
  have hfit : Fits W (rank + 1) := call.width_fits.of_le (by omega)
  have hinc : ExecWithin W (.op (.bin .add 7 7 8)) c (c.set 7 (rank + 1)) 1 := by
    have he : BinOp.add.eval (c.regs 7) (c.regs 8) = rank + 1 := by rw [hc7, hc8]; rfl
    rw [← he] at hfit ⊢
    exact ExecWithin.bin hfit
  have hrun : ExecWithin W sharedCompareCode x (c.set 7 (rank + 1)) 10 := by
    have h := hb.within.seq (hflag.seq hinc)
    exact h
  refine ⟨c.set 7 (rank + 1), hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbmem⟩
  · intro p
    fin_cases p <;> simp [c, Data.set]
    · exact hbframe 0
    · exact hbframe 1
    · exact hbframe 2
    · exact hbframe 3
    · exact hbframe 4
  · simp [c, Data.set, rank]
  · simpa [c, Data.set] using (hbframe 6).trans hx.cursor_reg
  · simp [Data.set, rank]
  · simpa [Data.set] using hc8
  · simpa [c, Data.set] using (hbframe 9).trans hx.zero_reg
  · simpa [c, Data.set] using (hbframe 10).trans hx.digitMask_reg

private theorem shared_step_exec {W record mask shared width letterBits i : ℕ} {input x : Data 14}
    (call : RecordSharedCall W record mask shared width letterBits input)
    (hx : MatchInvariant record mask shared width letterBits i x) (hi : i < width) :
    ∃ y, ExecWithin W sharedMatchStep x y 15 ∧
      MatchInvariant record mask shared width letterBits (i + 1) y ∧ y.mem = x.mem := by
  let b := (x.set 11 (mask >>> i)).set 11 (wordBit mask i)
  have hb := shared_read_bit_exec call.mask_fits (call.digit_fits.of_le Nat.one_le_two_pow) hx
  have hbI : MatchInvariant record mask shared width letterBits i b := by
    constructor <;> wram_simp [b, hx.record_reg, hx.mask_reg, hx.shared_reg, hx.width_reg,
      hx.letterBits_reg, hx.flag_bit, hx.flag_matches, hx.cursor_reg, hx.rank_reg, hx.one_reg,
      hx.zero_reg, hx.digitMask_reg]
  have hbbit : b.regs 11 = wordBit mask i := by wram_simp [b]
  let branch : Code Basis.standard 14 :=
    .branch (.eq 11 9) (.op (.copy 5 5)) sharedCompareCode
  obtain ⟨c, hc, hcData, hc6, hcM⟩ : ∃ c, ExecWithin W branch b c 12 ∧
      MatchInvariant record mask shared width letterBits (i + 1) (c.set 6 (i + 1)) ∧
      c.regs 6 = i ∧ c.mem = b.mem := by
    by_cases hbit : mask.testBit i = true
    · have hone : wordBit mask i = 1 := by rwa [test_bit_eq_decide_word_bit, decide_eq_true_eq] at hbit
      have hcond : ¬(Cond.eq 11 9).Holds b := by simp [Cond.holds_eq, hbbit, hone, hbI.zero_reg]
      obtain ⟨c, hc, hcframe, hcFlag, hc6, hc7, hc8, hc9, hc10, hcM⟩ :=
        shared_compare_exec call hbI hi
      have hsucc : sharedRank mask (i + 1) = sharedRank mask i + 1 := by
        rw [shared_rank_succ, hbit]
        rfl
      refine ⟨c, hc.branch_neg hcond, ?_, hc6, hcM⟩
      constructor
      · simpa [Data.set] using (hcframe 0).trans hbI.record_reg
      · simpa [Data.set] using (hcframe 1).trans hbI.mask_reg
      · simpa [Data.set] using (hcframe 2).trans hbI.shared_reg
      · simpa [Data.set] using (hcframe 3).trans hbI.width_reg
      · simpa [Data.set] using (hcframe 4).trans hbI.letterBits_reg
      · simp only [Data.set_regs, Function.update_of_ne (by decide : (5 : Fin 14) ≠ 6), hcFlag, comparedFlag]
        split <;> simp [hbI.flag_bit]
      · rw [shared_matches_succ, imp_iff_right hbit]
        simp only [Data.set_regs, Function.update_of_ne (by decide : (5 : Fin 14) ≠ 6), hcFlag, comparedFlag]
        split <;> simp [hbI.flag_matches, *]
      · simp [Data.set]
      · simpa [Data.set, hsucc] using hc7
      · simpa [Data.set] using hc8
      · simpa [Data.set] using hc9
      · simpa [Data.set] using hc10
    · have hB : mask.testBit i = false := Bool.eq_false_of_not_eq_true hbit
      have hzero : wordBit mask i = 0 := by
        have hne : wordBit mask i ≠ 1 := fun he => hbit (by simp [test_bit_eq_decide_word_bit, he])
        have hp := word_bit_lt mask i
        omega
      have hcond : (Cond.eq 11 9).Holds b := by simp [Cond.holds_eq, hbbit, hzero, hbI.zero_reg]
      let c := b.set 5 (b.regs 5)
      have hcEq : c = b := by
        change b.set 5 (b.regs 5) = b
        cases b
        simp [Data.set]
      have hc : ExecWithin W (.op (.copy 5 5) : Code Basis.standard 14) b c 1 :=
        ExecWithin.copy
      refine ⟨c, (hc.branch_pos hcond).mono (by decide), ?_, by rw [hcEq, hbI.cursor_reg], rfl⟩
      have hsucc : sharedRank mask (i + 1) = sharedRank mask i := by simp [shared_rank_succ, hB]
      have hmatch : recordSharedMatches record mask shared letterBits (i + 1) ↔
          recordSharedMatches record mask shared letterBits i := by rw [shared_matches_succ]; simp [hB]
      rw [hcEq]
      constructor <;>
        wram_simp [hbI.record_reg, hbI.mask_reg, hbI.shared_reg, hbI.width_reg,
          hbI.letterBits_reg, hbI.flag_bit, hbI.flag_matches, hbI.rank_reg, hbI.one_reg,
          hbI.zero_reg, hbI.digitMask_reg, hmatch, hsucc]
  have hc8 : c.regs 8 = 1 := by simpa [Data.set] using hcData.one_reg
  have hnext : BinOp.add.eval (c.regs 6) (c.regs 8) = i + 1 := by rw [hc6, hc8]; rfl
  have hfit : Fits W (i + 1) := call.width_fits.of_le (Nat.succ_le_of_lt hi)
  have hinc : ExecWithin W (.op (.bin .add 6 6 8)) c (c.set 6 (i + 1)) 1 := by
    rw [← hnext] at hfit ⊢
    exact ExecWithin.bin hfit
  exact ⟨c.set 6 (i + 1), hb.within.seq (hc.seq hinc), hcData, hcM⟩

/-- An addressed-data-free shared restriction check with a bound depending only on
the logical number of positions. -/
theorem record_shared_code_execBounded {W L record mask shared width letterBits : ℕ}
    {x : Data 14} (call : RecordSharedCall W record mask shared width letterBits x) :
    ∃ y, ExecBounded W L recordSharedCode x y (17 * width + 9) ∧
      y.regs 5 < 2 ∧ (y.regs 5 = 1 ↔ recordSharedMatches record mask shared letterBits width) ∧
      y.mem = x.mem := by
  obtain ⟨a, ha, haI, haM⟩ := shared_setup_exec call
  let P (i : ℕ) (b : Data 14) :=
    MatchInvariant record mask shared width letterBits i b ∧ b.mem = x.mem
  have hstep (b : Data 14) (hb : P (b.regs 6) b) (hi : b.regs 6 < width) :
      ∃ c, ExecWithin W sharedMatchStep b c 15 ∧
        P (b.regs 6 + 1) c ∧ c.regs 6 = b.regs 6 + 1 := by
    obtain ⟨c, hc, hcI, hcM⟩ := shared_step_exec call hb.1 hi
    exact ⟨c, hc, ⟨hcI, hcM.trans hb.2⟩, hcI.cursor_reg⟩
  have hzero : a.regs 6 ≤ width := by rw [haI.cursor_reg]; exact Nat.zero_le _
  have hinit : P (a.regs 6) a := by rw [haI.cursor_reg]; exact ⟨haI, haM⟩
  obtain ⟨y, hloop, hlast, _⟩ := ExecWithin.loop_count (index := 6) (limit := 3) P
    (fun _ h => h.1.width_reg) hstep hzero hinit
  rw [haI.cursor_reg, Nat.sub_zero] at hloop
  have hrun : ExecWithin W recordSharedCode x y (17 * width + 9) :=
    (ha.within.seq hloop).mono (by omega)
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by decide) hrun, hlast.1.flag_bit,
    hlast.1.flag_matches, hlast.2⟩

end DesignPIR.Lib.TreeServers
