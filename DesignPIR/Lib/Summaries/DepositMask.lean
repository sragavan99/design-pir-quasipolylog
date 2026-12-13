import DesignPIR.Lib.RamKit.Encoding
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! Expand an indicator vector on a current answer set to an ambient-position bit mask. -/

namespace DesignPIR.Lib.Summaries

open Cslib.WordRAM RamKit

/-- Scan the first `n` positions. The first result is the expanded indicator and the
second is the number of one bits in the current set that have been visited. -/
def depositMask (current indicator : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 =>
    let prior := depositMask current indicator n
    if wordBit current n = 0 then prior
    else (prior.1 ||| (wordBit indicator prior.2 <<< n), prior.2 + 1)

private theorem depositMask_seen_le (current indicator n : ℕ) :
    (depositMask current indicator n).2 ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [depositMask]
    split <;> omega

/-- The deposited mask fits in the scanned ambient positions. -/
theorem depositMask_mask_lt (current indicator n : ℕ) :
    (depositMask current indicator n).1 < 2 ^ n := by
  induction n with
  | zero => simp [depositMask]
  | succ n ih =>
    simp only [depositMask]
    have hp := Nat.pow_le_pow_right two_pos (show n ≤ n + 1 by omega)
    split
    · exact ih.trans_le hp
    · refine Nat.or_lt_two_pow (ih.trans_le hp) ?_
      rw [Nat.shiftLeft_eq, pow_succ']
      exact Nat.mul_lt_mul_of_pos_right (word_bit_lt _ _) (Nat.two_pow_pos _)

private def depositStepCode : Code Basis.standard 11 :=
  .seq (.op (Op.bin .shiftRight 8 2 4)) <|
  .seq (.op (Op.bin .and 8 8 6)) <|
  .seq (.branch (.eq 8 7) (.op (.copy 0 0))
      (.seq (.op (Op.bin .shiftRight 9 3 5)) <|
       .seq (.op (Op.bin .and 9 9 6)) <|
       .seq (.op (Op.bin .shiftLeft 9 9 4)) <|
       .seq (.op (Op.bin .or 0 0 9)) (.op (Op.bin .add 5 5 6)))) <|
  .op (Op.bin .add 4 4 6)

/-- Register `1` is the ambient width, `2` holds the current set and `3` its compact
indicator. Register `0` receives the expanded mask, and `5` receives the current set's size. -/
def depositMaskCode : Code Basis.standard 11 :=
  .seq (.op (.const 0 0)) <|
  .seq (.op (.const 4 0)) <|
  .seq (.op (.const 5 0)) <|
  .seq (.op (.const 6 1)) <|
  .seq (.op (.const 7 0)) <|
  .loop (.lt 4 1) depositStepCode

private theorem depositStepCode_exec {W : ℕ} (x : Data 11)
    (hW : 0 < W) (hn : x.regs 4 < W) (hnfit : Fits W (x.regs 4 + 1))
    (hsource : Fits W (x.regs 2)) (hindicator : Fits W (x.regs 3))
    (hacc : x.regs 0 = (depositMask (x.regs 2) (x.regs 3) (x.regs 4)).1)
    (hseen : x.regs 5 = (depositMask (x.regs 2) (x.regs 3) (x.regs 4)).2)
    (hOne : x.regs 6 = 1) (hZero : x.regs 7 = 0) :
    ∃ y, ExecWithin W depositStepCode x y 10 ∧
      y.regs 0 = (depositMask (x.regs 2) (x.regs 3) (x.regs 4 + 1)).1 ∧
      y.regs 5 = (depositMask (x.regs 2) (x.regs 3) (x.regs 4 + 1)).2 ∧
      y.regs 4 = x.regs 4 + 1 ∧ y.regs 1 = x.regs 1 ∧ y.regs 2 = x.regs 2 ∧ y.regs 3 = x.regs 3 ∧
      y.regs 6 = 1 ∧ y.regs 7 = 0 ∧ y.mem = x.mem := by
  have hsrcShift := hsource.of_le (Nat.shiftRight_le (x.regs 2) (x.regs 4))
  have hcoefShift := hindicator.of_le (Nat.shiftRight_le (x.regs 3) (x.regs 5))
  have h1 : Fits W 1 := Nat.one_lt_two_pow (by omega)
  have hf (v i : ℕ) : Fits W (wordBit v i) := h1.of_le (Nat.le_of_lt_succ (word_bit_lt v i))
  have hcoef : Fits W (wordBit (x.regs 3) (x.regs 5) <<< x.regs 4) := by
    rw [Fits, Nat.shiftLeft_eq]
    calc
      _ < 2 * 2 ^ x.regs 4 := Nat.mul_lt_mul_of_pos_right (word_bit_lt _ _) (Nat.two_pow_pos _)
      _ ≤ 2 ^ W := by rw [← pow_succ']; exact Nat.pow_le_pow_right two_pos (by omega)
  have haccfit : Fits W (x.regs 0) := by
    rw [hacc]
    exact (depositMask_mask_lt _ _ _).trans_le (Nat.pow_le_pow_right two_pos hn.le)
  have hnew := Nat.or_lt_two_pow haccfit hcoef
  have hseenfit : Fits W (x.regs 5 + 1) := by
    have := depositMask_seen_le (x.regs 2) (x.regs 3) (x.regs 4)
    exact hnfit.of_le (by omega)
  have hsourceBit := hf (x.regs 2) (x.regs 4)
  have hcoefBit := hf (x.regs 3) (x.regs 5)
  unfold wordBit at hsourceBit hcoefBit hcoef hnew
  unfold depositStepCode
  by_cases hbit : wordBit (x.regs 2) (x.regs 4) = 0
  · have hbit' : (x.regs 2 >>> x.regs 4) &&& 1 = 0 := hbit
    wram_exec [hZero, hOne, hsrcShift, hsourceBit, hbit', hnfit]
    wram_simp [depositMask, hbit, hacc, hseen, hOne, hZero]
  · have hbit' : (x.regs 2 >>> x.regs 4) &&& 1 ≠ 0 := hbit
    wram_exec [hZero, hOne, hsrcShift, hsourceBit, hbit', hcoefShift, hcoefBit, hcoef, hnew, hseenfit, hnfit]
    wram_simp [depositMask, hbit', hacc, hseen, hOne, hZero, wordBit]

/-- The compact indicator is expanded with a scan of the logical stage width. -/
theorem depositMaskCode_exec {W : ℕ} (hW : 0 < W) (x : Data 11)
    (hwidth : x.regs 1 ≤ W) (hfitWidth : Fits W (x.regs 1))
    (hsource : Fits W (x.regs 2)) (hindicator : Fits W (x.regs 3)) :
    ∃ y, ExecWithin W depositMaskCode x y (x.regs 1 * 12 + 7) ∧
      y.regs 0 = (depositMask (x.regs 2) (x.regs 3) (x.regs 1)).1 ∧
      y.regs 5 = (depositMask (x.regs 2) (x.regs 3) (x.regs 1)).2 ∧
      y.regs 1 = x.regs 1 ∧ y.regs 2 = x.regs 2 ∧ y.regs 3 = x.regs 3 ∧ y.mem = x.mem := by
  let P (i : ℕ) (s : Data 11) :=
    s.regs 0 = (depositMask (x.regs 2) (x.regs 3) i).1 ∧
    s.regs 5 = (depositMask (x.regs 2) (x.regs 3) i).2 ∧
    s.regs 1 = x.regs 1 ∧ s.regs 2 = x.regs 2 ∧ s.regs 3 = x.regs 3 ∧
    s.regs 6 = 1 ∧ s.regs 7 = 0 ∧ s.mem = x.mem
  have hbody (a : Data 11) (ha : P (a.regs 4) a) (hi : a.regs 4 < x.regs 1) :
      ∃ b, ExecWithin W depositStepCode a b 10 ∧ P (a.regs 4 + 1) b ∧ b.regs 4 = a.regs 4 + 1 := by
    obtain ⟨ha0, ha5, ha1, ha2, ha3, ha6, ha7, ham⟩ := ha
    obtain ⟨b, hb, hb0, hb5, hb4, hb1, hb2, hb3, hb6, hb7, hbm⟩ :=
      depositStepCode_exec a hW (by omega) (hfitWidth.of_le (by omega))
        (by rwa [ha2]) (by rwa [ha3]) (by rwa [ha2, ha3]) (by rwa [ha2, ha3]) ha6 ha7
    refine ⟨b, hb, ⟨?_, ?_, hb1.trans ha1, hb2.trans ha2, hb3.trans ha3, hb6, hb7, hbm.trans ham⟩, hb4⟩
    · rwa [ha2, ha3] at hb0
    · rwa [ha2, ha3] at hb5
  have h0 : Fits W 0 := Nat.two_pow_pos _
  have h1 : Fits W 1 := Nat.one_lt_two_pow (by omega)
  let a := ((((x.set 0 0).set 4 0).set 5 0).set 6 1).set 7 0
  have ha : P (a.regs 4) a := by simp [a, P, Data.set_regs, depositMask]
  have hai : a.regs 4 = 0 := by simp [a, Data.set_regs]
  obtain ⟨y, hy, hp, _⟩ := ExecWithin.loop_count (index := 4) (limit := 1) P (fun _ h => h.2.2.1)
    hbody (by rw [hai]; exact Nat.zero_le _) ha
  refine ⟨y, ?_, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.2.2⟩
  unfold depositMaskCode
  exact ((Exec.const (B := Basis.standard) h0).within.seq ((Exec.const h0).within.seq
    ((Exec.const h0).within.seq ((Exec.const h1).within.seq ((Exec.const h0).within.seq hy))))).mono
    (by rw [hai]; omega)

end DesignPIR.Lib.Summaries
