import DesignPIR.Lib.RAddr.WideMasks
import DesignPIR.Lib.Summaries.DepositMask
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop

/-! Expand compact indicators into a two-word position mask. -/

namespace DesignPIR.Lib.RAddr

open Cslib.WordRAM RamKit Summaries

private def depositReadBank : Fin 7 → Fin 16 := ![9, 2, 3, 7, 6, 10, 11]
private def depositInsertBank : Fin 7 → Fin 16 := ![9, 0, 1, 7, 6, 12, 11]

private def depositCoefficientCode : Code Basis.standard 16 :=
  .seq (.op (.bin .shiftRight 9 5 8)) (.op (.bin .and 9 9 14))

private def depositSelectedCode : Code Basis.standard 16 :=
  .seq depositCoefficientCode <|
  .seq (insertTwoWordBitCode.rename depositInsertBank)
    (.op (.bin .add 8 8 14))

private def depositTwoWordBody : Code Basis.standard 16 :=
  .seq (readTwoWordBitCode.rename depositReadBank) <|
  .seq (.branch (.eq 9 15) (.op (.copy 8 8)) depositSelectedCode)
    (.op (.bin .add 7 7 14))

private def depositTwoWordStart : Code Basis.standard 16 :=
  .seq (.op (.const 0 0)) <|
  .seq (.op (.const 1 0)) <|
  .seq (.op (.width 6)) <|
  .seq (.op (.const 7 0)) <|
  .seq (.op (.const 8 0)) <|
  .seq (.op (.const 14 1)) (.op (.const 15 0))

/-- Deposit the compact indicator in r5 into the source mask in r2–r3 over
the logical width in r4. The mask goes to r0–r1 and the source count to r8. -/
def depositTwoWordMaskCode : Code Basis.standard 16 :=
  .seq depositTwoWordStart (.loop (.lt 7 4) depositTwoWordBody)

theorem depositTwoWordMaskCode_isRegOnly : IsRegOnlyCode depositTwoWordMaskCode := by decide

private theorem depositMask_seen_le (current indicator n : ℕ) :
    (depositMask current indicator n).2 ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [depositMask]
    split <;> omega

private theorem deposit_coefficient_code_exec {W : ℕ} (x : Data 16)
    (hindicator : Fits W (x.regs 5)) (hone : x.regs 14 = 1) (hW : 0 < W) :
    ExecWithin W depositCoefficientCode x (x.set 9 (wordBit (x.regs 5) (x.regs 8))) 2 := by
  let z := x.set 9 (x.regs 5 >>> x.regs 8)
  have hshift : ExecWithin W (.op (.bin .shiftRight 9 5 8)) x z 1 :=
    ExecWithin.bin (hindicator.of_le (Nat.shiftRight_le _ _))
  have hbit : Fits W (wordBit (x.regs 5) (x.regs 8)) :=
    (fits_one hW.ne').of_le (Nat.le_of_lt_succ (word_bit_lt _ _))
  have hand : ExecWithin W (.op (.bin .and 9 9 14)) z
      (x.set 9 (wordBit (x.regs 5) (x.regs 8))) 1 := by
    simpa [z, Data.set, BinOp.eval, Data.set_set, wordBit, hone] using
      (ExecWithin.bin (f := .and) (x := z) (d := 9) (i := 9) (j := 14)
        (by simpa [z, Data.set, BinOp.eval, wordBit, hone] using hbit))
  exact hshift.seq hand

private theorem deposit_selected_code_exec {W : ℕ} (x : Data 16)
    (hW : 0 < W) (hwidthReg : x.regs 6 = W) (hone : x.regs 14 = 1)
    (hpos : x.regs 7 < 2 * W) (hcount : Fits W (x.regs 8 + 1))
    (hindicator : Fits W (x.regs 5)) (houtLo : Fits W (x.regs 0)) (houtHi : Fits W (x.regs 1)) :
    ∃ y, ExecWithin W depositSelectedCode x y 8 ∧
      Fits W (y.regs 0) ∧ Fits W (y.regs 1) ∧
      twoWordValue W (y.regs 0) (y.regs 1) = twoWordValue W (x.regs 0) (x.regs 1) |||
        (wordBit (x.regs 5) (x.regs 8) <<< x.regs 7) ∧
      y.regs 8 = x.regs 8 + 1 ∧ y.mem = x.mem := by
  let coeff := wordBit (x.regs 5) (x.regs 8)
  let a := x.set 9 coeff
  have ha := deposit_coefficient_code_exec x hindicator hone hW
  obtain ⟨b, hb, ⟨hb0, hb1, hbOut, _, hbMem⟩, hbf⟩ := ExecWithin.rename_post
    (by decide : Function.Injective depositInsertBank)
    (insert_two_word_bit_code_exec (a.comap depositInsertBank)
      (show a.regs 6 = W from hwidthReg)
      (show Fits W (a.regs 0) from houtLo)
      (show Fits W (a.regs 1) from houtHi)
      (show a.regs 9 < 2 from word_bit_lt _ _)
      (show a.regs 7 < 2 * W from hpos))
  have hb8 : b.regs 8 = x.regs 8 := (hbf 8 (by decide)).trans rfl
  have hb14 : b.regs 14 = 1 := (hbf 14 (by decide)).trans hone
  let y := b.set 8 (x.regs 8 + 1)
  have hinc : ExecWithin W (.op (.bin .add 8 8 14)) b y 1 := by
    simpa only [y, BinOp.eval, hb8, hb14] using
      (ExecWithin.bin (f := .add) (x := b) (d := 8) (i := 8) (j := 14)
        (by simpa only [BinOp.eval, hb8, hb14] using hcount))
  exact ⟨y, ha.seq (hb.seq hinc), hb0, hb1, hbOut, by simp [y, Data.set], hbMem⟩

private def depositStableRegs : List (Fin 16) := [2, 3, 4, 5, 6, 14, 15]
private def depositInputRegs : List (Fin 16) := [2, 3, 4, 5]

private theorem deposit_two_word_body_exec {W : ℕ} (x : Data 16)
    (hW : 0 < W) (hwidth : Fits W (x.regs 4)) (hpair : x.regs 4 ≤ 2 * W)
    (hwidthReg : x.regs 6 = W) (hone : x.regs 14 = 1) (hzero : x.regs 15 = 0)
    (hi : x.regs 7 < x.regs 4) (hseen : x.regs 8 ≤ x.regs 7)
    (hlo : Fits W (x.regs 2)) (hhi : Fits W (x.regs 3)) (hindicator : Fits W (x.regs 5))
    (houtLo : Fits W (x.regs 0)) (houtHi : Fits W (x.regs 1)) :
    let matchBit := wordBit (twoWordValue W (x.regs 2) (x.regs 3)) (x.regs 7)
    ∃ y, ExecWithin W depositTwoWordBody x y 17 ∧ y.regs 7 = x.regs 7 + 1 ∧
      Fits W (y.regs 0) ∧ Fits W (y.regs 1) ∧
      twoWordValue W (y.regs 0) (y.regs 1) =
        (if matchBit = 0 then twoWordValue W (x.regs 0) (x.regs 1)
        else twoWordValue W (x.regs 0) (x.regs 1) |||
          (wordBit (x.regs 5) (x.regs 8) <<< x.regs 7)) ∧
      y.regs 8 = (if matchBit = 0 then x.regs 8 else x.regs 8 + 1) ∧
      (∀ i ∈ depositStableRegs, y.regs i = x.regs i) ∧ y.mem = x.mem := by
  dsimp only
  let matchBit := wordBit (twoWordValue W (x.regs 2) (x.regs 3)) (x.regs 7)
  obtain ⟨a, ha, ⟨hbit, _, ham⟩, haf⟩ := ExecWithin.rename_post
    (by decide : Function.Injective depositReadBank)
    (read_two_word_bit_code_exec (x.comap depositReadBank) hW
      (show x.regs 6 = W from hwidthReg) (show Fits W (x.regs 2) from hlo)
      (show Fits W (x.regs 3) from hhi) (show Fits W (x.regs 7) from hwidth.of_le hi.le))
  change a.regs 9 = matchBit at hbit
  have ha0 := haf 0 (by decide)
  have ha1 := haf 1 (by decide)
  have ha5 := haf 5 (by decide)
  have ha7 := ha.regs_eq (show (readTwoWordBitCode.rename depositReadBank).Preserves 7 by decide)
  have ha8 := haf 8 (by decide)
  have ha14 := haf 14 (by decide)
  have ha15 := haf 15 (by decide)
  let cond := Cond.eq (9 : Fin 16) 15
  let yes : Code Basis.standard 16 := .op (.copy 8 8)
  obtain ⟨b, hb, hb0, hb1, hbOut, hbSeen, hbm⟩ :
      ∃ b, ExecWithin W (.branch cond yes depositSelectedCode) a b 10 ∧
        Fits W (b.regs 0) ∧ Fits W (b.regs 1) ∧
        twoWordValue W (b.regs 0) (b.regs 1) = (if matchBit = 0 then twoWordValue W (x.regs 0) (x.regs 1)
          else twoWordValue W (x.regs 0) (x.regs 1) ||| (wordBit (x.regs 5) (x.regs 8) <<< x.regs 7)) ∧
        b.regs 8 = (if matchBit = 0 then x.regs 8 else x.regs 8 + 1) ∧ b.mem = a.mem := by
    by_cases hz : matchBit = 0
    · have hc : cond.Holds a := by simp [cond, Cond.Holds, hbit, ha15, hzero, hz]
      have he : ExecWithin W yes a a 1 := by
        have hself : a.set 8 (a.regs 8) = a := by
          cases a
          simp [Data.set]
        simpa only [yes, hself] using
          (ExecWithin.copy (B := Basis.standard) (x := a) (w := W) (d := 8) (s := 8))
      exact ⟨a, (ExecWithin.branch_pos hc he).mono (by decide), by rwa [ha0], by rwa [ha1],
        by rw [ha0, ha1, ite_eq_left hz], by rw [ha8, ite_eq_left hz], rfl⟩
    · have hc : ¬ cond.Holds a := by simp [cond, Cond.Holds, hbit, ha15, hzero, hz]
      have ha6 := ha.regs_eq (show (readTwoWordBitCode.rename depositReadBank).Preserves 6 by decide)
      obtain ⟨b, hb, hb0, hb1, hbOut, hb8, hbm⟩ := deposit_selected_code_exec a hW
        (ha6.trans hwidthReg) (ha14.trans hone) (by rw [ha7]; omega)
        (by rw [ha8]; exact hwidth.of_le (by omega))
        (by rwa [ha5]) (by rwa [ha0]) (by rwa [ha1])
      exact ⟨b, ExecWithin.branch_neg hc hb, hb0, hb1, by rw [ite_eq_right hz]; rwa [ha0, ha1, ha5, ha7, ha8] at hbOut,
        by rw [ite_eq_right hz]; rwa [ha8] at hb8, hbm⟩
  have hb7 : b.regs 7 = x.regs 7 :=
    (hb.regs_eq (show (Code.branch cond yes depositSelectedCode).Preserves 7 by decide)).trans ha7
  have hb14 : b.regs 14 = 1 :=
    (hb.regs_eq (show (Code.branch cond yes depositSelectedCode).Preserves 14 by decide)).trans (ha14.trans hone)
  let y := b.set 7 (x.regs 7 + 1)
  have hinc : ExecWithin W (.op (.bin .add 7 7 14)) b y 1 := by
    simpa only [y, BinOp.eval, hb7, hb14] using
      (ExecWithin.bin (f := .add) (x := b) (d := 7) (i := 7) (j := 14)
        (by simpa only [BinOp.eval, hb7, hb14] using hwidth.of_le (Nat.succ_le_of_lt hi)))
  have he : ExecWithin W depositTwoWordBody x y 17 := ha.seq (hb.seq hinc)
  refine ⟨y, he, by simp [y, Data.set], ?_, ?_, ?_, ?_, ?_, hbm.trans ham⟩
  · simpa [y, Data.set] using hb0
  · simpa [y, Data.set] using hb1
  · simpa [y, Data.set, matchBit] using hbOut
  · simpa [y, Data.set, matchBit] using hbSeen
  · intro k hk
    apply he.regs_eq
    fin_cases k <;> (first | decide | contradiction)

set_option maxHeartbeats 1000000 in
/-- Expand one compact lowering indicator with the same logical semantics as
`Summaries.depositMaskCode`. The scan also returns the source mask's population count. -/
theorem deposit_two_word_mask_code_exec {W : ℕ} (x : Data 16)
    (hW : 0 < W) (hwidth : Fits W (x.regs 4)) (hpair : x.regs 4 ≤ 2 * W)
    (hlo : Fits W (x.regs 2)) (hhi : Fits W (x.regs 3)) (hindicator : Fits W (x.regs 5)) :
    let result := depositMask (twoWordValue W (x.regs 2) (x.regs 3)) (x.regs 5) (x.regs 4)
    ∃ y, ExecWithin W depositTwoWordMaskCode x y (19 * x.regs 4 + 9) ∧
      Fits W (y.regs 0) ∧ Fits W (y.regs 1) ∧
      twoWordValue W (y.regs 0) (y.regs 1) = result.1 ∧ y.regs 8 = result.2 ∧
      (∀ i ∈ ([2, 3, 4, 5] : List (Fin 16)), y.regs i = x.regs i) ∧ y.mem = x.mem := by
  dsimp only
  let width := x.regs 4
  let mask := twoWordValue W (x.regs 2) (x.regs 3)
  let indicator := x.regs 5
  let keep (y : Data 16) := ∀ i ∈ depositInputRegs, y.regs i = x.regs i
  let P (i : ℕ) (y : Data 16) :=
    Fits W (y.regs 0) ∧ Fits W (y.regs 1) ∧ twoWordValue W (y.regs 0) (y.regs 1) =
      (depositMask mask indicator i).1 ∧ y.regs 8 = (depositMask mask indicator i).2 ∧
      keep y ∧ y.regs 6 = W ∧ y.regs 14 = 1 ∧ y.regs 15 = 0 ∧ y.mem = x.mem
  let a := ((((((x.set 0 0).set 1 0).set 6 W).set 7 0).set 8 0).set 14 1).set 15 0
  have a0 : a.regs 7 = 0 := by simp [a, Data.set]
  have hstart : ExecWithin W depositTwoWordStart x a 7 :=
    (ExecWithin.const (fits_zero W)).seq
      ((ExecWithin.const (fits_zero W)).seq (ExecWithin.width.seq
      ((ExecWithin.const (fits_zero W)).seq ((ExecWithin.const (fits_zero W)).seq
      ((ExecWithin.const (fits_one hW.ne')).seq (ExecWithin.const (fits_zero W)))))))
  have ha : P 0 a := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · simp [a, Data.set]
    · simp [a, Data.set]
    · simp [a, Data.set, twoWordValue, depositMask]
    · simp [a, Data.set, depositMask]
    · intro k hk
      fin_cases k <;> first | rfl | contradiction
    · simp [a, Data.set]
    · simp [a, Data.set]
    · simp [a, Data.set]
  have hlimit (y : Data 16) (hy : P (y.regs 7) y) : y.regs 4 = width := hy.2.2.2.2.1 4 (by decide)
  have hbody (y : Data 16) (hy : P (y.regs 7) y) (hi : y.regs 7 < width) :
      ∃ z, ExecWithin W depositTwoWordBody y z 17 ∧ P (y.regs 7 + 1) z ∧ z.regs 7 = y.regs 7 + 1 := by
    obtain ⟨h0, h1, hacc, hseen, hyKeep, hphys, hOne, hZero, hm⟩ := hy
    have h2 := hyKeep 2 (by decide)
    have h3 := hyKeep 3 (by decide)
    have h4 := hyKeep 4 (by decide)
    have h5 := hyKeep 5 (by decide)
    have hseenLe : y.regs 8 ≤ y.regs 7 := hseen ▸ depositMask_seen_le mask indicator (y.regs 7)
    obtain ⟨z, hz, hiz, hz0, hz1, hout, hzSeen, hzKeep, hzm⟩ := deposit_two_word_body_exec y hW
      (by rwa [h4]) (by rwa [h4]) hphys hOne hZero (by rwa [h4]) hseenLe
      (by rwa [h2]) (by rwa [h3]) (by rwa [h5]) h0 h1
    refine ⟨z, hz, ⟨hz0, hz1, ?_, ?_, ?_, ?_, ?_, ?_, hzm.trans hm⟩, hiz⟩
    · rw [hout, hacc, h2, h3, h5, hseen]
      simp only [depositMask, mask, indicator]
      split <;> rfl
    · rw [hzSeen, h2, h3, hseen]
      simp only [depositMask, mask, indicator]
      split <;> rfl
    · intro k hk
      have hStable : k ∈ depositStableRegs := by
        simp only [depositInputRegs, depositStableRegs, List.mem_cons] at hk ⊢
        tauto
      exact (hzKeep k hStable).trans (hyKeep k hk)
    · exact (hzKeep 6 (by decide)).trans hphys
    · exact (hzKeep 14 (by decide)).trans hOne
    · exact (hzKeep 15 (by decide)).trans hZero
  obtain ⟨y, hy, hyP, _⟩ := ExecWithin.loop_count (index := 7) (limit := 4) P hlimit hbody
    (x := a) (by rw [a0]; exact Nat.zero_le _) (by rwa [a0])
  rw [a0, Nat.sub_zero] at hy
  obtain ⟨hyLo, hyHi, hyResult, hySeen, hyKeep, _, _, _, hyMem⟩ := hyP
  exact ⟨y, (hstart.seq hy).mono (by dsimp [width]; omega), hyLo, hyHi, hyResult, hySeen, hyKeep, hyMem⟩

end DesignPIR.Lib.RAddr
