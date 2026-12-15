import DesignPIR.Lib.RAddr.WideMasks
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop

/-! Rotate a position mask that occupies up to two physical words. -/

namespace DesignPIR.Lib.RAddr

open Cslib.WordRAM RamKit

private theorem word_bit_eq_testBit (x i : ℕ) : wordBit x i = (x.testBit i).toNat := by
  rw [word_bit_eq_div_mod, Nat.toNat_testBit]

private theorem mod_two_pow_succ_insert (x i : ℕ) :
    x % 2 ^ (i + 1) = (x % 2 ^ i) ||| (wordBit x i <<< i) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft, word_bit_eq_testBit,
    Nat.testBit_bool_toNat]
  rcases lt_trichotomy j i with h | rfl | h
  · simp [h, Nat.not_le_of_lt h, show j < i + 1 by omega]
  · simp
  · simp [h.le, Nat.not_lt_of_le h.le, Nat.not_lt_of_le (Nat.succ_le_of_lt h),
      Nat.ne_of_gt (Nat.sub_pos_of_lt h)]

private def rotationSource (width shift i : ℕ) : ℕ :=
  if i < shift then width - shift + i else i - shift

private theorem rotationSource_lt {width shift i : ℕ} (hshift : shift ≤ width) (hi : i < width) :
    rotationSource width shift i < width := by
  unfold rotationSource
  split <;> omega

private theorem word_bit_rotateMask {width mask shift i : ℕ} (hmask : mask < 2 ^ width)
    (hshift : shift ≤ width) (hi : i < width) :
    wordBit mask (rotationSource width shift i) = wordBit (Summaries.rotateMask width mask shift) i := by
  have hsource := rotationSource_lt hshift hi
  have hEq : (rotationSource width shift i + shift) % width = i := by
    unfold rotationSource
    split
    · rw [show width - shift + i + shift = i + width by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hi]
    · rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi]
  by_cases hs : shift < width
  · have he := Summaries.rotateMask_testBit hmask hs hsource
    rw [hEq] at he
    simpa only [word_bit_eq_testBit] using congrArg Bool.toNat he.symm
  · have he : shift = width := by omega
    subst shift
    simp [rotationSource, hi, Summaries.rotateMask, Nat.mod_one]

private def rotateReadBank : Fin 7 → Fin 15 := ![10, 2, 3, 9, 6, 11, 12]
private def rotateInsertBank : Fin 7 → Fin 15 := ![10, 0, 1, 7, 6, 13, 12]

private def rotateSourceCode : Code Basis.standard 15 :=
  .branch (.lt 7 5) (.op (.bin .add 9 8 7)) (.op (.bin .sub 9 7 5))

private def rotateTwoWordBody : Code Basis.standard 15 :=
  .seq rotateSourceCode <|
  .seq (readTwoWordBitCode.rename rotateReadBank) <|
  .seq (insertTwoWordBitCode.rename rotateInsertBank)
    (.op (.bin .add 7 7 14))

private def rotateTwoWordStart : Code Basis.standard 15 :=
  .seq (.op (.const 0 0)) <|
  .seq (.op (.const 1 0)) <|
  .seq (.op (.width 6)) <|
  .seq (.op (.const 7 0)) <|
  .seq (.op (.bin .sub 8 4 5)) (.op (.const 14 1))

/-- Rotate a logical mask in registers r2 and r3. Registers r4 and r5 hold
the logical width and shift. The two-word result is in r0 and r1. -/
def rotateTwoWordMaskCode : Code Basis.standard 15 :=
  .seq rotateTwoWordStart (.loop (.lt 7 4) rotateTwoWordBody)

theorem rotateTwoWordMaskCode_isRegOnly : IsRegOnlyCode rotateTwoWordMaskCode := by decide

private theorem rotate_source_code_exec {W : ℕ} (x : Data 15)
    (hwidth : Fits W (x.regs 4)) (hcut : x.regs 8 = x.regs 4 - x.regs 5)
    (hshift : x.regs 5 ≤ x.regs 4) (hi : x.regs 7 < x.regs 4) :
    ExecWithin W rotateSourceCode x
      (x.set 9 (rotationSource (x.regs 4) (x.regs 5) (x.regs 7))) 3 := by
  unfold rotateSourceCode rotationSource
  by_cases h : x.regs 7 < x.regs 5
  · rw [ite_eq_left h]
    have hf := hwidth.of_le (show x.regs 8 + x.regs 7 ≤ x.regs 4 by omega)
    have he : ExecWithin W (.op (.bin .add 9 8 7)) x (x.set 9 (x.regs 8 + x.regs 7)) 1 :=
      ExecWithin.bin hf
    rw [hcut] at he
    exact (ExecWithin.branch_pos (show (Cond.lt (7 : Fin 15) 5).Holds x from h) he).mono (by decide)
  · rw [ite_eq_right h]
    have hf := hwidth.of_le (show x.regs 7 - x.regs 5 ≤ x.regs 4 by omega)
    exact ExecWithin.branch_neg (show ¬ (Cond.lt (7 : Fin 15) 5).Holds x from h) (ExecWithin.bin hf)

private theorem rotate_two_word_body_exec {W : ℕ} (x : Data 15) (hW : 0 < W)
    (hwidth : Fits W (x.regs 4)) (hpair : x.regs 4 ≤ 2 * W)
    (hshift : x.regs 5 ≤ x.regs 4) (hwidthReg : x.regs 6 = W)
    (hcut : x.regs 8 = x.regs 4 - x.regs 5) (hone : x.regs 14 = 1)
    (hi : x.regs 7 < x.regs 4)
    (hlo : Fits W (x.regs 2)) (hhi : Fits W (x.regs 3))
    (hmask : twoWordValue W (x.regs 2) (x.regs 3) < 2 ^ x.regs 4)
    (houtLo : Fits W (x.regs 0)) (houtHi : Fits W (x.regs 1)) :
    ∃ y, ExecWithin W rotateTwoWordBody x y 15 ∧ y.regs 7 = x.regs 7 + 1 ∧
      Fits W (y.regs 0) ∧ Fits W (y.regs 1) ∧
      twoWordValue W (y.regs 0) (y.regs 1) =
        twoWordValue W (x.regs 0) (x.regs 1) |||
          (wordBit (Summaries.rotateMask (x.regs 4)
            (twoWordValue W (x.regs 2) (x.regs 3)) (x.regs 5)) (x.regs 7) <<< x.regs 7) ∧
      (∀ i ∈ ([2, 3, 4, 5, 6, 8, 14] : List (Fin 15)), y.regs i = x.regs i) ∧ y.mem = x.mem := by
  let source := rotationSource (x.regs 4) (x.regs 5) (x.regs 7)
  let a := x.set 9 source
  have hsource : source < x.regs 4 := rotationSource_lt hshift hi
  have ha := rotate_source_code_exec x hwidth hcut hshift hi
  obtain ⟨b, hb, ⟨hbit, _, hm⟩, hbf⟩ := ExecWithin.rename_post
    (by decide : Function.Injective rotateReadBank)
    (read_two_word_bit_code_exec (a.comap rotateReadBank) hW
      (show a.regs 6 = W by simpa [a, Data.set] using hwidthReg)
      (show Fits W (a.regs 2) by simpa [a, Data.set] using hlo)
      (show Fits W (a.regs 3) by simpa [a, Data.set] using hhi)
      (show Fits W (a.regs 9) by simpa [a, Data.set] using hwidth.of_le hsource.le))
  have hbBit : b.regs 10 = wordBit (twoWordValue W (x.regs 2) (x.regs 3)) source := by
    change b.regs 10 = wordBit (twoWordValue W (a.regs 2) (a.regs 3)) (a.regs 9) at hbit
    simpa [a, Data.set] using hbit
  have hbOutLo : b.regs 0 = x.regs 0 := (hbf 0 (by decide)).trans rfl
  have hbOutHi : b.regs 1 = x.regs 1 := (hbf 1 (by decide)).trans rfl
  have hbIdx : b.regs 7 = x.regs 7 := (hbf 7 (by decide)).trans rfl
  have hbOne : b.regs 14 = 1 := (hbf 14 (by decide)).trans hone
  have hbW : b.regs 6 = W := by
    rw [hb.regs_eq (show (readTwoWordBitCode.rename rotateReadBank).Preserves 6 by decide)]
    exact hwidthReg
  have hrun := insert_two_word_bit_code_exec (b.comap rotateInsertBank)
    (show b.regs 6 = W from hbW) (show Fits W (b.regs 0) by rwa [hbOutLo])
    (show Fits W (b.regs 1) by rwa [hbOutHi])
    (show b.regs 10 < 2 by rw [hbBit]; exact word_bit_lt _ _)
    (show b.regs 7 < 2 * W by rw [hbIdx]; omega)
  obtain ⟨c, hc, ⟨hcLo, hcHi, hcOut, hcKeep, hcMem⟩, hcf⟩ :=
    ExecWithin.rename_post (by decide : Function.Injective rotateInsertBank) hrun
  have hcIdx : c.regs 7 = x.regs 7 := (hcKeep 3 (by decide) (by decide) (by decide)).trans hbIdx
  have hcOne : c.regs 14 = 1 := (hcf 14 (by decide)).trans hbOne
  let y := c.set 7 (x.regs 7 + 1)
  have hinc : ExecWithin W (.op (.bin .add 7 7 14)) c y 1 := by
    simpa only [y, BinOp.eval, hcIdx, hcOne] using
      (ExecWithin.bin (f := .add) (x := c) (d := 7) (i := 7) (j := 14)
        (by simpa only [BinOp.eval, hcIdx, hcOne] using hwidth.of_le (Nat.succ_le_of_lt hi)))
  have he : ExecWithin W rotateTwoWordBody x y 15 := ha.seq (hb.seq (hc.seq hinc))
  change Fits W (c.regs 0) at hcLo
  change Fits W (c.regs 1) at hcHi
  change twoWordValue W (c.regs 0) (c.regs 1) = twoWordValue W (b.regs 0) (b.regs 1) |||
    (b.regs 10 <<< b.regs 7) at hcOut
  refine ⟨y, he, by simp [y, Data.set], ?_, ?_, ?_, ?_, hcMem.trans hm⟩
  · simpa [y, Data.set] using hcLo
  · simpa [y, Data.set] using hcHi
  · rw [hbOutLo, hbOutHi, hbBit, hbIdx, word_bit_rotateMask hmask hshift hi] at hcOut
    simpa [y, Data.set] using hcOut
  · intro k hk
    apply he.regs_eq
    fin_cases k <;> (first | decide | contradiction)

set_option maxHeartbeats 1000000 in
/-- The same logical rotation as the one-word routine, with a scan over the logical
positions. Only the result and scratch registers change. -/
theorem rotate_two_word_mask_code_exec {W : ℕ} (x : Data 15)
    (hW : 0 < W) (hwidth : Fits W (x.regs 4)) (hpair : x.regs 4 ≤ 2 * W)
    (hshift : x.regs 5 ≤ x.regs 4) (hlo : Fits W (x.regs 2)) (hhi : Fits W (x.regs 3))
    (hmask : twoWordValue W (x.regs 2) (x.regs 3) < 2 ^ x.regs 4) :
    ∃ y, ExecWithin W rotateTwoWordMaskCode x y (17 * x.regs 4 + 8) ∧
      Fits W (y.regs 0) ∧ Fits W (y.regs 1) ∧
      twoWordValue W (y.regs 0) (y.regs 1) =
        Summaries.rotateMask (x.regs 4) (twoWordValue W (x.regs 2) (x.regs 3)) (x.regs 5) ∧
      (∀ i ∈ ([2, 3, 4, 5] : List (Fin 15)), y.regs i = x.regs i) ∧ y.mem = x.mem := by
  let width := x.regs 4
  let shift := x.regs 5
  let mask := twoWordValue W (x.regs 2) (x.regs 3)
  let result := Summaries.rotateMask width mask shift
  let keep (y : Data 15) := ∀ i ∈ ([2, 3, 4, 5] : List (Fin 15)), y.regs i = x.regs i
  let P (i : ℕ) (y : Data 15) :=
    Fits W (y.regs 0) ∧ Fits W (y.regs 1) ∧ twoWordValue W (y.regs 0) (y.regs 1) = result % 2 ^ i ∧
      keep y ∧ y.regs 6 = W ∧ y.regs 8 = width - shift ∧ y.regs 14 = 1 ∧ y.mem = x.mem
  let a := (((((x.set 0 0).set 1 0).set 6 W).set 7 0).set 8 (width - shift)).set 14 1
  have a0 : a.regs 7 = 0 := by simp [a, Data.set]
  have hstart : ExecWithin W rotateTwoWordStart x a 6 := by
    have hfit : Fits W (width - shift) := hwidth.of_le (Nat.sub_le ..)
    unfold rotateTwoWordStart
    refine (ExecWithin.const (fits_zero W)).seq
      ((ExecWithin.const (fits_zero W)).seq (ExecWithin.width.seq
      ((ExecWithin.const (fits_zero W)).seq ((ExecWithin.bin (f := .sub) ?_).seq
      (ExecWithin.const (fits_one hW.ne'))))))
    simpa [Data.set, BinOp.eval, width, shift] using hfit
  have ha : P 0 a := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · simp [a, Data.set]
    · simp [a, Data.set]
    · simp [a, Data.set, twoWordValue, Nat.mod_one]
    · intro k hk
      fin_cases k <;> first | rfl | contradiction
    · simp [a, Data.set]
    · simp [a, Data.set]
    · simp [a, Data.set]
  have hlimit (y : Data 15) (hy : P (y.regs 7) y) : y.regs 4 = width := hy.2.2.2.1 4 (by decide)
  have hbody (y : Data 15) (hy : P (y.regs 7) y) (hi : y.regs 7 < width) :
      ∃ z, ExecWithin W rotateTwoWordBody y z 15 ∧ P (y.regs 7 + 1) z ∧ z.regs 7 = y.regs 7 + 1 := by
    obtain ⟨h0, h1, hacc, hyKeep, hphys, hcut, hOne, hm⟩ := hy
    have h2 := hyKeep 2 (by decide)
    have h3 := hyKeep 3 (by decide)
    have h4 := hyKeep 4 (by decide)
    have h5 := hyKeep 5 (by decide)
    obtain ⟨z, hz, hiz, hz0, hz1, hout, hzKeep, hzm⟩ := rotate_two_word_body_exec y hW
      (by rwa [h4]) (by rwa [h4]) (by rwa [h4, h5]) hphys (by rwa [h4, h5]) hOne
      (by rwa [h4]) (by rwa [h2]) (by rwa [h3]) (by rwa [h2, h3, h4]) h0 h1
    refine ⟨z, hz, ⟨hz0, hz1, ?_, ?_, ?_, ?_, ?_, hzm.trans hm⟩, hiz⟩
    · rw [hout, hacc, h2, h3, h4, h5, mod_two_pow_succ_insert]
    · intro i hi
      exact (hzKeep i (by simp only [List.mem_cons] at hi ⊢; tauto)).trans
        (hyKeep i hi)
    · exact (hzKeep 6 (by decide)).trans hphys
    · exact (hzKeep 8 (by decide)).trans hcut
    · exact (hzKeep 14 (by decide)).trans hOne
  obtain ⟨y, hy, hyP, _⟩ := ExecWithin.loop_count (index := 7) (limit := 4) P hlimit hbody
    (x := a) (by rw [a0]; exact Nat.zero_le _) (by rwa [a0])
  rw [a0, Nat.sub_zero] at hy
  obtain ⟨hyLo, hyHi, hyResult, hyKeep, _, _, _, hyMem⟩ := hyP
  have hres : result < 2 ^ width := Summaries.rotateMask_lt hmask hshift
  rw [Nat.mod_eq_of_lt hres] at hyResult
  exact ⟨y, (hstart.seq hy).mono (by dsimp [width]; omega), hyLo, hyHi, hyResult, hyKeep, hyMem⟩

end DesignPIR.Lib.RAddr
