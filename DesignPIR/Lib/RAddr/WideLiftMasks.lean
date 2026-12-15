import DesignPIR.Lib.RAddr.WideMasks
import DesignPIR.Lib.Summaries.LiftMasks

/-! # Lift one-word child masks into a two-word parent mask -/

namespace DesignPIR.Lib.RAddr

open Cslib.WordRAM

private theorem shiftRightShiftLeft_le (v cut : ℕ) : (v >>> cut) <<< cut ≤ v := by
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  exact Nat.div_mul_le_self _ _

private theorem sub_shiftRightShiftLeft (v cut : ℕ) : v - ((v >>> cut) <<< cut) = v % 2 ^ cut := by
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have h := Nat.mod_add_div v (2 ^ cut)
  rw [mul_comm] at h
  omega

private theorem twoWordValue_or (W a b c d : ℕ) :
    twoWordValue W (a ||| c) (b ||| d) = twoWordValue W a b ||| twoWordValue W c d := by
  simp only [twoWordValue, Nat.shiftLeft_or_distrib]
  ac_rfl

private theorem splitShiftLeft {W v s : ℕ} (hs : s ≤ W) (hlow : Fits W ((v % 2 ^ (W - s)) <<< s)) :
    twoWordValue W ((v % 2 ^ (W - s)) <<< s) (v >>> (W - s)) = v <<< s := by
  rw [twoWordValue_eq_add hlow, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hpow : (2 : ℕ) ^ W = 2 ^ (W - s) * 2 ^ s := by rw [← pow_add, Nat.sub_add_cancel hs]
  rw [hpow, ← Nat.mul_assoc, ← Nat.add_mul, Nat.mul_comm (v / 2 ^ (W - s)), Nat.mod_add_div]

private def rotateWordPrepare : Code Basis.standard 10 :=
  .seq (.op (.width 5)) <|
  .seq (.op (.bin .sub 6 3 4)) <|
  .seq (.op (.bin .shiftRight 7 2 6)) <|
  .seq (.op (.bin .shiftLeft 8 7 6)) (.op (.bin .sub 8 2 8))

private def rotateWordShiftLow : Code Basis.standard 10 :=
  .seq (.op (.bin .sub 6 5 4)) <|
  .seq (.op (.bin .shiftRight 1 8 6)) <|
  .seq (.op (.bin .shiftLeft 9 1 6)) <|
  .seq (.op (.bin .sub 0 8 9)) <|
  .seq (.op (.bin .shiftLeft 0 0 4)) (.op (.bin .or 0 0 7))

private def rotateWordShiftHigh : Code Basis.standard 10 :=
  .seq (.op (.bin .sub 6 4 5)) <|
  .seq (.op (.bin .shiftLeft 1 8 6)) (.op (.copy 0 7))

/-- Rotate the one-word mask in r2 at logical width r3 by shift r4. The output is
in r0 and r1, low word first. The cutoff separates the wrapped portion from
the portion shifted across at most one physical word boundary. -/
private def rotateWordToPairCode : Code Basis.standard 10 :=
  .seq rotateWordPrepare (.branch (.lt 4 5) rotateWordShiftLow rotateWordShiftHigh)

private theorem rotateWordPrepare_exec {W : ℕ} (x : Data 10)
    (hmask : Fits W (x.regs 2)) (hwidth : Fits W (x.regs 3)) :
    ∃ y, Exec W rotateWordPrepare x y 5 ∧ y.regs 5 = W ∧
      y.regs 7 = x.regs 2 >>> (x.regs 3 - x.regs 4) ∧
      y.regs 8 = x.regs 2 % 2 ^ (x.regs 3 - x.regs 4) ∧
      y.regs 2 = x.regs 2 ∧ y.regs 3 = x.regs 3 ∧ y.regs 4 = x.regs 4 ∧ y.mem = x.mem := by
  let cut := x.regs 3 - x.regs 4
  have hcut := hwidth.of_le (Nat.sub_le (x.regs 3) (x.regs 4))
  have hright := hmask.of_le (Nat.shiftRight_le (x.regs 2) cut)
  have hleft := hmask.of_le (shiftRightShiftLeft_le (x.regs 2) cut)
  have hsub := hmask.of_le (Nat.sub_le (x.regs 2) (((x.regs 2) >>> cut) <<< cut))
  unfold cut at hright hleft hsub
  unfold rotateWordPrepare
  wram_exec [hcut, hright, hleft, hsub]
  wram_simp [sub_shiftRightShiftLeft]

private theorem rotateWordShiftLow_exec {W : ℕ} (x : Data 10) (hW : x.regs 5 = W)
    (hs : x.regs 4 < W) (hpart : Fits W (x.regs 8)) (hwrap : Fits W (x.regs 7)) :
    ∃ y, Exec W rotateWordShiftLow x y 6 ∧ Fits W (y.regs 0) ∧ Fits W (y.regs 1) ∧
      twoWordValue W (y.regs 0) (y.regs 1) = (x.regs 8 <<< x.regs 4) ||| x.regs 7 ∧ y.mem = x.mem := by
  let cut := W - x.regs 4
  have hcut : Fits W cut := (show Fits W W from Nat.lt_two_pow_self).of_le (Nat.sub_le W _)
  have hright := hpart.of_le (Nat.shiftRight_le (x.regs 8) cut)
  have hleft := hpart.of_le (shiftRightShiftLeft_le (x.regs 8) cut)
  have hsub := hpart.of_le (Nat.sub_le (x.regs 8) ((x.regs 8 >>> cut) <<< cut))
  have hlow : Fits W ((x.regs 8 % 2 ^ cut) <<< x.regs 4) := by
    rw [Fits, Nat.shiftLeft_eq]
    refine (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos _)).trans_le ?_
    rw [← pow_add, show cut + x.regs 4 = W from Nat.sub_add_cancel hs.le]
  have hlow' : Fits W ((x.regs 8 - ((x.regs 8 >>> cut) <<< cut)) <<< x.regs 4) := by
    rwa [sub_shiftRightShiftLeft]
  have hor := Nat.or_lt_two_pow hlow' hwrap
  have hpair := splitShiftLeft hs.le hlow
  unfold twoWordValue at hpair
  have hout :
      twoWordValue W (((x.regs 8 % 2 ^ cut) <<< x.regs 4) ||| x.regs 7) (x.regs 8 >>> cut) =
        (x.regs 8 <<< x.regs 4) ||| x.regs 7 := by
    rw [← hpair, twoWordValue]
    ac_rfl
  have houtFit : Fits W (((x.regs 8 % 2 ^ cut) <<< x.regs 4) ||| x.regs 7) :=
    Nat.or_lt_two_pow hlow hwrap
  unfold cut at hcut hright hleft hsub hlow' hor hout houtFit
  unfold rotateWordShiftLow
  wram_exec [hW, hcut, hright, hleft, hsub, hlow', hor]
  wram_simp [hW, sub_shiftRightShiftLeft, houtFit, hright, hout]

private theorem rotateWordShiftHigh_exec {W : ℕ} (x : Data 10) (hW : x.regs 5 = W)
    (hs : W ≤ x.regs 4) (hsFit : Fits W (x.regs 4)) (hwrap : Fits W (x.regs 7))
    (hhigh : Fits W (x.regs 8 <<< (x.regs 4 - W))) :
    ∃ y, Exec W rotateWordShiftHigh x y 3 ∧ Fits W (y.regs 0) ∧ Fits W (y.regs 1) ∧
      twoWordValue W (y.regs 0) (y.regs 1) = (x.regs 8 <<< x.regs 4) ||| x.regs 7 ∧ y.mem = x.mem := by
  have hsub := hsFit.of_le (Nat.sub_le (x.regs 4) W)
  have hout : twoWordValue W (x.regs 7) (x.regs 8 <<< (x.regs 4 - W)) =
      (x.regs 8 <<< x.regs 4) ||| x.regs 7 := by
    rw [twoWordValue, ← Nat.shiftLeft_add, Nat.sub_add_cancel hs, Nat.or_comm]
  unfold rotateWordShiftHigh
  wram_exec [hW, hsub, hhigh]
  wram_simp [hW, hwrap, hhigh, hout]

private theorem rotateWordToPairCode_exec {W : ℕ} (x : Data 10)
    (hmask : Fits W (x.regs 2)) (hwidth : Fits W (x.regs 3))
    (hpair : x.regs 3 ≤ 2 * W) (hshift : x.regs 4 ≤ x.regs 3) :
    ∃ y, ExecWithin W rotateWordToPairCode x y 12 ∧ Fits W (y.regs 0) ∧ Fits W (y.regs 1) ∧
      twoWordValue W (y.regs 0) (y.regs 1) = Summaries.rotateMask (x.regs 3) (x.regs 2) (x.regs 4) ∧
      y.regs 5 = W ∧ y.mem = x.mem := by
  obtain ⟨a, ha, haW, haWrap, haPart, _, _, haShift, ham⟩ := rotateWordPrepare_exec x hmask hwidth
  have hPartFits : Fits W (a.regs 8) := haPart ▸ hmask.of_le (Nat.mod_le ..)
  have hWrapFits : Fits W (a.regs 7) := haWrap ▸ hmask.of_le (Nat.shiftRight_le ..)
  have hspec : ∀ aOut : Data 10, twoWordValue W (aOut.regs 0) (aOut.regs 1) =
      (a.regs 8 <<< a.regs 4) ||| a.regs 7 →
      twoWordValue W (aOut.regs 0) (aOut.regs 1) = Summaries.rotateMask (x.regs 3) (x.regs 2) (x.regs 4) := by
    intro y hy
    rw [hy, haPart, haShift, haWrap, Summaries.rotateMask]
  by_cases hs : a.regs 4 < W
  · obtain ⟨y, hy, hlo, hhi, hout, hmem⟩ := rotateWordShiftLow_exec a haW hs hPartFits hWrapFits
    have hc : (Cond.lt (4 : Fin 10) 5).Holds a := by rwa [Cond.Holds, haW]
    exact ⟨y, ha.within.seq (hy.within.branch_pos hc), hlo, hhi, hspec _ hout,
      (hy.regs_eq (by decide)).trans haW, hmem.trans ham⟩
  · have hc : ¬ (Cond.lt (4 : Fin 10) 5).Holds a := by rwa [Cond.Holds, haW]
    have hhigh : Fits W (a.regs 8 <<< (a.regs 4 - W)) := by
      rw [haPart, haShift, Fits, Nat.shiftLeft_eq]
      refine (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos _)).trans_le ?_
      rw [← pow_add]
      exact Nat.pow_le_pow_right two_pos (by omega)
    obtain ⟨y, hy, hlo, hhi, hout, hmem⟩ :=
      rotateWordShiftHigh_exec a haW (by omega) (by rw [haShift]; exact hwidth.of_le hshift) hWrapFits hhigh
    exact ⟨y, (ha.within.seq (hy.within.branch_neg hc)).mono (by decide), hlo, hhi, hspec _ hout,
      (hy.regs_eq (by decide)).trans haW, hmem.trans ham⟩

private def liftLeftPairBank : Fin 10 → Fin 17 := ![0, 1, 4, 7, 8, 10, 11, 12, 13, 14]
private def liftRightPairBank : Fin 10 → Fin 17 := ![15, 16, 5, 7, 9, 10, 11, 12, 13, 14]
private def liftPivotBank : Fin 7 → Fin 17 := ![6, 0, 1, 3, 10, 11, 12]

private def liftPairSetup : Code Basis.standard 17 :=
  .seq (.op (.const 6 1)) <|
  .seq (.op (.bin .add 7 2 2)) <|
  .seq (.op (.bin .add 7 7 6)) <|
  .seq (.op (.bin .add 8 3 6)) <|
  .seq (.op (.bin .mod 8 8 7)) (.op (.bin .add 9 2 6))

private def liftPairShift : Code Basis.standard 17 :=
  .branch (.lt 8 9) (.op (.bin .add 9 8 2)) (.op (.bin .sub 9 8 9))

private def liftPairUnion : Code Basis.standard 17 :=
  .seq (.op (.bin .or 0 0 15)) (.op (.bin .or 1 1 16))

/-- Registers r2–r5 contain preceding width, pivot and the two one-word child masks.
Registers r0 and r1 return the lifted answer mask, low word first. -/
def wideLiftMasksCode : Code Basis.standard 17 :=
  .seq liftPairSetup <|
  .seq liftPairShift <|
  .seq (rotateWordToPairCode.rename liftLeftPairBank) <|
  .seq (rotateWordToPairCode.rename liftRightPairBank) <|
  .seq liftPairUnion (insertTwoWordBitCode.rename liftPivotBank)

theorem wideLiftMasksCode_isRegOnly : IsRegOnlyCode wideLiftMasksCode := by decide

private theorem liftPairSetup_exec {W : ℕ} (x : Data 17)
    (hwidth : Fits W (2 * x.regs 2 + 1)) (hpivot : x.regs 3 < 2 * x.regs 2 + 1) :
    ∃ y, Exec W liftPairSetup x y 6 ∧ y.regs 6 = 1 ∧ y.regs 7 = 2 * x.regs 2 + 1 ∧
      y.regs 8 = (x.regs 3 + 1) % (2 * x.regs 2 + 1) ∧ y.regs 9 = x.regs 2 + 1 ∧
      y.mem = x.mem := by
  have hone := hwidth.of_le (show 1 ≤ 2 * x.regs 2 + 1 by omega)
  have hdouble := hwidth.of_le (show x.regs 2 + x.regs 2 ≤ 2 * x.regs 2 + 1 by omega)
  have hwidth' : Fits W (x.regs 2 + x.regs 2 + 1) := by simpa only [two_mul] using hwidth
  have hpivot' := hwidth.of_le (Nat.succ_le_of_lt hpivot)
  have hmod := hpivot'.of_le (Nat.mod_le (x.regs 3 + 1) (x.regs 2 + x.regs 2 + 1))
  have hcut := hwidth.of_le (show x.regs 2 + 1 ≤ 2 * x.regs 2 + 1 by omega)
  unfold liftPairSetup
  wram_exec [hone, hdouble, hwidth', hpivot', hmod, hcut]
  wram_simp [two_mul]

private theorem liftPairShift_exec {W : ℕ} (x : Data 17)
    (hwidth : Fits W (2 * x.regs 2 + 1)) (h8 : x.regs 8 < 2 * x.regs 2 + 1)
    (h9 : x.regs 9 = x.regs 2 + 1) :
    ∃ y, ExecWithin W liftPairShift x y 3 ∧
      y.regs 9 = (x.regs 8 + x.regs 2) % (2 * x.regs 2 + 1) ∧ y.mem = x.mem := by
  by_cases h : x.regs 8 < x.regs 9
  · have hOut : x.regs 8 + x.regs 2 < 2 * x.regs 2 + 1 := by omega
    have he := Exec.bin (x := x) (f := .add) (d := 9) (i := 8) (j := 2) (hwidth.of_le hOut.le)
    exact ⟨_, (he.within.branch_pos (show (Cond.lt (8 : Fin 17) 9).Holds x from h)).mono (by decide), by simp [Data.set, BinOp.eval, Nat.mod_eq_of_lt hOut], rfl⟩
  · have hSub : x.regs 8 - x.regs 9 < 2 * x.regs 2 + 1 := by omega
    have hOut : (x.regs 8 + x.regs 2) % (2 * x.regs 2 + 1) = x.regs 8 - x.regs 9 := by
      rw [Nat.mod_eq_sub_mod (by omega), show x.regs 8 + x.regs 2 - (2 * x.regs 2 + 1) =
        x.regs 8 - x.regs 9 by omega, Nat.mod_eq_of_lt hSub]
    have he := Exec.bin (x := x) (f := .sub) (d := 9) (i := 8) (j := 9) (hwidth.of_le hSub.le)
    exact ⟨_, he.within.branch_neg h, by simp [Data.set, BinOp.eval, hOut], rfl⟩

private theorem liftPairUnion_exec {W : ℕ} (x : Data 17)
    (hLo : Fits W (x.regs 0)) (hHi : Fits W (x.regs 1))
    (hRightLo : Fits W (x.regs 15)) (hRightHi : Fits W (x.regs 16)) :
    ∃ y, Exec W liftPairUnion x y 2 ∧ Fits W (y.regs 0) ∧ Fits W (y.regs 1) ∧
      twoWordValue W (y.regs 0) (y.regs 1) =
        twoWordValue W (x.regs 0) (x.regs 1) ||| twoWordValue W (x.regs 15) (x.regs 16) ∧
      y.mem = x.mem := by
  have hlo : Fits W (x.regs 0 ||| x.regs 15) := Nat.or_lt_two_pow hLo hRightLo
  have hhi : Fits W (x.regs 1 ||| x.regs 16) := Nat.or_lt_two_pow hHi hRightHi
  unfold liftPairUnion
  wram_exec [hlo, hhi]
  wram_simp [hlo, hhi, twoWordValue_or]

set_option maxHeartbeats 1000000 in
/-- The two-word lift agrees with the original logical mask, preserves the inputs and
uses no memory operations. The instruction bound is independent of the logical width. -/
theorem wideLiftMasksCode_exec {W : ℕ} (x : Data 17)
    (hwidth : Fits W (2 * x.regs 2 + 1)) (hpair : 2 * x.regs 2 + 1 ≤ 2 * W)
    (hpivot : x.regs 3 < 2 * x.regs 2 + 1)
    (hleft : x.regs 4 < 2 ^ x.regs 2) (hright : x.regs 5 < 2 ^ x.regs 2) :
    ∃ y, ExecWithin W wideLiftMasksCode x y 40 ∧ Fits W (y.regs 0) ∧ Fits W (y.regs 1) ∧
      twoWordValue W (y.regs 0) (y.regs 1) =
        Summaries.liftedPositionMask (x.regs 2) (x.regs 3) (x.regs 4) (x.regs 5) ∧
      y.regs 2 = x.regs 2 ∧ y.regs 3 = x.regs 3 ∧ y.regs 4 = x.regs 4 ∧ y.regs 5 = x.regs 5 ∧
      y.mem = x.mem := by
  let width := 2 * x.regs 2 + 1
  have hleftFit : Fits W (x.regs 4) := hleft.trans_le
    (Nat.pow_le_pow_right two_pos (show x.regs 2 ≤ W by omega))
  have hrightFit : Fits W (x.regs 5) := hright.trans_le
    (Nat.pow_le_pow_right two_pos (show x.regs 2 ≤ W by omega))
  have hpos : 0 < width := by omega
  obtain ⟨a, ha, ha6, haWidth, haL, haCut, ham⟩ := liftPairSetup_exec x hwidth hpivot
  have ha2 : a.regs 2 = x.regs 2 := ha.regs_eq (by decide)
  obtain ⟨b, hb, hbR, hbm⟩ := liftPairShift_exec a (by rwa [ha2])
    (by rw [ha2, haL]; exact Nat.mod_lt _ hpos) (haCut.trans (by rw [ha2]))
  rw [ha2, haL, Nat.mod_add_mod, Nat.add_right_comm] at hbR
  have hbWidth : b.regs 7 = width := (hb.regs_eq (by decide)).trans haWidth
  have hbL : b.regs 8 = (x.regs 3 + 1) % width := (hb.regs_eq (by decide)).trans haL
  have hb4 : b.regs 4 = x.regs 4 := (ha.within.seq hb).regs_eq (by decide)
  have hb5 : b.regs 5 = x.regs 5 := (ha.within.seq hb).regs_eq (by decide)
  obtain ⟨c, hc, ⟨hcLo, hcHi, hcVal, _, hcm⟩, hcf⟩ := ExecWithin.rename_post
    (by decide : Function.Injective liftLeftPairBank)
    (rotateWordToPairCode_exec (b.comap liftLeftPairBank) (show Fits W (b.regs 4) by rwa [hb4])
      (show Fits W (b.regs 7) by rwa [hbWidth]) (show b.regs 7 ≤ 2 * W by rwa [hbWidth])
      (show b.regs 8 ≤ b.regs 7 by rw [hbL, hbWidth]; exact (Nat.mod_lt _ hpos).le))
  have hcWidth : c.regs 7 = width := (hc.regs_eq (by decide)).trans hbWidth
  have hcR : c.regs 9 = (x.regs 3 + x.regs 2 + 1) % width := (hcf 9 (by decide)).trans hbR
  have hc5 : c.regs 5 = x.regs 5 := (hcf 5 (by decide)).trans hb5
  obtain ⟨d, hd, ⟨hdLo, hdHi, hdVal, hdW, hdm⟩, hdf⟩ := ExecWithin.rename_post
    (by decide : Function.Injective liftRightPairBank)
    (rotateWordToPairCode_exec (c.comap liftRightPairBank) (show Fits W (c.regs 5) by rwa [hc5])
      (show Fits W (c.regs 7) by rwa [hcWidth]) (show c.regs 7 ≤ 2 * W by rwa [hcWidth])
      (show c.regs 9 ≤ c.regs 7 by rw [hcR, hcWidth]; exact (Nat.mod_lt _ hpos).le))
  have hd0 := hdf 0 (by decide)
  have hd1 := hdf 1 (by decide)
  obtain ⟨e, he, heLo, heHi, heVal, hem⟩ := liftPairUnion_exec d
    (by rw [hd0]; exact hcLo) (by rw [hd1]; exact hcHi) hdLo hdHi
  have hpre := ha.within.seq (hb.seq (hc.seq (hd.seq he.within)))
  have he6 : e.regs 6 = 1 := by
    exact (hb.seq (hc.seq (hd.seq he.within))).regs_eq (by decide) |>.trans
      ha6
  have he3 : e.regs 3 = x.regs 3 := hpre.regs_eq (by decide)
  obtain ⟨y, hy, ⟨hyLo, hyHi, hyVal, _, hym⟩, _⟩ := ExecWithin.rename_post
    (by decide : Function.Injective liftPivotBank)
    (insert_two_word_bit_code_exec (e.comap liftPivotBank)
      (show e.regs 10 = W from (he.regs_eq (by decide)).trans hdW) heLo heHi
      (show e.regs 6 < 2 by rw [he6]; decide)
      (show e.regs 3 < 2 * W by rw [he3]; omega))
  have hExec : ExecWithin W wideLiftMasksCode x y 40 := by
    exact (ha.within.seq (hb.seq (hc.seq (hd.seq (he.within.seq hy))))).mono (by decide)
  refine ⟨y, hExec, hyLo, hyHi, ?_, hExec.regs_eq (by decide), hExec.regs_eq (by decide),
    hExec.regs_eq (by decide), hExec.regs_eq (by decide), hym.trans (hem.trans (hdm.trans (hcm.trans (hbm.trans ham))))⟩
  change twoWordValue W (y.regs 0) (y.regs 1) = twoWordValue W (e.regs 0) (e.regs 1) |||
    (e.regs 6 <<< e.regs 3) at hyVal
  change twoWordValue W (c.regs 0) (c.regs 1) = Summaries.rotateMask (b.regs 7) (b.regs 4) (b.regs 8) at hcVal
  change twoWordValue W (d.regs 15) (d.regs 16) = Summaries.rotateMask (c.regs 7) (c.regs 5) (c.regs 9) at hdVal
  rw [hyVal, heVal, hd0, hd1, hcVal, hdVal, he6, he3, hb4, hbWidth, hbL, hc5, hcWidth, hcR,
    Summaries.liftedPositionMask]
  dsimp [width]
  ac_rfl

end DesignPIR.Lib.RAddr
