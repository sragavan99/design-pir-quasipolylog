import DesignPIR.Lib.RAddr.WideMasks
import DesignPIR.Lib.Summaries.LoweringCheck

/-! Validate lowering rows whose positions occupy two physical words. -/

namespace DesignPIR.Lib.RAddr

open Cslib.WordRAM Summaries
open scoped Classical

private theorem twoWordValue_pair_eq {W lo hi lo' hi' : ℕ}
    (hlo : Fits W lo) (hlo' : Fits W lo') :
    twoWordValue W lo hi = twoWordValue W lo' hi' ↔ lo = lo' ∧ hi = hi' := by
  rw [twoWordValue_eq_add hlo, twoWordValue_eq_add hlo']
  constructor
  · intro h
    have hlow := congrArg (fun a : ℕ => a % 2 ^ W) h
    have hhigh := congrArg (fun a : ℕ => a / 2 ^ W) h
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo,
      Nat.mod_eq_of_lt hlo'] at hlow
    rw [hlow] at hhigh
    have he : hi * 2 ^ W = hi' * 2 ^ W := by omega
    exact ⟨hlow, Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) he⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem twoWordValue_and {W lo hi lo' hi' : ℕ} (hlo : Fits W lo) (hlo' : Fits W lo') :
    twoWordValue W (lo &&& lo') (hi &&& hi') = twoWordValue W lo hi &&& twoWordValue W lo' hi' := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [twoWordValue_testBit (hlo.of_le Nat.and_le_left)]
  simp only [Nat.testBit_and, twoWordValue_testBit hlo, twoWordValue_testBit hlo']
  by_cases h : i < W <;> simp [h]

private def wideKeepTests : List (Cond 21 × Bool) :=
  [(.lt 10 5, true), (.eq 7 11, true), (.eq 8 11, true), (.eq 9 11, true)]

private def wideLowerTests : List (Cond 21 × Bool) :=
  [(.eq 10 5, true), (.eq 13 11, true), (.eq 14 11, true),
   (.eq 20 11, false), (.eq 15 2, true), (.eq 19 17, true), (.lt 9 6, true)]

private def wideLowerPrepare : Code Basis.standard 21 :=
  .seq (.op (.const 11 0)) <|
  .seq (.op (.const 12 1)) <|
  .seq (.op (.bin .shiftRight 13 7 10)) <|
  .seq (.op (.bin .shiftRight 14 8 10)) <|
  .seq (.op (.bin .and 15 2 1)) (.op (.bin .and 19 17 16))

private def wideLowerDifferent : Code Basis.standard 21 :=
  .branch (.eq 1 3)
    (.branch (.eq 16 18) (.op (.const 20 0)) (.op (.const 20 1)))
    (.op (.const 20 1))

private def wideLowerKeep : Code Basis.standard 21 :=
  .seq (registerTestsCode 0 wideKeepTests) <|
  .seq (.op (.copy 1 3)) <|
  .seq (.op (.copy 16 18)) <|
  .seq (.op (.const 2 0)) (.op (.const 17 0))

/-- The low words keep their old slots. The high words of next, subset and current
are in slots 16, 17 and 18. The validity bit is returned in slot 0. -/
def wideLoweringCheckCode : Code Basis.standard 21 :=
  .seq wideLowerPrepare <|
  .branch (.eq 4 12) wideLowerKeep (.seq wideLowerDifferent (registerTestsCode 0 wideLowerTests))

theorem wideLoweringCheckCode_isRegOnly : IsRegOnlyCode wideLoweringCheckCode := by decide

private theorem wide_lower_prepare_exec {W : ℕ} (x : Data 21) (hW : 0 < W)
    (hsLo : Fits W (x.regs 2)) (hsHi : Fits W (x.regs 17))
    (hn : Fits W (x.regs 7)) (hs : Fits W (x.regs 8)) :
    ExecWithin W wideLowerPrepare x
      ((((((x.set 11 0).set 12 1).set 13 (x.regs 7 >>> x.regs 10)).set 14
        (x.regs 8 >>> x.regs 10)).set 15 (x.regs 2 &&& x.regs 1)).set 19
        (x.regs 17 &&& x.regs 16)) 6 := by
  have h0 : Fits W 0 := fits_zero W
  have h1 : Fits W 1 := fits_one hW.ne'
  have hnext := hn.of_le (Nat.shiftRight_le (x.regs 7) (x.regs 10))
  have hsubset := hs.of_le (Nat.shiftRight_le (x.regs 8) (x.regs 10))
  have hlo := hsLo.of_le (Nat.and_le_left : x.regs 2 &&& x.regs 1 ≤ x.regs 2)
  have hhi := hsHi.of_le (Nat.and_le_left : x.regs 17 &&& x.regs 16 ≤ x.regs 17)
  unfold wideLowerPrepare
  wram_exec [h0, h1, hnext, hsubset, hlo, hhi]

private theorem wide_lower_different_exec {W : ℕ} (x : Data 21) (hW : 0 < W) :
    ExecWithin W wideLowerDifferent x
      (x.set 20 (if x.regs 1 = x.regs 3 ∧ x.regs 16 = x.regs 18 then 0 else 1)) 5 := by
  have h0 : Fits W 0 := fits_zero W
  have h1 : Fits W 1 := fits_one hW.ne'
  unfold wideLowerDifferent
  by_cases hlo : (Cond.eq (1 : Fin 21) 3).Holds x
  · by_cases hhi : (Cond.eq (16 : Fin 21) 18).Holds x
    · have he : x.regs 1 = x.regs 3 ∧ x.regs 16 = x.regs 18 := ⟨hlo, hhi⟩
      rw [ite_eq_left he]
      exact (ExecWithin.branch_pos hlo
        (ExecWithin.branch_pos hhi (ExecWithin.const h0))).mono (by decide)
    · have he : ¬ (x.regs 1 = x.regs 3 ∧ x.regs 16 = x.regs 18) := fun h => hhi h.2
      rw [ite_eq_right he]
      exact (ExecWithin.branch_pos hlo
        (ExecWithin.branch_neg hhi (ExecWithin.const h1))).mono (by decide)
  · have he : ¬ (x.regs 1 = x.regs 3 ∧ x.regs 16 = x.regs 18) := fun h => hlo h.1
    rw [ite_eq_right he]
    exact (ExecWithin.branch_neg hlo (ExecWithin.const h1)).mono (by decide)

set_option maxHeartbeats 1000000 in
theorem wide_lowering_check_code_exec {W : ℕ} (x : Data 21) (hW : 0 < W)
    (hcLo : Fits W (x.regs 3)) (hnLo : Fits W (x.regs 1))
    (hsLo : Fits W (x.regs 2)) (hsHi : Fits W (x.regs 17))
    (hn : Fits W (x.regs 7)) (hs : Fits W (x.regs 8)) :
    let current := twoWordValue W (x.regs 3) (x.regs 18)
    let next := twoWordValue W (x.regs 1) (x.regs 16)
    let subset := twoWordValue W (x.regs 2) (x.regs 17)
    let valid := loweringCheck current next subset (x.regs 4) (x.regs 5)
      (x.regs 6) (x.regs 7) (x.regs 8) (x.regs 9) (x.regs 10)
    ∃ y, ExecWithin W wideLoweringCheckCode x y 28 ∧
      y.regs 0 = (if valid then 1 else 0) ∧
      (y.regs 1 = if x.regs 4 = 1 then x.regs 3 else x.regs 1) ∧
      (y.regs 16 = if x.regs 4 = 1 then x.regs 18 else x.regs 16) ∧
      (y.regs 2 = if x.regs 4 = 1 then 0 else x.regs 2) ∧
      (y.regs 17 = if x.regs 4 = 1 then 0 else x.regs 17) ∧
      (∀ i ∈ ([3, 4, 5, 6, 7, 8, 9, 10, 18] : List (Fin 21)), y.regs i = x.regs i) ∧ y.mem = x.mem := by
  dsimp only
  let z := ((((((x.set 11 0).set 12 1).set 13 (x.regs 7 >>> x.regs 10)).set 14
        (x.regs 8 >>> x.regs 10)).set 15 (x.regs 2 &&& x.regs 1)).set 19
        (x.regs 17 &&& x.regs 16))
  have hz := wide_lower_prepare_exec x hW hsLo hsHi hn hs
  have hframe {y : Data 21} (he : ExecWithin W wideLoweringCheckCode x y 28) :
      ∀ i ∈ ([3, 4, 5, 6, 7, 8, 9, 10, 18] : List (Fin 21)), y.regs i = x.regs i := by
    intro i hi
    apply he.regs_eq
    fin_cases i <;> (first | decide | contradiction)
  by_cases hkeep : x.regs 4 = 1
  · have hc : (Cond.eq (4 : Fin 21) 12).Holds z := by simpa [Cond.Holds, z, Data.set]
    let a := z.set 0 (if RegisterTestsHold z wideKeepTests then 1 else 0)
    have ha : ExecWithin W (registerTestsCode 0 wideKeepTests) z a 9 :=
      registerTestsCode_exec hW 0 z wideKeepTests
    let y := (((a.set 1 (x.regs 3)).set 16 (x.regs 18)).set 2 0).set 17 0
    have he : ExecWithin W wideLowerKeep z y 13 := by
      unfold wideLowerKeep
      let b := a.set 1 (x.regs 3)
      let c := b.set 16 (x.regs 18)
      have h3 : a.regs 3 = x.regs 3 := by simp [a, z, Data.set]
      have h18 : b.regs 18 = x.regs 18 := by simp [b, a, z, Data.set]
      have hb : ExecWithin W (.op (.copy 1 3) : Code Basis.standard 21) a b 1 := by
        simpa only [b, h3] using (ExecWithin.copy (B := Basis.standard) (w := W) (d := 1) (s := 3) (x := a))
      have hd : ExecWithin W (.op (.copy 16 18) : Code Basis.standard 21) b c 1 := by
        simpa only [c, h18] using (ExecWithin.copy (B := Basis.standard) (w := W) (d := 16) (s := 18) (x := b))
      exact ha.seq (hb.seq (hd.seq
        ((ExecWithin.const (fits_zero W)).seq (ExecWithin.const (fits_zero W)))))
    have hy : ExecWithin W wideLoweringCheckCode x y 28 :=
      (hz.seq (ExecWithin.branch_pos hc he)).mono (by decide)
    refine ⟨y, hy, ?_, ?_, ?_, ?_, ?_, hframe hy, rfl⟩
    · simp [y, a, z, wideKeepTests, RegisterTestsHold, RegisterTestHolds, Cond.Holds, Data.set,
        loweringCheck, hkeep]
    all_goals simp [y, a, z, Data.set, hkeep]
  · have hc : ¬ (Cond.eq (4 : Fin 21) 12).Holds z := by simpa [Cond.Holds, z, Data.set]
    let different := if z.regs 1 = z.regs 3 ∧ z.regs 16 = z.regs 18 then 0 else 1
    let a := z.set 20 different
    let y := a.set 0 (if RegisterTestsHold a wideLowerTests then 1 else 0)
    have ha := wide_lower_different_exec z hW
    have hy : ExecWithin W wideLoweringCheckCode x y 28 :=
      hz.seq ((ha.seq (registerTestsCode_exec hW 0 a wideLowerTests)).branch_neg hc)
    have heq := twoWordValue_pair_eq hnLo hcLo (hi := x.regs 16) (hi' := x.regs 18)
    have hsub :
        (twoWordValue W (x.regs 2) (x.regs 17) &&& twoWordValue W (x.regs 1) (x.regs 16) =
          twoWordValue W (x.regs 2) (x.regs 17)) ↔
          x.regs 2 &&& x.regs 1 = x.regs 2 ∧ x.regs 17 &&& x.regs 16 = x.regs 17 := by
      rw [← twoWordValue_and hsLo hnLo]
      exact twoWordValue_pair_eq (hsLo.of_le Nat.and_le_left) hsLo
    refine ⟨y, hy, ?_, ?_, ?_, ?_, ?_, hframe hy, rfl⟩
    · simp only [y, a, different, z, Data.set, Function.update_self, wideLowerTests, RegisterTestsHold,
        RegisterTestHolds, Cond.Holds, loweringCheck, hkeep, ite_false]
      simp [heq, hsub, Function.update_of_ne, and_assoc]
    all_goals simp [y, a, z, Data.set, hkeep]

end DesignPIR.Lib.RAddr
