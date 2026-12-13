import DesignPIR.Defs.Truncation
import DesignPIR.Lib.RamKit.FieldOps
import CslibFrontier.Computability.WordRAM.Call

/-! Horner evaluation of a power-basis coordinate string in another stage field. -/

namespace DesignPIR.Lib.Summaries

open Cslib.WordRAM RamKit Finset

/-- Evaluate `count` consecutive bits as a polynomial, starting at bit `offset`. -/
noncomputable def evalWordFrom {j : ℕ} (coefficients : ℕ) (x : StageField j) (offset : ℕ) :
    ℕ → StageField j
  | 0 => 0
  | count + 1 => evalWordFrom coefficients x (offset + 1) count * x +
      algebraMap F2 (StageField j) (wordBit coefficients offset : F2)

/-- The Horner recurrence evaluates the bit coefficients in their weight order. -/
theorem evalWordFrom_eq_sum {j : ℕ} (coefficients : ℕ) (x : StageField j) (offset count : ℕ) :
    evalWordFrom coefficients x offset count = ∑ i ∈ range count,
      algebraMap F2 (StageField j) (wordBit coefficients (offset + i) : F2) * x ^ i := by
  induction count generalizing offset with
  | zero => simp [evalWordFrom]
  | succ count ih =>
    rw [evalWordFrom, ih, sum_range_succ', sum_mul]
    simp only [Nat.add_zero, pow_zero, mul_one]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [pow_succ, ← mul_assoc, show offset + 1 + i = offset + (i + 1) by omega]

/-- For a word representing a source stage-field element, Horner computes the frozen
`evaluatePowerBasis` formula in the target stage field. -/
theorem evalWordFrom_stageWord {j k : ℕ} (x : StageField j) (c : StageField k) :
    evalWordFrom (stageWord k c) x 0 (stageFieldDegree k) =
      evaluatePowerBasis (stageFieldBasis k) x c := by
  rw [evalWordFrom_eq_sum, ← Fin.sum_univ_eq_sum_range]
  unfold evaluatePowerBasis
  refine sum_congr rfl fun i _ => ?_
  rw [zero_add, stage_word_bit, ZMod.natCast_zmod_val, Module.Basis.coord_apply]

private def hornerMulBank : Fin 9 → Fin 16 := ![10, 11, 3, 4, 0, 12, 13, 14, 15]

private theorem hornerMulBank_injective : Function.Injective hornerMulBank := by decide

private def hornerFinishCode : Code Basis.standard 16 :=
  .seq (.op (Op.bin .sub 6 6 8)) <|
  .seq (.op (Op.bin .shiftRight 9 1 6)) <|
  .seq (.op (Op.bin .and 9 9 8)) <|
  .op (Op.bin .xor 0 0 9)

private theorem hornerFinishCode_exec {j W : ℕ} (hW : stageFieldDegree j ≤ W)
    (x : Data 16) (c : StageField j) (hc : x.regs 0 = stageWord j c) (hOne : x.regs 8 = 1)
    (hifit : Fits W (x.regs 6)) (hword : Fits W (x.regs 1)) :
    ∃ y, Exec W hornerFinishCode x y 4 ∧
      y.regs 0 = stageWord j (c + algebraMap F2 (StageField j)
        (wordBit (x.regs 1) (x.regs 6 - 1) : F2)) ∧ y.regs 6 = x.regs 6 - 1 ∧
      y.regs 1 = x.regs 1 ∧ y.regs 2 = x.regs 2 ∧ y.regs 3 = x.regs 3 ∧ y.regs 4 = x.regs 4 ∧
      y.regs 5 = x.regs 5 ∧ y.regs 7 = x.regs 7 ∧ y.regs 8 = x.regs 8 ∧ y.mem = x.mem := by
  let digit := wordBit (x.regs 1) (x.regs 6 - 1)
  have hval : stageWord j (algebraMap F2 (StageField j) (digit : F2)) = digit := by
    rw [stage_word_algebra_map_bit]
    exact ZMod.val_natCast_of_lt (word_bit_lt _ _)
  have he : stageWord j (c + algebraMap F2 (StageField j) (digit : F2)) =
      stageWord j c ^^^ digit := by rw [stage_word_add, hval]
  have hd := hifit.of_le (Nat.sub_le (x.regs 6) 1)
  have hs := hword.of_le (Nat.shiftRight_le (x.regs 1) (x.regs 6 - 1))
  have hbit : Fits W digit := (word_bit_lt _ _).trans_le (Nat.pow_le_pow_right two_pos
    (show 1 ≤ W by unfold stageFieldDegree at hW; omega))
  have hsum : Fits W (stageWord j c ^^^ digit) := by
    rw [← he]
    exact (stage_word_lt _ _).trans_le (Nat.pow_le_pow_right two_pos hW)
  unfold digit wordBit at hbit hsum
  unfold hornerFinishCode
  wram_exec [hOne, hc, hd, hs, hbit, hsum]
  wram_simp [hOne, hc]
  exact he.symm

private def hornerPrepCode : Code Basis.standard 16 :=
  .seq (.op (.copy 10 0)) (.op (.copy 11 2))

private def hornerBody : Code Basis.standard 16 :=
  .seq hornerPrepCode (.seq (fieldMulCode.rename hornerMulBank) hornerFinishCode)

/-- Horner at a target-stage point. The inputs in registers 1 through 5 are the source
coordinate word, the target point, its monic modulus, field degree, and coefficient count.
The evaluation is returned in register 0. -/
def powerBasisCode : Code Basis.standard 16 :=
  .seq (.op (.const 0 0)) <|
  .seq (.op (.copy 6 5)) <|
  .seq (.op (.const 7 0)) <|
  .seq (.op (.const 8 1)) <|
  .loop (.lt 7 6) hornerBody

/-- Horner runs in `count * (11 * degree + 14) + 6` instructions. The coefficient
count is supplied by the source field and may be smaller than the physical word width. -/
theorem powerBasisCode_exec {j W : ℕ} (hW : stageFieldDegree j < W) (x : Data 16)
    (point : StageField j) (hp : x.regs 2 = stageWord j point) (hg : x.regs 3 = stageModulus j)
    (hm : x.regs 4 = stageFieldDegree j) (hword : Fits W (x.regs 1)) (hc : Fits W (x.regs 5)) :
    ∃ y, ExecWithin W powerBasisCode x y (x.regs 5 * (11 * stageFieldDegree j + 14) + 6) ∧
      y.regs 0 = stageWord j (evalWordFrom (x.regs 1) point 0 (x.regs 5)) ∧
      y.regs 1 = x.regs 1 ∧ y.regs 2 = x.regs 2 ∧ y.regs 3 = x.regs 3 ∧ y.regs 4 = x.regs 4 ∧
      y.regs 5 = x.regs 5 ∧ y.mem = x.mem := by
  let acc (i : ℕ) := evalWordFrom (x.regs 1) point i (x.regs 5 - i)
  let I (y : Data 16) := y.regs 6 ≤ x.regs 5 ∧ y.regs 0 = stageWord j (acc (y.regs 6)) ∧
    y.regs 1 = x.regs 1 ∧ y.regs 2 = x.regs 2 ∧ y.regs 3 = x.regs 3 ∧ y.regs 4 = x.regs 4 ∧
    y.regs 5 = x.regs 5 ∧ y.regs 7 = 0 ∧ y.regs 8 = 1 ∧ y.mem = x.mem
  have hbody (a : Data 16) (ha : I a) (hcond : (Cond.lt 7 6).Holds a) :
      ∃ z, ExecWithin W hornerBody a z (11 * stageFieldDegree j + 12) ∧ I z ∧ z.regs 6 < a.regs 6 := by
    obtain ⟨hal, ha0, ha1, ha2, ha3, ha4, ha5, ha7, ha8, ham⟩ := ha
    have hi : 0 < a.regs 6 := by simpa only [Cond.holds_lt, ha7] using hcond
    let p := a.set 10 (a.regs 0)
    let q := p.set 11 (p.regs 2)
    have hprep : Exec W hornerPrepCode a q 2 :=
      Exec.copy.seq Exec.copy
    obtain ⟨b, hb, hpost, hframe⟩ := ExecWithin.rename_post hornerMulBank_injective
      (stage_word_mul_code_exec_within j (x := q.comap hornerMulBank) hW (acc (a.regs 6)) point
        (by simp [q, p, Data.comap, hornerMulBank, Data.set_regs, ha0])
        (by simp [q, p, Data.comap, hornerMulBank, Data.set_regs, ha2, hp])
        (by simp [q, p, Data.comap, hornerMulBank, Data.set_regs, ha3, hg])
        (by simp [q, p, Data.comap, hornerMulBank, Data.set_regs, ha4, hm]))
    have hb0 : b.regs 0 = stageWord j (acc (a.regs 6) * point) := hpost.1
    have hb3 : b.regs 3 = x.regs 3 := hpost.2.1.trans hg.symm
    have hb4 : b.regs 4 = x.regs 4 := hpost.2.2.1.trans hm.symm
    have hbm : b.mem = x.mem := hpost.2.2.2.trans ham
    have hunchanged (i : Fin 16) (hi : ∀ k, hornerMulBank k ≠ i) (hne : i ≠ 10 ∧ i ≠ 11) :
        b.regs i = a.regs i := by
      rw [hframe _ hi]
      simp [q, p, Data.set_regs, Function.update_of_ne hne.1, Function.update_of_ne hne.2]
    have hb1 := (hunchanged 1 (by decide) (by decide)).trans ha1
    have hb2 := (hunchanged 2 (by decide) (by decide)).trans ha2
    have hb5 := (hunchanged 5 (by decide) (by decide)).trans ha5
    have hb6 := hunchanged 6 (by decide) (by decide)
    have hb7 := (hunchanged 7 (by decide) (by decide)).trans ha7
    have hb8 := (hunchanged 8 (by decide) (by decide)).trans ha8
    obtain ⟨z, hz, hz0, hz6, hz1, hz2, hz3, hz4, hz5, hz7, hz8, hzm⟩ :=
      hornerFinishCode_exec hW.le b _ hb0 hb8 (by rw [hb6]; exact hc.of_le hal)
        (by rwa [hb1])
    have hzidx : z.regs 6 = a.regs 6 - 1 := hz6.trans (congrArg (fun i => i - 1) hb6)
    have haacc : acc (z.regs 6) = acc (a.regs 6) * point +
        algebraMap F2 (StageField j) (wordBit (b.regs 1) (b.regs 6 - 1) : F2) := by
      rw [hb1, hb6, hzidx]
      unfold acc
      rw [show x.regs 5 - (a.regs 6 - 1) = (x.regs 5 - a.regs 6) + 1 by omega, evalWordFrom,
        show a.regs 6 - 1 + 1 = a.regs 6 by omega]
    refine ⟨z, ?_, ⟨by omega, hz0.trans (congrArg (stageWord j) haacc.symm), hz1.trans hb1,
      hz2.trans hb2, hz3.trans hb3, hz4.trans hb4, hz5.trans hb5, hz7.trans hb7,
      hz8.trans hb8, hzm.trans hbm⟩, by omega⟩
    exact (hprep.within.seq (hb.seq hz.within)).mono (by omega)
  have h0 : Fits W 0 := Nat.two_pow_pos _
  have h1 : Fits W 1 := Nat.one_lt_two_pow (by omega)
  let a := (((x.set 0 0).set 6 (x.regs 5)).set 7 0).set 8 1
  have hi : a.regs 6 = x.regs 5 := by simp [a, Data.set_regs]
  have hI : I a := by simp [I, a, Data.set_regs, acc, evalWordFrom, stage_word_zero]
  obtain ⟨y, hy, hpost, hstop⟩ := ExecWithin.loop_invariant (cond := .lt 7 6) I (fun a => a.regs 6) hbody hI
  have hyidx : y.regs 6 = 0 := by
    have hy0 : y.regs 7 = 0 := hpost.2.2.2.2.2.2.2.1
    simp only [Cond.holds_lt, hy0] at hstop
    omega
  have hy0 := hpost.2.1
  rw [hyidx] at hy0
  have hyres : y.regs 0 = stageWord j (evalWordFrom (x.regs 1) point 0 (x.regs 5)) := by
    simpa only [acc, Nat.sub_zero] using hy0
  refine ⟨y, ?_, hyres, hpost.2.2.1, hpost.2.2.2.1, hpost.2.2.2.2.1, hpost.2.2.2.2.2.1,
    hpost.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2⟩
  have hcopy : (x.set 0 0).regs (5 : Fin 16) = x.regs 5 := by simp [Data.set_regs]
  unfold powerBasisCode
  exact ((Exec.const (B := Basis.standard) h0).within.seq
    ((hcopy ▸ (Exec.copy (B := Basis.standard) (r := 16) (x := x.set 0 0) (d := 6) (s := 5))).within.seq
      ((Exec.const (B := Basis.standard) h0).within.seq ((Exec.const h1).within.seq hy)))).mono (by rw [hi]; simp only [show 11 * stageFieldDegree j + 12 + 2 = 11 * stageFieldDegree j + 14 by omega]; omega)

end DesignPIR.Lib.Summaries
