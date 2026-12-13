import DesignPIR.Lib.TwoBuild.Address
import DesignPIR.Lib.TreeMain.BoundedCalls
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-! # Pack the per-terminal query summaries into one online lookup offset -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM

private def summaryOffsetBody : Code Basis.standard 9 :=
  .seq (.op (Op.bin .sub 8 7 4)) <|
  .seq (.op (Op.bin .add 8 0 8)) <|
  .seq (.op (.load 8 8)) <|
  .seq (.op (Op.bin .shiftLeft 8 8 5)) <|
  .seq (.op (Op.bin .add 3 3 8)) <|
  .seq (.op (Op.bin .add 5 5 2)) (.op (Op.bin .add 4 4 6))

private def summaryOffsetSetup : Code Basis.standard 9 :=
  .seq (.op (.const 3 0)) <|
  .seq (.op (.const 4 0)) <|
  .seq (.op (.const 5 0)) <|
  .seq (.op (.const 6 1)) (.op (Op.bin .sub 7 1 6))

/-- Scan the array in reverse terminal order. Its first terminal occupies the highest
field. Registers 0–2 are the source base, terminal count and summary width. -/
def summaryOffsetCode : Code Basis.standard 9 :=
  .seq summaryOffsetSetup (.loop (.lt 4 1) summaryOffsetBody)

private def summaryDigit {d width : ℕ} (h : Fin d → Bits width) (i : ℕ) : ℕ :=
  if hi : i < d then (TwoBuild.bitCode (h (Fin.rev ⟨i, hi⟩))).val else 0

private def summaryPrefix {d width : ℕ} (h : Fin d → Bits width) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, summaryDigit h j * 2 ^ (j * width)

private theorem summaryDigit_lt {d width : ℕ} (h : Fin d → Bits width) (i : ℕ) :
    summaryDigit h i < 2 ^ width := by
  unfold summaryDigit
  split
  · exact Fin.isLt _
  · exact Nat.two_pow_pos _

private theorem summaryPrefix_lt {d width : ℕ} (h : Fin d → Bits width) (i : ℕ) :
    summaryPrefix h i < 2 ^ (i * width) := by
  induction i with
  | zero => simp [summaryPrefix]
  | succ i ih =>
    rw [summaryPrefix, Finset.sum_range_succ, Nat.succ_mul, pow_add]
    change summaryPrefix h i + summaryDigit h i * 2 ^ (i * width) <
      2 ^ (i * width) * 2 ^ width
    have hd := Nat.mul_le_mul_right (2 ^ (i * width)) (Nat.succ_le_of_lt (summaryDigit_lt h i))
    rw [Nat.succ_mul, Nat.mul_comm (2 ^ width)] at hd
    omega

private theorem summaryPrefix_all {d width : ℕ} (h : Fin d → Bits width) :
    summaryPrefix h d = (TwoBuild.summaryTupleCode d width h).val := by
  rw [summaryPrefix, TwoBuild.summaryTupleCode_val, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [summaryDigit, dite_eq_left i.isLt, Nat.mul_comm (i : ℕ) width, pow_mul]

set_option maxHeartbeats 650000 in
/-- Read each stored summary word exactly once and pack the canonical offset in r3.
All loop bounds are logical counts fixed by the summary layout. -/
theorem summaryOffsetCode_execBounded {W L d width base : ℕ} {x : Data 9}
    (hW : 0 < W) (hd : 0 < d) (hEnd : Fits W (base + d)) (hBelow : base + d ≤ L)
    (hFit : Fits W (2 ^ (d * width)))
    (hbase : x.regs 0 = base) (hdreg : x.regs 1 = d) (hw : x.regs 2 = width)
    (h : Fin d → Bits width) (hmem : ∀ i, x.mem (base + i.val) = (TwoBuild.bitCode (h i)).val) :
    ∃ y, ExecBounded W L summaryOffsetCode x y (9 * d + 7) ∧
      y.regs 3 = (TwoBuild.summaryTupleCode d width h).val ∧ y.mem = x.mem := by
  let P (i : ℕ) (z : Data 9) := z.regs 0 = base ∧ z.regs 1 = d ∧ z.regs 2 = width ∧
    z.regs 3 = summaryPrefix h i ∧ z.regs 5 = i * width ∧ z.regs 6 = 1 ∧
    z.regs 7 = d - 1 ∧ z.mem = x.mem
  have h1 : Fits W 1 := fits_one hW.ne'
  have h0 := h1.of_le (show 0 ≤ 1 by decide)
  have hdFits : Fits W d := hEnd.of_le (Nat.le_add_left _ _)
  have hdSub := hdFits.of_le (Nat.sub_le d 1)
  have hbody (z : Data 9) (hz : P (z.regs 4) z) (hi : z.regs 4 < d) :
      ∃ t, ExecBounded W L summaryOffsetBody z t 7 ∧ P (z.regs 4 + 1) t ∧ t.regs 4 = z.regs 4 + 1 := by
    let i := z.regs 4
    let ν : Fin d := Fin.rev ⟨i, hi⟩
    have hir : d - 1 - i = ν.val := by
      rw [Fin.val_rev]
      change d - 1 - i = d - (i + 1)
      omega
    have hid : i ≤ d - 1 := by omega
    have hAddr : Fits W (base + ν.val) := hEnd.of_le (Nat.add_le_add_left ν.isLt.le _)
    have hSub : Fits W (d - 1 - i) := hdSub.of_le (Nat.sub_le ..)
    have hRead : z.mem (base + (d - 1 - z.regs 4)) = summaryDigit h i := by
      change z.mem (base + (d - 1 - i)) = _
      rw [hir, hz.2.2.2.2.2.2.2, hmem, summaryDigit, dite_eq_left hi]
    have hNext : summaryPrefix h (i + 1) = summaryPrefix h i + (summaryDigit h i <<< (i * width)) := by
      rw [summaryPrefix, Finset.sum_range_succ, Nat.shiftLeft_eq]
      rfl
    have hMult : (i + 1) * width ≤ d * width := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hi)
    have hCap := hFit.of_le (Nat.pow_le_pow_right two_pos hMult)
    have hAcc : Fits W (summaryPrefix h i + (summaryDigit h i <<< (i * width))) := by
      rw [← hNext]
      exact hCap.of_le (summaryPrefix_lt h (i + 1)).le
    have hShift := hAcc.of_le (Nat.le_add_left _ _)
    have hPos : Fits W (i * width + width) := by
      rw [← Nat.add_one_mul]
      exact hFit.of_le (hMult.trans Nat.lt_two_pow_self.le)
    have hInc : Fits W (i + 1) := hdFits.of_le (Nat.succ_le_of_lt hi)
    rcases hz with ⟨hz0, hz1, hz2, hz3, hz5, hz6, hz7, hzm⟩
    let a := z.set 8 (d - 1 - i)
    let b := a.set 8 (base + ν.val)
    let c := b.set 8 (summaryDigit h i)
    let e := c.set 8 (summaryDigit h i <<< (i * width))
    let f := e.set 3 (summaryPrefix h i + (summaryDigit h i <<< (i * width)))
    let g := f.set 5 (i * width + width)
    let t := g.set 4 (i + 1)
    have ha : ExecBounded W L (.op (.bin .sub 8 7 4) : Code Basis.standard 9) z a 1 := by
      have hEq : d - 1 - i = BinOp.sub.eval (z.regs 7) (z.regs 4) := by rw [hz7]; rfl
      simpa only [a, hEq] using (ExecBounded.bin (d := 8) (i := 7) (j := 4) (f := .sub) (hEq ▸ hSub))
    have hb : ExecBounded W L (.op (.bin .add 8 0 8) : Code Basis.standard 9) a b 1 := by
      have hEq : base + ν.val = BinOp.add.eval (a.regs 0) (a.regs 8) := by
        change base + ν.val = z.regs 0 + (d - 1 - i)
        rw [hz0, hir]
      simpa only [b, hEq] using (ExecBounded.bin (d := 8) (i := 0) (j := 8) (f := .add) (hEq ▸ hAddr))
    have hc : ExecBounded W L (.op (.load 8 8) : Code Basis.standard 9) b c 1 := by
      have hEq : b.mem (b.regs 8) = summaryDigit h i := by
        change z.mem (base + ν.val) = _
        rwa [← hir]
      simpa only [c, hEq] using (ExecBounded.load (d := 8) (a := 8) (x := b)
        (show base + ν.val < L from Nat.lt_of_lt_of_le (Nat.add_lt_add_left ν.isLt _) hBelow))
    have he : ExecBounded W L (.op (.bin .shiftLeft 8 8 5) : Code Basis.standard 9) c e 1 := by
      have hEq : summaryDigit h i <<< (i * width) = BinOp.shiftLeft.eval (c.regs 8) (c.regs 5) := by
        change summaryDigit h i <<< (i * width) = summaryDigit h i <<< z.regs 5
        rw [hz5]
      simpa only [e, hEq] using (ExecBounded.bin (d := 8) (i := 8) (j := 5) (f := .shiftLeft) (hEq ▸ hShift))
    have hf : ExecBounded W L (.op (.bin .add 3 3 8) : Code Basis.standard 9) e f 1 := by
      have hEq : summaryPrefix h i + (summaryDigit h i <<< (i * width)) =
          BinOp.add.eval (e.regs 3) (e.regs 8) := by
        change _ = z.regs 3 + (summaryDigit h i <<< (i * width))
        rw [hz3]
      simpa only [f, hEq] using (ExecBounded.bin (d := 3) (i := 3) (j := 8) (f := .add) (hEq ▸ hAcc))
    have hg : ExecBounded W L (.op (.bin .add 5 5 2) : Code Basis.standard 9) f g 1 := by
      have hEq : i * width + width = BinOp.add.eval (f.regs 5) (f.regs 2) := by
        change _ = z.regs 5 + z.regs 2
        rw [hz5, hz2]
      simpa only [g, hEq] using (ExecBounded.bin (d := 5) (i := 5) (j := 2) (f := .add) (hEq ▸ hPos))
    have ht : ExecBounded W L (.op (.bin .add 4 4 6) : Code Basis.standard 9) g t 1 := by
      have hEq : i + 1 = BinOp.add.eval (g.regs 4) (g.regs 6) := by
        change _ = i + z.regs 6
        rw [hz6]
      simpa only [t, hEq] using (ExecBounded.bin (d := 4) (i := 4) (j := 6) (f := .add) (hEq ▸ hInc))
    exact ⟨t, ha.seq (hb.seq (hc.seq (he.seq (hf.seq (hg.seq ht))))),
      ⟨hz0, hz1, hz2, hNext.symm, (Nat.add_one_mul i width).symm, hz6, hz7, hzm⟩, rfl⟩
  let z := (((((x.set 3 0).set 4 0).set 5 0).set 6 1).set 7 (d - 1))
  have hz : ExecWithin W summaryOffsetSetup x z 5 := by
    have hone : 1 ≤ d := hd
    unfold summaryOffsetSetup
    wram_exec [hdreg, hone, hdSub, h0, h1]
  have hP : P (z.regs 4) z := by
    change P 0 z
    exact ⟨hbase, hdreg, hw, by simp [summaryPrefix, z, Data.set], (Nat.zero_mul _).symm, rfl, rfl, rfl⟩
  have hzBound : ExecBounded W L summaryOffsetSetup x z 5 :=
    ExecBounded.of_execWithin_regOnly (by decide) hz
  obtain ⟨y, hy, hY, _⟩ := TreeMain.execBounded_loop_count (N := d) (T := 7) (index := 4) (limit := 1)
    (body := summaryOffsetBody) P (fun _ hp => hp.2.1) hbody (x := z) (Nat.zero_le d) hP
  refine ⟨y, (hzBound.seq hy).mono ?_, hY.2.2.2.1.trans (summaryPrefix_all h), hY.2.2.2.2.2.2.2⟩
  change 5 + ((d - 0) * (7 + 2) + 2) ≤ _
  omega

/-- Read each stored summary word exactly once and pack the canonical offset in r3.
All loop bounds are logical counts fixed by the summary layout. -/
theorem summaryOffsetCode_execWithin {W d width base : ℕ} {x : Data 9}
    (hW : 0 < W) (hd : 0 < d) (hEnd : Fits W (base + d)) (hFit : Fits W (2 ^ (d * width)))
    (hbase : x.regs 0 = base) (hdreg : x.regs 1 = d) (hw : x.regs 2 = width)
    (h : Fin d → Bits width) (hmem : ∀ i, x.mem (base + i.val) = (TwoBuild.bitCode (h i)).val) :
    ∃ y, ExecWithin W summaryOffsetCode x y (9 * d + 7) ∧
      y.regs 3 = (TwoBuild.summaryTupleCode d width h).val ∧ y.mem = x.mem := by
  obtain ⟨y, hy, hpost⟩ := summaryOffsetCode_execBounded hW hd hEnd le_rfl hFit hbase hdreg hw h hmem
  exact ⟨y, hy.toExecWithin, hpost⟩

end DesignPIR.Lib.TwoServers
