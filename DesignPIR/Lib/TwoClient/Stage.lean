import DesignPIR.Defs.Tower
import CslibFrontier.Computability.WordRAM.Structured

/-! Compute the first tower stage from the database length. -/

namespace DesignPIR.Lib.TwoClient

open Cslib.WordRAM

private theorem clog_succ_eq_log_add_one {v : ℕ} (hv : 0 < v) :
    Nat.clog 2 (v + 1) = Nat.log 2 v + 1 := by
  apply le_antisymm
  · exact Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) v)
  · apply Nat.succ_le_of_lt
    apply (Nat.lt_clog_iff_pow_lt (by decide)).2
    exact (Nat.pow_log_le_self 2 hv.ne').trans_lt (Nat.lt_succ_self _)

/-- The first stage is the floor binary logarithm of the ceiling binary logarithm. -/
theorem first_tree_stage_eq_log_clog {n : ℕ} (hn : 2 ≤ n) :
    firstTreeStage n = Nat.log 2 (Nat.clog 2 n) := by
  unfold firstTreeStage
  rw [clog_succ_eq_log_add_one (Nat.clog_pos (by decide) (by omega)), Nat.add_sub_cancel]

private def bitLengthBody : Code Basis.standard 8 :=
  .seq (.op (.bin .shiftRight 3 3 5)) (.op (.bin .add 4 4 5))

private def bitLengthLoop : Code Basis.standard 8 :=
  .loop (.lt 6 3) bitLengthBody

private theorem bit_length_loop_exec {W : ℕ} (x : Data 8) {v : ℕ}
    (hv : 0 < v) (hvalue : x.regs 3 = v) (hcounter : x.regs 4 = 0)
    (hone : x.regs 5 = 1) (hzero : x.regs 6 = 0)
    (hfit : Fits W v) :
    Exec W bitLengthLoop x ((x.set 3 0).set 4 (Nat.log 2 v + 1))
      ((Nat.log 2 v + 1) * 4 + 2) := by
  let states (i : ℕ) := (x.set 3 (v >>> i)).set 4 i
  have hstate0 : states 0 = x := by
    cases x with
    | mk regs mem =>
      have h3 : Function.update regs (3 : Fin 8) v = regs :=
        Function.update_eq_self_iff.2 hvalue.symm
      have h4 : Function.update regs (4 : Fin 8) 0 = regs :=
        Function.update_eq_self_iff.2 hcounter.symm
      simp [states, Data.set, h3, h4]
  have hstateLast : states (Nat.log 2 v + 1) = (x.set 3 0).set 4 (Nat.log 2 v + 1) := by
    unfold states
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.lt_pow_succ_log_self (by decide) _)]
  have hvalue_i (i : ℕ) : (states i).regs 3 = v >>> i := by simp [states, Data.set]
  have hcounter_i (i : ℕ) : (states i).regs 4 = i := by simp [states, Data.set]
  have hone_i (i : ℕ) : (states i).regs 5 = 1 := by simp [states, Data.set, hone]
  have hzero_i (i : ℕ) : (states i).regs 6 = 0 := by simp [states, Data.set, hzero]
  suffices h : Exec W bitLengthLoop (states 0) (states (Nat.log 2 v + 1))
      ((Nat.log 2 v + 1) * 4 + 2) by
    simpa only [hstate0, hstateLast] using h
  apply Exec.loop states (Nat.log 2 v + 1) 2
  · intro i hi
    change (states i).regs 6 < (states i).regs 3
    rw [hzero_i, hvalue_i, Nat.shiftRight_eq_div_pow]
    apply Nat.div_pos
    · exact (Nat.le_log_iff_pow_le (by decide) hv.ne').1 (by omega)
    · positivity
  · change ¬ (states (Nat.log 2 v + 1)).regs 6 < (states (Nat.log 2 v + 1)).regs 3
    rw [hzero_i, hstateLast]
    simp [Data.set]
  · intro i hi
    unfold bitLengthBody
    have hshift : BinOp.shiftRight.eval ((states i).regs 3) ((states i).regs 5) =
        v >>> (i + 1) := by
      rw [hvalue_i, hone_i, BinOp.eval, Nat.shiftRight_add]
    have hfshift : Fits W (v >>> (i + 1)) := by
      unfold Fits
      rw [Nat.shiftRight_eq_div_pow]
      exact (Nat.div_le_self v _).trans_lt hfit
    have hop : Exec W (.op (.bin .shiftRight 3 3 5)) (states i)
        ((states i).set 3 (v >>> (i + 1))) 1 := by
      simpa only [hshift] using (Exec.bin (x := states i) (d := (3 : Fin 8))
        (i := 3) (j := 5) (f := .shiftRight) (hshift ▸ hfshift))
    have hcounter' : (((states i).set 3 (v >>> (i + 1))).regs 4) = i := by
      simpa [Data.set] using hcounter_i i
    have hone' : (((states i).set 3 (v >>> (i + 1))).regs 5) = 1 := by
      simpa [Data.set] using hone_i i
    have hsum : BinOp.add.eval (((states i).set 3 (v >>> (i + 1))).regs 4)
        (((states i).set 3 (v >>> (i + 1))).regs 5) = i + 1 := by
      rw [hcounter', hone', BinOp.eval]
    have hfcount : Fits W (i + 1) :=
      (show i + 1 ≤ v from (Nat.succ_le_of_lt hi).trans (Nat.log_lt_self 2 hv.ne')).trans_lt hfit
    have hnext : (((states i).set 3 (v >>> (i + 1))).set 4 (i + 1)) = states (i + 1) := by
      simp [states, Data.set, Function.update_comm (show (3 : Fin 8) ≠ 4 by decide)]
    have hadd : Exec W (.op (.bin .add 4 4 5))
        ((states i).set 3 (v >>> (i + 1))) (states (i + 1)) 1 := by
      simpa only [hsum, hnext] using (Exec.bin
        (x := (states i).set 3 (v >>> (i + 1))) (d := (4 : Fin 8))
        (i := 4) (j := 5) (f := .add) (hsum ▸ hfcount))
    exact Exec.seq hop hadd

/-- With the database length in register 0, returns its first stage in register 1 and
the stage width in register 2. Registers 3 through 6 are scratch. -/
def stageCode : Code Basis.standard 8 :=
  .seq (.op (.const 5 1))
  (.seq (.op (.const 6 0))
  (.seq (.op (.const 4 0))
  (.seq (.op (.bin .sub 3 0 5))
  (.seq bitLengthLoop
  (.seq (.op (.copy 3 4))
  (.seq (.op (.const 4 0))
  (.seq bitLengthLoop
  (.seq (.op (.bin .sub 1 4 5))
  (.seq (.op (.bin .shiftLeft 2 5 4))
    (.op (.bin .sub 2 2 5)))))))))))

/-- The instruction allowance of the stage computation. -/
def stageSteps (n : ℕ) : ℕ :=
  4 * (Nat.clog 2 n + firstTreeStage n + 1) + 13

private theorem bin_exec_eq {W r : ℕ} {x : Data r} {d i j : Fin r} {f : BinOp} {v : ℕ}
    (heq : f.eval (x.regs i) (x.regs j) = v) (hv : Fits W v) :
    Exec W (.op (.bin f d i j)) x (x.set d v) 1 := by
  subst v
  exact Exec.bin hv

/-- The stage computation leaves memory and the input register unchanged. -/
theorem stage_code_exec {W n : ℕ} (x : Data 8) (hn : 2 ≤ n) (hinput : x.regs 0 = n)
    (hfit : Fits W (2 * n)) :
    ∃ y, ExecWithin W stageCode x y (stageSteps n) ∧ y.mem = x.mem ∧
      y.regs 0 = n ∧ y.regs 1 = firstTreeStage n ∧
      y.regs 2 = lagrangeWidth (firstTreeStage n) := by
  let c := Nat.clog 2 n
  let j := firstTreeStage n
  have hclog : Nat.log 2 (n - 1) + 1 = c := by
    have hs := clog_succ_eq_log_add_one (show 0 < n - 1 by omega)
    rwa [show n - 1 + 1 = n by omega, eq_comm] at hs
  have hc : 0 < c := Nat.clog_pos (by decide) (by omega)
  have hc_le : c ≤ n := by
    rw [← hclog]
    exact (Nat.log_lt_self 2 (show n - 1 ≠ 0 by omega)).trans_le (Nat.sub_le n 1)
  have hj : j = Nat.log 2 c := first_tree_stage_eq_log_clog hn
  have hpow_le : 2 ^ (j + 1) ≤ 2 * n := by
    rw [hj, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ ((Nat.pow_log_le_self 2 hc.ne').trans hc_le)
  have hf (v : ℕ) (hv : v ≤ 2 * n) : Fits W v := hv.trans_lt hfit
  let x1 := x.set 5 1
  let x2 := x1.set 6 0
  let x3 := x2.set 4 0
  let x4 := x3.set 3 (n - 1)
  let x5 := (x4.set 3 0).set 4 c
  let x6 := x5.set 3 c
  let x7 := x6.set 4 0
  let x8 := (x7.set 3 0).set 4 (j + 1)
  let x9 := x8.set 1 j
  let x10 := x9.set 2 (2 ^ (j + 1))
  let x11 := x10.set 2 (lagrangeWidth j)
  have h1 : Exec (B := Basis.standard) W (.op (.const 5 1)) x x1 1 := Exec.const (hf _ (by omega))
  have h2 : Exec (B := Basis.standard) W (.op (.const 6 0)) x1 x2 1 := Exec.const (hf _ (by omega))
  have h3 : Exec (B := Basis.standard) W (.op (.const 4 0)) x2 x3 1 := Exec.const (hf _ (by omega))
  have h4 : Exec W (.op (.bin .sub 3 0 5)) x3 x4 1 := by
    apply bin_exec_eq _ (hf _ (by omega))
    simp [x3, x2, x1, Data.set, hinput]
  have h5 : Exec W bitLengthLoop x4 x5 (c * 4 + 2) := by
    have he := bit_length_loop_exec x4 (show 0 < n - 1 by omega)
      (by simp [x4, Data.set]) (by simp [x4, x3, Data.set])
      (by simp [x4, x3, x2, x1, Data.set]) (by simp [x4, x3, x2, Data.set])
      (hf _ (by omega))
    simpa only [hclog, x5] using he
  have h6 : Exec (B := Basis.standard) W (.op (.copy 3 4)) x5 x6 1 := by
    have he : x5.regs 4 = c := by simp [x5, Data.set]
    simpa only [x6, he] using (Exec.copy (B := Basis.standard) (x := x5) (d := 3) (s := 4) (w := W))
  have h7 : Exec (B := Basis.standard) W (.op (.const 4 0)) x6 x7 1 := Exec.const (hf _ (by omega))
  have h8 : Exec W bitLengthLoop x7 x8 ((j + 1) * 4 + 2) := by
    have he := bit_length_loop_exec x7 hc
      (by simp [x7, x6, Data.set]) (by simp [x7, Data.set])
      (by simp [x7, x6, x5, x4, x3, x2, x1, Data.set])
      (by simp [x7, x6, x5, x4, x3, x2, Data.set]) (hf _ (hc_le.trans (by omega)))
    simpa only [← hj, x8] using he
  have h9 : Exec W (.op (.bin .sub 1 4 5)) x8 x9 1 := by
    apply bin_exec_eq _ (hf j ?_)
    · simp [x8, x7, x6, x5, x4, x3, x2, x1, Data.set]
    · rw [hj]
      exact (Nat.log_lt_self 2 hc.ne').le.trans (hc_le.trans (show n ≤ 2 * n by omega))
  have h10 : Exec W (.op (.bin .shiftLeft 2 5 4)) x9 x10 1 := by
    apply bin_exec_eq _ (hf _ hpow_le)
    simp [x9, x8, x7, x6, x5, x4, x3, x2, x1, Data.set, Nat.shiftLeft_eq]
  have h11 : Exec W (.op (.bin .sub 2 2 5)) x10 x11 1 := by
    apply bin_exec_eq _ (hf _ ((Nat.sub_le _ _).trans hpow_le))
    simp [x10, x9, x8, x7, x6, x5, x4, x3, x2, x1, Data.set, j]
  refine ⟨x11, ?_, rfl, ?_, ?_, ?_⟩
  · have hex := Exec.seq h1 (Exec.seq h2 (Exec.seq h3 (Exec.seq h4
      (Exec.seq h5 (Exec.seq h6 (Exec.seq h7 (Exec.seq h8 (Exec.seq h9
        (Exec.seq h10 h11)))))))))
    exact hex.within.mono (by simp only [stageSteps, c, j]; omega)
  · simp [x11, x10, x9, x8, x7, x6, x5, x4, x3, x2, x1, Data.set, hinput]
  · simp [x11, x10, x9, Data.set, j]
  · simp [x11, Data.set, j]

end DesignPIR.Lib.TwoClient
