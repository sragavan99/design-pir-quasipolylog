import DesignPIR.Lib.TwoClient.Stage
import DesignPIR.Lib.TwoClient.Budget
import DesignPIR.Lib.TwoClient.Programs
import DesignPIR.Lib.RAddr.Core

/-! The two-server size computation with its database input and its intermediate values
bounded separately. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM TwoClient

/-- The stage width, cap arithmetic, and length products in the client size computation. -/
def clientSizesAuxBound (n : ℕ) : ℕ :=
  let j := firstTreeStage n
  let w := lagrangeWidth j
  max (w + 1) (max (j * j + 2) (2 * (w + 1) * (queryLength j + answerLength j)))

private theorem clog_succ_eq_log_add_one {v : ℕ} (hv : 0 < v) :
    Nat.clog 2 (v + 1) = Nat.log 2 v + 1 := by
  apply le_antisymm
  · exact Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) v)
  · apply Nat.succ_le_of_lt
    apply (Nat.lt_clog_iff_pow_lt (by decide)).2
    exact (Nat.pow_log_le_self 2 hv.ne').trans_lt (Nat.lt_succ_self _)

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

private theorem bin_exec_eq {W r : ℕ} {x : Data r} {d i j : Fin r} {f : BinOp} {v : ℕ}
    (heq : f.eval (x.regs i) (x.regs j) = v) (hv : Fits W v) :
    Exec W (.op (.bin f d i j)) x (x.set d v) 1 := by
  subst v
  exact Exec.bin hv

/-- The stage computation needs only the input length and the successor of its stage width to fit. -/
theorem stage_code_exec_of_fits {W n : ℕ} (x : Data 8) (hn : 2 ≤ n) (hinput : x.regs 0 = n)
    (hfit : Fits W n) (hpow : Fits W (2 ^ (firstTreeStage n + 1))) :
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
  have h1 : Exec (B := Basis.standard) W (.op (.const 5 1)) x x1 1 := Exec.const (hfit.of_le (by omega))
  have h2 : Exec (B := Basis.standard) W (.op (.const 6 0)) x1 x2 1 := Exec.const (hfit.of_le (by omega))
  have h3 : Exec (B := Basis.standard) W (.op (.const 4 0)) x2 x3 1 := Exec.const (hfit.of_le (by omega))
  have h4 : Exec W (.op (.bin .sub 3 0 5)) x3 x4 1 := by
    apply bin_exec_eq _ (hfit.of_le (by omega))
    simp [x3, x2, x1, Data.set, hinput]
  have h5 : Exec W bitLengthLoop x4 x5 (c * 4 + 2) := by
    have he := bit_length_loop_exec x4 (show 0 < n - 1 by omega)
      (by simp [x4, Data.set]) (by simp [x4, x3, Data.set])
      (by simp [x4, x3, x2, x1, Data.set]) (by simp [x4, x3, x2, Data.set])
      (hfit.of_le (by omega))
    simpa only [hclog, x5] using he
  have h6 : Exec (B := Basis.standard) W (.op (.copy 3 4)) x5 x6 1 := by
    have he : x5.regs 4 = c := by simp [x5, Data.set]
    simpa only [x6, he] using (Exec.copy (B := Basis.standard) (x := x5) (d := 3) (s := 4) (w := W))
  have h7 : Exec (B := Basis.standard) W (.op (.const 4 0)) x6 x7 1 := Exec.const (hfit.of_le (by omega))
  have h8 : Exec W bitLengthLoop x7 x8 ((j + 1) * 4 + 2) := by
    have he := bit_length_loop_exec x7 hc
      (by simp [x7, x6, Data.set]) (by simp [x7, Data.set])
      (by simp [x7, x6, x5, x4, x3, x2, x1, Data.set])
      (by simp [x7, x6, x5, x4, x3, x2, Data.set]) (hfit.of_le hc_le)
    simpa only [← hj, x8] using he
  have h9 : Exec W (.op (.bin .sub 1 4 5)) x8 x9 1 := by
    apply bin_exec_eq _ (hfit.of_le ?_)
    · simp [x8, x7, x6, x5, x4, x3, x2, x1, Data.set]
    · rw [hj]
      exact (Nat.log_lt_self 2 hc.ne').le.trans hc_le
  have h10 : Exec W (.op (.bin .shiftLeft 2 5 4)) x9 x10 1 := by
    apply bin_exec_eq _ (show Fits W (2 ^ (j + 1)) from hpow)
    simp [x9, x8, x7, x6, x5, x4, x3, x2, x1, Data.set, Nat.shiftLeft_eq]
  have h11 : Exec W (.op (.bin .sub 2 2 5)) x10 x11 1 := by
    apply bin_exec_eq _ (hpow.of_le (Nat.sub_le _ _))
    simp [x10, x9, x8, x7, x6, x5, x4, x3, x2, x1, Data.set, j]
  refine ⟨x11, ?_, rfl, ?_, ?_, ?_⟩
  · have hex := Exec.seq h1 (Exec.seq h2 (Exec.seq h3 (Exec.seq h4
      (Exec.seq h5 (Exec.seq h6 (Exec.seq h7 (Exec.seq h8 (Exec.seq h9
        (Exec.seq h10 h11)))))))))
    exact hex.within.mono (by simp only [stageSteps, c, j]; omega)
  · simp [x11, x10, x9, x8, x7, x6, x5, x4, x3, x2, x1, Data.set, hinput]
  · simp [x11, x10, x9, Data.set, j]
  · simp [x11, Data.set, j]

private def stageBank : Fin 8 → Fin 16 := Fin.castLE (by decide)
private def queryBank : Fin 8 → Fin 16 := ![2, 8, 10, 3, 4, 5, 6, 7]
private def answerBank : Fin 8 → Fin 16 := ![2, 8, 11, 3, 4, 5, 6, 7]

private theorem stage_bank_injective : Function.Injective stageBank :=
  Fin.castLE_injective _

private theorem query_bank_injective : Function.Injective queryBank := by decide
private theorem answer_bank_injective : Function.Injective answerBank := by decide

private def queryCapCode : Code Basis.standard 16 :=
  .seq (.op (.const 9 1)) <|
  .seq (.op (.bin .sub 8 1 9)) <|
  .seq (.op (.bin .mul 8 1 8)) <|
  .seq (.op (.const 9 2)) <|
  .seq (.op (.bin .div 8 8 9)) <|
  .seq (.op (.const 9 1)) (.op (.bin .add 8 8 9))

private theorem query_cap_le (j : ℕ) : lagrangeQueryCap j ≤ j * j + 2 := by
  rw [lagrangeQueryCap, Nat.choose_two_right]
  have h := (Nat.div_le_self (j * (j - 1)) 2).trans
    (Nat.mul_le_mul_left j (Nat.sub_le j 1))
  omega

private theorem query_cap_code_exec {W j : ℕ} (x : Data 16) (hj : x.regs 1 = j)
    (hf : Fits W (j * j + 2)) :
    ∃ y, Exec W queryCapCode x y 7 ∧ y.regs 8 = lagrangeQueryCap j ∧
      y.mem = x.mem ∧ y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧ y.regs 2 = x.regs 2 := by
  have hf1 : Fits W 1 := (show 1 ≤ j * j + 2 by omega).trans_lt hf
  have hf2 : Fits W 2 := (show 2 ≤ j * j + 2 by omega).trans_lt hf
  have hsub : Fits W (j - 1) := by
    cases j with
    | zero => exact (show 0 ≤ 2 by decide).trans_lt hf2
    | succ j =>
      apply Nat.lt_of_le_of_lt _ hf
      rw [Nat.succ_sub_one, Nat.succ_mul]
      omega
  have hmul : Fits W (j * (j - 1)) :=
    ((Nat.mul_le_mul_left j (Nat.sub_le j 1)).trans (Nat.le_add_right _ _)).trans_lt hf
  have hdiv : Fits W (j * (j - 1) / 2) := (Nat.div_le_self _ _).trans_lt hmul
  have hcap : Fits W (j * (j - 1) / 2 + 1) := by
    rw [add_comm, ← Nat.choose_two_right]
    exact (query_cap_le j).trans_lt hf
  unfold queryCapCode
  wram_exec [hf1, hf2, hsub, hmul, hdiv, hcap, hj]
  wram_simp [hj, lagrangeQueryCap, Nat.choose_two_right, add_comm]

theorem client_sizes_code_exec_of_fits {W n : ℕ} (x : Data 16) (hn : 2 ≤ n) (hinput : x.regs 0 = n)
    (hfit : Fits W n) (hbound : Fits W (clientSizesAuxBound n)) :
    ∃ y, ExecWithin W clientSizesCode x y (clientSizesSteps n) ∧ y.mem = x.mem ∧
      y.regs 0 = n ∧ y.regs 1 = firstTreeStage n ∧ y.regs 2 = lagrangeWidth (firstTreeStage n) ∧
      y.regs 10 = queryLength (firstTreeStage n) ∧ y.regs 11 = answerLength (firstTreeStage n) := by
  let j := firstTreeStage n
  let w := lagrangeWidth j
  let k := lagrangeQueryCap j
  have hfstage : Fits W (2 ^ (j + 1)) := by
    have hw : lagrangeWidth j + 1 = 2 ^ (j + 1) :=
      Nat.sub_add_cancel Nat.one_le_two_pow
    rw [← hw]
    exact hbound.of_le (le_max_left _ _)
  have hfcap : Fits W (j * j + 2) :=
    ((le_max_left _ _).trans (le_max_right (w + 1) _)).trans_lt hbound
  have hfboth : Fits W (2 * (w + 1) * (queryLength j + answerLength j)) :=
    ((le_max_right _ _).trans (le_max_right (w + 1) _)).trans_lt hbound
  have hfk : Fits W k := (query_cap_le j).trans_lt hfcap
  have hfj : Fits W j := by
    have hle : ∀ a : ℕ, a ≤ a * a + 2
      | 0 => by decide
      | a + 1 => by rw [Nat.succ_mul]; omega
    exact (hle j).trans_lt hfcap
  have hfQ : Fits W (2 * (w + 1) * tableLength w k) := by
    exact (Nat.mul_le_mul_left _ (Nat.le_add_right (queryLength j) (answerLength j))).trans_lt hfboth
  have hfA : Fits W (2 * (w + 1) * tableLength w j) := by
    exact (Nat.mul_le_mul_left _ (Nat.le_add_left (answerLength j) (queryLength j))).trans_lt hfboth
  have h1run := stage_code_exec_of_fits (x.comap stageBank) hn hinput hfit hfstage
  obtain ⟨x1, h1, ⟨hm1, h01, hj1, hw1⟩, _⟩ := ExecWithin.rename_post stage_bank_injective h1run
  change x1.regs 0 = n at h01
  change x1.regs 1 = j at hj1
  change x1.regs 2 = w at hw1
  obtain ⟨x2, h2, hk2, hm2, h02, hj2, hw2⟩ := query_cap_code_exec x1 hj1 hfcap
  have h3run := table_length_code_exec (x2.comap queryBank) (hw2.trans hw1) hk2 hfk hfQ
  obtain ⟨x3, h3, ⟨hm3, hw3, _, hQ3⟩, hframe3⟩ := ExecWithin.rename_post query_bank_injective h3run
  change x3.regs 2 = w at hw3
  change x3.regs 10 = queryLength j at hQ3
  have h03 : x3.regs 0 = n := (hframe3 0 (by decide)).trans (h02.trans h01)
  have hj3 : x3.regs 1 = j := (hframe3 1 (by decide)).trans (hj2.trans hj1)
  let x4 := x3.set 8 (x3.regs 1)
  have h4 : Exec (B := Basis.standard) W (.op (.copy 8 1)) x3 x4 1 := Exec.copy
  have hw4 : (x4.comap answerBank).regs 0 = w := by
    change x4.regs 2 = w
    simp [x4, Data.set, hw3]
  have hj4 : (x4.comap answerBank).regs 1 = j := by
    change x4.regs 8 = j
    simp [x4, Data.set, hj3]
  have h5run := table_length_code_exec (x4.comap answerBank) hw4 hj4 hfj hfA
  obtain ⟨x5, h5, ⟨hm5, hw5, _, hA5⟩, hframe5⟩ := ExecWithin.rename_post answer_bank_injective h5run
  change x5.regs 2 = w at hw5
  change x5.regs 11 = answerLength j at hA5
  refine ⟨x5, ?_, ?_, ?_, ?_, hw5, ?_, hA5⟩
  · exact (h1.seq (h2.within.seq (h3.seq (h4.within.seq h5)))).mono
      (by simp only [clientSizesSteps, j]; omega)
  · exact hm5.trans (hm3.trans (hm2.trans hm1))
  · rw [hframe5 0 (by decide)]
    simp [x4, Data.set, h03]
  · rw [hframe5 1 (by decide)]
    simp [x4, Data.set, hj3, j]
  · rw [hframe5 10 (by decide)]
    simp [x4, Data.set, hQ3, j]

/-- The arithmetic after reading the database length fits in a quadratic communication bound. -/
theorem clientSizesAuxBound_le_comm (n : ℕ) :
    clientSizesAuxBound n ≤ 2 * ((TwoBuild.directScheme n).toPIRScheme.comm + 1) ^ 2 := by
  let j := firstTreeStage n
  let w := lagrangeWidth j
  let Q := queryLength j
  let A := answerLength j
  let C := (TwoBuild.directScheme n).toPIRScheme.comm
  have hC : C = 2 * (Q + A) :=
    lagrange_comm_eq _ (TwoBuild.directScheme_isLagrange n)
  have hw : w ≤ Q := by
    change w ≤ tableLength w (lagrangeQueryCap j)
    rw [tableLength]
    have hk : 1 < lagrangeQueryCap j + 1 := by unfold lagrangeQueryCap; omega
    calc
      w ≤ w.choose 1 * 2 ^ 1 := by rw [Nat.choose_one_right]; omega
      _ ≤ _ := Finset.single_le_sum (f := fun i => w.choose i * 2 ^ i)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)
  have hjw : j ≤ w := by
    change j ≤ 2 ^ (j + 1) - 1
    have h := Nat.lt_two_pow_self (n := j + 1)
    omega
  have hwC : w ≤ C := by omega
  have hjC : j ≤ C := hjw.trans hwC
  have hsq : (C + 1) ^ 2 = (C + 1) * (C + 1) := pow_two _
  have hsmall : C + 1 ≤ (C + 1) ^ 2 := by
    rw [hsq]
    simpa only [one_mul] using Nat.mul_le_mul_right (C + 1) (show 1 ≤ C + 1 by omega)
  have hjprod : j * j ≤ C * C := Nat.mul_le_mul hjC hjC
  have hCprod : C * C ≤ (C + 1) ^ 2 := by
    rw [hsq]
    exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  change max (w + 1) (max (j * j + 2) (2 * (w + 1) * (Q + A))) ≤ 2 * (C + 1) ^ 2
  refine max_le (by omega) (max_le ?_ ?_)
  · have hmul : j * j ≤ (C + 1) ^ 2 := hjprod.trans hCprod
    have hwpos : 1 ≤ w := by
      change 1 ≤ 2 ^ (j + 1) - 1
      have h := Nat.lt_two_pow_self (n := j + 1)
      omega
    have hQ : 1 ≤ Q := hwpos.trans hw
    have hbig : 2 ≤ (C + 1) ^ 2 := (show 2 ≤ C + 1 from by omega).trans hsmall
    omega
  · have hprod : (w + 1) * (Q + A) ≤ (C + 1) ^ 2 := by
      rw [hsq]
      exact Nat.mul_le_mul (by omega) (by omega)
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hprod

private theorem client_input_header_code_bounded {W L n i : ℕ} (x : Data 48)
    (hmem1 : x.mem 1 = n) (hmem2 : x.mem 2 = i) (hfit : Fits W 2) (hL : 2 < L) :
    ∃ y, ExecBounded W L clientInputHeaderCode x y 4 ∧
      y.regs 0 = n ∧ y.regs 16 = i ∧ y.mem = x.mem := by
  let x₁ := x.set 30 1
  let x₂ := x₁.set 0 n
  let x₃ := x₂.set 30 2
  let x₄ := x₃.set 16 i
  have h₁ : ExecBounded (B := Basis.standard) W L (.op (.const 30 1)) x x₁ 1 :=
    ExecBounded.const (hfit.of_le (by decide))
  have h₂ : ExecBounded (B := Basis.standard) W L (.op (.load 0 30)) x₁ x₂ 1 := by
    have hreg : x₁.regs 30 = 1 := by simp [x₁]
    have hmem : x₁.mem 1 = n := hmem1
    simpa only [hreg, hmem, x₂] using
      (ExecBounded.load (x := x₁) (L := L) (w := W) (B := Basis.standard)
        (d := 0) (a := 30) (by rw [hreg]; omega))
  have h₃ : ExecBounded (B := Basis.standard) W L (.op (.const 30 2)) x₂ x₃ 1 :=
    ExecBounded.const hfit
  have h₄ : ExecBounded (B := Basis.standard) W L (.op (.load 16 30)) x₃ x₄ 1 := by
    have hreg : x₃.regs 30 = 2 := by simp [x₃]
    have hmem : x₃.mem 2 = i := hmem2
    simpa only [hreg, hmem, x₄] using
      (ExecBounded.load (x := x₃) (L := L) (w := W) (B := Basis.standard)
        (d := 16) (a := 30) (by rwa [hreg]))
  exact ⟨x₄, h₁.seq (h₂.seq (h₃.seq h₄)), by simp [x₄, x₃, x₂, Data.set],
    by simp [x₄], rfl⟩

/-- The fixed size setup reads addresses 1 and 2. The rest of the setup only uses registers. -/
theorem client_setup_code_bounded {W L n i : ℕ} (x : Data 48) (hn : 2 ≤ n)
    (hmem1 : x.mem 1 = n) (hmem2 : x.mem 2 = i)
    (hfit : Fits W n) (hsize : Fits W (clientSizesAuxBound n)) (hL : 2 < L) :
    ∃ y, ExecBounded W L clientSetupCode x y (4 + clientSizesSteps n) ∧
      y.mem = x.mem ∧ y.regs 0 = n ∧ y.regs 1 = firstTreeStage n ∧
      y.regs 2 = lagrangeWidth (firstTreeStage n) ∧ y.regs 16 = i ∧
      y.regs 10 = queryLength (firstTreeStage n) ∧ y.regs 11 = answerLength (firstTreeStage n) := by
  obtain ⟨z, hz, h0, hi, hm⟩ := client_input_header_code_bounded x hmem1 hmem2 (hfit.of_le hn) hL
  have hbank : Function.Injective sizesBank := Fin.castLE_injective _
  have hinput : (z.comap sizesBank).regs 0 = n := h0
  obtain ⟨y, hy, ⟨hmy, hny, hJ, hw, hQ, hA⟩, hframe⟩ := ExecWithin.rename_post hbank
    (client_sizes_code_exec_of_fits (z.comap sizesBank) hn hinput hfit hsize)
  have hTarget : y.regs 16 = i := (hframe 16 (by decide)).trans hi
  have hReg : IsRegOnlyCode (clientSizesCode.rename sizesBank) := by decide
  exact ⟨y, hz.seq (ExecBounded.of_execWithin_regOnly hReg hy),
    hmy.trans hm, hny, hJ, hw, hTarget, hQ, hA⟩

end DesignPIR.Lib.RTwoTime
