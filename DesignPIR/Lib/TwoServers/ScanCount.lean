import DesignPIR.Lib.TwoServers.Bounds
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.BoundedExec

/-! # Calculate the path and shared-word loop bounds from the initial stage -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM Summaries

private theorem traceCodeLength_mono (jStar : ℕ) : Monotone (traceCodeLength jStar) :=
  monotone_nat_of_le_succ fun i => by have h := Nat.zero_le (traceCodeLength jStar i); simp only [traceCodeLength]; omega

private def countStep : Code Basis.standard 11 :=
  .seq (.op (Op.bin .add 1 1 4)) <|
  .seq (.op (Op.bin .mul 7 1 1)) <|
  .seq (.op (Op.bin .mul 7 7 6)) <|
  .seq (.op (Op.bin .mul 8 1 5)) <|
  .seq (.op (Op.bin .sub 7 7 8)) <|
  .seq (.op (Op.bin .add 7 7 6)) <|
  .seq (.op (Op.bin .mul 2 2 5)) <|
  .seq (.op (Op.bin .add 2 2 7)) <|
  .seq (.op (Op.bin .mul 3 3 5)) <|
  .seq (.op (.const 7 0))
       (.op (.const 8 0))

private def countStart (jStar : ℕ) : Code Basis.standard 11 :=
  .seq (.op (.const 1 jStar)) <|
  .seq (.op (.const 2 0)) <|
  .seq (.op (.const 3 1)) <|
  .seq (.op (.const 4 1)) <|
  .seq (.op (.const 5 2)) <|
  .seq (.op (.const 6 8)) <|
  .seq (.op (.const 7 0))
       (.op (.const 8 0))

private def countFinish (jStar : ℕ) : Code Basis.standard 11 :=
  .seq (.op (.const 7 (2 * jStar + 3))) <|
  .seq (.op (Op.bin .mul 9 7 3)) <|
  .seq (.op (Op.bin .add 8 2 9))
       (.op (Op.bin .shiftLeft 10 4 8))

/-- Given initial stage `J` in register 0, compute `pathCodeLength J jStar` in register 2,
`truncationBlocks J jStar` in register 3, the shared-code width in register 9, and the total
number of scanned pairs in register 10. The loop visits the logical stages above the cutoff. -/
def scanCountCode (jStar : ℕ) : Code Basis.standard 11 :=
  .seq (countStart jStar) <| .seq (.loop (.lt 1 0) countStep) (countFinish jStar)

theorem scanCountCode_isRegOnly (jStar : ℕ) : IsRegOnlyCode (scanCountCode jStar) := by
  unfold scanCountCode countStart countStep countFinish
  repeat' constructor

/-- The scanned prefix and a quadratic in the stage bound every word in the scan setup. -/
theorem scanCountCode_execWithin {W J jStar : ℕ} {x : Data 11}
    (hJ : x.regs 0 = J) (hjStar : 1 ≤ jStar) (hcut : jStar ≤ J)
    (hfit : Fits W (max (8 * J ^ 2 + 8) (scannedPairs J jStar))) :
    ∃ y, ExecWithin W (scanCountCode jStar) x y (13 * (J - jStar) + 14) ∧
      y.regs 0 = J ∧ y.regs 2 = pathCodeLength J jStar ∧
      y.regs 3 = truncationBlocks J jStar ∧
      y.regs 9 = (2 * jStar + 3) * truncationBlocks J jStar ∧
      y.regs 10 = scannedPairs J jStar ∧ y.mem = x.mem := by
  let depth := J - jStar
  let pathBits := pathCodeLength J jStar
  let sharedBits := (2 * jStar + 3) * truncationBlocks J jStar
  have hdepth : jStar + depth = J := Nat.add_sub_of_le hcut
  have hpoly (v : ℕ) (hv : v ≤ 8 * J ^ 2 + 8) : Fits W v :=
    hfit.of_le (hv.trans (le_max_left _ _))
  have hcount (v : ℕ) (hv : v ≤ scannedPairs J jStar) : Fits W v :=
    hfit.of_le (hv.trans (le_max_right _ _))
  have hpair : pathBits + sharedBits ≤ scannedPairs J jStar := Nat.lt_two_pow_self.le
  have hd : truncationBlocks J jStar ≤ sharedBits := by
    dsimp [sharedBits]
    simpa only [one_mul] using Nat.mul_le_mul_right (truncationBlocks J jStar) (show 1 ≤ 2 * jStar + 3 by omega)
  have hJquad : J ≤ J ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_left J (by omega)
  let t (i : ℕ) : Data 11 :=
    let current := ((x.set 1 (jStar + i)).set 2 (traceCodeLength jStar i)).set 3 (2 ^ i)
    ((((current.set 4 1).set 5 2).set 6 8).set 7 0).set 8 0
  have hinit : Exec W (countStart jStar) x (t 0) 8 := by
    have hj : Fits W jStar := hpoly _ (by omega)
    have hf (v : ℕ) (hv : v ≤ 8) : Fits W v := hpoly _ (by omega)
    unfold countStart
    wram_exec (disch := first | apply hf; decide | omega)
    rfl
  have hstep (i : ℕ) (hi : i < depth) : ExecWithin W countStep (t i) (t (i + 1)) 11 := by
    let j := jStar + i + 1
    let old := traceCodeLength jStar i
    have hj₀ : 1 ≤ j := by unfold j; omega
    have hjJ : j ≤ J := by unfold j; omega
    have hjsq : j ^ 2 ≤ J ^ 2 := Nat.pow_le_pow_left hjJ 2
    have hjSquare : j ≤ j ^ 2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_left j (by omega)
    have hnJ : Fits W j := hpoly _ (by omega)
    have hsquare : Fits W (j * j) := hpoly _ (by rw [← pow_two]; omega)
    have hh : Fits W (j * j * 8) := hpoly _ (by rw [← pow_two]; omega)
    have hl : Fits W (j * 2) := hpoly _ (by omega)
    have hdif : Fits W (j * j * 8 - j * 2) := hh.of_le (Nat.sub_le ..)
    have hstage : Fits W (j * j * 8 - j * 2 + 8) := hpoly _ (by rw [← pow_two]; omega)
    have hlen : traceCodeLength jStar (i + 1) ≤ pathBits := traceCodeLength_mono jStar (by omega)
    have hlen' : 2 * old ≤ pathBits := by
      have hold : traceCodeLength jStar (i + 1) = stageCodeLength j + 2 * old := rfl
      omega
    have hdouble : Fits W (old * 2) := hcount _ (by omega)
    have hnew : Fits W (old * 2 + (j * j * 8 - j * 2 + 8)) := hcount _ (by
      have he : old * 2 + (j * j * 8 - j * 2 + 8) = traceCodeLength jStar (i + 1) := by
        rw [traceCodeLength, stageCodeLength]
        change old * 2 + (j * j * 8 - j * 2 + 8) = 8 * j ^ 2 - 2 * j + 8 + 2 * old
        rw [pow_two, Nat.mul_comm 8, Nat.mul_comm 2 j, Nat.mul_comm 2 old, Nat.add_comm]
      rw [he]; omega)
    have htwice : Fits W (2 ^ i * 2) := hcount _ (by
      rw [← pow_succ]
      have hp : 2 ^ (i + 1) ≤ truncationBlocks J jStar :=
        Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
      omega)
    have hOne : Fits W 1 := hpoly _ (by omega)
    have ht1 : (t i).regs 1 = jStar + i := by simp [t, Data.set]
    have ht2 : (t i).regs 2 = old := by simp [t, Data.set, old]
    have ht3 : (t i).regs 3 = 2 ^ i := by simp [t, Data.set]
    have ht4 : (t i).regs 4 = 1 := by simp [t, Data.set]
    have ht5 : (t i).regs 5 = 2 := by simp [t, Data.set]
    have ht6 : (t i).regs 6 = 8 := by simp [t, Data.set]
    have hnext : jStar + i + 1 = j := rfl
    have hsub : j * 2 ≤ j * j * 8 := by rw [← pow_two]; omega
    unfold countStep
    wram_exec [ht1, ht2, ht3, ht4, ht5, ht6, hnext, hnJ, hsquare, hh, hl, hdif, hstage, hdouble, hnew, htwice, hsub]
    ext a
    · fin_cases a <;>
        simp [t, Data.set, old, j, traceCodeLength, stageCodeLength, pow_succ, Nat.mul_comm,
          Nat.add_comm, Nat.add_assoc]
    · rfl
  have hloop : ExecWithin W (.loop (.lt 1 0) countStep) (t 0) (t depth) (depth * 13 + 2) :=
    ExecWithin.loop t depth 11 (by intro i hi; simp [Cond.holds_lt, t, Data.set, hJ]; omega)
      (by simp [Cond.holds_lt, t, Data.set, hJ, hdepth]) hstep
  have hreg2 : (t depth).regs 2 = pathBits := by simp [t, Data.set, depth, pathBits, pathCodeLength]
  have hreg3 : (t depth).regs 3 = truncationBlocks J jStar := by
    simp [t, Data.set, depth, truncationBlocks]
  have hreg4 : (t depth).regs 4 = 1 := by simp [t, Data.set]
  have hcoef : Fits W (2 * jStar + 3) := hpoly _ (by omega)
  have hshared : Fits W sharedBits := hcount _ (by omega)
  have hexponent : Fits W (pathBits + sharedBits) := hcount _ hpair
  have hvalue : Fits W (2 ^ (pathBits + sharedBits)) := hcount _ le_rfl
  have hlast : ∃ y, Exec W (countFinish jStar) (t depth) y 4 ∧
      y.regs 0 = J ∧ y.regs 2 = pathBits ∧ y.regs 3 = truncationBlocks J jStar ∧
      y.regs 9 = sharedBits ∧ y.regs 10 = scannedPairs J jStar ∧ y.mem = x.mem := by
    have hreg0 : (t depth).regs 0 = J := by simp [t, Data.set, hJ]
    have hmem : (t depth).mem = x.mem := rfl
    have hmul : (2 * jStar + 3) * truncationBlocks J jStar = sharedBits := rfl
    unfold countFinish
    wram_exec [hreg0, hreg2, hreg3, hreg4, hmem, hmul, Nat.shiftLeft_eq, Nat.one_mul, hcoef,
      hshared, hexponent, hvalue]
    simp [Data.set, hreg0, hreg2, hreg3, hmem, scannedPairs, pathBits, sharedBits]
  obtain ⟨y, hfin, hy⟩ := hlast
  exact ⟨y, (hinit.within.seq (hloop.seq hfin.within)).mono (by omega), hy⟩

end DesignPIR.Lib.TwoServers
