import DesignPIR.Lib.Summaries.DecodePathModel
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! Uniform validation of the numeric fields of one lowering row. -/

namespace DesignPIR.Lib.Summaries

open Cslib.WordRAM
open scoped Classical

/-- Whether a comparison has the required polarity in the register state. -/
def RegisterTestHolds {r : ℕ} (x : Data r) (test : Cond r × Bool) : Prop :=
  if test.2 then test.1.Holds x else ¬test.1.Holds x

/-- All requested register comparisons hold in sequence. -/
def RegisterTestsHold {r : ℕ} (x : Data r) : List (Cond r × Bool) → Prop
  | [] => True
  | test :: tests => RegisterTestHolds x test ∧ RegisterTestsHold x tests

/-- Set the output flag to one exactly when all register comparisons succeed. -/
def registerTestsCode {r : ℕ} (out : Fin r) : List (Cond r × Bool) → Code Basis.standard r
  | [] => .op (.const out 1)
  | (cond, true) :: more => .branch cond (registerTestsCode out more) (.op (.const out 0))
  | (cond, false) :: more => .branch cond (.op (.const out 0)) (registerTestsCode out more)

/-- The comparison chain changes only the flag and spends at most two steps per test. -/
theorem registerTestsCode_exec {r W : ℕ} (hW : 0 < W) (out : Fin r) (x : Data r)
    (tests : List (Cond r × Bool)) :
    ExecWithin W (registerTestsCode out tests) x (x.set out (if RegisterTestsHold x tests then 1 else 0))
      (2 * tests.length + 1) := by
  have h0 : Fits W 0 := Nat.two_pow_pos _
  have h1 : Fits W 1 := Nat.one_lt_two_pow (Nat.ne_of_gt hW)
  induction tests with
  | nil => simpa [registerTestsCode, RegisterTestsHold] using
      (Exec.const (B := Basis.standard) (d := out) (x := x) h1).within
  | cons test tests ih =>
    rcases test with ⟨cond, polarity⟩
    cases polarity <;> by_cases hc : cond.Holds x
    · simpa [registerTestsCode, RegisterTestsHold, RegisterTestHolds, hc] using
        ((Exec.const (d := out) (x := x) h0).within.branch_pos hc).mono (show 1 + 1 ≤ 2 * (tests.length + 1) + 1 by omega)
    · simpa [registerTestsCode, RegisterTestsHold, RegisterTestHolds, hc, Nat.add_assoc, Nat.mul_add, Nat.add_comm 2] using
        ih.branch_neg hc
    · have hex := (ih.branch_pos (neg := .op (.const out 0)) hc).mono
        (show 2 * tests.length + 1 + 1 ≤ 2 * (tests.length + 1) + 1 by omega)
      simpa [registerTestsCode, RegisterTestsHold, RegisterTestHolds, hc] using hex
    · simpa [registerTestsCode, RegisterTestsHold, RegisterTestHolds, hc] using
        ((Exec.const (d := out) (x := x) h0).within.branch_neg hc).mono (show 1 + 2 ≤ 2 * (tests.length + 1) + 1 by omega)


private def keepTests : List (Cond 16 × Bool) :=
  [(.lt 10 5, true), (.eq 7 11, true), (.eq 8 11, true), (.eq 9 11, true)]

private def lowerTests : List (Cond 16 × Bool) :=
  [(.eq 10 5, true), (.eq 13 11, true), (.eq 14 11, true),
   (.eq 1 3, false), (.eq 15 2, true), (.lt 9 6, true)]

private def loweringCheckPrepare : Code Basis.standard 16 :=
  .seq (.op (.const 11 0)) <|
  .seq (.op (.const 12 1)) <|
  .seq (.op (Op.bin .shiftRight 13 7 10)) <|
  .seq (.op (Op.bin .shiftRight 14 8 10)) <|
  .op (Op.bin .and 15 2 1)

private def loweringCheckKeep : Code Basis.standard 16 :=
  .seq (registerTestsCode 0 keepTests) <|
  .seq (.op (.copy 1 3)) <|
  .op (.const 2 0)

/-- The fields use registers `3`–`10` for current mask, keep flag, scheduled size,
node bound, compact next and subset indicators, node index and current cardinality.
Registers `1` and `2` initially have the expanded indicators and receive the
selected next and subset masks. Register `0` receives validity. -/
def loweringCheckCode : Code Basis.standard 16 :=
  .seq loweringCheckPrepare <|
  .branch (.eq 4 12) loweringCheckKeep (registerTestsCode 0 lowerTests)

/-- The arithmetic validation condition after expanding the two indicator masks. -/
def loweringCheck (current next subset keep size nodeBound nextIndicator subsetIndicator node count : ℕ) : Prop :=
  if keep = 1 then
    count < size ∧ nextIndicator = 0 ∧ subsetIndicator = 0 ∧ node = 0
  else
    count = size ∧ nextIndicator >>> count = 0 ∧ subsetIndicator >>> count = 0 ∧
      next ≠ current ∧ subset &&& next = subset ∧ node < nodeBound

private theorem loweringCheckPrepare_exec {W : ℕ} (hW : 0 < W) (x : Data 16)
    (hsubset : Fits W (x.regs 2))
    (hn : Fits W (x.regs 7)) (hs : Fits W (x.regs 8)) :
    Exec W loweringCheckPrepare x
      (((((x.set 11 0).set 12 1).set 13 (x.regs 7 >>> x.regs 10)).set 14
        (x.regs 8 >>> x.regs 10)).set 15 (x.regs 2 &&& x.regs 1)) 5 := by
  have h0 : Fits W 0 := Nat.two_pow_pos _
  have h1 : Fits W 1 := Nat.one_lt_two_pow (Nat.ne_of_gt hW)
  have hshiftN := hn.of_le (Nat.shiftRight_le (x.regs 7) (x.regs 10))
  have hshiftS := hs.of_le (Nat.shiftRight_le (x.regs 8) (x.regs 10))
  have hinter := hsubset.of_le (Nat.and_le_left : x.regs 2 &&& x.regs 1 ≤ x.regs 2)
  unfold loweringCheckPrepare
  wram_exec [h0, h1, hshiftN, hshiftS, hinter]

/-- Validation takes at most twenty steps, preserves its source fields and memory,
and returns the keep masks or the two expanded masks as appropriate. -/
theorem loweringCheckCode_exec {W : ℕ} (hW : 0 < W) (x : Data 16)
    (hsubset : Fits W (x.regs 2))
    (hn : Fits W (x.regs 7)) (hs : Fits W (x.regs 8)) :
    let valid := loweringCheck (x.regs 3) (x.regs 1) (x.regs 2) (x.regs 4) (x.regs 5)
      (x.regs 6) (x.regs 7) (x.regs 8) (x.regs 9) (x.regs 10)
    ∃ y, ExecWithin W loweringCheckCode x y 20 ∧
      y.regs 0 = (if valid then 1 else 0) ∧
      y.regs 1 = (if x.regs 4 = 1 then x.regs 3 else x.regs 1) ∧
      y.regs 2 = (if x.regs 4 = 1 then 0 else x.regs 2) ∧
      (∀ i : Fin 16, 3 ≤ i.val → i.val ≤ 10 → y.regs i = x.regs i) ∧ y.mem = x.mem := by
  classical
  let z := (((((x.set 11 0).set 12 1).set 13 (x.regs 7 >>> x.regs 10)).set 14
        (x.regs 8 >>> x.regs 10)).set 15 (x.regs 2 &&& x.regs 1))
  have hz := loweringCheckPrepare_exec hW x hsubset hn hs
  have h0 : Fits W 0 := Nat.two_pow_pos _
  have frame (i : Fin 16) (h₁ : 3 ≤ i.val) (h₂ : i.val ≤ 10) : z.regs i = x.regs i := by
    have ne11 : i ≠ 11 := fun e => by rw [e] at h₂; contradiction
    have ne12 : i ≠ 12 := fun e => by rw [e] at h₂; contradiction
    have ne13 : i ≠ 13 := fun e => by rw [e] at h₂; contradiction
    have ne14 : i ≠ 14 := fun e => by rw [e] at h₂; contradiction
    have ne15 : i ≠ 15 := fun e => by rw [e] at h₂; contradiction
    simp [z, Data.set_regs, ne11, ne12, ne13, ne14, ne15]
  by_cases hk : x.regs 4 = 1
  · have hcond : (Cond.eq (4 : Fin 16) 12).Holds z := by simpa [Cond.Holds, z, Data.set_regs] using hk
    let a := z.set 0 (if RegisterTestsHold z keepTests then 1 else 0)
    have htests : ExecWithin W (registerTestsCode 0 keepTests) z a 9 := registerTestsCode_exec hW 0 z keepTests
    have ha3 : a.regs 3 = x.regs 3 := by simp [a, z, Data.set_regs]
    have hcopy : Exec (B := Basis.standard) W (.op (.copy 1 3)) a (a.set 1 (x.regs 3)) 1 := by
      simpa only [ha3] using (Exec.copy (B := Basis.standard) (d := 1) (s := 3) (x := a))
    let y := (a.set 1 (x.regs 3)).set 2 0
    have hlast : Exec (B := Basis.standard) W (.op (.const 2 0)) (a.set 1 (x.regs 3)) y 1 := Exec.const h0
    refine ⟨y, (hz.within.seq ((htests.seq (hcopy.within.seq hlast.within)).branch_pos hcond)).mono (by decide), ?_, ?_, ?_, ?_, rfl⟩
    · simp [y, a, keepTests, RegisterTestsHold, RegisterTestHolds, Cond.Holds, z, Data.set_regs, loweringCheck, hk]
    · simp [y, Data.set_regs, hk]
    · simp [y, Data.set_regs, hk]
    · intro i hi hj
      have ne0 : i ≠ 0 := fun e => by rw [e] at hi; contradiction
      have ne1 : i ≠ 1 := fun e => by rw [e] at hi; contradiction
      have ne2 : i ≠ 2 := fun e => by rw [e] at hi; contradiction
      simpa [y, a, Data.set_regs, ne0, ne1, ne2] using frame i hi hj
  · have hcond : ¬ (Cond.eq (4 : Fin 16) 12).Holds z := by simpa [Cond.Holds, z, Data.set_regs] using hk
    let y := z.set 0 (if RegisterTestsHold z lowerTests then 1 else 0)
    have htests : ExecWithin W (registerTestsCode 0 lowerTests) z y 13 := registerTestsCode_exec hW 0 z lowerTests
    refine ⟨y, hz.within.seq (htests.branch_neg hcond), ?_, ?_, ?_, ?_, rfl⟩
    · simp [y, lowerTests, RegisterTestsHold, RegisterTestHolds, Cond.Holds, z, Data.set_regs, loweringCheck, hk]
    · simp [y, z, Data.set_regs, hk]
    · simp [y, z, Data.set_regs, hk]
    · intro i hi hj
      have ne0 : i ≠ 0 := fun e => by rw [e] at hi; contradiction
      simpa [y, Data.set_regs, ne0] using frame i hi hj

end DesignPIR.Lib.Summaries
