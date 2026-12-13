import DesignPIR.Lib.Summaries.ReadNodePrefix
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! Compute the runtime field widths and interpolation bounds of a node. -/

namespace DesignPIR.Lib.Summaries

open Cslib.WordRAM

/-- Prepare the prefix register bank, the persistent lowering and suffix parameters,
and the constants used to write the workspace. Registers `64`, `65`, and `66`
contain the preceding stage, packed base, and starting bit offset. -/
def nodeSetupCode : Code Basis.standard 80 :=
  .seq (.op (.const 69 1)) <|
  .seq (.op (.const 70 4)) <|
  .seq (.op (.const 71 9)) <|
  .seq (.op (.copy 8 64)) <|
  .seq (.op (.copy 9 65)) <|
  .seq (.op (.copy 10 66)) <|
  .seq (.op (Op.bin .add 7 64 69)) <|
  .seq (.op (Op.bin .add 12 7 69)) <|
  .seq (.op (Op.bin .shiftLeft 45 69 7)) <|
  .seq (.op (Op.bin .sub 5 45 69)) <|
  .seq (.op (Op.bin .add 6 45 45)) <|
  .seq (.op (Op.bin .sub 6 6 69)) <|
  .seq (.op (Op.bin .add 43 64 64)) <|
  .seq (.op (Op.bin .add 43 43 69)) <|
  .seq (.op (Op.bin .add 44 43 69)) <|
  .seq (.op (Op.bin .add 44 44 69)) <|
  .seq (.op (Op.bin .add 46 64 70)) <|
  .seq (.op (Op.bin .add 47 44 69)) <|
  .seq (.op (Op.bin .mul 48 12 70)) <|
  .seq (.op (Op.bin .sub 49 48 69)) <|
  .seq (.op (Op.bin .shiftLeft 50 69 64)) <|
  .seq (.op (Op.bin .mul 49 50 49)) <|
  .seq (.op (Op.bin .add 49 49 69)) <|
  .op (Op.bin .add 45 45 69)

/-- All stage-dependent parameters are computed from the preceding stage in 24 steps. -/
theorem nodeSetupCode_exec {W j : ℕ} (x : Data 80) (hj : x.regs 64 = j)
    (hW : 2 * j + 4 < W) :
    ∃ y, Exec W nodeSetupCode x y 24 ∧
      y.regs 5 = lagrangeWidth j ∧ y.regs 6 = lagrangeWidth (j + 1) ∧
      y.regs 7 = j + 1 ∧ y.regs 8 = j ∧
      y.regs 9 = x.regs 65 ∧ y.regs 10 = x.regs 66 ∧ y.regs 12 = j + 2 ∧
      y.regs 43 = 2 * j + 1 ∧ y.regs 44 = 2 * j + 3 ∧ y.regs 45 = 2 ^ (j + 1) + 1 ∧
      y.regs 46 = j + 4 ∧ y.regs 47 = 2 * j + 4 ∧
      y.regs 48 = stageFieldDegree (j + 1) ∧ y.regs 49 = childNodeCount j ∧
      y.regs 64 = j ∧ y.regs 65 = x.regs 65 ∧ y.regs 66 = x.regs 66 ∧ y.regs 67 = x.regs 67 ∧
      y.regs 69 = 1 ∧ y.regs 71 = 9 ∧ y.mem = x.mem := by
  have hsmall : Fits W (2 * j + 4) := Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right two_pos hW.le)
  have h1 : Fits W 1 := hsmall.of_le (by omega)
  have h4 : Fits W 4 := hsmall.of_le (by omega)
  have h9 : Fits W 9 :=
    (by decide : 9 < 2 ^ (4 : ℕ)).trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hi1 : Fits W (j + 1) := hsmall.of_le (by omega)
  have hi2 : Fits W (j + 1 + 1) := hsmall.of_le (by omega)
  have hpow : Fits W (1 <<< (j + 1)) := by
    rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hpow2 : Fits W ((1 <<< (j + 1)) + (1 <<< (j + 1))) := by
    rw [Nat.shiftLeft_eq, one_mul, ← two_mul, ← pow_succ']
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hprev := hpow.of_le (Nat.sub_le (1 <<< (j + 1)) 1)
  have hcur := hpow2.of_le (Nat.sub_le ((1 <<< (j + 1)) + (1 <<< (j + 1))) 1)
  have hsum : Fits W (j + j) := hsmall.of_le (by omega)
  have hsum1 : Fits W (j + j + 1) := hsmall.of_le (by omega)
  have hsum2 : Fits W (j + j + 1 + 1) := hsmall.of_le (by omega)
  have hsum3 : Fits W (j + j + 1 + 1 + 1) := hsmall.of_le (by omega)
  have hsum4 : Fits W (j + j + 1 + 1 + 1 + 1) := hsmall.of_le (by omega)
  have hj4 : Fits W (j + 4) := hsmall.of_le (by omega)
  have hdeg : Fits W ((j + 1 + 1) * 4) := by
    change (j + 1 + 1) * 4 < 2 ^ W
    have hlt := Nat.lt_two_pow_self (n := 2 * j + 4)
    calc
      _ = (2 * j + 4) * 2 := by omega
      _ < 2 ^ (2 * j + 4) * 2 := Nat.mul_lt_mul_of_pos_right hlt (by decide)
      _ ≤ 2 ^ W := by rw [← pow_succ]; exact Nat.pow_le_pow_right two_pos (by omega)
  have hd1 := hdeg.of_le (Nat.sub_le ((j + 1 + 1) * 4) 1)
  have hpow0 : Fits W (1 <<< j) := by
    rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hchild : Fits W ((1 <<< j) * ((j + 1 + 1) * 4 - 1) + 1) := by
    have h := childNodeCount_le j
    unfold childNodeCount stageFieldDegree at h
    rw [Nat.shiftLeft_eq, one_mul, Fits, Nat.mul_comm (j + 1 + 1) 4, Nat.add_comm _ 1]
    exact h.trans_lt (Nat.pow_lt_pow_right (by decide) hW)
  have hc1 := hchild.of_le (Nat.le_succ ((1 <<< j) * ((j + 1 + 1) * 4 - 1)))
  have hfactor : Fits W ((1 <<< (j + 1)) + 1) := hpow2.of_le (by
    have hp : 1 ≤ 1 <<< (j + 1) := by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.one_le_two_pow
    omega)
  unfold nodeSetupCode
  wram_exec [hj, h1, h4, h9, hi1, hi2, hpow, hpow2, hprev, hcur, hsum, hsum1, hsum2,
    hsum3, hsum4, hj4, hdeg, hd1, hpow0, hchild, hc1, hfactor]
  wram_simp [hj, Nat.shiftLeft_eq, one_mul, stageFieldDegree, childNodeCount, lagrangeWidth, Nat.mul_comm, Nat.add_comm]
  rw [Nat.add_comm 1 (j + 1), pow_succ']
  omega

end DesignPIR.Lib.Summaries
