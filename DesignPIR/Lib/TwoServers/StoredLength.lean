import DesignPIR.Defs.BlockSummary
import DesignPIR.Defs.TPrivate
import CslibFrontier.Computability.WordRAM.Time
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.ListOutput

/-! # Computing the padded storage length of the two-server scheme -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM

/-- Fixed number of address bits per terminal block, including the reserved slots. -/
def storageStride (jStar : ℕ) : ℕ :=
  truncationConstant jStar + 2 * jStar + 3 + summaryLength jStar 2

/-- The bit length of the padded tabulation is a power of two. -/
theorem padded_length_eq (J jStar : ℕ) :
    tabulationPairBound J jStar 2 * 2 ^ (truncationBlocks J jStar * summaryLength jStar 2) =
      2 ^ (storageStride jStar * truncationBlocks J jStar) := by
  simp only [tabulationPairBound, ← pow_add, storageStride]
  congr 1
  ring

/-- The stage power is bounded by the number of binary digits available for the input size. -/
theorem stage_power_le_log_succ {n : ℕ} (hn : 2 ≤ n) :
    2 ^ firstTreeStage n ≤ Nat.log 2 n + 1 := by
  let m := Nat.clog 2 n
  have hm : 0 < m := Nat.clog_pos (by decide) (by omega)
  have hclog : 0 < Nat.clog 2 (m + 1) := Nat.clog_pos (by decide) (by omega)
  have hstage : firstTreeStage n < Nat.clog 2 (m + 1) := by
    change Nat.clog 2 (m + 1) - 1 < Nat.clog 2 (m + 1)
    omega
  exact (Nat.le_of_lt_succ (Nat.pow_lt_of_lt_clog hstage)).trans
    (Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) n).le)

/-- The padded storage length fits all of the sufficiently wide words, with a multiplier that
only depends on the fixed truncation cutoff. -/
theorem padded_length_fits {W n jStar : ℕ} (hn : 2 ≤ n)
    (hW : logWidth (storageStride jStar + 1) n ≤ W) :
    Fits W (2 ^ (storageStride jStar * truncationBlocks (firstTreeStage n) jStar)) := by
  have hd : truncationBlocks (firstTreeStage n) jStar ≤ Nat.log 2 n + 1 :=
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le (firstTreeStage n) jStar)).trans
      (stage_power_le_log_succ hn)
  have hmul := Nat.mul_le_mul_left (storageStride jStar) hd
  have hlen : storageStride jStar * truncationBlocks (firstTreeStage n) jStar < W := by
    apply lt_of_le_of_lt hmul
    apply lt_of_lt_of_le _ hW
    rw [logWidth, Nat.add_mul, one_mul]
    omega
  exact Nat.pow_lt_pow_right (by decide) hlen

/-- Compute the padded storage length from the stage in register 1. The output is in register 13.
Register 14 is scratch and register 15 holds 1 on return. The same routine computes the logical
storage length used by the server and the preprocessing. -/
def paddedLengthCode (jStar : ℕ) : Code Basis.standard 16 :=
  .seq (.op (.const 14 jStar)) <|
  .seq (.op (Op.bin .sub 13 1 14)) <|
  .seq (.op (.const 15 1)) <|
  .seq (.op (Op.bin .shiftLeft 13 15 13)) <|
  .seq (.op (.const 14 (storageStride jStar))) <|
  .seq (.op (Op.bin .mul 13 13 14))
       (.op (Op.bin .shiftLeft 13 15 13))

/-- The storage-length routine computes the layout length in seven instructions. Its only width
requirements are that the stage and the result fit. -/
theorem paddedLengthCode_exec {W J jStar : ℕ} {x : Data 16}
    (hstage : x.regs 1 = J) (hj : jStar ≤ J) (hJ : Fits W J)
    (hfit : Fits W (2 ^ (storageStride jStar * truncationBlocks J jStar))) :
    ∃ y, Exec W (paddedLengthCode jStar) x y 7 ∧
      y.regs 13 = 2 ^ (storageStride jStar * truncationBlocks J jStar) ∧
      y.regs 10 = x.regs 10 ∧ y.regs 11 = x.regs 11 ∧ y.mem = x.mem ∧ y.regs 1 = J := by
  have hstride : 1 ≤ storageStride jStar := by unfold storageStride; omega
  have hblocks : 1 ≤ truncationBlocks J jStar := Nat.one_le_two_pow
  have hExp : Fits W (storageStride jStar * truncationBlocks J jStar) :=
    hfit.of_le Nat.lt_two_pow_self.le
  have hD : Fits W (truncationBlocks J jStar) :=
    hExp.of_le (by simpa using Nat.mul_le_mul_right (truncationBlocks J jStar) hstride)
  have hshift : Fits W (J - jStar) := hJ.of_le (Nat.sub_le ..)
  have hthreshold : Fits W jStar := hJ.of_le hj
  have hcoef : Fits W (storageStride jStar) :=
    hExp.of_le (by simpa using Nat.mul_le_mul_left (storageStride jStar) hblocks)
  have hOne : Fits W 1 := hD.of_le hblocks
  have hmul : Fits W (truncationBlocks J jStar * storageStride jStar) := by
    simpa only [Nat.mul_comm] using hExp
  have hResult : Fits W (2 ^ (truncationBlocks J jStar * storageStride jStar)) := by
    simpa only [Nat.mul_comm] using hfit
  have hpow : 2 ^ (J - jStar) = truncationBlocks J jStar := rfl
  unfold paddedLengthCode
  wram_exec [hstage, Nat.shiftLeft_eq, hpow, Nat.mul_one, Nat.one_mul]
  wram_simp [hstage, Nat.mul_comm]

/-- Store the five client lengths and the two copies of the stored length at address 8.
Registers 10 and 11 contain the query and answer lengths and register 13 the stored length. -/
def writeLengthsCode : Code Basis.standard 16 :=
  .seq (.op (.const 12 8)) <|
  .seq (.op (.const 14 7)) <|
  .seq (.op (.store 12 14)) <|
  .seq (.op (.const 12 9)) <|
  .seq (.op (.store 12 10)) <|
  .seq (.op (.const 12 10)) <|
  .seq (.op (.store 12 10)) <|
  .seq (.op (.const 12 11)) <|
  .seq (.op (.store 12 10)) <|
  .seq (.op (.const 12 12)) <|
  .seq (.op (.store 12 11)) <|
  .seq (.op (.const 12 13)) <|
  .seq (.op (.store 12 11)) <|
  .seq (.op (.const 12 14)) <|
  .seq (.op (.store 12 13)) <|
  .seq (.op (.const 12 15)) <|
  .seq (.op (.store 12 13))
       (.op (.const 12 8))

/-- After eighteen instructions register 12 points to the complete seven-word length list. -/
theorem writeLengthsCode_exec {W : ℕ} {x : Data 16} (hW : Fits W 15) :
    ∃ y, Exec W writeLengthsCode x y 18 ∧ y.regs 12 = 8 ∧
      outputList y.mem 8 = [x.regs 10, x.regs 10, x.regs 10, x.regs 11, x.regs 11,
        x.regs 13, x.regs 13] := by
  have hf (u : ℕ) (hu : u ≤ 15) : Fits W u := hW.of_le hu
  unfold writeLengthsCode
  wram_exec (disch := first | apply hf; decide | omega)
  simp [outputList, List.range_succ, Data.write, Function.update]

end DesignPIR.Lib.TwoServers
