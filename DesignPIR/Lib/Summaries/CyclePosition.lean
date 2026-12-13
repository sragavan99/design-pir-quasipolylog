import DesignPIR.Defs.Truncation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! Computing the cycle maps of `lem:labels-time`. -/

namespace DesignPIR.Lib.Summaries

open Cslib.WordRAM

/-- The position in one of the two copies of a cyclically lifted design. -/
def cyclePosition (w pivot side position : ℕ) : ℕ :=
  (pivot + side * w + position + 1) % (2 * w + 1)

/-- The arithmetic formula agrees with the frozen cycle map on either side of a pivot. -/
theorem lagrangeChildMap_val (j : ℕ) (p : Fin (lagrangeWidth (j + 1))) (right : Bool)
    (r : Fin (lagrangeWidth j)) :
    (lagrangeChildMap j p right r).val =
      cyclePosition (lagrangeWidth j) p.val right.toNat r.val := by
  cases right <;>
    simp [lagrangeChildMap, lagrangeLiftPosition, finCongr, blockMap, cycAdd, cyclePosition,
      Nat.add_assoc, Nat.mod_add_mod]

/-- Inputs are the preceding width, pivot, side bit and position in registers `1` through `4`.
Register `0` receives the position of the chosen copy and register `5` is scratch. -/
def cyclePositionCode : Code Basis.standard 6 :=
  .seq (.op (Op.bin .mul 0 3 1)) <|
  .seq (.op (Op.bin .add 0 2 0)) <|
  .seq (.op (Op.bin .add 0 0 4)) <|
  .seq (.op (.const 5 1)) <|
  .seq (.op (Op.bin .add 0 0 5)) <|
  .seq (.op (Op.bin .add 5 1 5)) <|
  .seq (.op (Op.bin .add 5 1 5)) <|
  .op (Op.bin .mod 0 0 5)

/-- The cycle position takes eight word-RAM instructions. Inputs and memory are preserved. -/
theorem cyclePositionCode_exec {W : ℕ} (x : Data 6)
    (hsum : Fits W (x.regs 2 + x.regs 3 * x.regs 1 + x.regs 4 + 1))
    (hmod : Fits W (2 * x.regs 1 + 1)) :
    ∃ y, Exec W cyclePositionCode x y 8 ∧
      y.regs 0 = cyclePosition (x.regs 1) (x.regs 2) (x.regs 3) (x.regs 4) ∧
      y.regs 1 = x.regs 1 ∧ y.regs 2 = x.regs 2 ∧ y.regs 3 = x.regs 3 ∧
      y.regs 4 = x.regs 4 ∧ y.mem = x.mem := by
  have hmul : Fits W (x.regs 3 * x.regs 1) := hsum.of_le (by omega)
  have hadd : Fits W (x.regs 2 + x.regs 3 * x.regs 1) := hsum.of_le (by omega)
  have hpos : Fits W (x.regs 2 + x.regs 3 * x.regs 1 + x.regs 4) := hsum.of_le (by omega)
  have h1 : Fits W 1 := hmod.of_le (by omega)
  have hw : Fits W (x.regs 1 + 1) := hmod.of_le (by omega)
  have hw' : Fits W (x.regs 1 + (x.regs 1 + 1)) := hmod.of_le (by omega)
  have hout : Fits W ((x.regs 2 + x.regs 3 * x.regs 1 + x.regs 4 + 1) %
      (x.regs 1 + (x.regs 1 + 1))) := hsum.of_le (Nat.mod_le _ _)
  unfold cyclePositionCode
  wram_exec [hmul, hadd, hpos, h1, hsum, hw, hw', hout]
  wram_simp [cyclePosition]
  congr 1
  omega

end DesignPIR.Lib.Summaries
