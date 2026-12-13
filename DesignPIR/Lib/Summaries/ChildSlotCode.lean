import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! The loop body that checks one tagged child position and updates its bit mask. -/

namespace DesignPIR.Lib.Summaries

open Cslib.WordRAM

/-- State for the left-to-right scan of a padded child answer set. `previous` is the last
positive, one-based position and `ended` says that a zero slot has been seen. -/
structure ChildSlotState where
  valid : Bool
  ended : Bool
  previous : ℕ
  mask : ℕ

/-- A positive position must be in range, increasing, and precede all padding. -/
def checkChildSlot (bound slot : ℕ) (s : ChildSlotState) : ChildSlotState :=
  if slot = 0 then { s with ended := true }
  else if s.ended then { s with valid := false }
  else if s.previous < slot then
    if bound < slot then { s with valid := false }
    else { s with previous := slot, mask := s.mask ||| (1 <<< (slot - 1)) }
  else { s with valid := false }

private def childSlotAcceptCode : Code Basis.standard 9 :=
  .seq (.op (Op.bin .sub 8 4 7)) <|
  .seq (.op (Op.bin .shiftLeft 8 7 8)) <|
  .seq (.op (Op.bin .or 3 3 8)) (.op (.copy 2 4))

/-- Registers `0`–`3` hold validity, padding status, previous position and mask.
`4` holds the incoming slot, `5` the position upper bound, `6` zero and `7` one.
Register `8` is scratch. -/
def childSlotStepCode : Code Basis.standard 9 :=
  let reject := .op (.const 0 0)
  .branch (.eq 4 6) (.op (.const 1 1)) <|
  .branch (.eq 1 6)
    (.branch (.lt 2 4) (.branch (.lt 5 4) reject childSlotAcceptCode) reject) reject

/-- Validation and mask insertion take at most ten instructions per slot. -/
theorem childSlotStepCode_exec {W : ℕ} (hW : 0 < W) (x : Data 9) (s : ChildSlotState)
    (hvalid : x.regs 0 = s.valid.toNat) (hended : x.regs 1 = s.ended.toNat)
    (hprev : x.regs 2 = s.previous) (hmask : x.regs 3 = s.mask)
    (hzero : x.regs 6 = 0) (hone : x.regs 7 = 1)
    (hbound : x.regs 5 ≤ W) (hmaskFit : Fits W s.mask) (hslotFit : Fits W (x.regs 4)) :
    let t := checkChildSlot (x.regs 5) (x.regs 4) s
    ∃ y, ExecWithin W childSlotStepCode x y 10 ∧
      y.regs 0 = t.valid.toNat ∧ y.regs 1 = t.ended.toNat ∧
      y.regs 2 = t.previous ∧ y.regs 3 = t.mask ∧
      y.regs 4 = x.regs 4 ∧ y.regs 5 = x.regs 5 ∧ y.regs 6 = 0 ∧ y.regs 7 = 1 ∧ y.mem = x.mem := by
  have h0 : Fits W 0 := Nat.two_pow_pos _
  have h1 : Fits W 1 := Nat.one_lt_two_pow (by omega)
  by_cases hslotZero : x.regs 4 = 0
  · unfold childSlotStepCode
    wram_exec [hzero, hslotZero, h1]
    wram_simp [checkChildSlot, hslotZero, hvalid, hprev, hmask, hzero, hone]
    simp [*]
  · cases hend : s.ended with
    | true =>
      unfold childSlotStepCode
      wram_exec [hzero, hslotZero, hended, hend, h0]
      wram_simp [checkChildSlot, hslotZero, hend, hprev, hmask, hzero, hone]
      simp [*]
    | false =>
      by_cases hinc : s.previous < x.regs 4
      · by_cases hlimit : x.regs 5 < x.regs 4
        · unfold childSlotStepCode
          wram_exec [hzero, hslotZero, hended, hend, hprev, hinc, hlimit, h0]
          wram_simp [checkChildSlot, hslotZero, hend, hinc, hlimit, hprev, hmask, hzero, hone]
          simp [*]
        · have hsub : Fits W (x.regs 4 - 1) := hslotFit.of_le (Nat.sub_le _ _)
          have hsingle : Fits W (1 <<< (x.regs 4 - 1)) := by
            rw [Fits, Nat.shiftLeft_eq, one_mul]
            exact Nat.pow_lt_pow_right (by decide) (by omega)
          have hor : Fits W (s.mask ||| (1 <<< (x.regs 4 - 1))) :=
            Nat.or_lt_two_pow hmaskFit hsingle
          unfold childSlotStepCode childSlotAcceptCode
          wram_exec [hzero, hone, hslotZero, hended, hend, hprev, hinc, hlimit, hmask, hsub, hsingle, hor]
          wram_simp [checkChildSlot, hslotZero, hend, hinc, hlimit, hvalid, hzero, hone, hmask]
          simp [*]
      · unfold childSlotStepCode
        wram_exec [hzero, hslotZero, hended, hend, hprev, hinc, h0]
        wram_simp [checkChildSlot, hslotZero, hend, hinc, hprev, hmask, hzero, hone]
        simp [*]

end DesignPIR.Lib.Summaries
