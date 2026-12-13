import DesignPIR.Lib.Summaries.ReadFields
import DesignPIR.Lib.Summaries.LoweringCheck

/-! Read and check the basis index and interpolation nodes of a packed stage label. -/

namespace DesignPIR.Lib.Summaries

open Cslib.WordRAM
open scoped Classical

/-- The last three words of a decoded label's header. -/
structure DecodedNodeSuffix where
  basisIndex : ℕ
  leftPoint : ℕ
  rightPoint : ℕ

/-- Parse the fields after the last scheduled lowering row. -/
def decodeNodeSuffix (read : TraceFieldReader) (j start : ℕ) : Option DecodedNodeSuffix :=
  let i := read start (j + 4)
  let left := read (start + (j + 4)) (2 * j + 4)
  let right := read (start + (j + 4) + (2 * j + 4)) (2 * j + 4)
  if i < stageFieldDegree (j + 1) ∧ left < childNodeCount j ∧ right < childNodeCount j then
    some ⟨i, left, right⟩
  else none

def nodeSuffixFields : List FieldRegisters := [(0, 17), (1, 18), (2, 18)]
private def nodeSuffixTests : List (Cond 32 × Bool) := [(.lt 0 10, true), (.lt 1 11, true), (.lt 2 11, true)]

/-- The packed base and cursor are registers `30` and `31`. Basis and point widths
are `17` and `18`, and basis and point bounds are `10` and `11`.
Registers `0`–`2` receive the fields and `3` receives validity. -/
def readNodeSuffixCode : Code Basis.standard 32 :=
  .seq (readFieldsCode nodeSuffixFields) (registerTestsCode 3 nodeSuffixTests)

theorem nodeSuffixFit {W j : ℕ} (x : Data 32)
    (hwidth : 2 * j + 4 ≤ W) (hi : x.regs 17 = j + 4) (hp : x.regs 18 = 2 * j + 4)
    (hEnd : Fits W (x.regs 31 + (5 * j + 12)))
    (hmem : ∀ i < 5 * j + 12, Fits W (x.regs 30 + (x.regs 31 + i) / W) ∧
      Fits W (x.mem (x.regs 30 + (x.regs 31 + i) / W))) :
    ReadFieldsFit W nodeSuffixFields x := by
  simp [nodeSuffixFields, ReadFieldsFit, readOneField, fieldRegister, Data.set_regs, hi, hp]
  refine ⟨by omega, hEnd.of_le (by omega), ?_, hwidth, hEnd.of_le (by omega), ?_,
    hwidth, hEnd.of_le (by omega), ?_⟩
  · intro i hi
    exact hmem i (by omega)
  · intro i hi
    simpa only [Nat.add_assoc] using hmem (j + 4 + i) (by omega)
  · intro i hi
    simpa only [Nat.add_assoc] using hmem (j + 4 + (2 * j + 4) + i) (by omega)

/-- The suffix validation preserves the input and uses a logical-length allowance. -/
theorem readNodeSuffixCode_exec {W j : ℕ} (x : Data 32)
    (hwidth : 2 * j + 4 ≤ W) (hi : x.regs 17 = j + 4) (hp : x.regs 18 = 2 * j + 4)
    (hdeg : x.regs 10 = stageFieldDegree (j + 1)) (hcount : x.regs 11 = childNodeCount j)
    (hEnd : Fits W (x.regs 31 + (5 * j + 12)))
    (hmem : ∀ i < 5 * j + 12, Fits W (x.regs 30 + (x.regs 31 + i) / W) ∧
      Fits W (x.mem (x.regs 30 + (x.regs 31 + i) / W))) :
    let result := decodeNodeSuffix (fun p c => readField W (x.regs 30) p c x.mem) j (x.regs 31)
    ∃ y, ExecWithin W readNodeSuffixCode x y (14 * (5 * j + 12) + 26) ∧
      y.regs 3 = result.isSome.toNat ∧
      (∀ row, result = some row → y.regs 0 = row.basisIndex ∧ y.regs 1 = row.leftPoint ∧ y.regs 2 = row.rightPoint) ∧
      y.regs 30 = x.regs 30 ∧ y.regs 31 = x.regs 31 + (5 * j + 12) ∧ y.mem = x.mem := by
  have hW : 0 < W := by omega
  obtain ⟨a, ha, hregs, hbase, hstart, hmemory⟩ := readFieldsCode_exec hW nodeSuffixFields x x
    ⟨fun _ => rfl, rfl, rfl, rfl⟩ (nodeSuffixFit x hwidth hi hp hEnd hmem)
  have ha0 := hregs 0
  have ha1 := hregs 1
  have ha2 := hregs 2
  have ha10 := hregs 10
  have ha11 := hregs 11
  simp [readFields, readOneField, nodeSuffixFields, fieldRegister, Data.set_regs, hi, hp]
    at ha0 ha1 ha2 ha10 ha11 hbase hstart hmemory
  have hcost : readFieldsCost W nodeSuffixFields x = 14 * (5 * j + 12) + 19 := by
    simp [readFieldsCost, readOneField, nodeSuffixFields, fieldRegister, Data.set_regs, hi, hp]
    omega
  let flag := if RegisterTestsHold a nodeSuffixTests then 1 else 0
  let y := a.set 3 flag
  have htests : ExecWithin W (registerTestsCode 3 nodeSuffixTests) a y 7 :=
    registerTestsCode_exec hW 3 a nodeSuffixTests
  refine ⟨y, ?_, ?_, ?_, ?_, ?_, hmemory⟩
  · have he := ha.seq htests
    rw [hcost] at he
    exact he
  · simp [y, flag, Data.set_regs, nodeSuffixTests, RegisterTestsHold, RegisterTestHolds,
      Cond.Holds, ha0, ha1, ha2, ha10, ha11, hdeg, hcount, decodeNodeSuffix]
    split <;> rfl
  · intro row hrow
    simp only [decodeNodeSuffix] at hrow
    split at hrow
    · cases hrow
      simp [y, Data.set_regs, ha0, ha1, ha2]
    · contradiction
  · simpa [y, Data.set_regs] using hbase
  · have he : a.regs 31 = x.regs 31 + (5 * j + 12) := by omega
    simpa [y, Data.set_regs] using he

end DesignPIR.Lib.Summaries
