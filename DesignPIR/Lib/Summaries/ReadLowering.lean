import DesignPIR.Lib.Summaries.ReadFields
import DesignPIR.Lib.Summaries.LoweringExpand

/-! Extract, expand, and validate one packed lowering row. -/

namespace DesignPIR.Lib.Summaries

open Cslib.WordRAM

def packedLoweringFields : List FieldRegisters :=
  [(4, 17), (7, 18), (8, 18), (9, 19)]

private def packedLoweringBank : Fin 23 → Fin 32 := fieldRegister

private theorem packedLoweringBank_inj : packedLoweringBank.Injective := by decide

/-- Base and bit offset use registers `30` and `31`. Registers `17`–`19` contain
the three field widths. Register `3` holds the current mask, `5` the required set size,
`6` the node bound, and `16` the ambient width. The routine sets validity (`0`),
next and subset masks (`1` and `2`), keep flag (`4`), and node index (`9`). -/
def readLoweringCode : Code Basis.standard 32 :=
  .seq (readFieldsCode packedLoweringFields) (loweringExpandCode.rename packedLoweringBank)

theorem packedLoweringFields_fit {W j : ℕ} (x : Data 32)
    (hwidth : 2 * j + 3 ≤ W)
    (h1 : x.regs 17 = 1) (hs : x.regs 18 = 2 * j + 1) (hn : x.regs 19 = 2 * j + 3)
    (hEnd : Fits W (x.regs 31 + 6 * (j + 1)))
    (hmem : ∀ i < 6 * (j + 1), Fits W (x.regs 30 + (x.regs 31 + i) / W) ∧
      Fits W (x.mem (x.regs 30 + (x.regs 31 + i) / W))) :
    ReadFieldsFit W packedLoweringFields x := by
  simp [packedLoweringFields, ReadFieldsFit, readOneField, fieldRegister, Data.set_regs, h1, hs, hn]
  refine ⟨by omega, hEnd.of_le (by omega), ?_, by omega, hEnd.of_le (by omega), ?_,
    by omega, hEnd.of_le (by omega), ?_, hwidth, hEnd.of_le (by omega), ?_⟩
  · simpa using hmem 0 (by omega)
  · intro i hi
    simpa only [Nat.add_assoc] using hmem (1 + i) (by omega)
  · intro i hi
    simpa only [Nat.add_assoc] using hmem (1 + (2 * j + 1) + i) (by omega)
  · intro i hi
    simpa only [Nat.add_assoc] using hmem (1 + (2 * j + 1) + (2 * j + 1) + i) (by omega)

/-- One packed row takes `84 * (j + 1) + 24 * lagrangeWidth (j + 1) + 59`
instructions. The cursor is advanced even for an invalid row. -/
theorem readLoweringCode_exec {W j step : ℕ} (x : Data 32)
    (hwidth : 2 * j + 3 ≤ W) (hamb : lagrangeWidth (j + 1) ≤ W)
    (hcurrent : Fits W (x.regs 3))
    (hsize : x.regs 5 = 2 * (j + 1) - 1 - step)
    (hbound : x.regs 6 = loweringNodeCount (j + 1) (2 * (j + 1) - 1 - step))
    (hambient : x.regs 16 = lagrangeWidth (j + 1))
    (h1 : x.regs 17 = 1) (hs : x.regs 18 = 2 * j + 1) (hn : x.regs 19 = 2 * j + 3)
    (hEnd : Fits W (x.regs 31 + 6 * (j + 1)))
    (hmem : ∀ i < 6 * (j + 1), Fits W (x.regs 30 + (x.regs 31 + i) / W) ∧
      Fits W (x.mem (x.regs 30 + (x.regs 31 + i) / W))) :
    let result := decodeLoweringRow (fun p c => readField W (x.regs 30) p c x.mem) j step
      (x.regs 31) (x.regs 3)
    ∃ y, ExecWithin W readLoweringCode x y
        (84 * (j + 1) + 24 * lagrangeWidth (j + 1) + 59) ∧
      y.regs 0 = result.isSome.toNat ∧
      (∀ row, result = some row → y.regs 1 = row.next ∧ y.regs 2 = row.subset) ∧
      y.regs 3 = x.regs 3 ∧ y.regs 5 = x.regs 5 ∧ y.regs 6 = x.regs 6 ∧ y.regs 16 = x.regs 16 ∧
      y.regs 4 = readField W (x.regs 30) (x.regs 31) 1 x.mem ∧
      y.regs 9 = readField W (x.regs 30) (x.regs 31 + 1 + 2 * (2 * j + 1)) (2 * j + 3) x.mem ∧
      y.regs 30 = x.regs 30 ∧ y.regs 31 = x.regs 31 + 6 * (j + 1) ∧ y.mem = x.mem ∧
      (x.regs 3 < 2 ^ lagrangeWidth (j + 1) → y.regs 1 < 2 ^ lagrangeWidth (j + 1)) := by
  have hW : 0 < W := by omega
  obtain ⟨a, ha, hpost, hbase, hcursor, hmemory⟩ :=
    readFieldsCode_exec hW packedLoweringFields x x ⟨fun _ => rfl, rfl, rfl, rfl⟩
      (packedLoweringFields_fit x hwidth h1 hs hn hEnd hmem)
  have ha3 := hpost 3
  have ha4 := hpost 4
  have ha5 := hpost 5
  have ha6 := hpost 6
  have ha7 := hpost 7
  have ha8 := hpost 8
  have ha9 := hpost 9
  have ha16 := hpost 16
  simp [readFields, packedLoweringFields, readOneField, fieldRegister, Data.set_regs, h1, hs, hn] at ha3 ha4 ha5 ha6 ha7 ha8 ha9 ha16 hbase hcursor hmemory
  have ha9' : a.regs 9 =
      readField W (x.regs 30) (x.regs 31 + 1 + 2 * (2 * j + 1)) (2 * j + 3) x.mem := by
    rw [show x.regs 31 + 1 + 2 * (2 * j + 1) =
      x.regs 31 + 1 + (2 * j + 1) + (2 * j + 1) by omega]
    exact ha9
  have hcursor' : a.regs 31 = x.regs 31 + 6 * (j + 1) := by omega
  have haWidth : a.regs 16 ≤ W := by rwa [ha16, hambient]
  have haWidthFit : Fits W (a.regs 16) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos haWidth)
  have ha7Fit : Fits W (a.regs 7) := by
    rw [ha7]
    exact (readField_lt _ _ _ _ _).trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have ha8Fit : Fits W (a.regs 8) := by
    rw [ha8]
    exact (readField_lt _ _ _ _ _).trans_le (Nat.pow_le_pow_right two_pos (by omega))
  obtain ⟨b, hb, hrow, hframe⟩ := ExecWithin.rename_post packedLoweringBank_inj
    (loweringExpandCode_exec hW (a.comap packedLoweringBank) haWidth haWidthFit
      (by change Fits W (a.regs 3); rwa [ha3]) ha7Fit ha8Fit)
  have hresult : loweringFieldsResult (a.regs 3) (a.regs 16) (a.regs 4) (a.regs 5)
      (a.regs 6) (a.regs 7) (a.regs 8) (a.regs 9) =
      decodeLoweringRow (fun p c => readField W (x.regs 30) p c x.mem) j step (x.regs 31) (x.regs 3) := by
    rw [decodeLoweringRow_eq_loweringFieldsResult]
    rw [ha3, ha16, hambient, ha4, ha5, hsize, ha6, hbound, ha7, ha8, ha9']
  obtain ⟨hb0, hbrow, hb3, hb4, hb5, hb6, _, _, hb9, hb16, hbm, hblimit⟩ := hrow
  change b.regs 0 = (loweringFieldsResult (a.regs 3) (a.regs 16) (a.regs 4) (a.regs 5)
    (a.regs 6) (a.regs 7) (a.regs 8) (a.regs 9)).isSome.toNat at hb0
  change ∀ row, loweringFieldsResult (a.regs 3) (a.regs 16) (a.regs 4) (a.regs 5)
    (a.regs 6) (a.regs 7) (a.regs 8) (a.regs 9) = some row →
      b.regs 1 = row.next ∧ b.regs 2 = row.subset at hbrow
  rw [hresult] at hb0 hbrow
  have hcost : readFieldsCost W packedLoweringFields x = 84 * (j + 1) + 25 := by
    simp [readFieldsCost, packedLoweringFields, readOneField, fieldRegister, Data.set_regs, h1, hs, hn]
    omega
  refine ⟨b, ?_, hb0, hbrow, hb3.trans ha3, hb5.trans ha5, hb6.trans ha6, hb16.trans ha16, hb4.trans ha4,
    hb9.trans ha9', (hframe 30 (by decide)).trans hbase, (hframe 31 (by decide)).trans hcursor',
    hbm.trans hmemory, ?_⟩
  · unfold readLoweringCode
    refine (ha.seq hb).mono ?_
    change readFieldsCost W packedLoweringFields x + (24 * a.regs 16 + 34) ≤ _
    rw [hcost, ha16, hambient]
    omega
  · change (a.regs 3 < 2 ^ a.regs 16 → b.regs 1 < 2 ^ a.regs 16) at hblimit
    rwa [ha3, ha16, hambient] at hblimit

end DesignPIR.Lib.Summaries
