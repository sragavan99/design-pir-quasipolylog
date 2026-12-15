import DesignPIR.Lib.RAddr.WideLoweringExpand
import DesignPIR.Lib.SummariesAlt.ReadNodeBounded

/-! Read a packed lowering row and recover its two-word masks. -/

namespace DesignPIR.Lib.RAddr

open Cslib.WordRAM Summaries

open private bound_readFields from DesignPIR.Lib.SummariesAlt.ReadNodeBounded

/-- The packed fields and cursors use the original bank. The current, next and
subset masks are pairs as in `wideLoweringExpandCode`. -/
def wideReadLoweringCode : Code Basis.standard 32 :=
  .seq (readFieldsCode packedLoweringFields) wideLoweringExpandCode

def wideReadLoweringTime (j : ℕ) : ℕ :=
  84 * (j + 1) + 38 * lagrangeWidth (j + 1) + 71

theorem wideReadLoweringCode_bounded {W L j step : ℕ} (x : Data 32)
    (hwidth : 2 * j + 3 ≤ W) (hamb : lagrangeWidth (j + 1) ≤ 2 * W)
    (hambFit : Fits W (lagrangeWidth (j + 1)))
    (hcurLo : Fits W (x.regs 3)) (hcurHi : Fits W (x.regs 22))
    (hsize : x.regs 5 = 2 * (j + 1) - 1 - step)
    (hbound : x.regs 6 = loweringNodeCount (j + 1) (2 * (j + 1) - 1 - step))
    (hambient : x.regs 16 = lagrangeWidth (j + 1))
    (h1 : x.regs 17 = 1) (hs : x.regs 18 = 2 * j + 1) (hn : x.regs 19 = 2 * j + 3)
    (hEnd : Fits W (x.regs 31 + 6 * (j + 1)))
    (hmem : ∀ i < 6 * (j + 1), Fits W (x.regs 30 + (x.regs 31 + i) / W) ∧
      Fits W (x.mem (x.regs 30 + (x.regs 31 + i) / W)))
    (haccess : ∀ i < 6 * (j + 1), x.regs 30 + (x.regs 31 + i) / W < L) :
    let current := twoWordValue W (x.regs 3) (x.regs 22)
    let result := decodeLoweringRow (fun p c => readField W (x.regs 30) p c x.mem) j step
      (x.regs 31) current
    ∃ y, ExecBounded W L wideReadLoweringCode x y (wideReadLoweringTime j) ∧
      y.regs 0 = result.isSome.toNat ∧
      (∀ row, result = some row → twoWordValue W (y.regs 1) (y.regs 20) = row.next ∧
        twoWordValue W (y.regs 2) (y.regs 21) = row.subset) ∧
      Fits W (y.regs 1) ∧ Fits W (y.regs 20) ∧ Fits W (y.regs 2) ∧ Fits W (y.regs 21) ∧
      y.regs 4 = readField W (x.regs 30) (x.regs 31) 1 x.mem ∧
      y.regs 9 = readField W (x.regs 30) (x.regs 31 + 1 + 2 * (2 * j + 1)) (2 * j + 3) x.mem ∧
      y.regs 30 = x.regs 30 ∧ y.regs 31 = x.regs 31 + 6 * (j + 1) ∧ y.mem = x.mem := by
  dsimp only
  have hW : 0 < W := by omega
  obtain ⟨a, ha, hpost, _, hcursor, hmemory⟩ :=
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
  have ha22 := hpost 22
  simp [readFields, packedLoweringFields, readOneField, fieldRegister, Data.set_regs, h1, hs, hn] at ha3 ha4 ha5 ha6 ha7 ha8 ha9 ha16 ha22 hcursor hmemory
  have ha9' : a.regs 9 =
      readField W (x.regs 30) (x.regs 31 + 1 + 2 * (2 * j + 1)) (2 * j + 3) x.mem := by
    rw [show x.regs 31 + 1 + 2 * (2 * j + 1) =
      x.regs 31 + 1 + (2 * j + 1) + (2 * j + 1) by omega]
    exact ha9
  have hcursor' : a.regs 31 = x.regs 31 + 6 * (j + 1) := by omega
  have ha7Fit : Fits W (a.regs 7) := by
    rw [ha7]
    exact (readField_lt _ _ _ _ _).trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have ha8Fit : Fits W (a.regs 8) := by
    rw [ha8]
    exact (readField_lt _ _ _ _ _).trans_le (Nat.pow_le_pow_right two_pos (by omega))
  obtain ⟨y, hy, hy0, hyrow, hy1, hy20, hy2, hy21, hym⟩ :=
    wideLoweringExpandCode_exec a hW (by rwa [ha16, hambient]) (by rwa [ha16, hambient])
      (by rwa [ha3]) (by rwa [ha22]) ha7Fit ha8Fit
  rw [ha3, ha22, ha16, hambient, ha4, ha5, hsize, ha6, hbound, ha7, ha8, ha9',
    ← decodeLoweringRow_eq_loweringFieldsResult (fun p c => readField W (x.regs 30) p c x.mem)] at hy0 hyrow
  have hcost : readFieldsCost W packedLoweringFields x = 84 * (j + 1) + 25 := by
    simp [readFieldsCost, packedLoweringFields, readOneField, fieldRegister, Data.set_regs, h1, hs, hn]
    omega
  have hlen : (packedLoweringFields.map fun f => x.regs (fieldRegister f.2)).sum = 6 * (j + 1) := by
    simp [packedLoweringFields, fieldRegister, h1, hs, hn]
    omega
  have hwidths : ∀ f ∈ packedLoweringFields, ∀ g ∈ packedLoweringFields, f.1 ≠ g.2 := by
    intro f hf g hg
    simp only [packedLoweringFields, List.mem_cons, List.not_mem_nil, or_false] at hf hg
    rcases hf with rfl | rfl | rfl | rfl <;> rcases hg with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨steps, hsteps, hexec⟩ := ha
  obtain ⟨hfields, hbase, _⟩ := bound_readFields packedLoweringFields hexec hwidths (by rwa [hlen])
  refine ⟨y, ?_, hy0, hyrow, hy1, hy20, hy2, hy21, ?_, ?_, ?_, ?_, hym.trans hmemory⟩
  · have hread : ExecBounded W L (readFieldsCode packedLoweringFields) x a (84 * (j + 1) + 25) :=
      ⟨steps, hsteps.trans_eq hcost, hfields⟩
    have hexpand : ExecBounded W L wideLoweringExpandCode a y (38 * a.regs 16 + 46) :=
      ExecBounded.of_execWithin_regOnly wideLoweringExpandCode_isRegOnly hy
    rw [ha16, hambient] at hexpand
    unfold wideReadLoweringCode wideReadLoweringTime
    exact (hread.seq hexpand).mono (by omega)
  · exact (hy.regs_eq (by decide)).trans ha4
  · exact (hy.regs_eq (by decide)).trans ha9'
  · exact (hy.regs_eq (by decide)).trans hbase
  · exact (hy.regs_eq (by decide)).trans hcursor'

end DesignPIR.Lib.RAddr
