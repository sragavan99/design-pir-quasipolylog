import DesignPIR.Lib.SummariesAlt.MaskedTableOracle

/-! Read a computed colex row on a unit target or the packed query. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM TreeClient SummariesAlt RamKit

/-- The row provider returns its coefficient base. A unit-target read keeps the
target ordinal outside the read bank, so it can feed more parent entries. -/
def selectorUnitRowLookupCode {r : ℕ} (bank : Fin 12 → Fin r)
    (row ordinal result : Fin r) : Code Basis.standard r :=
  .seq (.op (.copy (bank 1) row)) <|
  .seq (.op (.copy (bank 5) ordinal)) <|
    .seq (maskedTableUnitCode.rename bank) (.op (.copy result (bank 0)))

/-- Evaluate a computed row on the packed query at the caller's original address. -/
def selectorPackedRowLookupCode {r : ℕ} (bank : Fin 12 → Fin r)
    (row query len result : Fin r) : Code Basis.standard r :=
  .seq (.op (.copy (bank 1) row)) <|
  .seq (.op (.copy (bank 2) query)) <|
  .seq (.op (.copy (bank 3) len)) <|
    .seq (maskedTableDotCode.rename bank) (.op (.copy result (bank 0)))

/-- The lookup changes only the supplied bank and result slot and writes no memory. -/
def SelectorRowLookupFrame {r : ℕ} (bank : Fin 12 → Fin r) (result : Fin r) (x y : Data r) : Prop :=
  y.mem = x.mem ∧ ∀ k, k ≠ result → (∀ i, bank i ≠ k) → y.regs k = x.regs k

/-- A parent unit query reads exactly one coefficient from the supplied row. -/
theorem selector_unit_row_lookup_execBounded {r W L N : ℕ} {x : Data r}
    (bank : Fin 12 → Fin r) (hBank : bank.Injective) (row ordinal result : Fin r)
    (hOrdinal : ∀ j, bank j ≠ ordinal) (i : Fin N) (values : Bits N)
    (hi : x.regs ordinal = i.val)
    (hFit : Fits W (x.regs row + N)) (hBound : x.regs row + N ≤ L)
    (hRow : BitsAt (x.regs row) x.mem values) :
    ∃ y, ExecBounded W L (selectorUnitRowLookupCode bank row ordinal result) x y 5 ∧
      y.regs result = (values i).val ∧ SelectorRowLookupFrame bank result x y := by
  let a := x.set (bank 1) (x.regs row)
  let b := a.set (bank 5) (a.regs ordinal)
  have ha : ExecBounded (B := Basis.standard) W L (.op (.copy (bank 1) row)) x a 1 :=
    ExecBounded.copy
  have hb : ExecBounded (B := Basis.standard) W L (.op (.copy (bank 5) ordinal)) a b 1 :=
    ExecBounded.copy
  have hb1 : b.regs (bank 1) = x.regs row :=
    (Data.set_regs_of_ne (fun he => (by decide : (1 : Fin 12) ≠ 5) (hBank he)) _).trans
      (Data.set_regs_self ..)
  have hb5 : b.regs (bank 5) = i.val :=
    (Data.set_regs_self ..).trans ((Data.set_regs_of_ne (hOrdinal 1).symm _).trans hi)
  obtain ⟨c, hc, ⟨hcValue, hcMem, _⟩, hcOuter⟩ :=
    TreeMain.execBounded_rename_post (x := b) hBank
      (masked_table_unit_execBounded (x := b.comap bank) values i hb5
        (hb1.symm ▸ hFit) (hb1.symm ▸ hBound) (hb1.symm ▸ hRow))
  let y := c.set result (c.regs (bank 0))
  have hy : ExecBounded (B := Basis.standard) W L (.op (.copy result (bank 0))) c y 1 :=
    ExecBounded.copy
  refine ⟨y, ha.seq (hb.seq (hc.seq hy)), (Data.set_regs_self ..).trans hcValue, hcMem, ?_⟩
  intro k hk hkBank
  exact (Data.set_regs_of_ne hk _).trans ((hcOuter k hkBank).trans
    ((Data.set_regs_of_ne (hkBank 5).symm _).trans (Data.set_regs_of_ne (hkBank 1).symm _)))

/-- At the final packed query, the same row instead supplies the exact dot product. -/
theorem selector_packed_row_lookup_execBounded {r W L N : ℕ} {x : Data r}
    (bank : Fin 12 → Fin r) (hBank : bank.Injective) (row query len result : Fin r)
    (hQuery : ∀ j, bank j ≠ query) (hLen : ∀ j, bank j ≠ len)
    (values packed : Bits N) (hW : 0 < W) (hlen : x.regs len = N)
    (hFit : Fits W (x.regs row + N)) (hBound : x.regs row + N ≤ L)
    (hQueryFit : Fits W (x.regs query + (pack W packed).length))
    (hQueryBound : x.regs query + (pack W packed).length ≤ L)
    (hRow : BitsAt (x.regs row) x.mem values)
    (hPacked : Block.HoldsList (x.regs query) (pack W packed) x.mem) :
    ∃ y, ExecBounded W L (selectorPackedRowLookupCode bank row query len result) x y (15 * N + 9) ∧
      y.regs result = (∑ i : Fin N, packed i * values i).val ∧
      SelectorRowLookupFrame bank result x y := by
  let a := x.set (bank 1) (x.regs row)
  let b := a.set (bank 2) (a.regs query)
  let c := b.set (bank 3) (b.regs len)
  have ha : ExecBounded (B := Basis.standard) W L (.op (.copy (bank 1) row)) x a 1 :=
    ExecBounded.copy
  have hb : ExecBounded (B := Basis.standard) W L (.op (.copy (bank 2) query)) a b 1 :=
    ExecBounded.copy
  have hc : ExecBounded (B := Basis.standard) W L (.op (.copy (bank 3) len)) b c 1 :=
    ExecBounded.copy
  have hc1 : c.regs (bank 1) = x.regs row :=
    (Data.set_regs_of_ne (fun he => (by decide : (1 : Fin 12) ≠ 3) (hBank he)) _).trans
      ((Data.set_regs_of_ne (fun he => (by decide : (1 : Fin 12) ≠ 2) (hBank he)) _).trans
        (Data.set_regs_self ..))
  have hc2 : c.regs (bank 2) = x.regs query :=
    (Data.set_regs_of_ne (fun he => (by decide : (2 : Fin 12) ≠ 3) (hBank he)) _).trans
      ((Data.set_regs_self ..).trans (Data.set_regs_of_ne (hQuery 1).symm _))
  have hc3 : c.regs (bank 3) = N :=
    (Data.set_regs_self ..).trans ((Data.set_regs_of_ne (hLen 2).symm _).trans
      ((Data.set_regs_of_ne (hLen 1).symm _).trans hlen))
  obtain ⟨u, hu, ⟨huValue, huMem, _⟩, huOuter⟩ :=
    TreeMain.execBounded_rename_post (x := c) hBank
      (masked_table_dot_execBounded (x := c.comap bank) packed values hW hc3
        (hc1.symm ▸ hFit) (hc1.symm ▸ hBound) (hc2.symm ▸ hQueryFit) (hc2.symm ▸ hQueryBound)
        (hc1.symm ▸ hRow) (hc2.symm ▸ hPacked))
  let y := u.set result (u.regs (bank 0))
  have hy : ExecBounded (B := Basis.standard) W L (.op (.copy result (bank 0))) u y 1 :=
    ExecBounded.copy
  refine ⟨y, (ha.seq (hb.seq (hc.seq (hu.seq hy)))).mono (by omega),
    (Data.set_regs_self ..).trans huValue, huMem, ?_⟩
  intro k hk hkBank
  exact (Data.set_regs_of_ne hk _).trans ((huOuter k hkBank).trans
    ((Data.set_regs_of_ne (hkBank 3).symm _).trans ((Data.set_regs_of_ne (hkBank 2).symm _).trans
      (Data.set_regs_of_ne (hkBank 1).symm _))))

end DesignPIR.Lib.TreeServers
