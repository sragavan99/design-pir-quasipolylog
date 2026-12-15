import DesignPIR.Lib.SummariesAlt.SelectorRowWriter
import DesignPIR.Lib.SummariesAlt.TerminalTermMasks

/-! Select the current term's contiguous mask row within a wide selector writer. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM RamKit Tables Summaries SummariesAlt

/-- Select one term's factor-mask row at a runtime ordinal. Both operations
target the term bank, so the outer writer registers stay available. -/
def selectTermMaskRowCode {r : ℕ} (base stride index dest : Fin r) : Code Basis.standard r :=
  .seq (.op (.bin .mul dest index stride)) (.op (.bin .add dest base dest))

private theorem term_row_bin {r W L : ℕ} {x : Data r} {op : BinOp} {d a b : Fin r} {v : ℕ}
    (he : op.eval (x.regs a) (x.regs b) = v) (hf : Fits W v) :
    ExecBounded W L (.op (.bin op d a b)) x (x.set d v) 1 := by
  have h := ExecBounded.bin (d := d) (L := L) (he.symm ▸ hf)
  rw [he] at h
  exact h

theorem select_term_mask_row_execBounded {r W L base stride : ℕ} {x : Data r}
    (baseReg strideReg index dest : Fin r) (hSep : baseReg ≠ dest) (i : ℕ)
    (hbase : x.regs baseReg = base) (hstride : x.regs strideReg = stride)
    (hIndex : x.regs index = i) (hf : Fits W (base + i * stride)) :
    ∃ y, ExecBounded W L (selectTermMaskRowCode baseReg strideReg index dest) x y 2 ∧
      y = x.set dest (base + i * stride) := by
  let a := x.set dest (i * stride)
  let y := a.set dest (base + i * stride)
  have ha : ExecBounded W L (.op (.bin .mul dest index strideReg)) x a 1 :=
    term_row_bin (by simp [BinOp.eval, hstride, hIndex]) (hf.of_le (Nat.le_add_left _ _))
  have hy : ExecBounded W L (.op (.bin .add dest baseReg dest)) a y 1 :=
    term_row_bin (by rw [BinOp.eval, Data.set_regs_self, Data.set_regs_of_ne hSep, hbase]) hf
  exact ⟨y, ha.seq hy, by simp [y, a, Data.set, Function.update_idem]⟩

/-- Address the selected mask row before entering the term's nested evaluator. -/
def selectorTermFromMaskRowsCode {r : ℕ} (bank : Fin 56 → Fin r)
    (masks stride source : Fin r) (term : Code Basis.standard r) : Code Basis.standard r :=
  .seq (selectTermMaskRowCode masks stride (bank 25) source) term

/-- Adapt a term evaluator with an explicit mask-row pointer to the outer
writer's ordinal. Only the new term-local source register is changed before the call. -/
theorem selector_term_from_mask_rows_callback {r W L j C src workspace span cost maskBase : ℕ}
    (bank : Fin 56 → Fin r) (masks stride source : Fin r)
    (tower : Legacy.Statements.lem_tower) (answer : Finset (Fin (lagrangeWidth j)))
    (term : Code Basis.standard r) (origin : Data r)
    (rows : Fin (terminalMatchingTermCount j answer) → Fin C → StageField j)
    (ready : Data r → Prop)
    (hMasksSep : masks ≠ source) (hSourceSep : ∀ k, bank k ≠ source)
    (hArgs : ∀ x, ready x → x.regs masks = maskBase ∧ x.regs stride = 2 ^ j ∧
      Block.HoldsList maskBase (terminalTermMaskWords j answer) x.mem)
    (hFit : Fits W (maskBase + terminalMatchingTermCount j answer * 2 ^ j))
    (hTerm : ∀ (x : Data r) (i : Fin (terminalMatchingTermCount j answer)), ready x →
      (∀ k, SelectorWriterRegister k → x.regs (bank k) = origin.regs (bank k)) →
      x.regs (bank 25) = i.val →
      let y := x.set source (maskBase + i.val * 2 ^ j)
      Block.HoldsList (y.regs source)
        (List.ofFn fun a : Fin (2 ^ j) =>
          finsetPositionMask ((terminalTermFactorEquiv tower (terminalMatchingTermEquiv j answer i) a).val))
        y.mem →
      ∃ z, ExecBounded W L term y z cost ∧
        (∀ t : Fin C, z.mem (src + t) = stageWord j (rows i t)) ∧
        FrameWords y z workspace span ∧ ready z ∧
        (∀ k, SelectorWriterRegister k → z.regs (bank k) = y.regs (bank k)) ∧
        z.regs (bank 25) = y.regs (bank 25)) :
    WideSelectorTermCallback bank W L src workspace span (cost + 2) rows ready origin
      (selectorTermFromMaskRowsCode bank masks stride source term) := by
  intro x i hi hr hk
  obtain ⟨hm, hs, hbuf⟩ := hArgs x hr
  obtain ⟨y, hy, rfl⟩ := select_term_mask_row_execBounded masks stride (bank 25) source
    hMasksSep i.val hm hs hi (hFit.of_le (Nat.add_le_add_left (Nat.mul_le_mul_right _ i.isLt.le) _))
  have hrow := terminal_term_masks_row_at tower answer hbuf i
  obtain ⟨z, hz, hzRow, hzFrame, hzReady, hzKeep, hzIndex⟩ :=
    hTerm x i hr hk hi (by simpa only [Data.set_regs_self, Data.set_mem] using hrow)
  refine ⟨z, (hy.seq hz).mono (by omega), hzRow, hzFrame, hzReady, ?_, ?_⟩
  · intro k hkeep
    exact (hzKeep k hkeep).trans (Data.set_regs_of_ne (hSourceSep k) _)
  · exact hzIndex.trans (Data.set_regs_of_ne (hSourceSep 25) _)

end DesignPIR.Lib.TreeServers
