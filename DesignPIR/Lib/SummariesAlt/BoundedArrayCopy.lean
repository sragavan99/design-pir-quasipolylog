import CslibFrontier.Computability.WordRAM.Copy
import DesignPIR.Lib.TreeMain.BoundedCalls

/-! An address-frontier certificate for the native array-copy program. -/

namespace Cslib.WordRAM.ArrayCopy

/-- A native copy between disjoint or identical windows reads and writes below
their common address frontier. Its result and step allowance match the original
copy theorem. -/
theorem exec_of_separated_or_eq_bounded {W L : ℕ} (x : Data 7) (hOne : Fits W 1)
    (hSrcFits : Fits W (x.regs src + x.regs len))
    (hDstFits : Fits W (x.regs dst + x.regs len))
    (hDisjoint : x.regs src + x.regs len ≤ x.regs dst ∨
      x.regs dst + x.regs len ≤ x.regs src ∨ x.regs src = x.regs dst)
    (hSrcBelow : x.regs src + x.regs len ≤ L)
    (hDstBelow : x.regs dst + x.regs len ≤ L) :
    ∃ y, ExecBounded W L program x y (7 * x.regs len + 4) ∧
      y.mem = copyPrefix x.mem (x.regs src) (x.regs dst) (x.regs len) ∧
      y.regs src = x.regs src ∧ y.regs dst = x.regs dst ∧ y.regs len = x.regs len := by
  let invariant (_ : ℕ) (y : Data 7) : Prop :=
    y.regs src = x.regs src ∧ y.regs dst = x.regs dst ∧
      y.regs len = x.regs len ∧ y.regs one = 1
  have step (y : Data 7) (hy : invariant (y.regs idx) y) (hi : y.regs idx < x.regs len) :
      ∃ z, ExecBounded W L body y z 5 ∧ invariant (y.regs idx + 1) z ∧
        z.regs idx = y.regs idx + 1 := by
    obtain ⟨hs, hd, hn, ho⟩ := hy
    have srcFits : Fits W (y.regs src + y.regs idx) := hSrcFits.of_le (by omega)
    have dstFits : Fits W (y.regs dst + y.regs idx) := hDstFits.of_le (by omega)
    have incFits : Fits W (y.regs idx + 1) := hSrcFits.of_le (by omega)
    have srcBelow : y.regs src + y.regs idx < L := by omega
    have dstBelow : y.regs dst + y.regs idx < L := by omega
    let a := y.set addr (y.regs src + y.regs idx)
    let b := a.set value (a.mem (a.regs addr))
    let c := b.set addr (b.regs dst + b.regs idx)
    let d := c.write (c.regs addr) (c.regs value)
    let z := d.set idx (d.regs idx + d.regs one)
    have first : ExecBounded (B := Basis.standard) W L (.op (.bin .add addr src idx)) y a 1 :=
      ExecBounded.bin srcFits
    have read : ExecBounded (B := Basis.standard) W L (.op (.load value addr)) a b 1 :=
      ExecBounded.load (by simpa [a] using srcBelow)
    have second : ExecBounded (B := Basis.standard) W L (.op (.bin .add addr dst idx)) b c 1 := by
      apply ExecBounded.bin
      simpa +decide [BinOp.eval, b, a, Data.set, addr, value, dst, idx] using dstFits
    have write : ExecBounded (B := Basis.standard) W L (.op (.store addr value)) c d 1 :=
      ExecBounded.store (by simpa +decide [c, b, a, Data.set, addr, value, dst, idx] using dstBelow)
    have increment : ExecBounded (B := Basis.standard) W L (.op (.bin .add idx idx one)) d z 1 := by
      apply ExecBounded.bin
      simpa +decide [BinOp.eval, d, c, b, a, Data.set, addr, value, idx, one, ho] using incFits
    refine ⟨z, first.seq (read.seq (second.seq (write.seq increment))), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simpa +decide [z, d, c, b, a, Data.set, src, addr, value, idx] using hs
    · simpa +decide [z, d, c, b, a, Data.set, dst, addr, value, idx] using hd
    · simpa +decide [z, d, c, b, a, Data.set, len, addr, value, idx] using hn
    · simpa +decide [z, d, c, b, a, Data.set, one, addr, value, idx] using ho
    · simp +decide [z, d, c, b, a, Data.set, addr, value, idx, one, ho]
  let initialized := (x.set idx 0).set one 1
  have hi : initialized.regs idx = 0 := by simp +decide [initialized, idx, one]
  have hInv : invariant (initialized.regs idx) initialized := by
    simp +decide [invariant, initialized]
  obtain ⟨b, hb, _, _⟩ := DesignPIR.Lib.TreeMain.execBounded_loop_count
    (index := idx) (limit := len) invariant (fun _ hy => hy.2.2.1) step (by omega) hInv
  have hInitIndex : ExecBounded (B := Basis.standard) W L (.op (.const idx 0)) x (x.set idx 0) 1 :=
    ExecBounded.const (fits_zero W)
  have hInitOne : ExecBounded (B := Basis.standard) W L (.op (.const one 1)) (x.set idx 0) initialized 1 :=
    ExecBounded.const hOne
  have hCopy : ExecBounded W L program x b (7 * x.regs len + 4) := by
    unfold program
    exact (hInitIndex.seq (hInitOne.seq hb)).mono (by rw [hi]; omega)
  obtain ⟨y, hy, hMem, hs, hd, hn⟩ := exec_of_separated_or_eq x hOne hSrcFits hDstFits hDisjoint
  obtain ⟨steps, hSteps, hBounded⟩ := hCopy
  obtain ⟨_, _, hOrdinary⟩ := hy
  exact ⟨y, ⟨steps, hSteps, (hBounded.toExec.unique hOrdinary).1 ▸ hBounded⟩, hMem, hs, hd, hn⟩

end Cslib.WordRAM.ArrayCopy
