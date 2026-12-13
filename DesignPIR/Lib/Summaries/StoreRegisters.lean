import CslibFrontier.Computability.WordRAM.ListArray

/-! Store the contents of a fixed list of registers in consecutive words. -/

namespace DesignPIR.Lib.Summaries

open Cslib.WordRAM

/-- Write the source registers to memory and advance the pointer after each word.
The one register contains `1`. -/
def storeRegistersCode {r : ℕ} (cursor one : Fin r) : List (Fin r) → Code Basis.standard r
  | [] => .op (.copy one one)
  | src :: rest =>
    .seq (.op (.store cursor src)) <|
    .seq (.op (Op.bin .add cursor cursor one)) (storeRegistersCode cursor one rest)

/-- Consecutive stores represent the source values in order, preserving all other memory
and every register except the cursor. -/
theorem storeRegistersCode_exec {r W : ℕ} (cursor one : Fin r) (sources : List (Fin r)) (x : Data r)
    (hne : one ≠ cursor) (hone : x.regs one = 1)
    (hsources : ∀ src ∈ sources, src ≠ cursor)
    (hEnd : Fits W (x.regs cursor + sources.length)) :
    ∃ y, Exec W (storeRegistersCode cursor one sources) x y (2 * sources.length + 1) ∧
      y.regs cursor = x.regs cursor + sources.length ∧
      (∀ i, i ≠ cursor → y.regs i = x.regs i) ∧
      Block.HoldsList (x.regs cursor) (sources.map x.regs) y.mem ∧
      ∀ address, address < x.regs cursor ∨ x.regs cursor + sources.length ≤ address →
        y.mem address = x.mem address := by
  induction sources generalizing x with
  | nil =>
    have hself : x.set one (x.regs one) = x := Data.ext (Function.update_eq_self _ _) rfl
    refine ⟨x, ?_, by simp, fun _ _ => rfl, Block.holdsList_nil _ _, fun _ _ => rfl⟩
    simpa only [storeRegistersCode, List.length_nil, mul_zero, zero_add, hself] using
      (Exec.copy (B := Basis.standard) (d := one) (s := one) (x := x))
  | cons src rest ih =>
    let a := x.write (x.regs cursor) (x.regs src)
    let b := a.set cursor (x.regs cursor + 1)
    have hwrite : Exec (B := Basis.standard) W (.op (.store cursor src)) x a 1 := Exec.store
    have haddr : Fits W (a.regs cursor + a.regs one) := by
      change Fits W (x.regs cursor + x.regs one)
      rw [hone]
      exact hEnd.of_le (by simp)
    have hstep : Exec W (.op (Op.bin .add cursor cursor one)) a b 1 := by
      simpa only [a, b, BinOp.eval, Data.write_regs, hone] using
        (Exec.bin (f := .add) (d := cursor) (i := cursor) (j := one) (x := a) haddr)
    have hbFrame (i : Fin r) (hi : i ≠ cursor) : b.regs i = x.regs i := by simp [b, a, Data.set_regs, hi]
    have hbCursor : b.regs cursor = x.regs cursor + 1 := by simp [b, Data.set_regs]
    have hbEnd : Fits W (b.regs cursor + rest.length) := by
      rw [hbCursor]
      exact hEnd.of_le (by simp; omega)
    obtain ⟨y, hy, hcursor, hframe, hholds, hm⟩ :=
      ih b ((hbFrame one hne).trans hone) (fun s hs => hsources s (List.mem_cons_of_mem _ hs)) hbEnd
    have hmap : rest.map b.regs = rest.map x.regs :=
      List.map_congr_left fun i hi => hbFrame i (hsources i (List.mem_cons_of_mem _ hi))
    have hrow : Block.HoldsList (x.regs cursor) [x.regs src] y.mem := by
      intro i
      have hi : i.val = 0 := by
        have hi' := i.isLt
        change i.val < 1 at hi'
        omega
      change y.mem (x.regs cursor + i.val) = _
      have hhead := hm (x.regs cursor) (Or.inl (by omega))
      simpa [hi, a, b, Data.write_mem] using hhead
    have htail : Block.HoldsList (x.regs cursor + [x.regs src].length) (rest.map x.regs) y.mem := by
      simpa only [hbCursor, hmap, List.length_singleton] using hholds
    refine ⟨y, ?_, ?_, (fun i hi => (hframe i hi).trans (hbFrame i hi)), ?_, ?_⟩
    · have hsteps : 2 * (src :: rest).length + 1 = 1 + (1 + (2 * rest.length + 1)) := by
        rw [List.length_cons]
        omega
      rw [hsteps]
      exact hwrite.seq (hstep.seq hy)
    · rw [hcursor, hbCursor, List.length_cons]
      omega
    · exact hrow.append htail
    · intro address h
      have hbOutside : address < b.regs cursor ∨ b.regs cursor + rest.length ≤ address := by
        rw [hbCursor]
        simp only [List.length_cons] at h
        omega
      rw [hm address hbOutside]
      have hneAddr : address ≠ x.regs cursor := by
        simp only [List.length_cons] at h
        omega
      simp [b, a, Data.write_mem, hneAddr]

end DesignPIR.Lib.Summaries
