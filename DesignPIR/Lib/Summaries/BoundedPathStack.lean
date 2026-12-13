import DesignPIR.Lib.SummariesAlt.PathDecodeStack
import DesignPIR.Lib.TreeMain.BoundedCalls

/-! Address-frontier certificates for the preorder worklist instructions. -/

namespace DesignPIR.Lib.Summaries

open Cslib.WordRAM

/-- The existing register-store routine makes every store below its final cursor. -/
theorem storeRegistersCode_execBounded {r W L : ℕ} (cursor one : Fin r)
    (sources : List (Fin r)) (x : Data r) (hne : one ≠ cursor) (hone : x.regs one = 1)
    (hend : Fits W (x.regs cursor + sources.length)) (hL : x.regs cursor + sources.length ≤ L) :
    ∃ y, ExecBoundedExact W L (storeRegistersCode cursor one sources) x y (2 * sources.length + 1) := by
  induction sources generalizing x with
  | nil =>
    exact ⟨x.set one (x.regs one), .op trivial rfl⟩
  | cons src rest ih =>
    have hlast : x.regs cursor + 1 + rest.length = x.regs cursor + (src :: rest).length := by
      simp only [List.length_cons]
      omega
    let a := x.write (x.regs cursor) (x.regs src)
    let b := a.set cursor (x.regs cursor + 1)
    have ha : ExecBounded W L (.op (.store cursor src) : Code Basis.standard r) x a 1 :=
      ExecBounded.store (by simp only [List.length_cons] at hL; omega)
    have hfit : Fits W (x.regs cursor + 1) := hend.of_le (by rw [← hlast]; omega)
    have hb : ExecBounded W L (.op (.bin .add cursor cursor one)) a b 1 := by
      simpa only [a, b, BinOp.eval, Data.write_regs, hone] using
        (ExecBounded.bin (L := L) (x := a) (f := .add) (d := cursor) (i := cursor) (j := one)
          (show Fits W (BinOp.eval .add (a.regs cursor) (a.regs one)) by
            simpa only [a, BinOp.eval, Data.write_regs, hone] using hfit))
    have hbCur : b.regs cursor = x.regs cursor + 1 := by simp [b]
    have hbOne : b.regs one = 1 := by simp [b, a, hne, hone]
    obtain ⟨y, hy⟩ := ih b hbOne (by rwa [hbCur, hlast]) (by rwa [hbCur, hlast])
    obtain ⟨m, hm, ha⟩ := ha
    obtain ⟨n, hn, hb⟩ := hb
    have hm' : m = 1 := by cases ha; rfl
    have hn' : n = 1 := by cases hb; rfl
    subst m
    subst n
    refine ⟨y, ?_⟩
    have htime : 2 * (src :: rest).length + 1 = 1 + (1 + (2 * rest.length + 1)) := by
      simp only [List.length_cons]
      omega
    rw [htime]
    exact .seq ha (.seq hb hy)

/-- Push with the same frame and memory contract, below the exclusive frontier. -/
theorem pathDecodePushCode_execBounded {base W L : ℕ} {frames : List PathDecodeFrame}
    {frame : PathDecodeFrame} {x : Data 6} (hone : x.regs 4 = 1)
    (hstack : PathDecodeStackAt base frames x) (hframe : PathDecodeFrameRegisters frame x)
    (hEnd : Fits W (x.regs 0 + 3)) (hL : x.regs 0 + 3 ≤ L) :
    ∃ y, ExecBounded W L pathDecodePushCode x y 7 ∧
      PathDecodeStackAt base (frames ++ [frame]) y ∧
      (∀ r, r ≠ 0 → y.regs r = x.regs r) ∧
      (∀ a, a < x.regs 0 ∨ x.regs 0 + 3 ≤ a → y.mem a = x.mem a) := by
  obtain ⟨y, hy, hys, hyr, hym⟩ := pathDecodePushCode_exec hone hstack hframe hEnd
  obtain ⟨z, hz⟩ := storeRegistersCode_execBounded 0 4 [1, 2, 3] x (by decide) hone hEnd hL
  have he : ExecBoundedExact W L pathDecodePushCode x z 7 := hz
  obtain ⟨rfl, _⟩ := hy.unique he.toExec
  exact ⟨y, he.within, hys, hyr, hym⟩

private theorem pathDecodePop_boundedRun {W L : ℕ} (x : Data 6) (hone : x.regs 4 = 1)
    (hcursor : 3 ≤ x.regs 0) (hEnd : Fits W (x.regs 0)) (hL : x.regs 0 ≤ L) :
    ∃ y, ExecBounded W L pathDecodePopCode x y 6 := by
  let n := x.regs 0
  let a := x.set 0 (n - 1)
  let b := a.set 3 (a.mem (n - 1))
  let c := b.set 0 (n - 2)
  let d := c.set 2 (c.mem (n - 2))
  let e := d.set 0 (n - 3)
  let y := e.set 1 (e.mem (n - 3))
  have hn₁ : n - 1 < L := by dsimp [n]; omega
  have hn₂ : n - 2 < L := by dsimp [n]; omega
  have hn₃ : n - 3 < L := by dsimp [n]; omega
  have hf₁ := hEnd.of_le (show n - 1 ≤ n from Nat.sub_le ..)
  have hf₂ := hEnd.of_le (show n - 2 ≤ n from Nat.sub_le ..)
  have hf₃ := hEnd.of_le (show n - 3 ≤ n from Nat.sub_le ..)
  have hs₂ : n - 1 - 1 = n - 2 := by omega
  have hs₃ : n - 2 - 1 = n - 3 := by omega
  have ha : ExecBounded W L (.op (.bin .sub 0 0 4)) x a 1 := by
    simpa [a, BinOp.eval, hone, n] using
      (ExecBounded.bin (x := x) (f := .sub) (d := 0) (i := 0) (j := 4)
        (show Fits W (BinOp.eval .sub (x.regs 0) (x.regs 4)) by
          simpa [BinOp.eval, hone, n] using hf₁))
  have hb : ExecBounded W L (.op (.load 3 0) : Code Basis.standard 6) a b 1 := by
    simpa [a, b] using (ExecBounded.load (B := Basis.standard) (w := W)
      (x := a) (d := 3) (a := 0) (show a.regs 0 < L by simpa [a] using hn₁))
  have hc : ExecBounded W L (.op (.bin .sub 0 0 4)) b c 1 := by
    simpa [c, b, a, BinOp.eval, hone, hs₂] using
      (ExecBounded.bin (x := b) (f := .sub) (d := 0) (i := 0) (j := 4)
        (show Fits W (BinOp.eval .sub (b.regs 0) (b.regs 4)) by
          simpa [b, a, BinOp.eval, hone, hs₂] using hf₂))
  have hd : ExecBounded W L (.op (.load 2 0) : Code Basis.standard 6) c d 1 := by
    simpa [c, d] using (ExecBounded.load (B := Basis.standard) (w := W)
      (x := c) (d := 2) (a := 0) (show c.regs 0 < L by simpa [c] using hn₂))
  have he : ExecBounded W L (.op (.bin .sub 0 0 4)) d e 1 := by
    simpa [e, d, c, b, a, BinOp.eval, hone, hs₃] using
      (ExecBounded.bin (x := d) (f := .sub) (d := 0) (i := 0) (j := 4)
        (show Fits W (BinOp.eval .sub (d.regs 0) (d.regs 4)) by
          simpa [d, c, b, a, BinOp.eval, hone, hs₃] using hf₃))
  have hy : ExecBounded W L (.op (.load 1 0) : Code Basis.standard 6) e y 1 := by
    simpa [e, y] using (ExecBounded.load (B := Basis.standard) (w := W)
      (x := e) (d := 1) (a := 0) (show e.regs 0 < L by simpa [e] using hn₃))
  exact ⟨y, ha.seq (hb.seq (hc.seq (hd.seq (he.seq hy))))⟩

/-- Pop with the same restored frame and no memory writes, below the exclusive frontier. -/
theorem pathDecodePopCode_execBounded {base W L : ℕ} {frames : List PathDecodeFrame}
    {frame : PathDecodeFrame} {x : Data 6} (hone : x.regs 4 = 1)
    (hstack : PathDecodeStackAt base (frames ++ [frame]) x)
    (hEnd : Fits W (x.regs 0)) (hL : x.regs 0 ≤ L) :
    ∃ y, ExecBounded W L pathDecodePopCode x y 6 ∧ PathDecodeStackAt base frames y ∧
      PathDecodeFrameRegisters frame y ∧
      (∀ r : Fin 6, 4 ≤ r.val → y.regs r = x.regs r) ∧ y.mem = x.mem := by
  obtain ⟨y, hy, hys, hyf, hyr, hym⟩ := pathDecodePopCode_exec hone hstack hEnd
  have hcursor : 3 ≤ x.regs 0 := by
    rw [hstack.cursor_eq, pathDecodeStackWords_length, List.length_append, List.length_singleton]
    omega
  obtain ⟨z, m, hm, hz⟩ := pathDecodePop_boundedRun x hone hcursor hEnd hL
  obtain ⟨rfl, _⟩ := hy.unique hz.toExec
  exact ⟨y, ⟨m, hm, hz⟩, hys, hyf, hyr, hym⟩

end DesignPIR.Lib.Summaries
