import DesignPIR.Lib.TreeClient.ColexOrder
import DesignPIR.Lib.TreeMain.BoundedCalls

/-! Address-frontier refinement of the existing colex successor.

The private code fragments expose the instruction sequences for the access proof. They are
definitionally equal to the corresponding parts of the public program. Determinism transfers
its established colex and framing specifications to the bounded run.
-/

namespace DesignPIR.Lib.TreeClient

open Cslib.WordRAM

private def scanAccessTail : Code Basis.standard 10 :=
  .seq (.op (.bin .add 8 8 3)) <|
    .branch (.lt 8 9) (.op (.copy 5 4)) (.op (.copy 5 5))

private def scanAccessBody : Code Basis.standard 10 :=
  .seq (.op (.bin .sub 4 4 3)) <|
    .seq (.op (.bin .add 6 0 4)) <|
    .seq (.op (.bin .add 8 6 3)) <|
    .seq (.op (.load 9 8)) <|
    .seq (.op (.load 8 6)) scanAccessTail

private def scanAccessInvariant (x : Data 10) (n : ℕ) (z : Data 10) : Prop :=
  z.regs 0 = x.regs 0 ∧ z.regs 3 = 1 ∧ z.regs 4 = n ∧ z.regs 7 = 0 ∧
    n ≤ x.regs 1 ∧ z.mem = x.mem

private theorem scan_access_body_exec {w L n : ℕ} {x z : Data 10}
    (hI : scanAccessInvariant x (n + 1) z) (ha : Fits w (x.regs 0 + x.regs 1 + 1))
    (hL : x.regs 0 + x.regs 1 + 1 < L) (hn : Fits w (x.regs 2))
    (hm : ∀ i < x.regs 1, x.mem (x.regs 0 + i) < x.regs 2) :
    ∃ y, ExecBounded w L scanAccessBody z y 9 ∧ scanAccessInvariant x n y := by
  obtain ⟨hBase, hOne, hCursor, hZero, hSize, hMem⟩ := hI
  let slot := x.regs 0 + n
  let a := z.set 4 n
  let b := a.set 6 slot
  let c := b.set 8 (slot + 1)
  let d := c.set 9 (x.mem (slot + 1))
  let f := d.set 8 (x.mem slot)
  have hIndex : Fits w n := ha.of_le (by omega)
  have hSlot : Fits w slot := ha.of_le (by dsimp [slot]; omega)
  have hs : Fits w (slot + 1) := ha.of_le (by dsimp [slot]; omega)
  have hValue : Fits w (x.mem slot + 1) := Nat.lt_of_le_of_lt (hm n (by omega)) hn
  have hₐ : ExecBounded (B := Basis.standard) w L (.op (.bin .sub 4 4 3)) z a 1 := by
    have h : BinOp.sub.eval (z.regs 4) (z.regs 3) = n := by simp [BinOp.eval, hCursor, hOne]
    simpa only [h, a] using (ExecBounded.bin (L := L) (f := .sub) (d := 4) (i := 4) (j := 3)
      (x := z) (h.symm ▸ hIndex))
  have hb : ExecBounded (B := Basis.standard) w L (.op (.bin .add 6 0 4)) a b 1 := by
    have h : BinOp.add.eval (a.regs 0) (a.regs 4) = slot := by simp [BinOp.eval, a, hBase, slot]
    simpa only [h, b] using (ExecBounded.bin (L := L) (f := .add) (d := 6) (i := 0) (j := 4)
      (x := a) (h.symm ▸ hSlot))
  have hc : ExecBounded (B := Basis.standard) w L (.op (.bin .add 8 6 3)) b c 1 := by
    have h : BinOp.add.eval (b.regs 6) (b.regs 3) = slot + 1 := by simp [BinOp.eval, b, a, hOne]
    simpa only [h, c] using (ExecBounded.bin (L := L) (f := .add) (d := 8) (i := 6) (j := 3)
      (x := b) (h.symm ▸ hs))
  have hd : ExecBounded (B := Basis.standard) w L (.op (.load 9 8)) c d 1 := by
    have h : c.regs 8 < L := by
      change slot + 1 < L
      dsimp [slot]
      omega
    simpa [d, c, b, a, hMem] using
      (ExecBounded.load (B := Basis.standard) (w := w) (L := L) (x := c) (d := 9) (a := 8) h)
  have hf : ExecBounded (B := Basis.standard) w L (.op (.load 8 6)) d f 1 := by
    have h : d.regs 6 < L := by
      change slot < L
      dsimp [slot]
      omega
    simpa [f, d, c, b, a, hMem] using
      (ExecBounded.load (B := Basis.standard) (w := w) (L := L) (x := d) (d := 8) (a := 6) h)
  have hf8 : f.regs 8 = x.mem slot := rfl
  have hf3 : f.regs 3 = 1 := hOne
  obtain ⟨y, hy, hPost⟩ : ∃ y, ExecWithin w scanAccessTail f y 4 ∧ scanAccessInvariant x n y := by
    apply WP.exists_execWithin
    unfold scanAccessTail
    wram_exec [hf8, hf3, hValue]
    all_goals wram_simp [scanAccessInvariant, f, d, c, b, a, hBase, hOne, hZero, hMem]
    all_goals omega
  exact ⟨y, hₐ.seq (hb.seq (hc.seq (hd.seq (hf.seq
    (ExecBounded.of_execWithin_regOnly (by decide) hy))))), hPost⟩

private theorem scan_colex_access_exec {w L : ℕ} (x : Data 10)
    (hOne : Fits w 1) (ha : Fits w (x.regs 0 + x.regs 1 + 1)) (hn : Fits w (x.regs 2))
    (hL : x.regs 0 + x.regs 1 + 1 < L)
    (hm : ∀ i < x.regs 1, x.mem (x.regs 0 + i) < x.regs 2) :
    ∃ y, ExecBounded w L scanColexPivotCode x y (11 * x.regs 1 + 6) := by
  let a := x.set 3 1
  let b := a.set 4 (x.regs 1)
  let c := b.set 5 (x.regs 1)
  let d := c.set 7 0
  have hₐ : ExecBounded (B := Basis.standard) w L (.op (.const 3 1)) x a 1 := ExecBounded.const hOne
  have hb : ExecBounded (B := Basis.standard) w L (.op (.copy 4 1)) a b 1 := ExecBounded.copy
  have hc : ExecBounded (B := Basis.standard) w L (.op (.copy 5 1)) b c 1 := ExecBounded.copy
  have hd : ExecBounded (B := Basis.standard) w L (.op (.const 7 0)) c d 1 := ExecBounded.const (fits_zero w)
  let I n (_ : Unit) y := scanAccessInvariant x n y
  have hInit : I (x.regs 1) () d := ⟨rfl, rfl, rfl, rfl, le_rfl, rfl⟩
  obtain ⟨y, hy, _⟩ := ExecBounded.loop_invariant_state_additive (L := L)
    (cond := .lt 7 4) (code := scanAccessBody) (C := 0) (D := 9)
    I id (fun _ => 0)
    (by intro _ z hz; simp [Cond.holds_lt, hz.2.2.1, hz.2.2.2.1])
    (by
      intro n _ z hz
      refine ⟨by simp [Cond.holds_lt, hz.2.2.1, hz.2.2.2.1], ?_⟩
      simpa only [Nat.zero_mul, Nat.zero_add] using scan_access_body_exec hz ha hL hn hm)
    (s := ()) hInit
  have hLoop : ExecBounded w L (.loop (.lt 7 4) scanAccessBody) d y (11 * x.regs 1 + 2) := by
    simpa using hy
  exact ⟨y, (hₐ.seq (hb.seq (hc.seq (hd.seq hLoop)))).mono (by omega)⟩

private def resetAccessBody : Code Basis.standard 10 :=
  .seq (.op (.bin .add 6 0 4)) <|
    .seq (.op (.store 6 4)) (.op (.bin .add 4 4 3))

private def resetAccessInvariant (x : Data 10) (i : ℕ) (z : Data 10) : Prop :=
  z.regs 0 = x.regs 0 ∧ z.regs 1 = x.regs 1 ∧ z.regs 2 = x.regs 2 ∧ z.regs 3 = 1 ∧
    z.regs 4 = i ∧ z.regs 5 = x.regs 5 ∧ z.mem (x.regs 0 + x.regs 5) = x.mem (x.regs 0 + x.regs 5)

private theorem reset_colex_access_exec {w L : ℕ} {x : Data 10}
    (hOne : x.regs 3 = 1) (hZero : x.regs 4 = 0)
    (ha : Fits w (x.regs 0 + x.regs 5)) (hL : x.regs 0 + x.regs 5 < L) :
    ∃ y, ExecBounded w L (.loop (.lt 4 5) resetAccessBody) x y (5 * x.regs 5 + 2) ∧
      resetAccessInvariant x (x.regs 5) y := by
  have hInit : resetAccessInvariant x (x.regs 4) x := ⟨rfl, rfl, rfl, hOne, rfl, rfl, rfl⟩
  obtain ⟨y, hy, hI, _⟩ := TreeMain.execBounded_loop_count (index := 4) (limit := 5)
    (body := resetAccessBody) (T := 3) (P := resetAccessInvariant x)
    (fun _ h => h.2.2.2.2.2.1) (by
      intro z hI hlt
      obtain ⟨hBase, hSize, hDim, hOne, _, hPivot, hMem⟩ := hI
      let slot := x.regs 0 + z.regs 4
      let a := z.set 6 slot
      let b := a.write slot (z.regs 4)
      let c := b.set 4 (z.regs 4 + 1)
      have hfSlot : Fits w slot := ha.of_le (by dsimp [slot]; omega)
      have hfNext : Fits w (z.regs 4 + 1) := ha.of_le (by omega)
      have hₐ : ExecBounded (B := Basis.standard) w L (.op (.bin .add 6 0 4)) z a 1 := by
        have h : BinOp.add.eval (z.regs 0) (z.regs 4) = slot := by simp [BinOp.eval, hBase, slot]
        simpa only [h, a] using (ExecBounded.bin (L := L) (f := .add) (d := 6) (i := 0) (j := 4)
          (x := z) (h.symm ▸ hfSlot))
      have hb : ExecBounded (B := Basis.standard) w L (.op (.store 6 4)) a b 1 := by
        have hbnd : a.regs 6 < L := by
          change slot < L
          dsimp [slot]
          omega
        simpa [b, a] using (ExecBounded.store (B := Basis.standard) (w := w) (L := L)
          (x := a) (a := 6) (s := 4) hbnd)
      have hc : ExecBounded (B := Basis.standard) w L (.op (.bin .add 4 4 3)) b c 1 := by
        have h : BinOp.add.eval (b.regs 4) (b.regs 3) = z.regs 4 + 1 := by simp [BinOp.eval, b, a, hOne]
        simpa only [h, c] using (ExecBounded.bin (L := L) (f := .add) (d := 4) (i := 4) (j := 3)
          (x := b) (h.symm ▸ hfNext))
      have hne : x.regs 0 + x.regs 5 ≠ slot := by dsimp [slot]; omega
      refine ⟨c, hₐ.seq (hb.seq hc), ⟨hBase, hSize, hDim, hOne, rfl, hPivot, ?_⟩, rfl⟩
      simpa [c, b, a, hne] using hMem) (by omega) hInit
  exact ⟨y, by simpa [hZero, Nat.mul_comm] using hy, hI⟩

private def advanceColexAccessCode : Code Basis.standard 10 :=
  .seq (.op (.bin .add 6 0 5)) <|
    .seq (.op (.load 8 6)) <|
    .seq (.op (.bin .add 8 8 3)) (.op (.store 6 8))

private def appendColexAccessCode : Code Basis.standard 10 :=
  .seq (.op (.bin .add 6 0 1)) <|
    .seq (.op (.store 6 1)) <|
    .seq (.op (.bin .add 1 1 3)) <|
    .seq (.op (.bin .add 6 6 3)) (.op (.store 6 2))

private theorem colex_advance_access_exec {w L : ℕ} {x : Data 10}
    (hOne : x.regs 3 = 1) (ha : Fits w (x.regs 0 + x.regs 5))
    (hL : x.regs 0 + x.regs 5 < L) (hv : Fits w (x.mem (x.regs 0 + x.regs 5) + 1)) :
    ∃ y, ExecBounded w L advanceColexAccessCode x y 4 := by
  let slot := x.regs 0 + x.regs 5
  let a := x.set 6 slot
  let b := a.set 8 (x.mem slot)
  let c := b.set 8 (x.mem slot + 1)
  have hₐ : ExecBounded (B := Basis.standard) w L (.op (.bin .add 6 0 5)) x a 1 := ExecBounded.bin ha
  have hb : ExecBounded (B := Basis.standard) w L (.op (.load 8 6)) a b 1 := ExecBounded.load hL
  have hc : ExecBounded (B := Basis.standard) w L (.op (.bin .add 8 8 3)) b c 1 := by
    have h : BinOp.add.eval (b.regs 8) (b.regs 3) = x.mem slot + 1 := by simp [BinOp.eval, b, a, hOne]
    simpa only [h, c] using (ExecBounded.bin (L := L) (f := .add) (d := 8) (i := 8) (j := 3)
      (x := b) (h.symm ▸ hv))
  have hs : ExecBounded (B := Basis.standard) w L (.op (.store 6 8)) c
      (c.write slot (c.regs 8)) 1 := ExecBounded.store (show c.regs 6 < L from hL)
  exact ⟨_, hₐ.seq (hb.seq (hc.seq hs))⟩

private theorem colex_append_access_exec {w L : ℕ} {x : Data 10}
    (hOne : x.regs 3 = 1) (ha : Fits w (x.regs 0 + x.regs 1 + 1))
    (hL : x.regs 0 + x.regs 1 + 1 < L) :
    ∃ y, ExecBounded w L appendColexAccessCode x y 5 := by
  let slot := x.regs 0 + x.regs 1
  let a := x.set 6 slot
  let b := a.write slot (x.regs 1)
  let c := b.set 1 (x.regs 1 + 1)
  let d := c.set 6 (slot + 1)
  have hₐ : ExecBounded (B := Basis.standard) w L (.op (.bin .add 6 0 1)) x a 1 := ExecBounded.bin (ha.of_le (by change x.regs 0 + x.regs 1 ≤ _; omega))
  have hb : ExecBounded (B := Basis.standard) w L (.op (.store 6 1)) a b 1 := ExecBounded.store (by change slot < L; dsimp [slot]; omega)
  have hf : Fits w (x.regs 1 + 1) := ha.of_le (by omega)
  have hc : ExecBounded (B := Basis.standard) w L (.op (.bin .add 1 1 3)) b c 1 := by
    have h : BinOp.add.eval (b.regs 1) (b.regs 3) = x.regs 1 + 1 := by simp [BinOp.eval, b, a, hOne]
    simpa only [h, c] using (ExecBounded.bin (L := L) (f := .add) (d := 1) (i := 1) (j := 3)
      (x := b) (h.symm ▸ hf))
  have hd : ExecBounded (B := Basis.standard) w L (.op (.bin .add 6 6 3)) c d 1 := by
    have h : BinOp.add.eval (c.regs 6) (c.regs 3) = slot + 1 := by simp [BinOp.eval, c, b, a, hOne]
    simpa only [h, d] using (ExecBounded.bin (L := L) (f := .add) (d := 6) (i := 6) (j := 3)
      (x := c) (h.symm ▸ ha))
  have hs : ExecBounded (B := Basis.standard) w L (.op (.store 6 2)) d
      (d.write (slot + 1) (d.regs 2)) 1 := ExecBounded.store (show d.regs 6 < L from hL)
  exact ⟨_, hₐ.seq (hb.seq (hc.seq (hd.seq hs)))⟩

private theorem next_colex_access_exec {w L : ℕ} (x : Data 10)
    (hOne : Fits w 1) (ha : Fits w (x.regs 0 + x.regs 1 + 1)) (hn : Fits w (x.regs 2))
    (hL : x.regs 0 + x.regs 1 + 1 < L)
    (hm : ∀ i < x.regs 1, x.mem (x.regs 0 + i) < x.regs 2) :
    ∃ y, ExecBounded w L nextColexCode x y (16 * x.regs 1 + 15) := by
  obtain ⟨a, ⟨i, hi, hₐ⟩⟩ := scan_colex_access_exec x hOne ha hn hL hm
  obtain ⟨u, ⟨j, _, hu⟩, hBase, hSize, hDim, hOne, hCursor, hPivot, _, _, hMem⟩ :=
    scanColexPivotCode_execWithin x hOne (ha.of_le (by omega)) hn hm
  have eq := (hu.unique hₐ.toExec).1
  subst a
  have hResetFit : Fits w (u.regs 0 + u.regs 5) := ha.of_le (by omega)
  have hResetBound : u.regs 0 + u.regs 5 < L := by omega
  obtain ⟨v, hv, hvBase, hvSize, _, hvOne, _, hvPivot, hvMem⟩ :=
    reset_colex_access_exec hOne hCursor hResetFit hResetBound
  have hFinish : ∃ y, ExecBounded w L
      (.branch (.lt 5 1) advanceColexAccessCode appendColexAccessCode) v y 7 := by
    by_cases hlt : v.regs 5 < v.regs 1
    · have hp : u.regs 5 < x.regs 1 := by omega
      have hf : Fits w (x.mem (x.regs 0 + u.regs 5) + 1) :=
        Nat.lt_of_le_of_lt (hm _ hp) hn
      have hf' : Fits w (v.mem (v.regs 0 + v.regs 5) + 1) := by
        rwa [hvBase, hvPivot, hvMem, hBase, hMem]
      obtain ⟨y, hy⟩ := colex_advance_access_exec hvOne
        (by rwa [hvBase, hvPivot]) (by rwa [hvBase, hvPivot]) hf'
      exact ⟨y, (hy.branch_pos (Cond.holds_lt.mpr hlt)).mono (by decide)⟩
    · obtain ⟨y, hy⟩ := colex_append_access_exec hvOne
        (by rwa [hvBase, hvSize, hBase, hSize]) (by rwa [hvBase, hvSize, hBase, hSize])
      exact ⟨y, hy.branch_neg (fun h => hlt (Cond.holds_lt.mp h))⟩
  obtain ⟨y, hy⟩ := hFinish
  exact ⟨y, (hₐ.within.mono hi |>.seq (hv.seq hy)).mono (by omega)⟩

/-- Run the existing colex successor with every array and sentinel access strictly
below the supplied memory frontier. -/
theorem nextColexCode_execBounded_mask {N e cap w L : ℕ} (x : Data 10) (S : MaskCoordinate (Fin N) e cap)
    (hOne : Fits w 1) (ha : Fits w (x.regs 0 + x.regs 1 + 1)) (hn : Fits w N)
    (hDim : x.regs 2 = N) (hArray : MaskInArray (x.regs 0) (x.regs 1) x.mem S)
    (hNext : (maskCoord N e cap S).val + 1 < maskLength N (e * cap))
    (hL : x.regs 0 + x.regs 1 + 1 < L) :
    ∃ (y : Data 10) (T : MaskCoordinate (Fin N) e cap),
      ExecBounded w L nextColexCode x y (16 * x.regs 1 + 15) ∧
      (maskCoord N e cap T).val = (maskCoord N e cap S).val + 1 ∧
      y.regs 0 = x.regs 0 ∧ y.regs 2 = N ∧ MaskInArray (y.regs 0) (y.regs 1) y.mem T ∧
      (∀ addr, ¬(x.regs 0 ≤ addr ∧ addr ≤ x.regs 0 + x.regs 1 + 1) → y.mem addr = x.mem addr) := by
  have hm (i : ℕ) (hi : i < x.regs 1) : x.mem (x.regs 0 + i) < x.regs 2 := by
    rw [hArray.2 i hi.le, hDim]
    exact sortedMaskArray_lt S.val (hArray.1 ▸ hi)
  obtain ⟨z, hz⟩ := next_colex_access_exec x hOne ha (hDim.symm ▸ hn) hL hm
  obtain ⟨y, T, hy, hRest⟩ := nextColexCode_exec_mask x S hOne ha hn hDim hArray hNext
  obtain ⟨_, hTime, hExec⟩ := hz
  obtain ⟨_, _, hyExec⟩ := hy
  have he := (hyExec.unique hExec.toExec).1
  exact ⟨z, T, hExec.within.mono hTime, he ▸ hRest⟩

end DesignPIR.Lib.TreeClient
