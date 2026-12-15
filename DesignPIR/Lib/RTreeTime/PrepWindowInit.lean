import DesignPIR.Defs.WordRAM
import DesignPIR.Lib.SummariesAlt.BoundedArrayCopy
import CslibFrontier.Computability.WordRAM.ListArray

/-! Initialize the memory of one rebased leaf preparation call. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM

-- Native array-copy slots are src, dst, len, idx, addr, value, and one.
private def prepWindowCopyBank : Fin 7 → Fin 12 := ![5, 6, 4, 7, 9, 10, 8]

private def prepWindowHeaderCode : Code Basis.standard 12 :=
  .seq (.op (.const 5 2)) <|
  .seq (.op (.const 6 3)) <|
  .seq (.op (.const 8 1)) <|
  .seq (.op (.bin .add 7 4 5)) <|
  .seq (.op (.store 0 7)) <|
  .seq (.op (.bin .add 9 0 8)) <|
  .seq (.op (.store 9 2)) <|
  .seq (.op (.bin .add 9 0 5)) <|
  .seq (.op (.store 9 3)) (.op (.bin .add 6 0 6))

private def prepWindowClearBody : Code Basis.standard 12 :=
  .seq (.op (.bin .add 9 0 7)) <|
  .seq (.op (.store 9 10)) (.op (.bin .add 7 7 8))

private def prepWindowClearCode : Code Basis.standard 12 :=
  .seq (.op (.const 8 1)) <|
  .seq (.op (.const 10 0)) <|
  .seq (.op (.const 7 3)) <|
  .seq (.op (.bin .add 7 7 4)) (.loop (.lt 7 1) prepWindowClearBody)

/-- Set up the local input list and clear its scratch space. The first five registers
hold the window base, window length, database length, leaf number, and packed word count. -/
def prepWindowInitCode : Code Basis.standard 12 :=
  .seq prepWindowHeaderCode <|
  .seq (ArrayCopy.program.rename prepWindowCopyBank) prepWindowClearCode

private theorem prep_window_header_execBounded {W B window n b count : ℕ}
    {x : Data 12} (hWindow : x.regs 0 = window) (hN : x.regs 2 = n)
    (hB : x.regs 3 = b) (hCount : x.regs 4 = count)
    (hFit : Fits W (window + 3 + count)) (hBelow : window + 3 + count ≤ B) :
    ∃ y, ExecBounded W B prepWindowHeaderCode x y 10 ∧
      y.regs 0 = window ∧ y.regs 1 = x.regs 1 ∧ y.regs 4 = count ∧
      (y.comap prepWindowCopyBank).regs ArrayCopy.src = 2 ∧
      (y.comap prepWindowCopyBank).regs ArrayCopy.dst = window + 3 ∧
      y.mem =
        Function.update (Function.update (Function.update x.mem window (count + 2))
          (window + 1) n) (window + 2) b := by
  let a := x.set 5 2
  let c := a.set 6 3
  let d := c.set 8 1
  let e := d.set 7 (count + 2)
  let f := e.write window (count + 2)
  let g := f.set 9 (window + 1)
  let u := g.write (window + 1) n
  let v := u.set 9 (window + 2)
  let z := v.write (window + 2) b
  let y := z.set 6 (window + 3)
  have ha : ExecBounded (B := Basis.standard) W B (.op (.const 5 2)) x a 1 :=
    ExecBounded.const (hFit.of_le (by omega))
  have hc : ExecBounded (B := Basis.standard) W B (.op (.const 6 3)) a c 1 :=
    ExecBounded.const (hFit.of_le (by omega))
  have hd : ExecBounded (B := Basis.standard) W B (.op (.const 8 1)) c d 1 :=
    ExecBounded.const (hFit.of_le (by omega))
  have add {s : Data 12} (dest left right : Fin 12) (value : ℕ)
      (hEval : s.regs left + s.regs right = value) (hValue : Fits W value) :
      ExecBounded W B (.op (.bin .add dest left right)) s (s.set dest value) 1 := by
    simpa only [← hEval, BinOp.eval] using
      (ExecBounded.bin (L := B) (x := s) (d := dest) (i := left) (j := right)
        (f := .add) (by simpa only [BinOp.eval, hEval] using hValue))
  have store {s : Data 12} (addr src : Fin 12) (p value : ℕ)
      (hAddr : s.regs addr = p) (hVal : s.regs src = value) (hp : p < B) :
      ExecBounded (B := Basis.standard) W B (.op (.store addr src)) s (s.write p value) 1 := by
    simpa only [hAddr, hVal] using
      (ExecBounded.store (B := Basis.standard) (w := W) (L := B)
        (x := s) (a := addr) (s := src) (hAddr ▸ hp))
  have he := add (s := d) 7 4 5 (count + 2)
    (by simp +decide [d, c, a, hCount]) (hFit.of_le (by omega))
  have hf := store (s := e) 0 7 window (count + 2)
    (by simp +decide [e, d, c, a, hWindow]) (by simp [e]) (by omega)
  have hg := add (s := f) 9 0 8 (window + 1)
    (by simp +decide [f, e, d, c, a, hWindow]) (hFit.of_le (by omega))
  have hu := store (s := g) 9 2 (window + 1) n
    (by simp [g]) (by simp +decide [g, f, e, d, c, a, hN]) (by omega)
  have hv := add (s := u) 9 0 5 (window + 2)
    (by simp +decide [u, g, f, e, d, c, a, hWindow]) (hFit.of_le (by omega))
  have hz := store (s := v) 9 3 (window + 2) b
    (by simp [v]) (by simp +decide [v, u, g, f, e, d, c, a, hB]) (by omega)
  have hy := add (s := z) 6 0 6 (window + 3)
    (by simp +decide [z, v, u, g, f, e, d, c, a, hWindow]) (hFit.of_le (by omega))
  refine ⟨y, ha.seq (hc.seq (hd.seq (he.seq (hf.seq (hg.seq (hu.seq (hv.seq (hz.seq hy)))))))), ?_⟩
  simp +decide [Data.comap, prepWindowCopyBank, ArrayCopy.src, ArrayCopy.dst,
    y, z, v, u, g, f, e, d, c, a, hWindow, hCount]

private theorem prep_window_clear_execBounded {W B window L count : ℕ} {x : Data 12}
    (hWindow : x.regs 0 = window) (hL : x.regs 1 = L) (hCount : x.regs 4 = count)
    (hPos : 0 < window) (hLength : 3 + count ≤ L)
    (hEnd : window + L ≤ B) (hW : B ≤ 2 ^ W) :
    ∃ y, ExecBounded W B prepWindowClearCode x y (5 * L + 6) ∧
      y.mem = clear x.mem (window + (3 + count)) (L - (3 + count)) := by
  have fitLocal : Fits W L := by unfold Fits; omega
  let a := x.set 8 1
  let b := a.set 10 0
  let c := b.set 7 3
  let d := c.set 7 (3 + count)
  have hdIndex : d.regs 7 = 3 + count := by simp [d]
  let invariant (i : ℕ) (s : Data 12) :=
    3 + count ≤ i ∧ s.regs 0 = window ∧ s.regs 1 = L ∧ s.regs 8 = 1 ∧
    s.regs 10 = 0 ∧ s.mem = clear x.mem (window + (3 + count)) (i - (3 + count))
  have initial : invariant (d.regs 7) d := by
    simp +decide [invariant, hdIndex, d, c, b, a, hWindow, hL]
  have step (s : Data 12) (hs : invariant (s.regs 7) s) (hMore : s.regs 7 < L) :
      ∃ t, ExecBounded W B prepWindowClearBody s t 3 ∧
        invariant (s.regs 7 + 1) t ∧ t.regs 7 = s.regs 7 + 1 := by
    obtain ⟨hStart, hsBase, hsLimit, hsOne, hsZero, hsMem⟩ := hs
    let j := s.regs 7
    let e := s.set 9 (window + j)
    let f := e.write (window + j) 0
    let t := f.set 7 (j + 1)
    have hp : window + j < B := by dsimp [j]; omega
    have hpFit : Fits W (window + j) := by unfold Fits; omega
    have hiFit : Fits W (j + 1) := fitLocal.of_le (by dsimp [j]; omega)
    have he : ExecBounded W B (.op (.bin .add 9 0 7)) s e 1 := by
      simpa only [e, j, BinOp.eval, hsBase] using
        (ExecBounded.bin (L := B) (x := s) (d := 9) (i := 0) (j := 7) (f := .add)
          (by simpa only [BinOp.eval, hsBase] using hpFit))
    have hf : ExecBounded (B := Basis.standard) W B (.op (.store 9 10)) e f 1 := by
      simpa +decide [e, f, hsZero] using
        (ExecBounded.store (B := Basis.standard) (w := W) (L := B) (x := e)
          (a := 9) (s := 10) (by simpa [e] using hp))
    have ht : ExecBounded W B (.op (.bin .add 7 7 8)) f t 1 := by
      simpa +decide [t, f, e, j, BinOp.eval, hsOne] using
        (ExecBounded.bin (L := B) (x := f) (d := 7) (i := 7) (j := 8) (f := .add)
          (by simpa +decide [f, e, BinOp.eval, hsOne] using hiFit))
    refine ⟨t, he.seq (hf.seq ht), ?_, by simp [t, j]⟩
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
    · simpa +decide [t, f, e] using hsBase
    · simpa +decide [t, f, e] using hsLimit
    · simpa +decide [t, f, e] using hsOne
    · simpa +decide [t, f, e] using hsZero
    · simp only [t, f, e, Data.set_mem, Data.write_mem, hsMem]
      rw [show s.regs 7 + 1 - (3 + count) = (s.regs 7 - (3 + count)) + 1 by omega,
        clear_succ]
      rw [show window + (3 + count) + (s.regs 7 - (3 + count)) = window + j by dsimp [j]; omega]
  obtain ⟨y, hy, hyInv, _⟩ := TreeMain.execBounded_loop_count (index := 7) (limit := 1)
    invariant (fun _ hs => hs.2.2.1) step (by rwa [hdIndex]) initial
  have ha : ExecBounded (B := Basis.standard) W B (.op (.const 8 1)) x a 1 :=
    ExecBounded.const (fitLocal.of_le (by omega))
  have hb : ExecBounded (B := Basis.standard) W B (.op (.const 10 0)) a b 1 :=
    ExecBounded.const (fits_zero W)
  have hc : ExecBounded (B := Basis.standard) W B (.op (.const 7 3)) b c 1 :=
    ExecBounded.const (fitLocal.of_le (by omega))
  have hd : ExecBounded W B (.op (.bin .add 7 7 4)) c d 1 := by
    simpa +decide [d, c, b, a, BinOp.eval, hCount] using
      (ExecBounded.bin (L := B) (x := c) (d := 7) (i := 7) (j := 4) (f := .add)
        (by simpa +decide [c, b, a, BinOp.eval, hCount] using fitLocal.of_le hLength))
  exact ⟨y, (ha.seq (hb.seq (hc.seq (hd.seq hy)))).mono (by rw [hdIndex]; omega),
    hyInv.2.2.2.2.2⟩

private theorem prep_window_init_mem {r n b : ℕ} (payload : List ℕ) (window L : ℕ)
    (mem : ℕ → ℕ) (hPayload : Block.HoldsList 2 payload mem)
    (hDisj : 2 + payload.length ≤ window) (hLength : 3 + payload.length ≤ L) :
    let header := Function.update (Function.update (Function.update mem window (payload.length + 2))
      (window + 1) n) (window + 2) b
    let copied := ArrayCopy.copyPrefix header 2 (window + 3) payload.length
    let initialized := clear copied (window + (3 + payload.length)) (L - (3 + payload.length))
    (∀ a < L, initialized (window + a) = (Data.init (n :: b :: payload) : Data r).mem a) ∧
    (∀ a, a < window ∨ window + L ≤ a → initialized a = mem a) := by
  intro header copied initialized
  have headerOutside (a : ℕ) (ha : a < window ∨ window + 3 ≤ a) :
      header a = mem a := by
    simp only [header, Function.update_of_ne (show a ≠ window + 2 by omega),
      Function.update_of_ne (show a ≠ window + 1 by omega),
      Function.update_of_ne (show a ≠ window by omega)]
  have hPrefix (a : ℕ) (ha : a < 3 + payload.length) :
      initialized (window + a) = copied (window + a) := by
    exact clear_of_not_owns (by
      change ¬ (window + (3 + payload.length) ≤ window + a ∧ _)
      omega)
  have hHeader (a : ℕ) (ha : a < 3) : copied (window + a) = header (window + a) :=
    ArrayCopy.copyPrefix_outside (by omega)
  refine ⟨?_, ?_⟩
  · intro a ha
    rcases a with _ | _ | _ | a
    · rw [hPrefix 0 (by omega), hHeader 0 (by omega)]
      simp [header]
    · rw [hPrefix 1 (by omega), hHeader 1 (by omega)]
      simp [header]
    · rw [hPrefix 2 (by omega), hHeader 2 (by omega)]
      simp [header]
    · have hOffset : window + (a + 1 + 1 + 1) = window + 3 + a := by omega
      by_cases hj : a < payload.length
      · rw [hPrefix _ (by omega), hOffset]
        unfold copied
        rw [ArrayCopy.copyPrefix_read hj, headerOutside _ (Or.inl (by omega)), hPayload.get a hj]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      · have hTail : initialized (window + (a + 1 + 1 + 1)) = 0 := by
          apply clear_of_owns
          simp only [Block.Owns]
          omega
        rw [hTail]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hj)]
  · intro a ha
    unfold initialized copied
    rw [clear_of_not_owns (by simp only [Block.Owns]; omega),
      ArrayCopy.copyPrefix_outside (by omega)]
    apply headerOutside
    omega

/-- Prepare a private leaf window in a register bank. The payload remains intact in the
global input, and every cell of the local window agrees with the leaf program's initial memory. -/
theorem prep_window_init_execBounded {r W B window L n b : ℕ}
    (bank : Fin 12 → Fin r) (hBank : bank.Injective) (db : Bits n) {x : Data r}
    (hWindow : x.regs (bank 0) = window) (hL : x.regs (bank 1) = L)
    (hN : x.regs (bank 2) = n) (hB : x.regs (bank 3) = b)
    (hCount : x.regs (bank 4) = (pack W db).length)
    (hPayload : Block.HoldsList 2 (pack W db) x.mem)
    (hDisj : 2 + (pack W db).length ≤ window)
    (hEnd : window + L ≤ B) (hW : B ≤ 2 ^ W)
    (hLength : 3 + (pack W db).length < L) :
    ∃ y, ExecBounded W B (prepWindowInitCode.rename bank) x y
        (5 * L + 7 * (pack W db).length + 20) ∧
      (∀ a < L, y.mem (window + a) = (Data.init (n :: b :: pack W db) : Data r).mem a) ∧
      (∀ a, a < window ∨ window + L ≤ a → y.mem a = x.mem a) ∧
      ∀ i, (∀ j, bank j ≠ i) → y.regs i = x.regs i := by
  let count := (pack W db).length
  change 2 + count ≤ window at hDisj
  change 3 + count < L at hLength
  have hFit : Fits W (window + 3 + count) := by unfold Fits; omega
  have hBelow : window + 3 + count ≤ B := by omega
  let s := x.comap bank
  have hLocal : ∃ y, ExecBounded W B prepWindowInitCode s y (5 * L + 7 * count + 20) ∧
      (∀ a < L, y.mem (window + a) = (Data.init (n :: b :: pack W db) : Data r).mem a) ∧
      (∀ a, a < window ∨ window + L ≤ a → y.mem a = x.mem a) := by
    obtain ⟨u, hu, huWindow, huL, huCount, huSrc, huDst, huMem⟩ :=
      prep_window_header_execBounded (x := s) hWindow hN hB hCount hFit hBelow
    have huLen : (u.comap prepWindowCopyBank).regs ArrayCopy.len = count := by
      exact huCount
    have hCopy := ArrayCopy.exec_of_separated_or_eq_bounded (L := B) (u.comap prepWindowCopyBank)
      (hFit.of_le (by omega)) (by rw [huSrc, huLen]; exact hFit.of_le (by omega))
      (by rwa [huDst, huLen]) (by rw [huSrc, huDst, huLen]; exact Or.inl (by omega))
      (by rw [huSrc, huLen]; omega) (by rwa [huDst, huLen])
    rw [huSrc, huDst, huLen] at hCopy
    obtain ⟨v, hv, ⟨hvMem, _, _, hvCount⟩, hvRegs⟩ :=
      TreeMain.execBounded_rename_post (by decide : prepWindowCopyBank.Injective) hCopy
    have hvWindow : v.regs 0 = window := (hvRegs 0 (by decide)).trans huWindow
    have hvL : v.regs 1 = L := (hvRegs 1 (by decide)).trans huL |>.trans hL
    obtain ⟨y, hy, hyMem⟩ := prep_window_clear_execBounded (x := v)
      hvWindow hvL hvCount (by omega) (by omega) hEnd hW
    change v.mem = ArrayCopy.copyPrefix u.mem 2 (window + 3) count at hvMem
    rw [hvMem, huMem] at hyMem
    have hMem := prep_window_init_mem (n := n) (b := b) (r := r)
      (pack W db) window L x.mem hPayload hDisj (by omega)
    refine ⟨y, (hu.seq (hv.seq hy)).mono (by omega), ?_⟩
    rw [hyMem]
    exact hMem
  obtain ⟨y, hy, hMem, hFrame⟩ := TreeMain.execBounded_rename_post hBank hLocal
  exact ⟨y, hy, hMem.1, hMem.2, hFrame⟩

end DesignPIR.Lib.RTreeTime
