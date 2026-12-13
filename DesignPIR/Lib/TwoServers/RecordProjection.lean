import CslibFrontier.Computability.WordRAM.BoundedExec
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! # Restrict a binary record to a shared or terminal position array -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM

/-- A record restricted to a row of positions, encoded low bit first. Repeated positions are
allowed, so a caller can also use a row to impose consistency constraints. -/
def projectRecord (record : ℕ) (position : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => projectRecord record position i + ((record >>> position i) &&& 1) * 2 ^ i

private theorem projectRecord_lt (record : ℕ) (position : ℕ → ℕ) (i : ℕ) :
    projectRecord record position i < 2 ^ i := by
  induction i with
  | zero => simp [projectRecord]
  | succ i ih =>
      rw [projectRecord, pow_succ]
      have hd : ((record >>> position i) &&& 1) < 2 := by
        rw [Nat.and_two_pow_sub_one_eq_mod (record >>> position i) 1]
        exact Nat.mod_lt _ (by decide)
      have hterm : ((record >>> position i) &&& 1) * 2 ^ i ≤ 2 ^ i := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2 ^ i) (show _ ≤ 1 by omega)
      omega

private def projectTail : Code Basis.standard 9 :=
  .seq (.op (Op.bin .shiftRight 8 0 7)) <|
  .seq (.op (Op.bin .and 8 8 5)) <|
  .seq (.op (Op.bin .shiftLeft 8 8 3)) <|
  .seq (.op (Op.bin .add 4 4 8)) <|
  .seq (.op (Op.bin .add 3 3 5)) <|
  .seq (.op (.const 6 0)) <|
  .seq (.op (.const 7 0))
       (.op (.const 8 0))

private def projectLoopBody : Code Basis.standard 9 :=
  .seq (.op (Op.bin .add 6 1 3)) <|
  .seq (.op (.load 7 6)) projectTail

/-- Extract the source bits listed at consecutive memory positions. Registers 0–2 hold the
record, the first position address and the number of positions. Register 4 holds the result. -/
def projectRecordCode : Code Basis.standard 9 :=
  .seq (.op (.const 3 0)) <|
  .seq (.op (.const 4 0)) <|
  .seq (.op (.const 5 1)) <|
  .seq (.op (.const 6 0)) <|
  .seq (.op (.const 7 0)) <|
  .seq (.op (.const 8 0))
       (.loop (.lt 3 2) projectLoopBody)

/-- Projecting through `length` stored positions takes at most `12*length+8` instructions and
only reads the row. The result fits when the row length is at most the hardware width. -/
theorem projectRecordCode_execBounded {W L : ℕ} {x : Data 9} (hW : 0 < W)
    (hrecord : Fits W (x.regs 0)) (hwidth : x.regs 2 ≤ W)
    (hend : Fits W (x.regs 1 + x.regs 2)) (hL : x.regs 1 + x.regs 2 ≤ L) :
    ∃ y, ExecBounded W L projectRecordCode x y (12 * x.regs 2 + 8) ∧
      y.regs 4 = projectRecord (x.regs 0) (fun i => x.mem (x.regs 1 + i)) (x.regs 2) ∧
      y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧ y.regs 2 = x.regs 2 ∧ y.mem = x.mem := by
  let length := x.regs 2
  let position (i : ℕ) := x.mem (x.regs 1 + i)
  let result (i : ℕ) := projectRecord (x.regs 0) position i
  let states (i : ℕ) : Data 9 :=
    (((((x.set 3 i).set 4 (result i)).set 5 1).set 6 0).set 7 0).set 8 0
  have hOne : Fits W 1 := Nat.one_lt_two_pow hW.ne'
  have hZero : Fits W 0 := hOne.of_le (by decide)
  have hResult (i : ℕ) (hi : i ≤ length) : Fits W (result i) :=
    (projectRecord_lt _ _ i).trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (hi.trans hwidth))
  have hstep (i : ℕ) (hi : i < length) :
      ExecBounded W L projectLoopBody (states i) (states (i + 1)) 10 := by
    let addr := x.regs 1 + i
    let s := (states i).set 6 addr
    let t := s.set 7 (position i)
    have ha : addr < x.regs 1 + length := Nat.add_lt_add_left hi _
    have haddr : Fits W addr := hend.of_le ha.le
    have hs : ExecBounded W L (.op (Op.bin .add 6 1 3)) (states i) s 1 := by
      unfold s
      have he : BinOp.add.eval ((states i).regs 1) ((states i).regs 3) = addr := by
        simp [states, Data.set, BinOp.eval, addr]
      simpa only [he] using (ExecBounded.bin (d := 6) (f := .add) (i := 1) (j := 3)
        (show Fits W (BinOp.add.eval ((states i).regs 1) ((states i).regs 3)) by rwa [he]))
    have hload : ExecBounded (B := Basis.standard) W L (.op (.load 7 6)) s t 1 := by
      have hs6 : s.regs 6 = addr := by simp [s, Data.set]
      have hmem : s.mem (s.regs 6) = position i := by simp [hs6, s, states, addr, position]
      simpa only [hmem] using (ExecBounded.load (B := Basis.standard) (d := 7) (a := 6)
        (show s.regs 6 < L by rw [hs6]; exact ha.trans_le hL))
    have ht0 : t.regs 0 = x.regs 0 := by simp [t, s, states, Data.set]
    have ht3 : t.regs 3 = i := by simp [t, s, states, Data.set]
    have ht4 : t.regs 4 = result i := by simp [t, s, states, Data.set]
    have ht5 : t.regs 5 = 1 := by simp [t, s, states, Data.set]
    have ht7 : t.regs 7 = position i := by simp [t, Data.set]
    have hshift : Fits W (x.regs 0 >>> position i) := hrecord.of_le (Nat.shiftRight_le ..)
    have hd : ((x.regs 0 >>> position i) &&& 1) ≤ 1 := by
      have := Nat.and_two_pow_sub_one_eq_mod (x.regs 0 >>> position i) 1
      change (x.regs 0 >>> position i) &&& 1 = (x.regs 0 >>> position i) % 2 at this
      omega
    have hlow : Fits W ((x.regs 0 >>> position i) &&& 1) := hOne.of_le hd
    have hdigit : Fits W (((x.regs 0 >>> position i) &&& 1) * 2 ^ i) :=
      ((Nat.mul_le_mul_right (2 ^ i) hd).trans_lt (by simpa using
        (Nat.pow_lt_pow_right Nat.one_lt_two (hi.trans_le hwidth))))
    have hins : Fits W (i + 1) := hend.of_le (by dsimp only [length] at hi; omega)
    have hsum : Fits W (result i + ((x.regs 0 >>> position i) &&& 1) * 2 ^ i) :=
      hResult (i + 1) (by omega)
    have htail : Exec W projectTail t (states (i + 1)) 8 := by
      unfold projectTail
      wram_exec [ht0, ht3, ht4, ht5, ht7, Nat.shiftLeft_eq, hshift, hlow, hdigit, hins, hsum]
      ext a
      · fin_cases a <;> simp [states, t, s, result, projectRecord, Data.set]
      · rfl
    have hb : ExecBounded W L projectTail t (states (i + 1)) 8 :=
      (ExecBoundedExact.of_exec_regOnly (by simp [projectTail, IsRegOnlyCode, IsRegOnlyOp, Op.bin]) htail).within
    exact hs.seq (hload.seq hb)
  have hlo (i : ℕ) (hi : i < length) : (Cond.lt (3 : Fin 9) 2).Holds (states i) := by
    simpa [Cond.holds_lt, states, Data.set, length] using hi
  have hstop : ¬ (Cond.lt (3 : Fin 9) 2).Holds (states length) := by
    simp [Cond.holds_lt, states, Data.set, length]
  have hloop := ExecBounded.loop states length 10 hlo hstop hstep
  let z0 := x.set 3 0
  let z1 := z0.set 4 0
  let z2 := z1.set 5 1
  let z3 := z2.set 6 0
  let z4 := z3.set 7 0
  have hi0 : ExecBounded (B := Basis.standard) W L (.op (.const 3 0)) x z0 1 := ExecBounded.const hZero
  have hi1 : ExecBounded (B := Basis.standard) W L (.op (.const 4 0)) z0 z1 1 := ExecBounded.const hZero
  have hi2 : ExecBounded (B := Basis.standard) W L (.op (.const 5 1)) z1 z2 1 := ExecBounded.const hOne
  have hi3 : ExecBounded (B := Basis.standard) W L (.op (.const 6 0)) z2 z3 1 := ExecBounded.const hZero
  have hi4 : ExecBounded (B := Basis.standard) W L (.op (.const 7 0)) z3 z4 1 := ExecBounded.const hZero
  have hi5 : ExecBounded (B := Basis.standard) W L (.op (.const 8 0)) z4 (states 0) 1 := ExecBounded.const hZero
  refine ⟨states length, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · exact (hi0.seq (hi1.seq (hi2.seq (hi3.seq (hi4.seq (hi5.seq hloop)))))).mono (by omega)
  all_goals simp [states, Data.set, result, length, position]

end DesignPIR.Lib.TwoServers
