import DesignPIR.Lib.TreeClient.Combine
import DesignPIR.Lib.TreeMain.BoundedCalls

/-! Address certificates for the tree client's unpacked record and seed arrays. -/

open private recordBody from DesignPIR.Lib.TreeClient.Combine
open private unpackBody from DesignPIR.Lib.TreeClient.BitArrays

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit TreeClient

/-- A bounded execution and an ordinary execution of the same deterministic code have
the same step count and state. -/
theorem bounded_of_same_exec {r W L T U : ℕ} {c : Code Basis.standard r} {x y z : Data r}
    (h : ExecWithin W c x y T) (hb : ExecBounded W L c x z U) : ExecBounded W L c x y T := by
  obtain ⟨m, hm, he⟩ := h
  obtain ⟨k, _, hbe⟩ := hb
  obtain ⟨rfl, rfl⟩ := he.unique hbe.toExec
  exact ⟨m, hm, hbe⟩

/-- Prove a register instruction with the result written in the convenient arithmetic form. -/
theorem client_bin_bounded {r W L v : ℕ} {x : Data r} {d i j : Fin r} {f : BinOp}
    (hv : f.eval (x.regs i) (x.regs j) = v) (hFit : Fits W v) :
    ExecBounded W L (.op (.bin f d i j)) x (x.set d v) 1 := by
  subst v
  exact ExecBounded.bin hFit

private def recordRegisters (x : Data 8) (i : ℕ) (s : Data 8) : Prop :=
  s.regs 0 = x.regs 0 ∧ s.regs 1 = x.regs 1 ∧ s.regs 2 = x.regs 2 ∧
    s.regs 3 = i ∧ s.regs 4 = 1

/-- Expanding the record reads only registers and stores within the destination interval. -/
theorem record_bits_execBounded {W L : ℕ} (x : Data 8) (hW : 0 < W)
    (hFit : Fits W (x.regs 1 + x.regs 2)) (hIndex : Fits W (x.regs 0))
    (hBelow : x.regs 1 + x.regs 2 ≤ L) :
    ∃ y, ExecBounded W L recordBitsCode x y (7 * x.regs 2 + 4) ∧
      y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧ y.regs 2 = x.regs 2 ∧
      BitsAt (x.regs 1) y.mem (bitsOfWord (x.regs 2) (x.regs 0)) ∧
      ∀ addr, Outside (x.regs 1) (x.regs 2) addr → y.mem addr = x.mem addr := by
  have hOne : Fits W 1 := Nat.one_lt_two_pow hW.ne'
  let start := (x.set 3 0).set 4 1
  have hStart : recordRegisters x 0 start := by simp [recordRegisters, start, Data.set]
  obtain ⟨z, hz, _, _⟩ := TreeMain.execBounded_loop_count
      (W := W) (L := L) (body := recordBody) (index := 3) (limit := 2) (T := 5)
      (N := x.regs 2) (recordRegisters x) (fun _ h => h.2.2.1) (by
    intro s hS hi
    obtain ⟨h0, h1, h2, _, h4⟩ := hS
    let bit := wordBit (x.regs 0) (s.regs 3)
    let a := s.set 5 (x.regs 0 >>> s.regs 3)
    let b := a.set 5 bit
    let c := b.set 6 (x.regs 1 + s.regs 3)
    let d := c.write (x.regs 1 + s.regs 3) bit
    let next := d.set 3 (s.regs 3 + 1)
    have ea : ExecBounded W L (.op (.bin .shiftRight 5 0 3)) s a 1 :=
      client_bin_bounded (by simp only [BinOp.eval, h0]) (hIndex.of_le (Nat.shiftRight_le ..))
    have eb : ExecBounded W L (.op (.bin .and 5 5 4)) a b 1 :=
      client_bin_bounded (by simp [a, bit, wordBit, BinOp.eval, Data.set, h4])
        (hOne.of_le (Nat.le_of_lt_succ (word_bit_lt ..)))
    have ec : ExecBounded W L (.op (.bin .add 6 1 3)) b c 1 :=
      client_bin_bounded (by simp [a, b, Data.set, BinOp.eval, h1]) (hFit.of_le (by omega))
    have ed : ExecBounded (B := Basis.standard) W L (.op (.store 6 5)) c d 1 := by
      have hAddr : c.regs 6 = x.regs 1 + s.regs 3 := by simp [c, Data.set]
      have hBit : c.regs 5 = bit := by simp [a, b, c, Data.set]
      have hAccess : c.regs 6 < L := by rw [hAddr]; omega
      simpa only [hAddr, hBit, d] using (ExecBounded.store (B := Basis.standard)
        (w := W) (s := 5) hAccess)
    have en : ExecBounded W L (.op (.bin .add 3 3 4)) d next 1 :=
      client_bin_bounded (by simp [a, b, c, d, Data.set, Data.write, BinOp.eval, h4])
        (hFit.of_le (by omega))
    refine ⟨next, ea.seq (eb.seq (ec.seq (ed.seq en))), ?_, ?_⟩
    · simp [recordRegisters, a, b, c, d, next, Data.set, Data.write, h0, h1, h2, h4]
    · simp [next, Data.set]) (x := start) (by simp [start, Data.set]) (by
      simpa only [show start.regs 3 = 0 by simp [start, Data.set]] using hStart)
  have hBound : ExecBounded W L recordBitsCode x z (7 * x.regs 2 + 4) := by
    have hb := (ExecBounded.const (B := Basis.standard) (w := W) (L := L)
      (d := (3 : Fin 8)) (x := x) (hOne.of_le (by decide : 0 ≤ 1))).seq
      ((ExecBounded.const (d := 4) hOne).seq hz)
    apply hb.mono
    simp only [start, Data.set_regs_self, Data.set_regs_of_ne (by decide : (3 : Fin 8) ≠ 4), Nat.sub_zero]
    omega
  obtain ⟨y, hy, hp⟩ := recordBitsCode_execWithin x hW hFit hIndex
  exact ⟨y, bounded_of_same_exec hy hBound, hp⟩

private def unpackRegisters {W N : ℕ} (xs : Bits N) (x : Data 10) (i : ℕ) (s : Data 10) : Prop :=
  s.regs 0 = x.regs 0 ∧ s.regs 1 = x.regs 1 ∧ s.regs 2 = N ∧ s.regs 3 = 1 ∧
    s.regs 4 = i ∧ Block.HoldsList (x.regs 0) (pack W xs) s.mem

/-- Unpack a seed or a leaf answer without accessing beyond the packed input and bit array. -/
theorem unpack_execBounded {W L N : ℕ} (xs : Bits N) (x : Data 10)
    (hW : 0 < W) (hLen : x.regs 2 = N) (hFit : Fits W (x.regs 1 + N))
    (hBelow : x.regs 1 + N ≤ L) (hDisjoint : x.regs 0 + (pack W xs).length ≤ x.regs 1)
    (hPack : Block.HoldsList (x.regs 0) (pack W xs) x.mem) :
    ∃ y, ExecBounded W L unpackCode x y (13 * N + 4) ∧ y.regs 0 = x.regs 0 ∧
      y.regs 1 = x.regs 1 ∧ y.regs 2 = N ∧ BitsAt (x.regs 1) y.mem xs ∧
      ∀ addr, Outside (x.regs 1) N addr → y.mem addr = x.mem addr := by
  have hOne : Fits W 1 := Nat.one_lt_two_pow hW.ne'
  let start := (x.set 3 1).set 4 0
  have hStart : unpackRegisters (W := W) xs x 0 start := by
    simp [unpackRegisters, start, Data.set, hLen, hPack]
  obtain ⟨z, hz, _, _⟩ := TreeMain.execBounded_loop_count
      (W := W) (L := L) (body := unpackBody) (index := 4) (limit := 2) (T := 11)
      (N := N) (unpackRegisters (W := W) xs x) (fun _ h => h.2.2.1) (by
    intro s hS hi
    obtain ⟨h0, h1, h2, h3, _, hSrc⟩ := hS
    let i : Fin N := ⟨s.regs 4, hi⟩
    have hWord := div_lt_pack_length hW xs i
    have hiVal : i.val = s.regs 4 := rfl
    have hInput : s.regs 0 + i.val / W < x.regs 1 := by omega
    obtain ⟨a, ha, ha5, ha0, ha4, haMem, haFrame⟩ :=
      read_bit_code_execBounded_of_pack (dst := 5) (base := 0) (index := 4)
        (width := 6) (addr := 7) (offset := 8) (by decide) hW i rfl
        (hFit.of_le (by omega)) (h0.symm ▸ hSrc) (hFit.of_le (by omega)) (by omega : _ < L)
    have ha1 := (haFrame 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1
    have ha2 := (haFrame 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h2
    have ha3 := (haFrame 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h3
    let b := a.set 9 (x.regs 1 + i.val)
    let c := b.write (x.regs 1 + i.val) (xs i).val
    let next := c.set 4 (i.val + 1)
    have eb : ExecBounded W L (.op (.bin .add 9 1 4)) a b 1 :=
      client_bin_bounded (by simp only [BinOp.eval, ha1, ha4]) (hFit.of_le (by omega))
    have ec : ExecBounded (B := Basis.standard) W L (.op (.store 9 5)) b c 1 := by
      have hAddr : b.regs 9 = x.regs 1 + i.val := by simp [b, Data.set]
      have hValue : b.regs 5 = (xs i).val := by simp [b, Data.set, ha5]
      have hAccess : b.regs 9 < L := by rw [hAddr]; omega
      simpa only [hAddr, hValue, c] using (ExecBounded.store (B := Basis.standard)
        (w := W) (s := 5) hAccess)
    have en : ExecBounded W L (.op (.bin .add 4 4 3)) c next 1 :=
      client_bin_bounded (by simp [b, c, Data.set, Data.write, BinOp.eval, ha3, ha4])
        (hFit.of_le (by omega))
    refine ⟨next, ha.seq (eb.seq (ec.seq en)), ?_, ?_⟩
    · have hPreserved : Block.HoldsList (x.regs 0) (pack W xs) next.mem := by
        apply hSrc.frame
        intro addr hlo hhi
        change Function.update a.mem (x.regs 1 + i.val) (xs i).val addr = s.mem addr
        rw [Function.update_of_ne (by omega), haMem]
      refine ⟨?_, ?_, ?_, ?_, ?_, hPreserved⟩ <;>
        simp [next, c, b, Data.set, Data.write, ha0, h0, ha1, ha2, ha3, hiVal]
    · simp [next, Data.set, hiVal]) (x := start) (by simp [start, Data.set]) (by
      simpa only [show start.regs 4 = 0 by simp [start, Data.set]] using hStart)
  have hBound : ExecBounded W L unpackCode x z (13 * N + 4) := by
    have hb := (ExecBounded.const (B := Basis.standard) (w := W) (L := L)
      (d := (3 : Fin 10)) (x := x) hOne).seq
      ((ExecBounded.const (d := 4) (hOne.of_le (by decide : 0 ≤ 1))).seq hz)
    apply hb.mono
    simp only [start, Data.set_regs_self, Nat.sub_zero]
    omega
  obtain ⟨y, hy, hp⟩ := unpackCode_execWithin xs x hW hLen hFit hDisjoint hPack
  exact ⟨y, bounded_of_same_exec hy hBound, hp⟩

end DesignPIR.Lib.RTreeTime
