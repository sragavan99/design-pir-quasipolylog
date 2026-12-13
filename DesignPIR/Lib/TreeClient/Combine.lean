import DesignPIR.Lib.TreeClient.BitArrays
import DesignPIR.Lib.TreeBuild.Parameters

namespace DesignPIR.Lib.TreeClient

open Cslib.WordRAM DesignPIR.Lib.RamKit

private def recordBody : Code Basis.standard 8 :=
  .seq (.op (.bin .shiftRight 5 0 3)) <|
    .seq (.op (.bin .and 5 5 4)) <|
    .seq (.op (.bin .add 6 1 3)) <|
    .seq (.op (.store 6 5)) <|
    .op (.bin .add 3 3 4)

/-- Expand the record bits of an input index into a scratch vector. Registers 0, 1, 2 hold the
zero-based index, destination base and record length. -/
def recordBitsCode : Code Basis.standard 8 :=
  .seq (.op (.const 3 0)) <|
    .seq (.op (.const 4 1)) <|
    .loop (.lt 3 2) recordBody

private def RecordInvariant (x : Data 8) (i : ℕ) (y : Data 8) : Prop :=
  y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧ y.regs 2 = x.regs 2 ∧ y.regs 3 = i ∧ y.regs 4 = 1 ∧
  (∀ j < i, y.mem (x.regs 1 + j) = wordBit (x.regs 0) j) ∧
  (∀ addr, Outside (x.regs 1) i addr → y.mem addr = x.mem addr)

theorem recordBitsCode_execWithin {W : ℕ} (x : Data 8) (hW : 0 < W)
    (hFit : Fits W (x.regs 1 + x.regs 2)) (hIndex : Fits W (x.regs 0)) :
    ∃ y, ExecWithin W recordBitsCode x y (7 * x.regs 2 + 4) ∧
      y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧ y.regs 2 = x.regs 2 ∧
      BitsAt (x.regs 1) y.mem (bitsOfWord (x.regs 2) (x.regs 0)) ∧
      ∀ addr, Outside (x.regs 1) (x.regs 2) addr → y.mem addr = x.mem addr := by
  have hOne : Fits W 1 := Nat.one_lt_two_pow (by omega)
  apply WP.exists_execWithin
  unfold recordBitsCode
  wram_exec [hOne]
  apply WP.name
  intro z hz
  have hZero : z.regs 3 = 0 := by subst z; wram_simp
  have hInit : RecordInvariant x (z.regs 3) z := by
    subst z
    wram_simp [RecordInvariant]
    exact ⟨fun _ h => h.elim, fun _ _ => trivial⟩
  obtain ⟨y, he, hy, _⟩ := ExecWithin.loop_count (body := recordBody) (index := 3) (limit := 2)
    (T := 5) (RecordInvariant x) (fun _ h => h.2.2.1) (by
      intro s hs hi
      obtain ⟨h0, h1, h2, _, h4, hPrefix, hFrame⟩ := hs
      have hShift : Fits W (x.regs 0 >>> s.regs 3) :=
        hIndex.of_le (Nat.shiftRight_le ..)
      have hBit : Fits W ((x.regs 0 >>> s.regs 3) &&& 1) :=
        hOne.of_le (Nat.le_of_lt_succ (word_bit_lt ..))
      have ha : Fits W (x.regs 1 + s.regs 3) := hFit.of_le (by omega)
      have hInc : Fits W (s.regs 3 + 1) := hFit.of_le (by omega)
      apply WP.exists_execWithin
      unfold recordBody
      wram_exec [h0, h1, h4, hShift, hBit, ha, hInc]
      wram_simp [RecordInvariant, h0, h1, h2, h4]
      have hWrite := prefix_write_step (z := Function.update s.mem (x.regs 1 + s.regs 3)
        (wordBit (x.regs 0) (s.regs 3))) hPrefix (fun a ha => hFrame a (by unfold Outside; omega)) rfl
      exact ⟨hWrite.1, fun addr h => hWrite.2 addr (by unfold Outside at h; omega)⟩) (by omega) hInit
  obtain ⟨h0, h1, h2, _, _, hPrefix, hFrame⟩ := hy
  refine WP.of_execWithin he ⟨by simp [hZero, Nat.mul_comm], h0, h1, h2, ?_, hFrame⟩
  intro i
  rw [bits_of_word_val]
  exact hPrefix i.val i.isLt

theorem bitsOfWord_eq_record {n : ℕ} (i : Fin n) :
    bitsOfWord (lagrangeWidth (firstTreeStage n)) i.val = TreeBuild.record n i := by
  funext j
  apply ZMod.val_injective
  rw [bits_of_word_val, TreeBuild.record_apply, test_bit_eq_decide_word_bit]
  have hBit := word_bit_lt i.val j.val
  by_cases h : wordBit i.val j.val = 1
  · simp [h, ZMod.val_one]
  · have hZero : wordBit i.val j.val = 0 := by omega
    simp [hZero]

private def addBitsBody : Code Basis.standard 10 :=
  .seq (.op (.bin .add 6 0 4)) <|
    .seq (.op (.load 7 6)) <|
    .seq (.op (.bin .add 6 1 4)) <|
    .seq (.op (.load 8 6)) <|
    .seq (.op (.bin .xor 7 7 8)) <|
    .seq (.op (.bin .add 6 2 4)) <|
    .seq (.op (.store 6 7)) <|
    .op (.bin .add 4 4 5)

/-- Add two unpacked bit vectors into a fresh destination. Registers 0, 1 are the operands,
2 the destination and 3 the common length. -/
def addBitsCode : Code Basis.standard 10 :=
  .seq (.op (.const 4 0)) <|
    .seq (.op (.const 5 1)) <|
    .loop (.lt 4 3) addBitsBody

private def AddBitsInvariant {N : ℕ} (left right : Bits N) (x : Data 10) (i : ℕ) (y : Data 10) : Prop :=
  y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧ y.regs 2 = x.regs 2 ∧ y.regs 3 = N ∧
  y.regs 4 = i ∧ y.regs 5 = 1 ∧
  (∀ j : Fin N, j.val < i → y.mem (x.regs 2 + j.val) = (left j + right j).val) ∧
  (∀ addr, Outside (x.regs 2) i addr → y.mem addr = x.mem addr)

theorem addBitsCode_execWithin {W N : ℕ} (left right : Bits N) (x : Data 10) (hW : 0 < W)
    (hLen : x.regs 3 = N) (hFit : Fits W (x.regs 2 + N))
    (hSepL : x.regs 0 + N ≤ x.regs 2) (hSepR : x.regs 1 + N ≤ x.regs 2)
    (hLeft : BitsAt (x.regs 0) x.mem left) (hRight : BitsAt (x.regs 1) x.mem right) :
    ∃ y, ExecWithin W addBitsCode x y (10 * N + 4) ∧
      y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧ y.regs 2 = x.regs 2 ∧ y.regs 3 = N ∧
      BitsAt (x.regs 2) y.mem (fun j => left j + right j) ∧
      ∀ addr, Outside (x.regs 2) N addr → y.mem addr = x.mem addr := by
  have hOne : Fits W 1 := Nat.one_lt_two_pow (by omega)
  apply WP.exists_execWithin
  unfold addBitsCode
  wram_exec [hOne]
  apply WP.name
  intro z hz
  have hZero : z.regs 4 = 0 := by subst z; wram_simp
  have hInit : AddBitsInvariant left right x (z.regs 4) z := by
    subst z
    wram_simp [AddBitsInvariant, hLen]
    exact ⟨fun _ h => h.elim, fun _ _ => trivial⟩
  obtain ⟨y, he, hy, _⟩ := ExecWithin.loop_count (body := addBitsBody) (index := 4) (limit := 3)
    (T := 8) (AddBitsInvariant left right x) (fun _ h => h.2.2.2.1) (by
      intro s hs hi
      obtain ⟨h0, h1, h2, h3, _, h5, hPrefix, hFrame⟩ := hs
      let i : Fin N := ⟨s.regs 4, hi⟩
      have hReadL : s.mem (x.regs 0 + s.regs 4) = (left i).val := by
        rw [hFrame _ (Or.inl (by omega))]
        exact hLeft i
      have hReadR : s.mem (x.regs 1 + s.regs 4) = (right i).val := by
        rw [hFrame _ (Or.inl (by omega))]
        exact hRight i
      have ha : Fits W (x.regs 0 + s.regs 4) := hFit.of_le (by omega)
      have hb : Fits W (x.regs 1 + s.regs 4) := hFit.of_le (by omega)
      have hc : Fits W (x.regs 2 + s.regs 4) := hFit.of_le (by omega)
      have hInc : Fits W (s.regs 4 + 1) := hFit.of_le (by omega)
      have hAdded : Fits W ((left i).val ^^^ (right i).val) := by
        rw [← bit_val_add]
        exact hOne.of_le (Nat.le_of_lt_succ (ZMod.val_lt _))
      apply WP.exists_execWithin
      unfold addBitsBody
      wram_exec [h0, h1, h2, h5, hReadL, hReadR, ha, hb, hc, hInc, hAdded]
      wram_simp [AddBitsInvariant, h0, h1, h2, h3, h5]
      constructor
      · intro j hj
        change Function.update s.mem (x.regs 2 + s.regs 4)
          ((left i).val ^^^ (right i).val) (x.regs 2 + j.val) = _
        by_cases hEq : j.val = s.regs 4
        · have hji : j = i := Fin.ext hEq
          rw [hEq, Function.update_self, hji, ← bit_val_add]
        · rw [Function.update_of_ne (by omega)]
          exact hPrefix j (by omega)
      · intro addr hOut
        change Function.update s.mem (x.regs 2 + s.regs 4)
          ((left i).val ^^^ (right i).val) addr = _
        rw [Function.update_of_ne (by unfold Outside at hOut; omega)]
        exact hFrame addr (by unfold Outside at *; omega)) (by omega) hInit
  obtain ⟨h0, h1, h2, h3, _, _, hPrefix, hFrame⟩ := hy
  exact WP.of_execWithin he ⟨by simp [hZero, Nat.mul_comm], h0, h1, h2, h3,
    fun j => hPrefix j j.isLt, hFrame⟩

end DesignPIR.Lib.TreeClient
