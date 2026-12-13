import DesignPIR.Lib.TwoBuild.Client
import DesignPIR.Lib.RamKit.Encoding
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! Read the target's letters on one increasing array of positions. -/

namespace DesignPIR.Lib.TwoClient

open Cslib.WordRAM Finset

/-- Restrict a binary record to the first indicated positions and encode the result. -/
def recordProjection (record base : ℕ) (mem : ℕ → ℕ) (count : ℕ) : ℕ :=
  ∑ i ∈ range count, RamKit.wordBit record (mem (base + i)) * 2 ^ i

theorem record_projection_lt (record base : ℕ) (mem : ℕ → ℕ) (count : ℕ) :
    recordProjection record base mem count < 2 ^ count := by
  induction count with
  | zero => simp [recordProjection]
  | succ i ih =>
    have hd : RamKit.wordBit record (mem (base + i)) ≤ 1 :=
      Nat.le_of_lt_succ (RamKit.word_bit_lt _ _)
    have hmul : RamKit.wordBit record (mem (base + i)) * 2 ^ i ≤ 2 ^ i := by
      simpa only [one_mul] using Nat.mul_le_mul_right (2 ^ i) hd
    rw [recordProjection, Finset.sum_range_succ, pow_succ, mul_two]
    exact Nat.add_lt_add_of_lt_of_le ih hmul

private def recordProjectionBody : Code Basis.standard 7 :=
  .seq (.op (.bin .add 5 0 4)) <|
  .seq (.op (.load 5 5)) <|
  .seq (.op (.bin .shiftRight 5 2 5)) <|
  .seq (.op (.bin .and 5 5 6)) <|
  .seq (.op (.bin .shiftLeft 5 5 4)) <|
  .seq (.op (.bin .add 3 3 5)) (.op (.bin .add 4 4 6))

/-- Registers 0 and 1 describe an array of positions. Read the corresponding letters of
the target in register 2 and assemble their binary word in register 3. -/
def recordProjectionCode : Code Basis.standard 7 :=
  .seq (.op (.const 3 0)) <|
  .seq (.op (.const 4 0)) <|
  .seq (.op (.const 6 1)) (.loop (.lt 4 1) recordProjectionBody)

theorem record_projection_code_exec {W base count target : ℕ} (x : Data 7)
    (hbase : x.regs 0 = base) (hcount : x.regs 1 = count) (htarget : x.regs 2 = target)
    (haddr : Fits W (base + count)) (hrecord : Fits W target) (hbits : count < W) :
    ∃ y, ExecWithin W recordProjectionCode x y (9 * count + 5) ∧ y.mem = x.mem ∧
      y.regs 0 = base ∧ y.regs 1 = count ∧ y.regs 2 = target ∧
      y.regs 3 = recordProjection target base x.mem count := by
  let I (i : ℕ) (y : Data 7) : Prop :=
    y.regs 0 = base ∧ y.regs 1 = count ∧ y.regs 2 = target ∧ y.regs 6 = 1 ∧
      y.regs 3 = recordProjection target base x.mem i ∧ y.mem = x.mem
  have hbody (s : Data 7) (hI : I (s.regs 4) s) (hi : s.regs 4 < count) :
      ∃ z, ExecWithin W recordProjectionBody s z 7 ∧ I (s.regs 4 + 1) z ∧
        z.regs 4 = s.regs 4 + 1 := by
    obtain ⟨h0, h1, h2, h6, h3, hm⟩ := hI
    let i := s.regs 4
    let pos := x.mem (base + i)
    let digit := RamKit.wordBit target pos
    have ha : Fits W (base + i) := haddr.of_le (by omega)
    have hshift : Fits W (target >>> pos) := hrecord.of_le (Nat.shiftRight_le _ _)
    have hd : Fits W digit := (RamKit.word_bit_lt _ _).trans_le
      (by simpa using Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) (show 1 ≤ W by omega))
    have hsmall (v : ℕ) (hv : v < 2 ^ (i + 1)) : Fits W v :=
      hv.trans_le (Nat.pow_le_pow_right two_pos (by omega))
    have hmul : Fits W (digit * 2 ^ i) := by
      apply hsmall
      rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_right (RamKit.word_bit_lt _ _) (Nat.two_pow_pos _)
    have hshl : Fits W (digit <<< i) := by simpa only [Nat.shiftLeft_eq] using hmul
    have hsum : recordProjection target base x.mem (i + 1) =
        recordProjection target base x.mem i + digit * 2 ^ i := by
      exact Finset.sum_range_succ _ _
    have hadd : Fits W (recordProjection target base x.mem i + digit <<< i) := by
      rw [Nat.shiftLeft_eq, ← hsum]
      exact hsmall _ (record_projection_lt _ _ _ _)
    have hinc : Fits W (i + 1) := haddr.of_le (by omega)
    unfold digit RamKit.wordBit pos i at hd hshl hadd
    apply WP.exists_execWithin
    unfold recordProjectionBody
    wram_exec [h0, h2, h3, h6, hm, ha, hshift, hd, hshl, hadd, hinc, i, pos, digit]
    wram_simp [I, h0, h1, h2, h3, h6, hm, hsum, i, pos, digit, RamKit.wordBit, Nat.shiftLeft_eq]
  let x1 := x.set 3 0
  let x2 := x1.set 4 0
  let x3 := x2.set 6 1
  have hf0 : Fits W 0 := Nat.two_pow_pos W
  have hf1 : Fits W 1 := Nat.one_lt_two_pow (by omega)
  have h1 : Exec (B := Basis.standard) W (.op (.const 3 0)) x x1 1 := Exec.const hf0
  have h2 : Exec (B := Basis.standard) W (.op (.const 4 0)) x1 x2 1 := Exec.const hf0
  have h3 : Exec (B := Basis.standard) W (.op (.const 6 1)) x2 x3 1 := Exec.const hf1
  have hzero : x3.regs 4 = 0 := by simp [x3, x2, Data.set]
  have hstart : I (x3.regs 4) x3 := by
    simp [I, x3, x2, x1, Data.set, hbase, hcount, htarget, recordProjection]
  obtain ⟨y, he, ⟨hb, hc, ht, _, hp, hm⟩, _⟩ :=
    ExecWithin.loop_count (index := 4) (limit := 1) (N := count) I
      (fun _ h => h.2.1) hbody (by omega) hstart
  refine ⟨y, ?_, hm, hb, hc, ht, hp⟩
  exact (h1.within.seq (h2.within.seq (h3.within.seq he))).mono (by rw [hzero]; omega)

/-- The numerical projection agrees with the digit order of the canonical table. -/
theorem record_projection_eq_word_code {n : ℕ} (i : Fin n)
    (u : Finset (Fin (lagrangeWidth (firstTreeStage n)))) {base : ℕ} {mem : ℕ → ℕ}
    (h : ∀ k : Fin u.card, mem (base + k.val) = (u.orderIsoOfFin rfl k).val.val) :
    recordProjection i.val base mem u.card =
      (TwoBuild.wordCode TwoBuild.binaryLetter u (fun p => TwoBuild.record n i p)).val := by
  let letters (p : u) := TwoBuild.record n i p
  rw [TwoBuild.wordCode_val (Alphabet := F2) TwoBuild.binaryLetter u letters]
  unfold recordProjection
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  rw [h]
  change _ = (letters (u.orderIsoOfFin rfl k)).val * 2 ^ k.val
  congr 1
  unfold letters
  rw [TreeBuild.record_apply, RamKit.test_bit_eq_decide_word_bit]
  let d := RamKit.wordBit i.val (u.orderIsoOfFin rfl k).val.val
  change d = (if decide (d = 1) = true then (1 : F2) else 0).val
  have hdlt : d < 2 := RamKit.word_bit_lt _ _
  by_cases hd : d = 1
  · simp [hd, ZMod.val_one_eq_one_mod]
  · have hz : d = 0 := by omega
    simp [hz]

end DesignPIR.Lib.TwoClient
