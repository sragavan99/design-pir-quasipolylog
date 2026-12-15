import DesignPIR.Lib.RTwoTime.FiniteRoles
import DesignPIR.Lib.RamKit.PackedLayout

/-! A constant-time dispatch on finitely many database lengths. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM WordRAM RTwoTime RamKit

/-- Encode the selected sizes below `limit` in one program constant. -/
noncomputable def finiteSizeMask (limit : ℕ) (selected : ℕ → Prop) : ℕ := by
  classical
  exact wordOfBits (m := limit) (fun i => if selected i.val then 1 else 0)

theorem finite_size_mask_lt (limit : ℕ) (selected : ℕ → Prop) :
    finiteSizeMask limit selected < 2 ^ limit :=
  word_of_bits_lt _

theorem word_bit_finite_size_mask (limit n : ℕ) (selected : ℕ → Prop) :
    wordBit (finiteSizeMask limit selected) n = 1 ↔ n < limit ∧ selected n := by
  classical
  rw [finiteSizeMask, word_bit_word_of_bits]
  by_cases h : n < limit
  · simp only [h, dite_eq_left, true_and]
    by_cases hs : selected n
    · simp [hs, ZMod.val_one]
    · simp [hs]
  · simp [h]

private def finiteGuardTest {r : ℕ} (addr word : Fin r) (mask : ℕ) :
    Code Basis.standard r :=
  .seq (.op (.const addr mask)) <|
  .seq (.op (.bin .shiftRight addr addr word)) <|
  .seq (.op (.const word 1)) <|
  .op (.bin .and addr addr word)

/-- The word at input address 1 is the database length. Select the small branch when
its bit is set in the program's mask. The two scratch registers are caller-provided. -/
def finiteGuardCode {r : ℕ} (addr word : Fin r) (mask : ℕ)
    (small large : Code Basis.standard r) : Code Basis.standard r :=
  .seq (.op (.const addr 1)) <|
  .seq (.op (.load word addr)) <|
  .seq (finiteGuardTest addr word mask) <|
  .branch (.eq addr word) small large

private theorem finiteGuardTest_exec {r W : ℕ} {x : Data r} {addr word : Fin r} {mask : ℕ}
    (hne : addr ≠ word) (hW : 0 < W) (hMask : Fits W mask) :
    ∃ y, Exec W (finiteGuardTest addr word mask) x y 4 ∧
      y.regs addr = wordBit mask (x.regs word) ∧ y.regs word = 1 ∧
      LookupFrame addr word x y := by
  have hShift : Fits W (mask >>> x.regs word) := hMask.of_le (Nat.shiftRight_le _ _)
  have hBit : Fits W (wordBit mask (x.regs word)) :=
    (word_bit_lt _ _).trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hW)
  have hOne := fits_one hW.ne'
  have hne' := hne.symm
  unfold finiteGuardTest
  wram_exec (disch := assumption) [hne, hne', hMask, hShift, hBit, hOne, wordBit]
  refine ⟨?_, ?_, rfl, ?_⟩
  · wram_simp [hne, hne', wordBit]
  · wram_simp [hne, hne']
  · intro k ha hw
    wram_simp [ha, hw]

/-- The guard costs at most eight instructions and only changes its two scratch registers before
entering the selected body. -/
theorem finiteGuardCode_exec {r W B T : ℕ} {x : Data r}
    {addr word : Fin r} (hne : addr ≠ word) (hW : 0 < W) (hB : 1 < B)
    {mask : ℕ} (hMask : Fits W mask) {small large : Code Basis.standard r}
    (Q : Data r → Prop)
    (hBody : ∀ z, LookupFrame addr word x z →
      ∃ y, ExecBounded W B
        (if wordBit mask (x.mem 1) = 1 then small else large) z y T ∧ Q y) :
    ∃ y, ExecBounded W B (finiteGuardCode addr word mask small large) x y (T + 8) ∧ Q y := by
  let a := x.set addr 1
  let b := a.set word (x.mem 1)
  have ha : ExecBounded (B := Basis.standard) W B (.op (.const addr 1)) x a 1 :=
    ExecBounded.const (fits_one hW.ne')
  have hb : ExecBounded (B := Basis.standard) W B (.op (.load word addr)) a b 1 := by
    have haddr : a.regs addr = 1 := by simp [a, Data.set]
    simpa only [b, haddr, a, Data.set_mem] using
      (ExecBounded.load (w := W) (x := a) (d := word) (show a.regs addr < B by rwa [haddr]))
  have hFrame : LookupFrame addr word x b := by
    refine ⟨rfl, fun k ha hw => ?_⟩
    simp [b, a, Data.set, ha, hw]
  have hWord : b.regs word = x.mem 1 := by simp [b, Data.set]
  obtain ⟨z, hz, hA, hI, hZ⟩ := finiteGuardTest_exec (x := b) hne hW hMask
  have hRegOnly : IsRegOnlyCode (finiteGuardTest addr word mask) := by
    repeat' constructor
  have hTest : ExecBounded W B (finiteGuardTest addr word mask) b z 4 :=
    ExecBounded.of_execWithin_regOnly hRegOnly hz.within
  have hCond : (Cond.eq addr word).Holds z ↔ wordBit mask (x.mem 1) = 1 := by
    simp only [Cond.Holds, hA, hI, hWord]
  obtain ⟨y, he, hQ⟩ := hBody z (hFrame.trans hZ)
  unfold finiteGuardCode
  by_cases h : wordBit mask (x.mem 1) = 1
  · rw [ite_eq_left h] at he
    exact ⟨y, (ha.seq (hb.seq (hTest.seq (he.branch_pos (hCond.mpr h))))).mono (by omega), hQ⟩
  · rw [ite_eq_right h] at he
    exact ⟨y, (ha.seq (hb.seq (hTest.seq (he.branch_neg (fun h' => h (hCond.mp h')))))).mono
      (by omega), hQ⟩

end DesignPIR.Lib.RTreeTime
