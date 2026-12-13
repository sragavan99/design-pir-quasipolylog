import DesignPIR.Lib.Summaries.ReadField
import DesignPIR.Lib.Summaries.ChildSlotCode

/-! Bounded decoding of packed child-answer position fields. -/

namespace DesignPIR.Lib.Summaries

open Cslib.WordRAM

/-- The state after scanning a given number of packed child slots. -/
def readChildState (W base start width bound : ℕ) (mem : ℕ → ℕ) : ℕ → ChildSlotState
  | 0 => ⟨true, false, 0, 0⟩
  | i + 1 => checkChildSlot bound (readField W base (start + i * width) width mem)
      (readChildState W base start width bound mem i)

private theorem checkChildSlot_mask_fits {W bound slot : ℕ} (s : ChildSlotState)
    (hbound : bound ≤ W) (hmask : Fits W s.mask) : Fits W (checkChildSlot bound slot s).mask := by
  unfold checkChildSlot
  split
  · exact hmask
  split
  · exact hmask
  split
  · next hs =>
    split
    · exact hmask
    · next hb =>
      refine Nat.or_lt_two_pow hmask ?_
      rw [Nat.shiftLeft_eq, one_mul]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
  · exact hmask

/-- Every scanned membership mask fits its logical position bound, including rejected inputs. -/
theorem readChildState_mask_lt (W base start width bound : ℕ) (mem : ℕ → ℕ) (count : ℕ) :
    (readChildState W base start width bound mem count).mask < 2 ^ bound := by
  induction count with
  | zero => exact Nat.two_pow_pos _
  | succ i ih =>
    exact checkChildSlot_mask_fits _ (le_refl bound) ih

def childScanFieldBank : Fin 11 → Fin 22 := ![4, 9, 14, 11, 15, 16, 17, 18, 19, 20, 21]

def childScanCheckBank : Fin 9 → Fin 22 := Fin.castLE (by decide)

theorem childScanFieldBank_injective : childScanFieldBank.Injective := by decide

private theorem childScanCheckBank_injective : childScanCheckBank.Injective := by decide

def readChildAdvanceCode : Code Basis.standard 22 :=
  .seq (.op (Op.bin .add 13 13 7)) (.op (Op.bin .add 14 14 11))

def readChildBody : Code Basis.standard 22 :=
  .seq (readFieldCode.rename childScanFieldBank) <|
  .seq (childSlotStepCode.rename childScanCheckBank) readChildAdvanceCode

def readChildSetupCode : Code Basis.standard 22 :=
  .seq (.op (.const 0 1)) <|
  .seq (.op (.const 1 0)) <|
  .seq (.op (.const 2 0)) <|
  .seq (.op (.const 3 0)) <|
  .seq (.op (.const 6 0)) <|
  .seq (.op (.const 7 1)) <|
  .seq (.op (.const 13 0)) (.op (.copy 14 10))

/-- Read the child-set slots in order. Inputs are position upper bound (`5`), base word
address (`9`), starting bit offset (`10`), width per slot (`11`), and number of slots (`12`).
Outputs are validity (`0`) and a one-word position mask (`3`). -/
def readChildSlotsCode : Code Basis.standard 22 :=
  .seq readChildSetupCode (.loop (.lt 13 12) readChildBody)

private theorem readChildSetupCode_exec {W : ℕ} (hW : 0 < W) (x : Data 22) :
    ∃ y, Exec W readChildSetupCode x y 8 ∧ y.regs 0 = 1 ∧ y.regs 1 = 0 ∧
      y.regs 2 = 0 ∧ y.regs 3 = 0 ∧ y.regs 5 = x.regs 5 ∧ y.regs 6 = 0 ∧ y.regs 7 = 1 ∧
      y.regs 9 = x.regs 9 ∧ y.regs 10 = x.regs 10 ∧ y.regs 11 = x.regs 11 ∧ y.regs 12 = x.regs 12 ∧
      y.regs 13 = 0 ∧ y.regs 14 = x.regs 10 ∧ y.mem = x.mem := by
  have h0 : Fits W 0 := Nat.two_pow_pos _
  have h1 : Fits W 1 := Nat.one_lt_two_pow (by omega)
  unfold readChildSetupCode
  wram_exec [h0, h1]
  wram_simp

private theorem readChildAdvanceCode_exec {W : ℕ} (x : Data 22) (hOne : x.regs 7 = 1)
    (hi : Fits W (x.regs 13 + 1)) (hc : Fits W (x.regs 14 + x.regs 11)) :
    ∃ y, Exec W readChildAdvanceCode x y 2 ∧ y.regs 13 = x.regs 13 + 1 ∧
      y.regs 14 = x.regs 14 + x.regs 11 ∧ y.mem = x.mem ∧
      ∀ k, k ≠ 13 → k ≠ 14 → y.regs k = x.regs k := by
  let y := (x.set 13 (x.regs 13 + 1)).set 14 (x.regs 14 + x.regs 11)
  have h₁ : Exec W (.op (Op.bin .add 13 13 7)) x (x.set 13 (x.regs 13 + 1)) 1 := by
    have hf : Fits W (x.regs 13 + x.regs 7) := by simpa only [hOne] using hi
    simpa only [BinOp.eval, hOne] using
      (Exec.bin (f := .add) (x := x) (d := 13) (i := 13) (j := 7) hf)
  have h₂ : Exec W (.op (Op.bin .add 14 14 11)) (x.set 13 (x.regs 13 + 1)) y 1 := by
    unfold y
    simpa [Data.set_regs] using (Exec.bin (d := 14) (i := 14) (j := 11) (f := .add)
      (x := x.set 13 (x.regs 13 + 1)) (by simpa [Data.set_regs] using hc))
  refine ⟨y, h₁.seq h₂, ?_, ?_, rfl, ?_⟩
  · simp [y, Data.set_regs]
  · simp [y, Data.set_regs]
  · intro k hk₁ hk₂
    simp only [y, Data.set_regs, Function.update_of_ne hk₂, Function.update_of_ne hk₁]

/-- Packed child-slot scanning uses `(14 * width + 19) * count + 10` instructions.
It preserves the other inputs and the caller's memory. -/
theorem readChildSlotsCode_exec {W : ℕ} (hW : 0 < W) (x : Data 22)
    (hbound : x.regs 5 ≤ W) (hwidth : x.regs 11 ≤ W) (hcount : Fits W (x.regs 12))
    (hcursor : Fits W (x.regs 10 + x.regs 12 * x.regs 11))
    (hmem : ∀ i < x.regs 12 * x.regs 11,
      Fits W (x.regs 9 + (x.regs 10 + i) / W) ∧ Fits W (x.mem (x.regs 9 + (x.regs 10 + i) / W))) :
    let result := readChildState W (x.regs 9) (x.regs 10) (x.regs 11) (x.regs 5) x.mem (x.regs 12)
    ∃ y, ExecWithin W readChildSlotsCode x y (x.regs 12 * (14 * x.regs 11 + 19) + 10) ∧
      y.regs 0 = result.valid.toNat ∧ y.regs 3 = result.mask ∧ y.regs 5 = x.regs 5 ∧
      y.regs 9 = x.regs 9 ∧ y.regs 10 = x.regs 10 ∧ y.regs 11 = x.regs 11 ∧ y.regs 12 = x.regs 12 ∧
      y.mem = x.mem := by
  let spec := readChildState W (x.regs 9) (x.regs 10) (x.regs 11) (x.regs 5) x.mem
  let P (i : ℕ) (y : Data 22) :=
    y.regs 0 = (spec i).valid.toNat ∧ y.regs 1 = (spec i).ended.toNat ∧
    y.regs 2 = (spec i).previous ∧ y.regs 3 = (spec i).mask ∧ Fits W (spec i).mask ∧
    y.regs 5 = x.regs 5 ∧ y.regs 6 = 0 ∧ y.regs 7 = 1 ∧ y.regs 9 = x.regs 9 ∧
    y.regs 10 = x.regs 10 ∧ y.regs 11 = x.regs 11 ∧ y.regs 12 = x.regs 12 ∧
    y.regs 14 = x.regs 10 + i * x.regs 11 ∧ y.mem = x.mem
  have hbody (a : Data 22) (ha : P (a.regs 13) a) (hi : a.regs 13 < x.regs 12) :
      ∃ z, ExecWithin W readChildBody a z (14 * x.regs 11 + 17) ∧ P (a.regs 13 + 1) z ∧
        z.regs 13 = a.regs 13 + 1 := by
    obtain ⟨ha0, ha1, ha2, ha3, hMask, ha5, ha6, ha7, ha9, ha10, ha11, ha12, ha14, ham⟩ := ha
    let i := a.regs 13
    let slot := readField W (x.regs 9) (x.regs 10 + i * x.regs 11) (x.regs 11) x.mem
    have hpos : i * x.regs 11 + x.regs 11 ≤ x.regs 12 * x.regs 11 := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    change a.regs 13 * x.regs 11 + x.regs 11 ≤ _ at hpos
    have hoff : Fits W (a.regs 14 + a.regs 11) := by
      rw [ha14, ha11]
      exact hcursor.of_le (by omega)
    have hmem' : ∀ k < a.regs 11, Fits W (a.regs 9 + (a.regs 14 + k) / W) ∧
        Fits W (a.mem (a.regs 9 + (a.regs 14 + k) / W)) := by
      intro k hk
      rw [ha9, ha14, ham, Nat.add_assoc]
      rw [ha11] at hk
      exact hmem _ (by omega)
    obtain ⟨b, hb, hbpost, hbframe⟩ := ExecWithin.rename_post childScanFieldBank_injective
      (readFieldCode_exec hW (a.comap childScanFieldBank) (by simpa [childScanFieldBank, Data.comap, ha11] using hwidth)
        hoff hmem')
    have hb4 : b.regs 4 = slot := by
      have h := hbpost.1
      change b.regs 4 = readField W (a.regs 9) (a.regs 14) (a.regs 11) a.mem at h
      simpa only [slot, i, ha14, ha9, ha11, ham] using h
    have hb9 : b.regs 9 = x.regs 9 := hbpost.2.1.trans ha9
    have hb14 : b.regs 14 = x.regs 10 + i * x.regs 11 := hbpost.2.2.1.trans ha14
    have hb11 : b.regs 11 = x.regs 11 := hbpost.2.2.2.1.trans ha11
    have hbm : b.mem = x.mem := hbpost.2.2.2.2.trans ham
    have hb0 := (hbframe 0 (by decide)).trans ha0
    have hb1 := (hbframe 1 (by decide)).trans ha1
    have hb2 := (hbframe 2 (by decide)).trans ha2
    have hb3 := (hbframe 3 (by decide)).trans ha3
    have hb5 := (hbframe 5 (by decide)).trans ha5
    have hb6 := (hbframe 6 (by decide)).trans ha6
    have hb7 := (hbframe 7 (by decide)).trans ha7
    have hb10 := (hbframe 10 (by decide)).trans ha10
    have hb12 := (hbframe 12 (by decide)).trans ha12
    have hb13 := hbframe 13 (by decide)
    have hsf : Fits W (b.regs 4) := by
      rw [hb4]
      exact (readField_lt _ _ _ _ _).trans_le (Nat.pow_le_pow_right two_pos hwidth)
    obtain ⟨c, hc, hcpost, hcframe⟩ := ExecWithin.rename_post childScanCheckBank_injective
      (childSlotStepCode_exec hW (b.comap childScanCheckBank) (spec i)
        hb0 hb1 hb2 hb3 hb6 hb7 (by change b.regs 5 ≤ W; rwa [hb5]) hMask hsf)
    have hcresult : checkChildSlot (b.regs 5) (b.regs 4) (spec i) = spec (i + 1) := by
      rw [hb5, hb4]
      rfl
    have hc0 : c.regs 0 = (spec (i + 1)).valid.toNat := hcpost.1.trans (congrArg (fun t => t.valid.toNat) hcresult)
    have hc1 : c.regs 1 = (spec (i + 1)).ended.toNat := hcpost.2.1.trans (congrArg (fun t => t.ended.toNat) hcresult)
    have hc2 : c.regs 2 = (spec (i + 1)).previous := hcpost.2.2.1.trans (congrArg ChildSlotState.previous hcresult)
    have hc3 : c.regs 3 = (spec (i + 1)).mask := hcpost.2.2.2.1.trans (congrArg ChildSlotState.mask hcresult)
    have hc5 : c.regs 5 = x.regs 5 := hcpost.2.2.2.2.2.1.trans hb5
    have hc6 : c.regs 6 = 0 := hcpost.2.2.2.2.2.2.1
    have hc7 : c.regs 7 = 1 := hcpost.2.2.2.2.2.2.2.1
    have hcm : c.mem = x.mem := hcpost.2.2.2.2.2.2.2.2.trans hbm
    have hc9 := (hcframe 9 (by decide)).trans hb9
    have hc10 := (hcframe 10 (by decide)).trans hb10
    have hc11 := (hcframe 11 (by decide)).trans hb11
    have hc12 := (hcframe 12 (by decide)).trans hb12
    have hc13 := (hcframe 13 (by decide)).trans hb13
    have hc14 := (hcframe 14 (by decide)).trans hb14
    have hf13 : Fits W (c.regs 13 + 1) := by rw [hc13]; exact hcount.of_le (by omega)
    have hf14 : Fits W (c.regs 14 + c.regs 11) := by
      rw [hc14, hc11, Nat.add_assoc]
      exact hcursor.of_le (Nat.add_le_add_left hpos _)
    obtain ⟨z, hz, hz13, hz14, hzm, hzframe⟩ := readChildAdvanceCode_exec c hc7 hf13 hf14
    have zcursor : z.regs 14 = x.regs 10 + (i + 1) * x.regs 11 := by
      rw [hz14, hc14, hc11, Nat.add_mul, one_mul, Nat.add_assoc]
    have hzmask : Fits W (spec (i + 1)).mask := by
      rw [← hcresult]
      exact checkChildSlot_mask_fits _ (by rwa [hb5]) hMask
    refine ⟨z, ?_, ⟨?_, ?_, ?_, ?_, hzmask, ?_, ?_, ?_, ?_, ?_, ?_, ?_, zcursor, hzm.trans hcm⟩,
      hz13.trans (congrArg (· + 1) hc13)⟩
    · apply (hb.seq (hc.seq hz.within)).mono
      change 14 * a.regs 11 + 5 + (10 + 2) ≤ _
      rw [ha11]
    · exact (hzframe 0 (by decide) (by decide)).trans hc0
    · exact (hzframe 1 (by decide) (by decide)).trans hc1
    · exact (hzframe 2 (by decide) (by decide)).trans hc2
    · exact (hzframe 3 (by decide) (by decide)).trans hc3
    · exact (hzframe 5 (by decide) (by decide)).trans hc5
    · exact (hzframe 6 (by decide) (by decide)).trans hc6
    · exact (hzframe 7 (by decide) (by decide)).trans hc7
    · exact (hzframe 9 (by decide) (by decide)).trans hc9
    · exact (hzframe 10 (by decide) (by decide)).trans hc10
    · exact (hzframe 11 (by decide) (by decide)).trans hc11
    · exact (hzframe 12 (by decide) (by decide)).trans hc12
  obtain ⟨a, ha, ha0, ha1, ha2, ha3, ha5, ha6, ha7, ha9, ha10, ha11, ha12, ha13, ha14, ham⟩ :=
    readChildSetupCode_exec hW x
  have hinit : P (a.regs 13) a := by
    rw [ha13]
    exact ⟨ha0, ha1, ha2, ha3, Nat.two_pow_pos _, ha5, ha6, ha7, ha9, ha10, ha11, ha12, by simpa, ham⟩
  obtain ⟨y, hy, hpost, _⟩ := ExecWithin.loop_count (index := 13) (limit := 12) P
    (fun _ h => h.2.2.2.2.2.2.2.2.2.2.2.1) hbody (by rw [ha13]; exact Nat.zero_le _) hinit
  obtain ⟨hy0, _, _, hy3, _, hy5, _, _, hy9, hy10, hy11, hy12, _, hym⟩ := hpost
  refine ⟨y, ?_, hy0, hy3, hy5, hy9, hy10, hy11, hy12, hym⟩
  exact (ha.within.seq hy).mono (by rw [ha13]; simp only [Nat.sub_zero,
    show 14 * x.regs 11 + 17 + 2 = 14 * x.regs 11 + 19 by omega]; omega)

end DesignPIR.Lib.Summaries
