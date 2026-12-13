import DesignPIR.Lib.Summaries.ChildScanAgreement
import DesignPIR.Lib.Summaries.RotateMask

/-! Lift both child masks into the parent cycle and include the pivot. -/

namespace DesignPIR.Lib.Summaries

open Cslib.WordRAM

/-- Rotation of an in-range membership mask is the mask of the rotated positions. -/
theorem rotateMask_positionMask {width shift : ℕ} (positions : List ℕ)
    (hshift : shift < width) (hpositions : ∀ p ∈ positions, p < width) :
    rotateMask width (positionMask positions) shift =
      positionMask (positions.map fun p => (p + shift) % width) := by
  have hwidth : 0 < width := by omega
  have hbound := positionMask_lt hpositions
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < width
  · let p := (i + width - shift) % width
    have hp : p < width := Nat.mod_lt _ hwidth
    have he : (p + shift) % width = i := by
      unfold p
      rw [Nat.mod_add_mod, show i + width - shift + shift = i + width by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    rw [← he, rotateMask_testBit hbound hshift hp, he, positionMask_testBit, positionMask_testBit]
    simp only [decide_eq_decide]
    constructor
    · intro hm
      exact List.mem_map.mpr ⟨p, hm, he⟩
    · intro hm
      obtain ⟨q, hq, hqi⟩ := List.mem_map.mp hm
      have hmod : (q + shift) % width = (p + shift) % width := hqi.trans he.symm
      have hcancel : q % width = p % width := Nat.ModEq.add_right_cancel' shift hmod
      rw [Nat.mod_eq_of_lt (hpositions q hq), Nat.mod_eq_of_lt hp] at hcancel
      simpa only [hcancel] using hq
  · have hr : rotateMask width (positionMask positions) shift < 2 ^ width :=
      rotateMask_lt hbound hshift.le
    have hm : positionMask (positions.map fun p => (p + shift) % width) < 2 ^ width := by
      apply positionMask_lt
      intro p hm
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hm
      exact Nat.mod_lt _ hwidth
    have hpow := Nat.pow_le_pow_right two_pos (show width ≤ i by omega)
    rw [Nat.testBit_lt_two_pow (hr.trans_le hpow), Nat.testBit_lt_two_pow (hm.trans_le hpow)]

/-- Arithmetic formula for the root of two child sets lifted around a pivot. -/
def liftedPositionMask (w pivot left right : ℕ) : ℕ :=
  let width := 2 * w + 1
  (1 <<< pivot) ||| rotateMask width left ((pivot + 1) % width) |||
    rotateMask width right ((pivot + w + 1) % width)

/-- Lifting masks computes the same membership bits as mapping and joining child positions. -/
theorem liftedPositionMask_eq (w pivot : ℕ) (left right : List ℕ)
    (hleft : ∀ p ∈ left, p < w) (hright : ∀ p ∈ right, p < w) :
    liftedPositionMask w pivot (positionMask left) (positionMask right) =
      positionMask (pivot :: (left.map (cyclePosition w pivot 0)) ++
        (right.map (cyclePosition w pivot 1))) := by
  let n := 2 * w + 1
  have hn : 0 < n := by omega
  unfold liftedPositionMask
  change (1 <<< pivot) ||| rotateMask n (positionMask left) ((pivot + 1) % n) |||
    rotateMask n (positionMask right) ((pivot + w + 1) % n) = _
  rw [rotateMask_positionMask left (Nat.mod_lt _ hn) (fun p hp => by have := hleft p hp; omega),
    rotateMask_positionMask right (Nat.mod_lt _ hn) (fun p hp => by have := hright p hp; omega),
    positionMask_append, positionMask_cons]
  have hlmap : left.map (fun p => (p + (pivot + 1) % n) % n) = left.map (cyclePosition w pivot 0) := by
    apply List.map_congr_left
    intro p _
    unfold cyclePosition n
    simp only [zero_mul, add_zero, Nat.add_mod_mod]
    congr 1
    omega
  have hrmap : right.map (fun p => (p + (pivot + w + 1) % n) % n) = right.map (cyclePosition w pivot 1) := by
    apply List.map_congr_left
    intro p _
    unfold cyclePosition n
    simp only [one_mul, Nat.add_mod_mod]
    congr 1
    omega
  rw [hlmap, hrmap]

private def liftLeftBank : Fin 7 → Fin 14 := ![9, 6, 3, 7, 11, 12, 13]
private def liftRightBank : Fin 7 → Fin 14 := ![10, 6, 4, 8, 11, 12, 13]

private theorem liftLeftBank_inj : liftLeftBank.Injective := by decide
private theorem liftRightBank_inj : liftRightBank.Injective := by decide

private def liftMasksPrepare : Code Basis.standard 14 :=
  .seq (.op (.const 5 1)) <|
  .seq (.op (Op.bin .add 6 1 1)) <|
  .seq (.op (Op.bin .add 6 6 5)) <|
  .seq (.op (Op.bin .add 7 2 5)) <|
  .seq (.op (Op.bin .add 8 7 1)) <|
  .seq (.op (Op.bin .mod 7 7 6)) <|
  .op (Op.bin .mod 8 8 6)

private def liftMasksFinish : Code Basis.standard 14 :=
  .seq (.op (Op.bin .shiftLeft 0 5 2)) <|
  .seq (.op (Op.bin .or 0 0 9)) (.op (Op.bin .or 0 0 10))

/-- Registers `1`–`4` contain preceding width, pivot, left mask, and right mask.
Register `0` receives the lifted answer mask. -/
def liftMasksCode : Code Basis.standard 14 :=
  .seq liftMasksPrepare <|
  .seq (rotateMaskCode.rename liftLeftBank) <|
  .seq (rotateMaskCode.rename liftRightBank) liftMasksFinish

private theorem liftMasksPrepare_exec {W : ℕ} (x : Data 14)
    (hwidth : Fits W (2 * x.regs 1 + 1)) (hshift : Fits W (x.regs 2 + x.regs 1 + 1)) :
    ∃ y, Exec W liftMasksPrepare x y 7 ∧ y.regs 5 = 1 ∧
      y.regs 6 = 2 * x.regs 1 + 1 ∧ y.regs 7 = (x.regs 2 + 1) % (2 * x.regs 1 + 1) ∧
      y.regs 8 = (x.regs 2 + x.regs 1 + 1) % (2 * x.regs 1 + 1) ∧
      y.regs 1 = x.regs 1 ∧ y.regs 2 = x.regs 2 ∧ y.regs 3 = x.regs 3 ∧ y.regs 4 = x.regs 4 ∧
      y.mem = x.mem := by
  have h1 := hwidth.of_le (show 1 ≤ 2 * x.regs 1 + 1 by omega)
  have h2w := hwidth.of_le (show x.regs 1 + x.regs 1 ≤ 2 * x.regs 1 + 1 by omega)
  have h2w' : Fits W (x.regs 1 + x.regs 1 + 1) := by simpa only [two_mul] using hwidth
  have hp : Fits W (x.regs 2 + 1) := hshift.of_le (by omega)
  have hr : Fits W (x.regs 2 + 1 + x.regs 1) := hshift.of_le (by omega)
  have hlm := hp.of_le (Nat.mod_le (x.regs 2 + 1) (x.regs 1 + x.regs 1 + 1))
  have hrm := hr.of_le (Nat.mod_le (x.regs 2 + 1 + x.regs 1) (x.regs 1 + x.regs 1 + 1))
  unfold liftMasksPrepare
  wram_exec [h1, h2w, h2w', hp, hr, hlm, hrm]
  wram_simp [two_mul, Nat.add_right_comm (x.regs 2)]

/-- Both child masks are lifted and united with the pivot in 24 instructions. All four
inputs and the memory are preserved. -/
theorem liftMasksCode_exec {W : ℕ} (x : Data 14)
    (hwidth : 2 * x.regs 1 + 1 < W) (hpivot : x.regs 2 < 2 * x.regs 1 + 1)
    (hshift : Fits W (x.regs 2 + x.regs 1 + 1))
    (hleft : x.regs 3 < 2 ^ x.regs 1) (hright : x.regs 4 < 2 ^ x.regs 1) :
    ∃ y, Exec W liftMasksCode x y 24 ∧
      y.regs 0 = liftedPositionMask (x.regs 1) (x.regs 2) (x.regs 3) (x.regs 4) ∧
      y.regs 1 = x.regs 1 ∧ y.regs 2 = x.regs 2 ∧ y.regs 3 = x.regs 3 ∧ y.regs 4 = x.regs 4 ∧
      y.mem = x.mem := by
  let width := 2 * x.regs 1 + 1
  have hpos : 0 < width := by omega
  have hfit : Fits W width :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos hwidth.le)
  have heg := Nat.pow_le_pow_right two_pos (show x.regs 1 ≤ width by omega)
  obtain ⟨a, ha, ha5, ha6, ha7, ha8, ha1, ha2, ha3, ha4, ham⟩ :=
    liftMasksPrepare_exec x hfit hshift
  change a.regs 6 = width at ha6
  have ha7' : a.regs 7 < width := ha7 ▸ Nat.mod_lt _ hpos
  obtain ⟨b, hb, hbpost, hbframe⟩ := Exec.rename_post liftLeftBank_inj
    (rotateMaskCode_exec (a.comap liftLeftBank) (by change a.regs 6 < W; rwa [ha6])
      (by change a.regs 3 < 2 ^ a.regs 6; rw [ha3, ha6]; exact hleft.trans_le heg)
      (by change a.regs 7 ≤ a.regs 6; rw [ha6]; exact ha7'.le))
  obtain ⟨hb9, hb6, hb3, _, hbm⟩ := hbpost
  change b.regs 9 = rotateMask (a.regs 6) (a.regs 3) (a.regs 7) at hb9
  change b.regs 6 = a.regs 6 at hb6
  change b.regs 3 = a.regs 3 at hb3
  have hb4 := (hbframe 4 (by decide)).trans ha4
  have hb8 := (hbframe 8 (by decide)).trans ha8
  have hbWidth : b.regs 6 = width := hb6.trans ha6
  obtain ⟨c, hc, hcpost, hcframe⟩ := Exec.rename_post liftRightBank_inj
    (rotateMaskCode_exec (b.comap liftRightBank) (by change b.regs 6 < W; rwa [hbWidth])
      (by change b.regs 4 < 2 ^ b.regs 6; rw [hb4, hbWidth]; exact hright.trans_le heg)
      (by change b.regs 8 ≤ b.regs 6; rw [hbWidth, hb8]; exact (Nat.mod_lt _ hpos).le))
  obtain ⟨hc10, _, hc4, _, hcm⟩ := hcpost
  change c.regs 10 = rotateMask (b.regs 6) (b.regs 4) (b.regs 8) at hc10
  change c.regs 4 = b.regs 4 at hc4
  have hc1 := (hcframe 1 (by decide)).trans ((hbframe 1 (by decide)).trans ha1)
  have hc2 := (hcframe 2 (by decide)).trans ((hbframe 2 (by decide)).trans ha2)
  have hc3 := (hcframe 3 (by decide)).trans (hb3.trans ha3)
  have hc5 := (hcframe 5 (by decide)).trans ((hbframe 5 (by decide)).trans ha5)
  have hc9 := (hcframe 9 (by decide)).trans hb9
  have hh : Fits W (1 <<< x.regs 2) := by
    rw [Nat.shiftLeft_eq, one_mul, Fits]
    exact Nat.pow_lt_pow_right (by decide) (hpivot.trans hwidth)
  have hfl : Fits W (c.regs 9) := by
    rw [hc9, ha6, ha3, ha7]
    exact (rotateMask_lt (hleft.trans_le heg) (Nat.mod_lt _ hpos).le).trans_le
      (Nat.pow_le_pow_right two_pos hwidth.le)
  have hfr : Fits W (c.regs 10) := by
    rw [hc10, hbWidth, hb4, hb8]
    exact (rotateMask_lt (hright.trans_le heg) (Nat.mod_lt _ hpos).le).trans_le
      (Nat.pow_le_pow_right two_pos hwidth.le)
  have hor := Nat.or_lt_two_pow hh hfl
  have hlast := Nat.or_lt_two_pow hor hfr
  have hf : ∃ d, Exec W liftMasksFinish c d 3 ∧
      d.regs 0 = (1 <<< x.regs 2) ||| c.regs 9 ||| c.regs 10 ∧
      d.regs 1 = c.regs 1 ∧ d.regs 2 = c.regs 2 ∧ d.regs 3 = c.regs 3 ∧ d.regs 4 = c.regs 4 ∧
      d.mem = c.mem := by
    unfold liftMasksFinish
    wram_exec [hc2, hc5, hh, hor, hlast]
    wram_simp
  obtain ⟨d, hd, hd0, hd1, hd2, hd3, hd4, hdm⟩ := hf
  refine ⟨d, ha.seq (hb.seq (hc.seq hd)), ?_, hd1.trans hc1, hd2.trans hc2, hd3.trans hc3,
    hd4.trans (hc4.trans hb4), hdm.trans (hcm.trans (hbm.trans ham))⟩
  rw [hd0, hc9, hc10, ha6, ha3, ha7, hbWidth, hb4, hb8]
  rfl

end DesignPIR.Lib.Summaries
