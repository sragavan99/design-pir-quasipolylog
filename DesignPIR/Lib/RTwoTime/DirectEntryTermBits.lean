import DesignPIR.Lib.RAddr.WideLoweringStores
import DesignPIR.Lib.SummariesAlt.EntryInterpreter

/-! Relate the selected physical entry bit to the logical two-word entry mask. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM RAddr

open private xor_highest_eq_mod selected_entry_bit from DesignPIR.Lib.SummariesAlt.EntryInterpreter
open private twoWordValue_insertLow twoWordValue_insertHigh from DesignPIR.Lib.RAddr.WideMasks

/-- The single-bit mask at the highest set position fits whenever the word fits. -/
theorem directTermBitFits {W p : ℕ} (hp : p ≠ 0) (hfit : Fits W p) :
    Fits W (1 <<< p.log2) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact hfit.of_le (Nat.log2_self_le hp)

/-- The AND and divide instructions return the selected bit as a natural number. -/
theorem directTermSelectedBit (word i : ℕ) :
    (word &&& (1 <<< i)) / (1 <<< i) = (word.testBit i).toNat :=
  selected_entry_bit word i

private theorem directTermXorTop_eq_sub (p : ℕ) (hp : p ≠ 0) :
    p ^^^ (1 <<< p.log2) = p - 2 ^ p.log2 := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, xor_highest_eq_mod p hp,
    Nat.mod_eq_sub_mod (Nat.log2_self_le hp)]
  exact Nat.mod_eq_of_lt (by
    have h := Nat.lt_log2_self (n := p)
    rw [pow_succ] at h
    omega)

private theorem directTermLog2High {W p : ℕ} (h : 0 < p / 2 ^ W) :
    p.log2 = W + (p / 2 ^ W).log2 := by
  let lo := p % 2 ^ W
  let hi := p / 2 ^ W
  have hlo : lo < 2 ^ W := Nat.mod_lt _ (Nat.two_pow_pos W)
  have hParts : lo + hi * 2 ^ W = p := by
    rw [Nat.mul_comm hi]
    exact Nat.mod_add_div _ _
  have hp : p ≠ 0 := by
    intro hz
    simp [hz] at h
  change p.log2 = W + hi.log2
  apply (Nat.log2_eq_iff hp).mpr
  constructor
  · rw [pow_add, Nat.mul_comm (2 ^ W), ← hParts]
    exact (Nat.mul_le_mul_right _ (Nat.log2_self_le h.ne')).trans (Nat.le_add_left _ _)
  · rw [Nat.add_assoc, pow_add, Nat.mul_comm (2 ^ W), ← hParts]
    have hNext := Nat.mul_le_mul_right (2 ^ W) (Nat.succ_le_of_lt (Nat.lt_log2_self (n := hi)))
    rw [Nat.succ_mul] at hNext
    omega

/-- When the pending high word is nonzero, select its highest bit. Clearing it,
extending the mask, and reading the subset agree with the logical operations. -/
theorem directTermBitHigh {W p mask subset : ℕ} (h : 0 < p / 2 ^ W) :
    p.log2 = W + (p / 2 ^ W).log2 ∧
    (p % 2 ^ p.log2) % 2 ^ W = p % 2 ^ W ∧
    (p % 2 ^ p.log2) / 2 ^ W = (p / 2 ^ W) ^^^ (1 <<< (p / 2 ^ W).log2) ∧
    (mask ||| (1 <<< p.log2)) % 2 ^ W = mask % 2 ^ W ∧
    (mask ||| (1 <<< p.log2)) / 2 ^ W = (mask / 2 ^ W) ||| (1 <<< (p / 2 ^ W).log2) ∧
    subset.testBit p.log2 = (subset / 2 ^ W).testBit (p / 2 ^ W).log2 := by
  let lo := p % 2 ^ W
  let hi := p / 2 ^ W
  have hlog : p.log2 = W + hi.log2 := directTermLog2High h
  have hlo : Fits W lo := Nat.mod_lt _ (Nat.two_pow_pos W)
  have hmlo : Fits W (mask % 2 ^ W) := Nat.mod_lt _ (Nat.two_pow_pos W)
  have hp : p ≠ 0 := by
    intro hz
    simp [hz] at h
  have hParts : lo + hi * 2 ^ W = p := by
    rw [Nat.mul_comm hi]
    exact Nat.mod_add_div _ _
  have hmod : p % 2 ^ p.log2 = p - 2 ^ p.log2 := by
    rw [← xor_highest_eq_mod p hp]
    simpa only [Nat.shiftLeft_eq, Nat.one_mul] using directTermXorTop_eq_sub p hp
  have hClear : p % 2 ^ p.log2 = twoWordValue W lo (hi ^^^ (1 <<< hi.log2)) := by
    have hBound : 2 ^ hi.log2 * 2 ^ W ≤ hi * 2 ^ W :=
      Nat.mul_le_mul_right _ (Nat.log2_self_le h.ne')
    rw [hmod, hlog, pow_add, Nat.mul_comm (2 ^ W), ← hParts,
      Nat.add_sub_assoc hBound, twoWordValue_eq_add hlo, directTermXorTop_eq_sub hi h.ne', Nat.sub_mul]
  have hExtend : mask ||| (1 <<< p.log2) =
      twoWordValue W (mask % 2 ^ W) ((mask / 2 ^ W) ||| (1 <<< hi.log2)) := by
    calc
      _ = twoWordValue W (mask % 2 ^ W) (mask / 2 ^ W) ||| (1 <<< p.log2) := by
        rw [twoWordValue_split]
      _ = _ := by
        rw [hlog]
        have hIndex : W ≤ W + hi.log2 := Nat.le_add_right _ _
        simpa only [Nat.add_sub_cancel_left] using
          (twoWordValue_insertHigh (lo := mask % 2 ^ W) (hi := mask / 2 ^ W) (b := 1) hIndex).symm
  refine ⟨hlog, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hClear, twoWordValue_low hlo]
  · rw [hClear, twoWordValue_high hlo]
  · rw [hExtend, twoWordValue_low hmlo]
  · rw [hExtend, twoWordValue_high hmlo]
  · rw [Nat.testBit_div_two_pow, hlog, Nat.add_comm W]

/-- When the pending high word is zero, select the highest bit of the low word.
The updates preserve both high words and use the low subset bit. -/
theorem directTermBitLow {W p mask subset : ℕ} (hp : 0 < p) (h : p / 2 ^ W = 0) :
    p.log2 = (p % 2 ^ W).log2 ∧ p.log2 < W ∧
    (p % 2 ^ p.log2) % 2 ^ W = (p % 2 ^ W) ^^^ (1 <<< (p % 2 ^ W).log2) ∧
    (p % 2 ^ p.log2) / 2 ^ W = p / 2 ^ W ∧
    (mask ||| (1 <<< p.log2)) % 2 ^ W = (mask % 2 ^ W) ||| (1 <<< (p % 2 ^ W).log2) ∧
    (mask ||| (1 <<< p.log2)) / 2 ^ W = mask / 2 ^ W ∧
    subset.testBit p.log2 = (subset % 2 ^ W).testBit (p % 2 ^ W).log2 := by
  have hLow : p % 2 ^ W = p := by
    simpa only [h, mul_zero, Nat.add_zero] using Nat.mod_add_div p (2 ^ W)
  have hFit : Fits W p := hLow ▸ Nat.mod_lt p (Nat.two_pow_pos W)
  have hlog := (Nat.log2_lt hp.ne').mpr hFit
  have hmod : Fits W (p % 2 ^ p.log2) := hFit.of_le (Nat.mod_le _ _)
  have hExtend : mask ||| (1 <<< p.log2) =
      twoWordValue W ((mask % 2 ^ W) ||| (1 <<< p.log2)) (mask / 2 ^ W) := by
    rw [twoWordValue_insertLow, twoWordValue_split]
  have hExtendFit : Fits W ((mask % 2 ^ W) ||| (1 <<< p.log2)) :=
    Nat.or_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos W)) (directTermBitFits hp.ne' hFit)
  rw [hLow]
  refine ⟨rfl, hlog, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.mod_eq_of_lt hmod, Nat.shiftLeft_eq, Nat.one_mul, xor_highest_eq_mod p hp.ne']
  · rw [Nat.div_eq_of_lt hmod, h]
  · rw [hExtend, twoWordValue_low hExtendFit]
  · rw [hExtend, twoWordValue_high hExtendFit]
  · rw [Nat.testBit_mod_two_pow]
    simp [hlog]

end DesignPIR.Lib.RTwoTime
