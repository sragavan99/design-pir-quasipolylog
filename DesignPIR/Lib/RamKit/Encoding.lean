import DesignPIR.Defs.Tower
import DesignPIR.Defs.WordRAM

/-! # Binary encodings at the Word-RAM boundary -/

namespace DesignPIR.Lib.RamKit

open Cslib.WordRAM

/-- Encode the low-to-high coordinates of a bit string as a natural number. -/
def wordOfBits {m : ℕ} (x : Bits m) : ℕ :=
  ∑ i : Fin m, (x i).val * 2 ^ (i : ℕ)

/-- Test one bit of a natural number, returning 0 or 1 as a word. -/
def wordBit (x i : ℕ) : ℕ := (x >>> i) &&& 1

theorem word_bit_eq_div_mod (x i : ℕ) : wordBit x i = x / 2 ^ i % 2 := by
  unfold wordBit
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.and_two_pow_sub_one_eq_mod _ 1

theorem word_bit_lt (x i : ℕ) : wordBit x i < 2 := by
  rw [word_bit_eq_div_mod]
  exact Nat.mod_lt _ (by decide)

theorem test_bit_eq_decide_word_bit (x i : ℕ) : x.testBit i = decide (wordBit x i = 1) := by
  rw [word_bit_eq_div_mod, Nat.testBit_eq_decide_div_mod_eq]

/-- Read the low `m` bits of a word as field coordinates over `F2`. -/
def bitsOfWord (m x : ℕ) : Bits m := fun i => (wordBit x i : F2)

theorem bits_of_word_val (m x : ℕ) (i : Fin m) :
    (bitsOfWord m x i).val = wordBit x i :=
  ZMod.val_natCast_of_lt (word_bit_lt _ _)

private theorem word_of_bits_eq_sum_range {m : ℕ} (x : Bits m) :
    wordOfBits x = ∑ i ∈ Finset.range m, (if h : i < m then (x ⟨i, h⟩).val else 0) * 2 ^ i := by
  let f : ℕ → ℕ := fun i => (if h : i < m then (x ⟨i, h⟩).val else 0) * 2 ^ i
  change wordOfBits x = ∑ i ∈ Finset.range m, f i
  rw [← Fin.sum_univ_eq_sum_range f]
  exact Finset.sum_congr rfl fun i _ => by simp only [f, dite_eq_left i.isLt]

theorem word_of_bits_lt {m : ℕ} (x : Bits m) : wordOfBits x < 2 ^ m := by
  rw [word_of_bits_eq_sum_range]
  calc
    _ ≤ ∑ i ∈ Finset.range m, 2 ^ i := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hcoeff : (if h : i < m then (x ⟨i, h⟩).val else 0) ≤ 1 := by
        split_ifs with h
        · exact Nat.le_of_lt_succ (ZMod.val_lt (x ⟨i, h⟩))
        · decide
      simpa only [one_mul] using Nat.mul_le_mul_right (2 ^ i) hcoeff
    _ < _ := by
      have h := Nat.geomSum_eq (le_refl 2) m
      have hpos := Nat.one_le_two_pow (n := m)
      omega

/-- Read a finite binary sum at an arbitrary bit position. -/
theorem sum_bits_div_mod (W : ℕ) (f : ℕ → ℕ) (hf : ∀ j, f j < 2) (j : ℕ) :
    (∑ j' ∈ Finset.range W, f j' * 2 ^ j') / 2 ^ j % 2 = if j < W then f j else 0 := by
  induction W generalizing f j with
  | zero => simp
  | succ W ih =>
    rw [Finset.sum_range_succ']
    have hs : ∑ j' ∈ Finset.range W, f (j' + 1) * 2 ^ (j' + 1) =
        2 * ∑ j' ∈ Finset.range W, f (j' + 1) * 2 ^ j' := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j' _ => by ring
    rw [hs]
    have h0 := hf 0
    cases j with
    | zero => simp; omega
    | succ j =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      have hdiv : (2 * ∑ j' ∈ Finset.range W, f (j' + 1) * 2 ^ j' + f 0 * 2 ^ 0) / 2 =
          ∑ j' ∈ Finset.range W, f (j' + 1) * 2 ^ j' := by simp; omega
      rw [hdiv, ih (fun j' => f (j' + 1)) (fun j' => hf _) j]
      simp

theorem word_bit_word_of_bits {m : ℕ} (x : Bits m) (i : ℕ) :
    wordBit (wordOfBits x) i = if h : i < m then (x ⟨i, h⟩).val else 0 := by
  rw [word_bit_eq_div_mod, word_of_bits_eq_sum_range, sum_bits_div_mod]
  · split_ifs <;> rfl
  · intro j
    split_ifs with h
    · exact ZMod.val_lt _
    · decide

theorem bits_of_word_word_of_bits {m : ℕ} (x : Bits m) : bitsOfWord m (wordOfBits x) = x := by
  funext i
  simp only [bitsOfWord, word_bit_word_of_bits, dite_eq_left i.isLt, ZMod.natCast_zmod_val]

theorem word_of_bits_bits_of_word (m x : ℕ) (hx : x < 2 ^ m) :
    wordOfBits (bitsOfWord m x) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < m
  · rw [test_bit_eq_decide_word_bit, word_bit_word_of_bits, dite_eq_left hi, bits_of_word_val,
      test_bit_eq_decide_word_bit]
  · rw [test_bit_eq_decide_word_bit, word_bit_word_of_bits, dite_eq_right hi]
    exact (Nat.testBit_eq_false_of_lt (hx.trans_le (Nat.pow_le_pow_right two_pos (by omega)))).symm

theorem word_of_bits_injective (m : ℕ) : Function.Injective (@wordOfBits m) :=
  Function.LeftInverse.injective bits_of_word_word_of_bits

/-- The binary code of the coordinates in the frozen power basis of the stage field. -/
noncomputable def stageWord (j : ℕ) (x : StageField j) : ℕ :=
  wordOfBits fun i => (stageFieldBasis j).repr x i

/-- Decode the low coefficient bits in the stage power basis. -/
noncomputable def stageElement (j v : ℕ) : StageField j :=
  (stageFieldBasis j).equivFun.symm (bitsOfWord (stageFieldDegree j) v)

theorem stage_word_lt (j : ℕ) (x : StageField j) : stageWord j x < 2 ^ (stageFieldDegree j) :=
  word_of_bits_lt _

theorem stage_word_bit (j : ℕ) (x : StageField j) (i : Fin (stageFieldDegree j)) :
    wordBit (stageWord j x) i = ((stageFieldBasis j).repr x i).val := by
  simp only [stageWord, word_bit_word_of_bits, dite_eq_left i.isLt]

theorem stage_word_test_bit (j : ℕ) (x : StageField j) (i : Fin (stageFieldDegree j)) :
    (stageWord j x).testBit i = decide (((stageFieldBasis j).repr x i).val = 1) := by
  rw [test_bit_eq_decide_word_bit, stage_word_bit]

theorem stage_element_stage_word (j : ℕ) (x : StageField j) :
    stageElement j (stageWord j x) = x := by
  rw [stageElement, stageWord, bits_of_word_word_of_bits]
  exact (stageFieldBasis j).equivFun.symm_apply_apply x

theorem stage_word_stage_element (j v : ℕ) (hv : v < 2 ^ (stageFieldDegree j)) :
    stageWord j (stageElement j v) = v := by
  change wordOfBits ((stageFieldBasis j).equivFun ((stageFieldBasis j).equivFun.symm _)) = v
  rw [LinearEquiv.apply_symm_apply, word_of_bits_bits_of_word _ _ hv]

theorem stage_word_injective (j : ℕ) : Function.Injective (stageWord j) :=
  Function.LeftInverse.injective (stage_element_stage_word j)

end DesignPIR.Lib.RamKit
