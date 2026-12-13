import DesignPIR.Lib.TwoBuild.Client

/-! # Correspondence between the numerical codes and bit indexing -/

namespace DesignPIR.Lib.TwoBuild

open Finset

/-- Concatenating a low-digit tuple and a high-digit tuple gives their mixed-radix offset. -/
theorem radixCode_add_val {q m n : ℕ} (low : Fin m → Fin q) (high : Fin n → Fin q) :
    (radixCode q (m + n) (Fin.addCases low high)).val =
      (radixCode q m low).val + q ^ m * (radixCode q n high).val := by
  simp only [radixCode_val, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
    Fin.val_castAdd, Fin.val_natAdd, pow_add, mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ac_rfl

private theorem radixCode_mod {q m : ℕ} (x : Fin (m + 1) → Fin q) :
    (radixCode q (m + 1) x).val % q = (x 0).val := by
  change ((x 0).val + q * (radixCode q m (fun i => x i.succ)).val) % q = (x 0).val
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (x 0).isLt]

private theorem radixCode_div {q m : ℕ} (x : Fin (m + 1) → Fin q) :
    (radixCode q (m + 1) x).val / q = (radixCode q m (fun i => x i.succ)).val := by
  have hq : 0 < q := Nat.zero_le (x 0).val |>.trans_lt (x 0).isLt
  change ((x 0).val + q * (radixCode q m (fun i => x i.succ)).val) / q = _
  rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (x 0).isLt, zero_add]

private theorem bitCode_mod {m : ℕ} (x : Bits (m + 1)) :
    (bitCode x).val % 2 = (x 0).val :=
  radixCode_mod (fun i => binaryLetter (x i))

private theorem bitCode_div {m : ℕ} (x : Bits (m + 1)) :
    (bitCode x).val / 2 = (bitCode (fun i => x i.succ)).val :=
  radixCode_div (fun i => binaryLetter (x i))

/-- The digit at each in-bounds position agrees with the natural-number bit operation. -/
theorem bitCode_testBit {m : ℕ} (x : Bits m) (i : Fin m) :
    (bitCode x).val.testBit i.val = decide ((x i).val = 1) := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · change (bitCode x).val.testBit 0 = decide ((x 0).val = 1)
      rw [Nat.testBit_zero, bitCode_mod]
    · change (bitCode x).val.testBit k.val.succ = decide ((x k.succ).val = 1)
      rw [Nat.testBit_succ, bitCode_div, ih]

/-- Unpacking a code reads the corresponding digit of the number. -/
theorem bitCode_symm_apply {m : ℕ} (u : Fin (2 ^ m)) (i : Fin m) :
    bitCode.symm u i = if u.val.testBit i.val then 1 else 0 := by
  have h := bitCode_testBit (bitCode.symm u) i
  rw [Equiv.apply_symm_apply] at h
  rw [h]
  apply ZMod.val_injective 2
  have hlt := (bitCode.symm u i).val_lt
  split <;> simp_all only [decide_eq_true_eq, ZMod.val_one, ZMod.val_zero]; omega

/-- A record's numerical code is its index. -/
theorem bitCode_record_val {n : ℕ} (i : Fin n) : (bitCode (record n i)).val = i.val := by
  have hn : n ≤ 2 ^ lagrangeWidth (firstTreeStage n) := by
    by_cases hn : 2 ≤ n
    · exact Lagrange.records_le_width hn
    · have hpos := Nat.two_pow_pos (lagrangeWidth (firstTreeStage n))
      omega
  let u : Fin (2 ^ lagrangeWidth (firstTreeStage n)) := ⟨i.val, i.isLt.trans_le hn⟩
  have heq : record n i = bitCode.symm u := by
    funext p
    rw [bitCode_symm_apply, TreeBuild.record_apply]
  rw [heq, Equiv.apply_symm_apply]

end DesignPIR.Lib.TwoBuild
