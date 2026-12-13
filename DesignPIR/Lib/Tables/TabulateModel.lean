import DesignPIR.Defs.TimeTables

/-! # The mixed-radix tables of partial summation -/

namespace DesignPIR.Lib.Tables

open Finset

/-- Extend a finite bit array by zero. -/
def bitAt {n : ℕ} (bits : Bits n) (i : ℕ) : F2 :=
  if hi : i < n then bits ⟨i, hi⟩ else 0

@[simp] theorem bitAt_fin {n : ℕ} (bits : Bits n) (i : Fin n) : bitAt bits i = bits i := by
  simp [bitAt, i.isLt]

/-- The finite set of letters in positions already replaced by summaries is summed out.
The remaining alphabet letters must agree with the high mixed-radix digits of the entry. -/
def tabulateStage {d q μ : ℕ} (tables : Bits (q ^ d) × (Fin d → Bits (2 ^ μ * q)))
    (i e : ℕ) : F2 :=
  ∑ σ : Fin d → Fin q,
    if (finFunctionFinEquiv σ).val / q ^ i = e / (2 ^ μ) ^ i then
      tables.1 (finFunctionFinEquiv σ) *
        ∏ ν ∈ range i, if hν : ν < d then
          bitAt (tables.2 ⟨ν, hν⟩) (e / (2 ^ μ) ^ ν % (2 ^ μ) * q + (σ ⟨ν, hν⟩).val)
        else 0
    else 0

/-- The old entry for a letter in the next coordinate at a mixed-radix output index. -/
def tabulateOldIndex (q stride nextStride entry letter : ℕ) : ℕ :=
  (entry / nextStride * q + letter) * stride + entry % stride

theorem tabulate_stage_zero {d q μ : ℕ} (tables : Bits (q ^ d) × (Fin d → Bits (2 ^ μ * q)))
    {e : ℕ} (he : e < q ^ d) :
    tabulateStage tables 0 e = bitAt tables.1 e := by
  let σ : Fin d → Fin q := finFunctionFinEquiv.symm ⟨e, he⟩
  have hσ : finFunctionFinEquiv σ = ⟨e, he⟩ := Equiv.apply_symm_apply _ _
  unfold tabulateStage
  simp only [pow_zero, Nat.div_one, prod_range_zero, mul_one]
  rw [Fintype.sum_eq_single σ]
  · simp [hσ, bitAt, he]
  · intro τ ht
    have hne : (finFunctionFinEquiv τ).val ≠ e := fun h =>
      ht (finFunctionFinEquiv.injective (Fin.ext (h.trans (congrArg Fin.val hσ).symm)))
    exact ite_eq_right hne

private theorem digitFin {q d : ℕ} (σ : Fin d → Fin q) (ν : Fin d) :
    (finFunctionFinEquiv σ).val / q ^ ν.val % q = (σ ν).val := by
  exact congrArg Fin.val (congrFun (Equiv.symm_apply_apply finFunctionFinEquiv σ) ν)

private theorem digit_old {s q i ν e letter : ℕ} (hs : 0 < s) (hν : ν < i) :
    tabulateOldIndex q (s ^ i) (s ^ (i + 1)) e letter / s ^ ν % s =
      e / s ^ ν % s := by
  have hdvd : s ^ (ν + 1) ∣ s ^ i := pow_dvd_pow s (by omega)
  have hsmall : s ^ (ν + 1) ∣ (e / s ^ (i + 1) * q + letter) * s ^ i :=
    dvd_mul_of_dvd_right hdvd _
  have hmod : tabulateOldIndex q (s ^ i) (s ^ (i + 1)) e letter % s ^ (ν + 1) =
      e % s ^ (ν + 1) := by
    unfold tabulateOldIndex
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hsmall, zero_add,
      Nat.mod_mod_of_dvd _ (dvd_refl _), Nat.mod_mod_of_dvd _ hdvd]
  have hk : 0 < s ^ ν := pow_pos hs _
  have hreduce (a : ℕ) : a / s ^ ν % s = (a % s ^ (ν + 1)) / s ^ ν := by
    rw [pow_succ, Nat.mod_mul_right_div_self]
  rw [hreduce, hreduce e, hmod]

private theorem old_div {q stride nextStride entry letter : ℕ} (hs : 0 < stride) :
    tabulateOldIndex q stride nextStride entry letter / stride =
      entry / nextStride * q + letter := by
  unfold tabulateOldIndex
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt (Nat.mod_lt _ hs), zero_add]

/-- Contracting one coordinate uses exactly one sum over the (q) possible letters. -/
theorem tabulate_stage_succ {d q μ : ℕ} (tables : Bits (q ^ d) × (Fin d → Bits (2 ^ μ * q)))
    (hq : 0 < q) {i : ℕ} (hi : i < d) (e : ℕ) :
    tabulateStage tables (i + 1) e =
      ∑ letter : Fin q,
        tabulateStage tables i (tabulateOldIndex q ((2 ^ μ) ^ i) ((2 ^ μ) ^ (i + 1)) e letter) *
          bitAt (tables.2 ⟨i, hi⟩) (e / (2 ^ μ) ^ i % (2 ^ μ) * q + letter) := by
  let s : ℕ := 2 ^ μ
  have hs : 0 < s := by simp [s]
  unfold tabulateStage
  change (∑ σ : Fin d → Fin q, (if (finFunctionFinEquiv σ).val / q ^ (i + 1) = e / s ^ (i + 1) then _ else _)) = _
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  let σi : Fin q := σ ⟨i, hi⟩
  let suffix := (finFunctionFinEquiv σ).val / q ^ i
  have hrem : suffix % q = σi.val := digitFin σ ⟨i, hi⟩
  have hquot : suffix / q = (finFunctionFinEquiv σ).val / q ^ (i + 1) := by
    dsimp [suffix]
    rw [pow_succ, Nat.div_div_eq_div_mul]
  have hsplit : ∀ letter : Fin q,
      suffix = e / s ^ (i + 1) * q + letter ↔
        (finFunctionFinEquiv σ).val / q ^ (i + 1) = e / s ^ (i + 1) ∧ letter = σi := by
    intro letter
    constructor
    · intro heq
      constructor
      · rw [← hquot, heq, add_comm, Nat.add_mul_div_right _ _ hq,
          Nat.div_eq_of_lt letter.isLt, zero_add]
      · apply Fin.ext
        rw [← hrem, heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt letter.isLt]
    · rintro ⟨heq, rfl⟩
      rw [← hquot] at heq
      rw [← heq, ← hrem, Nat.div_add_mod']
  have ho (letter : Fin q) :
      tabulateOldIndex q ((2 ^ μ) ^ i) ((2 ^ μ) ^ (i + 1)) e letter / (2 ^ μ) ^ i =
        e / s ^ (i + 1) * q + letter := old_div (pow_pos hs _)
  simp_rw [ho]
  change _ = ∑ letter : Fin q, (if suffix = e / s ^ (i + 1) * q + letter then _ else _) * _
  simp_rw [hsplit]
  by_cases h : (finFunctionFinEquiv σ).val / q ^ (i + 1) = e / s ^ (i + 1)
  · simp only [h, true_and, ite_true]
    rw [Fintype.sum_eq_single σi]
    · simp only [ite_true, Finset.prod_range_succ, dite_eq_left hi, mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun ν hν => ?_
      have hn : ν < i := Finset.mem_range.1 hν
      rw [digit_old hs hn]
    · intro letter hne
      simp [hne]
  · simp only [h, false_and, ite_false, zero_mul, Finset.sum_const_zero]

/-- After the last coordinate, every alphabet word contributes and the table is precisely
the required one in base-(2^mu) order. -/
theorem tabulate_stage_final {d q μ : ℕ} (tables : Bits (q ^ d) × (Fin d → Bits (2 ^ μ * q)))
    (e : Fin (2 ^ (μ * d))) :
    tabulateStage tables d e = tabulateResult tables e := by
  let s : ℕ := 2 ^ μ
  have hes : e.val < (2 ^ μ) ^ d := by simpa [pow_mul] using e.isLt
  unfold tabulateStage tabulateResult
  simp only [Nat.div_eq_of_lt (finFunctionFinEquiv _).isLt, Nat.div_eq_of_lt hes, ite_true]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  rw [Finset.prod_fin_eq_prod_range]
  refine Finset.prod_congr rfl fun ν hν => ?_
  have hν' := Finset.mem_range.1 hν
  rw [dite_eq_left hν', dite_eq_left hν']
  have heq :
      (finProdFinEquiv
        (finFunctionFinEquiv.symm (Fin.cast (pow_mul 2 μ d) e) ⟨ν, hν'⟩, σ ⟨ν, hν'⟩)).val =
      e.val / s ^ ν % s * q + (σ ⟨ν, hν'⟩).val := by
    change (σ ⟨ν, hν'⟩).val + q * (e.val / s ^ ν % s) =
      e.val / s ^ ν % s * q + (σ ⟨ν, hν'⟩).val
    ac_rfl
  rw [← heq, bitAt_fin]

/-- The table size after replacing the first `i` alphabet coordinates by summaries. -/
def tabulateStageCount (q s d i : ℕ) : ℕ := s ^ i * q ^ (d - i)

theorem tabulate_stage_count_le {q s d i : ℕ} (hqs : q ≤ s) (hi : i ≤ d) :
    tabulateStageCount q s d i ≤ s ^ d := by
  calc
    s ^ i * q ^ (d - i) ≤ s ^ i * s ^ (d - i) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqs _)
    _ = s ^ d := by rw [← pow_add, Nat.add_sub_of_le hi]

theorem tabulate_stage_count_succ {q s d i : ℕ} (hq : 0 < q) (hi : i < d) :
    tabulateStageCount q s d (i + 1) = tabulateStageCount q s d i / q * s := by
  have hsub : d - i = d - (i + 1) + 1 := by omega
  unfold tabulateStageCount
  rw [hsub, pow_succ q, ← mul_assoc, Nat.mul_div_cancel _ hq, pow_succ s]
  ac_rfl

theorem tabulate_old_index_lt {q s d i e letter : ℕ} (hs : 0 < s) (hi : i < d)
    (he : e < tabulateStageCount q s d (i + 1)) (hl : letter < q) :
    tabulateOldIndex q (s ^ i) (s ^ (i + 1)) e letter < tabulateStageCount q s d i := by
  have hs' : 0 < s ^ i := pow_pos hs _
  have hhigh : e / s ^ (i + 1) < q ^ (d - (i + 1)) := by
    apply Nat.div_lt_of_lt_mul
    exact he
  have hrow : e / s ^ (i + 1) * q + letter < q ^ (d - i) := by
    have hsub : d - i = d - (i + 1) + 1 := by omega
    rw [hsub, pow_succ]
    calc
      _ < e / s ^ (i + 1) * q + q := Nat.add_lt_add_left hl _
      _ = (e / s ^ (i + 1) + 1) * q := (Nat.succ_mul ..).symm
      _ ≤ _ := Nat.mul_le_mul_right _ hhigh
  unfold tabulateOldIndex tabulateStageCount
  calc
    _ < (e / s ^ (i + 1) * q + letter) * s ^ i + s ^ i :=
      Nat.add_lt_add_left (Nat.mod_lt _ hs') _
    _ = (e / s ^ (i + 1) * q + letter + 1) * s ^ i := (Nat.succ_mul ..).symm
    _ ≤ q ^ (d - i) * s ^ i := Nat.mul_le_mul_right _ hrow
    _ = _ := mul_comm _ _

end DesignPIR.Lib.Tables
