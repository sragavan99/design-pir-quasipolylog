import DesignPIR.Lib.TreeServers.RecordEncoding
import DesignPIR.Lib.TreeServers.RecordShared
import DesignPIR.Lib.Summaries.TraceCode
import DesignPIR.Lib.TreeBuild.Parameters

/-! The numerical shared-word test agrees with the frozen sorted restriction. -/

namespace DesignPIR.Lib.TreeServers

open Finset RamKit

/-- A finite subset of record positions encoded as an ambient membership mask. -/
def recordPositionMask {width : ℕ} (s : Finset (Fin width)) : ℕ :=
  wordOfBits (ind s)

theorem record_position_mask_testBit {width : ℕ} (s : Finset (Fin width)) (p : Fin width) :
    (recordPositionMask s).testBit p.val = true ↔ p ∈ s := by
  rw [recordPositionMask, test_bit_eq_decide_word_bit, decide_eq_true_eq, word_bit_word_of_bits,
    dite_eq_left p.isLt]
  by_cases h : p ∈ s <;> simp [ind, h, show (1 : F2).val = 1 from rfl]

theorem shared_rank_position_mask {width : ℕ} (s : Finset (Fin width)) (p : s) :
    sharedRank (recordPositionMask s) p.val.val = ((s.orderIsoOfFin rfl).symm p).val := by
  let order : Fin s.card ≃o s := s.orderIsoOfFin rfl
  let q := order.symm p
  let e : Fin q.val ↪ ℕ :=
    ⟨fun i => (order ⟨i.val, i.isLt.trans q.isLt⟩).val.val, by
      intro a b he
      apply Fin.ext
      have h := order.injective (Subtype.ext (Fin.ext he))
      exact congrArg (fun u : Fin s.card => u.val) h⟩
  have hset : univ.map e = (range p.val.val).filter
      (fun i => (recordPositionMask s).testBit i = true) := by
    ext i
    simp only [mem_map, mem_univ, true_and, mem_filter, mem_range]
    constructor
    · rintro ⟨u, rfl⟩
      have hp : (order ⟨u.val, u.isLt.trans q.isLt⟩) < p := by
        rw [← order.apply_symm_apply p]
        exact order.strictMono u.isLt
      exact ⟨hp, (record_position_mask_testBit s _).2 (order ⟨u.val, u.isLt.trans q.isLt⟩).property⟩
    · rintro ⟨hi, hm⟩
      have hi' : i < width := hi.trans p.val.isLt
      let v : s := ⟨⟨i, hi'⟩, (record_position_mask_testBit s ⟨i, hi'⟩).1 hm⟩
      let j := order.symm v
      have hj : j < q := order.symm.strictMono hi
      refine ⟨⟨j.val, hj⟩, ?_⟩
      change (order j).val.val = i
      rw [order.apply_symm_apply]
  have hc := congrArg Finset.card hset
  simpa only [card_map, card_univ, Fintype.card_fin, sharedRank, q, order] using hc.symm

/-- The shared letters are packed by increasing selected position. -/
noncomputable def packedSharedCode {Alphabet : Type} {width m : ℕ} (letter : Alphabet ≃ Fin (2 ^ m))
    (s : Finset (Fin width)) (γ : s → Alphabet) : Fin (2 ^ (m * s.card)) :=
  recordCode letter (γ ∘ s.orderIsoOfFin rfl)

/-- The numerical test on encoded records is exactly the restriction condition. -/
theorem record_shared_matches_code_iff {Alphabet : Type} {width m : ℕ}
    (letter : Alphabet ≃ Fin (2 ^ m)) (s : Finset (Fin width))
    (γ : s → Alphabet) (z : Fin width → Alphabet) :
    recordSharedMatches (recordCode letter z).val (recordPositionMask s)
      (packedSharedCode letter s γ).val m width ↔ (fun p : s => z p) = γ := by
  let order : Fin s.card ≃o s := s.orderIsoOfFin rfl
  constructor
  · intro h
    funext p
    have hp := h p.val.val p.val.isLt ((record_position_mask_testBit s p.val).2 p.property)
    rw [shared_rank_position_mask s p, record_digit_code, packedSharedCode, record_digit_code] at hp
    exact letter.injective (Fin.ext (by simpa only [Function.comp_apply, OrderIso.apply_symm_apply] using hp))
  · intro h i hi hm
    have hs : (⟨i, hi⟩ : Fin width) ∈ s := (record_position_mask_testBit s ⟨i, hi⟩).1 hm
    let p : s := ⟨⟨i, hi⟩, hs⟩
    change recordDigit (recordCode letter z).val m p.val.val =
      recordDigit (packedSharedCode letter s γ).val m (sharedRank (recordPositionMask s) p.val.val)
    rw [shared_rank_position_mask s p, record_digit_code, packedSharedCode, record_digit_code]
    simp only [Function.comp_apply, OrderIso.apply_symm_apply, congrFun h p]

private theorem binary_digits_append {m k a b : ℕ} (ha : a < 2 ^ m) :
    Summaries.binaryDigits m a ++ Summaries.binaryDigits k b =
      Summaries.binaryDigits (m + k) (a + 2 ^ m * b) := by
  apply List.ext_getElem
  · simp
  · intro i hleft hright
    have hbit : (a + 2 ^ m * b).testBit i = if i < m then a.testBit i else b.testBit (i - m) := by
      rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ ha]
    by_cases hi : i < m
    · rw [List.getElem_append_left (by simpa using hi)]
      simp [Summaries.binaryDigits, hbit, hi]
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt hi)]
      simp [Summaries.binaryDigits, hbit, hi]

private theorem record_code_cons_val {Alphabet : Type} {m k : ℕ}
    (letter : Alphabet ≃ Fin (2 ^ m)) (z : Fin (k + 1) → Alphabet) :
    (recordCode letter z).val =
      (letter (z 0)).val + 2 ^ m * (recordCode letter (fun i : Fin k => z i.succ)).val := by
  rw [record_code_val, record_code_val, Fin.sum_univ_succ, mul_sum]
  simp only [Fin.val_zero, Nat.mul_zero, pow_zero, mul_one, Fin.val_succ]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.mul_succ, pow_add]
  ac_rfl

theorem flattened_record_digits {Alphabet : Type} {m k : ℕ}
    (letter : Alphabet ≃ Fin (2 ^ m)) (z : Fin k → Alphabet) :
    (List.ofFn fun i => Summaries.binaryDigits m (letter (z i)).val).flatten =
      Summaries.binaryDigits (m * k) (recordCode letter z).val := by
  induction k with
  | zero => simp [Summaries.binaryDigits]
  | succ k ih =>
    rw [List.ofFn_succ, List.flatten_cons, ih (fun i => z i.succ),
      binary_digits_append (letter (z 0)).isLt, record_code_cons_val, Nat.mul_succ, Nat.add_comm (m * k)]

/-- The packed shared word has exactly the frozen path code's shared-letter bits. -/
theorem shared_word_code_eq_digits {Alphabet : Type} {j jStar m : ℕ}
    {labels : TruncationLabels j jStar} (letter : Alphabet ≃ Fin (2 ^ m))
    (p : TabulationPair Alphabet labels) :
    Summaries.sharedWordCode m letter p =
      Summaries.binaryDigits (m * (labels.path p.1).sharedPositions.card)
        (packedSharedCode letter (labels.path p.1).sharedPositions p.2).val :=
  flattened_record_digits letter (p.2 ∘ (labels.path p.1).sharedPositions.orderIsoOfFin rfl)

/-- The root record needs no conversion from the numerical database index. -/
theorem record_code_root {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (recordCode TreeBuild.rootLetterCoord (TreeBuild.record n i)).val = i.val := by
  have hbound := i.isLt.trans_le (Lagrange.records_le_width hn)
  have hbits : TreeBuild.record n i = bitsOfWord (lagrangeWidth (firstTreeStage n)) i.val := by
    funext p
    simp only [TreeBuild.record_apply, bitsOfWord]
    by_cases h : i.val.testBit p.val
    · rw [test_bit_eq_decide_word_bit, decide_eq_true_eq] at h
      simp [h, test_bit_eq_decide_word_bit]
    · have hne : wordBit i.val p.val ≠ 1 := fun he => h (by simp [test_bit_eq_decide_word_bit, he])
      have hlt := word_bit_lt i.val p.val
      have hzero : wordBit i.val p.val = 0 := by omega
      simp [h, hzero]
  rw [hbits]
  have he : (recordCode TreeBuild.rootLetterCoord (bitsOfWord (lagrangeWidth (firstTreeStage n)) i.val)).val =
      wordOfBits (bitsOfWord (lagrangeWidth (firstTreeStage n)) i.val) := by
    rw [record_code_val, wordOfBits]
    simp only [one_mul]
    rfl
  rw [he, word_of_bits_bits_of_word _ _ hbound]

end DesignPIR.Lib.TreeServers
