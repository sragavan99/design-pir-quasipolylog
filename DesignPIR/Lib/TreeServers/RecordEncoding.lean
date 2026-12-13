import DesignPIR.Lib.TreeServers.RecordProject
import DesignPIR.Lib.TreeBuild.Coordinates

/-! Identify the packed forward projection with the alphabet words of the tree. -/

namespace DesignPIR.Lib.TreeServers

open Finset

/-- Encode an alphabet-valued record in increasing position order. -/
noncomputable def recordCode {Alphabet : Type} {m w : ℕ}
    (letter : Alphabet ≃ Fin (2 ^ m)) : (Fin w → Alphabet) ≃ Fin (2 ^ (m * w)) :=
  ((Equiv.arrowCongr (Equiv.refl _) letter).trans finFunctionFinEquiv).trans
    (finCongr (pow_mul 2 m w).symm)

theorem record_code_val {Alphabet : Type} {m w : ℕ} (letter : Alphabet ≃ Fin (2 ^ m))
    (z : Fin w → Alphabet) :
    (recordCode letter z).val = ∑ i, (letter (z i)).val * 2 ^ (m * (i : ℕ)) := by
  change (finFunctionFinEquiv (fun i => letter (z i))).val = _
  rw [finFunctionFinEquiv_apply]
  simp only [pow_mul]

/-- Extracting one field of a packed record yields exactly its letter code. -/
theorem record_digit_code {Alphabet : Type} {m w : ℕ} (letter : Alphabet ≃ Fin (2 ^ m))
    (z : Fin w → Alphabet) (i : Fin w) :
    recordDigit (recordCode letter z).val m i.val = (letter (z i)).val := by
  rw [record_digit_eq_div_mod]
  change (finFunctionFinEquiv (fun p => letter (z p))).val / (2 ^ m) ^ i.val % 2 ^ m = _
  change (finFunctionFinEquiv.symm (finFunctionFinEquiv (fun p => letter (z p))) i).val = _
  rw [Equiv.symm_apply_apply]

/-- Gathered fields encode the restriction along the supplied array of positions. -/
theorem project_record_eq_record_code {Alphabet : Type} {m w k : ℕ}
    (letter : Alphabet ≃ Fin (2 ^ m)) (z : Fin w → Alphabet) (p : Fin k → Fin w)
    (positions : ℕ → ℕ) (hpositions : ∀ i : Fin k, positions i.val = (p i).val) :
    projectRecord (recordCode letter z).val m positions k =
      (recordCode letter (z ∘ p)).val := by
  rw [projectRecord, record_code_val letter (z ∘ p), ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [hpositions i, record_digit_code]
  rfl

/-- Gathered positions in terminal-major order form the child alphabet words. -/
theorem project_record_eq_terminal_words {Alphabet : Type} {m w jStar d : ℕ}
    (letter : Alphabet ≃ Fin (2 ^ m)) (z : Fin w → Alphabet)
    (p : Fin d → Fin (lagrangeWidth jStar) → Fin w)
    (positions : ℕ → ℕ)
    (hpositions : ∀ (ν : Fin d) (i : Fin (lagrangeWidth jStar)),
      positions (ν.val * lagrangeWidth jStar + i.val) = (p ν i).val) :
    projectRecord (recordCode letter z).val m positions (d * lagrangeWidth jStar) =
      (recordCode (TreeBuild.childLetterCoord letter) (fun ν i => z (p ν i))).val := by
  let pair : Fin (d * lagrangeWidth jStar) → Fin w :=
    fun k => let (ν, i) := finProdFinEquiv.symm k; p ν i
  have hp (i : Fin (d * lagrangeWidth jStar)) : positions i.val = (pair i).val := by
    obtain ⟨⟨ν, p⟩, rfl⟩ := finProdFinEquiv.surjective i
    change positions (p.val + lagrangeWidth jStar * ν.val) = (pair (finProdFinEquiv (ν, p))).val
    simpa only [pair, Equiv.symm_apply_apply, Nat.add_comm, Nat.mul_comm] using hpositions ν p
  rw [project_record_eq_record_code letter z pair positions hp, record_code_val letter,
    ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, record_code_val (TreeBuild.childLetterCoord letter)]
  refine sum_congr rfl fun ν _ => ?_
  rw [TreeBuild.childLetterCoord_val, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have hindex : (finProdFinEquiv (ν, i)).val = ν.val * lagrangeWidth jStar + i.val := by
    change i.val + lagrangeWidth jStar * ν.val = _
    rw [Nat.add_comm, Nat.mul_comm (lagrangeWidth jStar)]
  simp only [Function.comp_apply, pair, Equiv.symm_apply_apply, hindex, ← pow_mul]
  rw [mul_assoc, ← pow_add]
  congr 2
  ring

/-- Encoding a zero-padded record leaves the gathered prefix word unchanged. -/
theorem record_code_pad {Alphabet : Type} {m d w : ℕ} (letter : Alphabet ≃ Fin (2 ^ m))
    (diamond : Alphabet) (hzero : (letter diamond).val = 0) (u : Fin d → Alphabet)
    (hd : d ≤ w) :
    (recordCode letter (fun p : Fin w => if h : p.val < d then u ⟨p.val, h⟩ else diamond)).val =
      (recordCode letter u).val := by
  rw [record_code_val, record_code_val]
  let f : ℕ → ℕ := fun i => if h : i < d then (letter (u ⟨i, h⟩)).val * 2 ^ (m * i) else 0
  have hp (p : Fin w) :
      (letter (if h : p.val < d then u ⟨p.val, h⟩ else diamond)).val * 2 ^ (m * p.val) =
      f p.val := by
    by_cases h : p.val < d <;> simp [f, h, hzero]
  simp_rw [hp]
  rw [Fin.sum_univ_eq_sum_range]
  calc
    ∑ i ∈ range w, f i = ∑ i ∈ range d, f i := by
      symm
      apply sum_subset (range_mono hd)
      intro i _ hi
      simp [f, show ¬ i < d from fun h => hi (mem_range.mpr h)]
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact sum_congr rfl fun i _ => by simp [f, i.isLt]

end DesignPIR.Lib.TreeServers
