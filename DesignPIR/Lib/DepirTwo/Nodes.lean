import DesignPIR.Defs.Truncation

/-! # Existence of valid interpolation-node choices -/

namespace DesignPIR.Lib.DepirTwo

open Finset

/-- A stage field has a subset of every size up to its order. -/
private theorem stageField_card_ge (j N : ℕ) (h : N ≤ 2 ^ stageFieldDegree j) :
    ∃ t : Finset (StageField j), t.card = N := by
  classical
  let _ : Fintype (StageField j) := Fintype.ofFinite _
  have hc : (univ : Finset (StageField j)).card = 2 ^ stageFieldDegree j := by
    rw [card_univ, ← Nat.card_eq_fintype_card,
      GaloisField.card 2 (stageFieldDegree j) (by simp [stageFieldDegree])]
  obtain ⟨t, -, ht⟩ := exists_subset_card_eq (s := (univ : Finset (StageField j))) (hc ▸ h)
  exact ⟨t, ht⟩

/-- The lowering node sets of `lem:lowering-interp` fit in the stage field. -/
private theorem lowering_nodes_le (j ℓ : ℕ) (h : ℓ ≤ 2 * j - 1) :
    1 + (2 ^ j + 1) * (ℓ - 1) ≤ 2 ^ stageFieldDegree j := by
  have h1 : 2 ^ j + 1 ≤ 2 ^ (j + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := j); omega
  have h2 : 2 * j + 1 < 2 ^ (2 * j + 1) := Nat.lt_two_pow_self
  have h3 : 1 + (2 ^ j + 1) * (ℓ - 1) ≤ (2 ^ j + 1) * (2 * j + 1) := by
    have h4 := Nat.mul_le_mul_left (2 ^ j + 1) (show ℓ - 1 ≤ 2 * j by omega)
    rw [mul_add, mul_one]
    omega
  calc 1 + (2 ^ j + 1) * (ℓ - 1) ≤ (2 ^ j + 1) * (2 * j + 1) := h3
    _ ≤ 2 ^ (j + 1) * 2 ^ (2 * j + 1) := Nat.mul_le_mul h1 h2.le
    _ = 2 ^ (3 * j + 2) := by rw [← pow_add]; ring_nf
    _ ≤ 2 ^ stageFieldDegree j := Nat.pow_le_pow_right (by norm_num) (by simp [stageFieldDegree]; omega)

/-- The child node sets of `lem:two-children` fit in the stage field. -/
private theorem child_nodes_le (j : ℕ) :
    1 + 2 ^ j * (stageFieldDegree (j + 1) - 1) ≤ 2 ^ stageFieldDegree j := by
  have h2 : j + 2 < 2 ^ (j + 2) := Nat.lt_two_pow_self
  have hd : stageFieldDegree (j + 1) - 1 = 4 * j + 7 := by simp [stageFieldDegree]; omega
  rw [hd]
  have hp := Nat.one_le_two_pow (n := j)
  calc 1 + 2 ^ j * (4 * j + 7) ≤ 2 ^ j * (4 * (j + 2)) := by nlinarith
    _ = 2 ^ (j + 2) * (j + 2) := by ring
    _ ≤ 2 ^ (j + 2) * 2 ^ (j + 2) := Nat.mul_le_mul_left _ h2.le
    _ = 2 ^ (2 * j + 4) := by rw [← pow_add]; ring_nf
    _ ≤ 2 ^ stageFieldDegree j := Nat.pow_le_pow_right (by norm_num) (by simp [stageFieldDegree]; omega)

/-- A valid choice of interpolation nodes exists: every stage field has room for the node
sets of `lem:lowering-interp` and `lem:two-children`. So the hypothesis `ξ.Valid` of
`lem:stage-expansion` and `prop:truncation` is satisfiable. -/
theorem nodeChoice_valid_exists : ∃ ξ : NodeChoice, ξ.Valid := by
  classical
  refine ⟨⟨fun j ℓ => if h : ℓ ≤ 2 * j - 1 then
      (stageField_card_ge j _ (lowering_nodes_le j ℓ h)).choose else ∅,
    fun j => (stageField_card_ge j _ (child_nodes_le j)).choose⟩, ?_, ?_⟩
  · intro j ℓ _ _ hℓ
    simp only [hℓ, ↓reduceDIte]
    exact (stageField_card_ge j _ (lowering_nodes_le j ℓ hℓ)).choose_spec
  · intro j _
    exact (stageField_card_ge j _ (child_nodes_le j)).choose_spec

end DesignPIR.Lib.DepirTwo
