import DesignPIR.Statements.Main

/-! Proof of `lem:cost-cap`. -/

namespace DesignPIR

open Finset

theorem lem_cost_cap : Statements.lem_cost_cap := by
  intro w T S hS
  calc
    cost 2 S = ∑ l ∈ range (T + 1), ∑ s ∈ S with s.card = l, 2 ^ l := by
      exact (sum_fiberwise_of_maps_to' (g := Finset.card)
        (fun s hs => mem_range.mpr (Nat.lt_succ_of_le (hS s hs))) (fun l => 2 ^ l)).symm
    _ ≤ ∑ l ∈ range (T + 1), w.choose l * 2 ^ l := by
      apply sum_le_sum
      intro l _
      have hsubset : (S.filter fun s => s.card = l) ⊆
          powersetCard l (univ : Finset (Fin w)) := by
        intro s hs
        exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hs).2⟩
      have hcard := card_le_card hsubset
      rw [card_powersetCard, card_univ, Fintype.card_fin] at hcard
      simpa only [sum_const, Nat.nsmul_eq_mul] using Nat.mul_le_mul_right (2 ^ l) hcard
    _ ≤ ∑ l ∈ range (T + 1), (2 * w) ^ l * T.choose l := by
      apply sum_le_sum
      intro l hl
      have hpos : 1 ≤ T.choose l := Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hl))
      calc
        w.choose l * 2 ^ l ≤ w ^ l * 2 ^ l := Nat.mul_le_mul_right _ (Nat.choose_le_pow w l)
        _ = (2 * w) ^ l := by rw [mul_comm (w ^ l), mul_pow]
        _ ≤ (2 * w) ^ l * T.choose l := by
          simpa only [mul_one] using Nat.mul_le_mul_left ((2 * w) ^ l) hpos
    _ = (1 + 2 * w) ^ T := by
      rw [add_comm 1 (2 * w), add_pow]
      simp only [one_pow, mul_one, Nat.cast_id]

end DesignPIR
