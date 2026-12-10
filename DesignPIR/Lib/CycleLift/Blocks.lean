import DesignPIR.Defs.Designs

/-! The two consecutive blocks used at a pivot of the cycle lift. -/

namespace DesignPIR.Lib.CycleLift

open Finset

variable {w : ℕ}

/-- The block of `w` positions immediately after `p`. -/
def block (p : CyclePos w) : Finset (CyclePos w) :=
  univ.image (blockMap w p)

theorem cycAdd_eq_add (p : CyclePos w) (a : ℕ) (ha : a < 2 * w + 1) :
    cycAdd p a = p + ⟨a, ha⟩ := rfl

private theorem cycAdd_zero (p : CyclePos w) : cycAdd p 0 = p := by
  apply Fin.ext
  simpa [cycAdd] using Nat.mod_eq_of_lt p.isLt

private theorem cycAdd_cycAdd (p : CyclePos w) (a b : ℕ) :
    cycAdd (cycAdd p a) b = cycAdd p (a + b) := by
  apply Fin.ext
  simp [cycAdd, Nat.add_assoc]

private theorem cycAdd_period (p : CyclePos w) (a : ℕ) :
    cycAdd p (a + (2 * w + 1)) = cycAdd p a := by
  apply Fin.ext
  simpa [cycAdd, ← Nat.add_assoc] using Nat.add_mod_right (p.val + a) (2 * w + 1)

private theorem offset_eq_of_cycAdd_eq {p : CyclePos w} {a b : ℕ}
    (ha : a < 2 * w + 1) (hb : b < 2 * w + 1) (h : cycAdd p a = cycAdd p b) : a = b := by
  rw [cycAdd_eq_add p a ha, cycAdd_eq_add p b hb] at h
  exact congrArg Fin.val (add_left_cancel h)

theorem blockMap_injective (p : CyclePos w) : Function.Injective (blockMap w p) := by
  intro r s h
  apply Fin.ext
  have hr := r.isLt
  have hs := s.isLt
  have heq : r.val + 1 = s.val + 1 := offset_eq_of_cycAdd_eq (by omega) (by omega) h
  omega

private theorem blockMap_next (p : CyclePos w) (r : Fin w) :
    blockMap w (cycAdd p w) r = cycAdd p (w + r.val + 1) := by
  rw [blockMap, cycAdd_cycAdd, Nat.add_assoc]

private theorem blockMap_next_next (p : CyclePos w) (r : Fin w) :
    blockMap w (cycAdd (cycAdd p w) w) r = cycAdd p r.val := by
  rw [blockMap_next, cycAdd_cycAdd]
  have hadd : w + (w + r.val + 1) = r.val + (2 * w + 1) := by omega
  rw [hadd, cycAdd_period]

theorem mem_block {p q : CyclePos w} :
    q ∈ block p ↔ ∃ r : Fin w, blockMap w p r = q := by
  simp [block]

private theorem card_block (p : CyclePos w) : (block p).card = w := by
  rw [block, card_image_of_injective _ (blockMap_injective p), card_univ, Fintype.card_fin]

private theorem pivot_notMem_block (p : CyclePos w) : p ∉ block p := by
  rintro hp
  obtain ⟨r, hr⟩ := mem_block.mp hp
  have hlt := r.isLt
  change cycAdd p (r.val + 1) = p at hr
  have heq : r.val + 1 = 0 := offset_eq_of_cycAdd_eq (p := p) (by omega) (by omega)
    (hr.trans (cycAdd_zero p).symm)
  omega

private theorem pivot_notMem_next_block (p : CyclePos w) : p ∉ block (cycAdd p w) := by
  rintro hp
  obtain ⟨r, hr⟩ := mem_block.mp hp
  have hlt := r.isLt
  rw [blockMap_next] at hr
  have heq : w + r.val + 1 = 0 := offset_eq_of_cycAdd_eq (p := p) (by omega) (by omega)
    (hr.trans (cycAdd_zero p).symm)
  omega

theorem disjoint_blocks (p : CyclePos w) : Disjoint (block p) (block (cycAdd p w)) := by
  refine disjoint_left.mpr ?_
  intro q hq hq'
  obtain ⟨r, hr⟩ := mem_block.mp hq
  obtain ⟨s, hs⟩ := mem_block.mp hq'
  have hrl := r.isLt
  have hsl := s.isLt
  rw [blockMap_next] at hs
  have heq : r.val + 1 = w + s.val + 1 := offset_eq_of_cycAdd_eq (p := p)
    (by omega) (by omega) (hr.trans hs.symm)
  omega

private theorem pivot_notMem_blocks (p : CyclePos w) :
    p ∉ block p ∪ block (cycAdd p w) :=
  notMem_union.mpr ⟨pivot_notMem_block p, pivot_notMem_next_block p⟩

theorem insert_union_blocks (p : CyclePos w) :
    insert p (block p ∪ block (cycAdd p w)) = univ := by
  apply (card_eq_iff_eq_univ _).mp
  rw [card_insert_of_notMem (pivot_notMem_blocks p), card_union_of_disjoint (disjoint_blocks p),
    card_block, card_block, Fintype.card_fin]
  omega

private theorem mem_insert_block_of_le {p : CyclePos w} {a : ℕ} (ha : a ≤ w) :
    cycAdd p a ∈ insert p (block p) := by
  rcases Nat.eq_zero_or_pos a with ha0 | ha0
  · simp [ha0, cycAdd_zero]
  · apply mem_insert_of_mem
    exact mem_block.mpr ⟨⟨a - 1, by omega⟩, by
      change cycAdd p (a - 1 + 1) = cycAdd p a
      rw [Nat.sub_add_cancel ha0]⟩

/-- The window of length `w + 1` from `p` ends at `p + w`. -/
theorem insert_next_next_block (p : CyclePos w) :
    insert (cycAdd p w) (block (cycAdd (cycAdd p w) w)) = insert p (block p) := by
  apply eq_of_subset_of_card_le
  · intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact mem_insert_block_of_le le_rfl
    · obtain ⟨r, rfl⟩ := mem_block.mp hq
      rw [blockMap_next_next]
      exact mem_insert_block_of_le r.isLt.le
  · rw [card_insert_of_notMem (pivot_notMem_block p),
      card_insert_of_notMem (pivot_notMem_next_block (cycAdd p w)), card_block, card_block]

/-- The product over the pivot and its two blocks is the product over the full cycle. -/
theorem mul_prod_blocks (p : CyclePos w) (l : CyclePos w → F2) :
    l p * (∏ q ∈ block p, l q) * (∏ q ∈ block (cycAdd p w), l q) = ∏ q, l q := by
  rw [mul_assoc, ← prod_union (disjoint_blocks p), ← prod_insert (pivot_notMem_blocks p),
    insert_union_blocks]

theorem mul_prod_next_next_block (p : CyclePos w) (l : CyclePos w → F2) :
    l (cycAdd p w) * (∏ q ∈ block (cycAdd (cycAdd p w) w), l q) =
      l p * ∏ q ∈ block p, l q := by
  rw [← prod_insert (pivot_notMem_next_block (cycAdd p w)), insert_next_next_block,
    prod_insert (pivot_notMem_block p)]

end DesignPIR.Lib.CycleLift
