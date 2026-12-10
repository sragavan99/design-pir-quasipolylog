import DesignPIR.Lib.CycleLift.Blocks
import DesignPIR.Proofs.lem_diff_basic

/-! The design identity for the cycle lift, by cancellation of the two mixed sums. -/

namespace DesignPIR.Lib.CycleLift

open Finset

variable {w : ℕ}

private theorem diff_blockCopy (F : MLPoly (Fin w)) (hF : IsDesign F) (p : CyclePos w) :
    diff (blockCopy p F) = fun l _ => ∏ q ∈ block p, l q := by
  rw [blockCopy, lem_diff_basic.2.1 (Fin w) (CyclePos w) (blockMap w p) (blockMap_injective p), hF]
  funext l y
  exact (prod_image (blockMap_injective p).injOn).symm

private theorem blockCopy_add_shift (F : MLPoly (Fin w)) (hF : IsDesign F)
    (p : CyclePos w) (l : CyclePos w → F2) (y : Finset (CyclePos w) → F2) :
    blockCopy p F l (y + shift l) = blockCopy p F l y + ∏ q ∈ block p, l q := by
  have h := congrFun (congrFun (diff_blockCopy F hF p) l) y
  change blockCopy p F l (y + shift l) + blockCopy p F l y = ∏ q ∈ block p, l q at h
  calc
    blockCopy p F l (y + shift l) =
        (blockCopy p F l (y + shift l) + blockCopy p F l y) + blockCopy p F l y := by
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    _ = _ := by rw [h, add_comm]

private theorem mul_add_mul_add (a b c d e : F2) :
    a * (b + c) * (d + e) + a * b * d = a * c * d + a * b * e + a * c * e := by
  calc
    _ = (a * b * d + a * b * d) + (a * c * d + a * b * e + a * c * e) := by ring
    _ = _ := by rw [CharTwo.add_self_eq_zero, zero_add]

private theorem sum_mixed_eq (F : MLPoly (Fin w)) (l : CyclePos w → F2)
    (y : Finset (CyclePos w) → F2) :
    ∑ p : CyclePos w, l p * (∏ q ∈ block p, l q) * blockCopy (cycAdd p w) F l y =
      ∑ p : CyclePos w, l p * blockCopy p F l y * ∏ q ∈ block (cycAdd p w), l q := by
  let e : Equiv.Perm (CyclePos w) := Equiv.addRight ⟨w, by omega⟩
  calc
    _ = ∑ p : CyclePos w, l (e p) * blockCopy (e p) F l y *
        ∏ q ∈ block (cycAdd (e p) w), l q := by
      apply sum_congr rfl
      intro p _
      change _ = l (cycAdd p w) * blockCopy (cycAdd p w) F l y *
        ∏ q ∈ block (cycAdd (cycAdd p w) w), l q
      rw [mul_right_comm (l (cycAdd p w)), mul_prod_next_next_block]
    _ = _ := Equiv.sum_comp e (fun p =>
      l p * blockCopy p F l y * ∏ q ∈ block (cycAdd p w), l q)

/-- The mixed terms cancel after shifting the pivot by one block. -/
theorem isDesign_lift (F : MLPoly (Fin w)) (hF : IsDesign F) : IsDesign (lift F) := by
  funext l y
  unfold diff lift
  rw [← sum_add_distrib]
  simp_rw [blockCopy_add_shift F hF, mul_add_mul_add, sum_add_distrib]
  rw [sum_mixed_eq F l y, CharTwo.add_self_eq_zero, zero_add]
  simp_rw [mul_prod_blocks]
  simp [nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, show (2 : F2) = 0 by decide]

end DesignPIR.Lib.CycleLift
