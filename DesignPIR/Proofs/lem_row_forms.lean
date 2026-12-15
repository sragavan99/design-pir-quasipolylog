import DesignPIR.Statements.Tower
import DesignPIR.Lib.Legacy.Statements.Tower

namespace DesignPIR

open Finset Lib.Lowering

theorem lem_row_forms : Statements.lem_row_forms := by
  intro X _ _ a S e ha _
  let K := GaloisField 2 a.card
  let _ : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = 2 ^ a.card := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 a.card ha.ne']
  have hbit (t : ℕ) (b : F2) :
      algebraMap F2 K b ^ (2 ^ t : ℕ) = algebraMap F2 K b := by
    rw [← map_pow, ZMod.pow_card_pow]
  dsimp only
  refine ⟨packedAnswer_indicator ha hcard e, ?_, ?_, ?_⟩
  · intro l y
    simp only [packedAnswer_apply]
  · intro u _ l y
    refine ⟨?_, invariantRow_apply e u l y, invariantRow_shift e u l y⟩
    rw [invariantRow_eq_rowSum_add, mul_comm (algebraMap F2 K (y u))]
  · intro t l y
    constructor
    · rw [packedAnswer_apply, sum_pow_char_pow]
      refine sum_congr rfl fun p _ => ?_
      rw [mul_pow, add_pow_char_pow, one_pow, hbit]
    · intro u _
      rw [invariantRow_apply, sum_pow_char_pow]
      refine sum_congr rfl fun p _ => ?_
      rw [mul_pow, add_pow_char_pow, mul_pow, hbit, hbit, hbit]

end DesignPIR
