import DesignPIR.Statements.RowPolyMore
import DesignPIR.Lib.RowPolyInterp.WordWeights

namespace DesignPIR

open Finset Lib.RowPolyInterp

theorem lem_word_weights : Statements.lem_word_weights := by
  intro m D hm S c s
  refine ⟨matchingWordFunction hm S c, fun t σ => ⟨?_, ?_⟩, ?_⟩
  · exact sum_wordWeight_matching hm (t, σ) S c
  · rw [matchingWordFunction_apply_factor, mul_assoc]
    dsimp only [s, letterExponent, Option.elim_some]
    congr 1
    let f (i : Fin D) := if i ∈ S then (traceDual m hm (σ i)) ^ (2 ^ (c i).val)
      else algebraMap F2 (GaloisField 2 m) (σ i 1)
    change (∏ i, f i) = _
    have hS : (∏ i ∈ S, f i) = ∏ i ∈ S, (traceDual m hm (σ i)) ^ (2 ^ (c i).val) :=
      prod_congr rfl fun i hi => ite_eq_left hi
    have hrest : (∏ i ∈ univ \ S, f i) =
        ∏ i ∈ univ \ S, algebraMap F2 (GaloisField 2 m) (σ i 1) :=
      prod_congr rfl fun i hi => ite_eq_right (mem_sdiff.mp hi).2
    rw [← hS, ← hrest, mul_comm, prod_sdiff (subset_univ S)]
  · exact matchingWordFunction_point_degree hm S c

end DesignPIR
