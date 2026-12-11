import DesignPIR.Statements.RowPolyMore
import DesignPIR.Lib.RowPolyInterp.LayerInterpolation
import DesignPIR.Lib.RowPoly.LayerInterpolation

namespace DesignPIR

open Finset Lib.RowPolyInterp

theorem lem_layer_interp : Statements.lem_layer_interp := by
  intro r d u _ hd hu
  obtain ⟨points, corrections, hpoints, hcorrections, hinterp⟩ :=
    Lib.RowPoly.layer_interpolation (I := Fin r) d u hd (by simpa using hu)
  let indicator : Finset (Fin r) ↪ (Fin r → F2) := ⟨ind, Lib.BooleanCube.ind_injective⟩
  refine ⟨(oddOccurrences points).map indicator, oddOccurrences corrections, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨p, hp, rfl⟩ := mem_map.mp hz
    change u ≤ hammingWeight (ind p) ∧ hammingWeight (ind p) ≤ u + d - 1
    rw [hammingWeight_ind]
    exact hpoints p (List.mem_toFinset.mp (mem_filter.mp hp).1)
  · intro S hS
    exact hcorrections S (List.mem_toFinset.mp (mem_filter.mp hS).1)
  · intro X _ _ coefficients f
    have heval (z : Finset (Fin r)) :
        f (ind z) = ∑ S ∈ z.powerset, coefficients S := by
      dsimp only [f]
      simp_rw [Lib.BooleanCube.cubeMono_ind, ite_smul, one_smul, zero_smul]
      rw [← sum_filter]
      congr 1
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_powerset]
    have hzero : f 0 = coefficients ∅ := by
      rw [show (0 : Fin r → F2) = ind ∅ by funext i; simp [ind],
        heval, powerset_empty, sum_singleton]
    rw [hzero, sum_map, sum_oddOccurrences, sum_oddOccurrences]
    simp_rw [show (fun z => f (indicator z)) = fun z => f (ind z) from rfl, heval]
    exact hinterp X coefficients

end DesignPIR
