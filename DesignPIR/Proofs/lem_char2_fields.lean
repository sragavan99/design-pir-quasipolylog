import DesignPIR.Statements.Prelims
import DesignPIR.Lib.Prelims.FiniteFields
import DesignPIR.Lib.RowPoly.BinaryWeight

namespace DesignPIR

open Finset
open Lib.Prelims

theorem lem_char2_fields : Statements.lem_char2_fields := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm
    have hm₀ : m ≠ 0 := by omega
    have hcard := GaloisField.card 2 m hm₀
    have hrank : Module.finrank F2 (GaloisField 2 m) = m := GaloisField.finrank 2 hm₀
    refine ⟨hcard, hrank, inferInstance, ?_, ?_, ?_⟩
    · rw [Nat.card_units, hcard]
    · intro z hz
      let _ := Fintype.ofFinite (GaloisField 2 m)
      rw [← hcard, Nat.card_eq_fintype_card]
      exact FiniteField.pow_card_sub_one_eq_one z hz
    · intro θ hθ
      obtain ⟨B, hB⟩ := exists_powerBasis_of_units_generator (F := F2) θ hθ
      refine ⟨B.basis.reindex (finCongr (B.finrank.symm.trans hrank)), fun j => ?_⟩
      rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, finCongr_symm_apply_coe, hB]
  · intro K _ _
    let _ : Algebra F2 K := ZMod.algebra K 2
    constructor
    · intro j
      exact ⟨map_add (iterateFrobenius K 2 j), ZMod.map_smul (iterateFrobenius K 2 j).toAddMonoidHom⟩
    · intro e
      refine ⟨(Lib.RowPoly.wt_eq_length_bitIndices e).symm, fun z => ?_⟩
      calc
        z ^ e = z ^ (e.bitIndices.map fun j => 2 ^ j).sum := by
          rw [Nat.sum_map_two_pow_bitIndices]
        _ = _ := by
          induction e.bitIndices with
          | nil => simp only [List.map_nil, List.sum_nil, pow_zero, List.prod_nil]
          | cons j js ih =>
            simp only [List.map_cons, List.sum_cons, List.prod_cons, pow_add, ih]
  · intro K _ N x Q hx hQ
    have hdegree : Q.degree < ((univ : Finset (Fin N)).card : WithBot ℕ) := by
      simpa only [Finset.card_univ, Fintype.card_fin] using hQ
    refine ⟨Lagrange.eq_interpolate hx.injOn hdegree, fun _ => ?_⟩
    simpa only [Finset.card_univ, Fintype.card_fin, div_eq_mul_inv, Finset.prod_inv_distrib]
      using Lagrange.coeff_eq_sum hx.injOn hdegree
  · intro m hm
    have hm₀ : m ≠ 0 := by omega
    refine ⟨?_, Algebra.trace_ne_zero _ _, existsUnique_trace_mul⟩
    intro z
    rw [FiniteField.algebraMap_trace_eq_sum_pow, GaloisField.finrank 2 hm₀,
      show Nat.card F2 = 2 by rw [Nat.card_eq_fintype_card, ZMod.card], Finset.sum_range]

end DesignPIR
