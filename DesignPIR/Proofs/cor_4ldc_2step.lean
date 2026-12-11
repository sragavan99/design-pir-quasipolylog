import DesignPIR.Proofs.lem_smooth_code_compile
import DesignPIR.Proofs.prop_binary_recursion
import DesignPIR.Proofs.thm_stages
import DesignPIR.Proofs.lem_seed_design
import DesignPIR.Lib.CodeCors.TwoStep
import DesignPIR.Lib.CodeCors.Affine

namespace DesignPIR

open Lib.CodeCors

theorem cor_4ldc_2step : Statements.cor_4ldc_2step := by
  refine ⟨385, 2, by norm_num, ?_⟩
  intro n hn
  have hn4 : 4 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  let w := Nat.clog 2 n
  let k := 64 * (firstTreeStage n + 1)
  let M := 2 * Fintype.card (BoundedSubset w k)
  obtain ⟨T, hT₀, hT₂, hD⟩ := exists_two_step_design_chain thm_stages lem_seed_design hn2
  have hw : 1 ≤ w := Nat.clog_pos (by decide) (by omega)
  have hk : 1 ≤ k := by dsimp [k]; omega
  obtain ⟨P, hPc, hPp, hPl, hPx, hPu, hM, answer, hAns, record, server, seed, coord, hQ, hQuery⟩ :=
    prop_binary_recursion w k 2 hw hk (by decide) T hT₀ hT₂ hD n hn2 (Nat.le_pow_clog (by decide) n)
  let pack : (Fin 2 → RecursionTable w k) ≃ Bits M :=
    { toFun := fun Y j => Y (coord j).1 (coord j).2
      invFun := fun q r b => q (coord.symm (r, b))
      left_inv := by intro Y; funext r b; simp
      right_inv := by intro q; funext j; simp }
  let offset := seed.trans pack
  let block (j : Fin M) := (coord j).1
  let δ (i : Fin n) (j : Fin M) := monomialTable (record i) (coord j).2
  let L (i : Fin n) := coordinateShift block (δ i)
  have hInj (i : Fin n) : Function.Injective (L i) := by
    apply coordinateShift_injective
    intro r
    let u : BoundedSubset w k := ⟨∅, by simp⟩
    refine ⟨coord.symm (r, u), ?_, ?_⟩
    · simp [block]
    · simp [δ, u, monomialTable, shift]
  have hFormula (i : Fin n) (ω : P.Seed) (b : Fin 4) :
      (P.query i ω).2 b ∘ Fin.cast (hQ b).symm = offset ω + L i (server b) :=
    funext (hQuery i ω b)
  have hBound : (M : ℝ) ≤ (2 : ℝ) ^ (385 * loglog n ^ 2) :=
    (show (M : ℝ) ≤ ((2 * (w + 1) ^ k : ℕ) : ℝ) by exact_mod_cast hM).trans
      (two_step_query_bound hn4)
  exact ⟨M, hBound, ⟨P, answer, hPc, hPp, hPl, hPx, hAns, hPu⟩,
    exists_affine_code hn2 P hPc hPp hPl hPx answer hAns hPu server offset L hInj hQ hFormula
      lem_smooth_code_compile,
    exists_affine_binary_dpf (by omega) P hPc hPx answer hAns server offset L hQ hFormula⟩

end DesignPIR
