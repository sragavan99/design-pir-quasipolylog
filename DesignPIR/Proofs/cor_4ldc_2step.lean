import DesignPIR.Proofs.lem_smooth_code_compile
import DesignPIR.Proofs.lem_one_step_deg
import DesignPIR.Proofs.thm_stages
import DesignPIR.Proofs.lem_seed_design
import DesignPIR.Lib.CodeCors.TwoStep
import DesignPIR.Lib.RCodes.Affine
import DesignPIR.Lib.RCodes.TwoStep

namespace DesignPIR

open Lib.CodeCors Lib.RCodes

theorem cor_4ldc_2step : Statements.cor_4ldc_2step := by
  refine ⟨385, 2, by norm_num, ?_⟩
  intro n hn
  have hn4 : 4 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  let w := Nat.clog 2 n
  let j := firstTreeStage n
  let width := 2 ^ (j + 1) - 1
  let k := 64 * (j + 1)
  let M := 2 * Fintype.card (BoundedSubset w k)
  have hw : 1 ≤ w := Nat.clog_pos (by decide) (by omega)
  have hwidth : w ≤ width := Lib.TPrivate.clog_le_first_stage_width hn2
  have hk : 1 ≤ k := by dsimp [k]; omega
  obtain ⟨G, hStage⟩ : ∃ G : MLPoly (Fin width), IsStageDesign j G := (thm_stages j).1
  have hGquery : G.HasQueryCap k := by
    intro u hu
    exact (hStage.2.1 u hu).trans (by dsimp [k]; omega)
  obtain ⟨record, place₁, place₂, P, answer, server, seed, coord, hQ, hPc, hPp, hPl, hPx,
      hAns, hPu, hQuery, hAnswer⟩ :=
    exists_two_step_scheme lem_one_step_deg lem_seed_design hn2 hw
      (Nat.le_pow_clog (by decide) n) hwidth hk G hStage.1 hGquery hStage.2.2.1
  let pack := tableEncoding coord
  let offset := seed.trans pack
  let block (a : Fin M) := (coord a).1
  let shift (i : Fin n) (a : Fin M) := monomialTable (record i) (coord a).2
  let L (i : Fin n) := coordinateShift block (shift i)
  have hInj (i : Fin n) : Function.Injective (L i) := by
    apply coordinateShift_injective
    intro r
    let u : BoundedSubset w k := ⟨∅, by simp⟩
    refine ⟨coord.symm (r, u), ?_, ?_⟩
    · simp [block]
    · simp [shift, u, monomialTable, DesignPIR.shift]
  have hFormula (i : Fin n) (ω : P.Seed) (b : Fin 4) :
      (P.query i ω).2 b ∘ Fin.cast (hQ b).symm = offset ω + L i (server b) :=
    funext (hQuery i ω b)
  have hM : M ≤ 2 * (w + 1) ^ k :=
    Nat.mul_le_mul_left 2 (Lib.SServers.card_boundedSubset_le w k)
  have hBound : (M : ℝ) ≤ (2 : ℝ) ^ (385 * loglog n ^ 2) :=
    (show (M : ℝ) ≤ ((2 * (w + 1) ^ k : ℕ) : ℝ) by exact_mod_cast hM).trans
      (two_step_query_bound hn4)
  refine ⟨hBound, G, record, place₁, place₂, P, answer, server, seed, coord, hQ,
    hStage, hPc, hPp, hPl, hPx, hAns, hPu, hQuery, hAnswer, ?_, ?_⟩
  · exact exists_affine_code_maps hn2 P hPc hPp hPl hPx answer hAns hPu server offset L hInj hQ
      hFormula lem_smooth_code_compile
  · obtain ⟨D, binarySeed, key, hDc, hDs, hKey, hGen, hEval⟩ :=
      exists_affine_binary_dpf_maps (show 1 ≤ n by omega) P hPc hPx answer hAns server
        offset L hQ hFormula
    refine ⟨D, binarySeed.trans pack.symm, key, hDc, hDs, hKey, ?_, hEval⟩
    intro i g ω b h
    change key b (D.gen i g ω b) h =
      pack (pack.symm (binarySeed ω)) h + g * (L i (server b)) h
    rw [pack.apply_symm_apply]
    exact congrFun (hGen i g ω b) h

end DesignPIR
