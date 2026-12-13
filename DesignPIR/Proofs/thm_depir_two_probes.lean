import DesignPIR.Statements.Depir
import DesignPIR.Lib.DepirTwo.Assembly
import DesignPIR.Lib.DepirTwo.Nodes
import DesignPIR.Proofs.cor_lagrange_tower
import DesignPIR.Proofs.prop_truncation
import DesignPIR.Proofs.lem_block_summary
import DesignPIR.Proofs.lem_tabulated_answer

namespace DesignPIR

open Lib.DepirTwo

theorem thm_depir_two_probes : Statements.thm_depir_two_probes := by
  obtain ⟨Cα, hexponent⟩ := exists_storageExponent_bound
  obtain ⟨Ccomm, nComm, -, hnComm, hTower⟩ := lagrange_tower_bounds cor_lagrange_tower
  refine ⟨Cα, Ccomm, ?_⟩
  intro ε hε hε1
  obtain ⟨jStar, hjStar, hα⟩ := hexponent ε hε hε1
  let n₀ := max nComm (2 ^ (lagrangeWidth jStar + 1))
  have hn₀ : 2 ≤ n₀ := hnComm.trans (le_max_left _ _)
  refine ⟨storageExponent ε jStar, (2 : ℝ) ^ storageExponent ε jStar, (2 : ℝ) ^ ε, n₀,
    hα, hn₀, ?_⟩
  intro n hn
  have hn' : 0 < n := (by decide : 0 < 2).trans_le (hn₀.trans hn)
  have hcomm : nComm ≤ n := (le_max_left _ _).trans hn
  obtain ⟨hrecord, hpow, hLag⟩ := hTower n hcomm
  have hj : jStar < firstTreeStage n := lt_firstTreeStage_of_large
    ((le_max_right _ _).trans hn) hrecord
  obtain ⟨ξ, hξ⟩ := nodeChoice_valid_exists
  exact exists_tabulatedScheme_conclusion prop_truncation lem_block_summary lem_tabulated_answer
    hn' hε.le hjStar.1.1 hj hjStar.1.2 hrecord hpow hLag hξ

end DesignPIR
