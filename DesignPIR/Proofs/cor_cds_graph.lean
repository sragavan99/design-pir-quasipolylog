import DesignPIR.Proofs.lem_graph_from_cds
import DesignPIR.Proofs.cor_cds_index
import DesignPIR.Lib.ForbiddenGraph.Communication

namespace DesignPIR

theorem cor_cds_graph : Statements.cor_cds_graph := by
  obtain ⟨K, n₀, hK, _, hcds⟩ := cor_cds_index
  refine ⟨4 * K + 7, max 4 n₀, by linarith, by omega, ?_⟩
  intro v hv Γ
  have hv₄ : 4 ≤ v := (le_max_left 4 n₀).trans hv
  have hn₀ : n₀ ≤ v + 1 := by omega
  obtain ⟨P, hcorrect, hprivate, hcomm⟩ := hcds (v + 1) hn₀
  have hlen (j : Option (Fin 1)) : P.len j ≤ P.comm :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (P.len i)) (Finset.mem_univ j)
  obtain ⟨S, hvalid, hsize⟩ := lem_graph_from_cds v (by omega) Γ P.comm
    ⟨P, hcorrect, hprivate, hlen none, hlen (some 0)⟩
  exact ⟨S, hvalid, (by exact_mod_cast hsize : (S.shareSize : ℝ) ≤
    ((Nat.clog 2 v * (P.comm + Nat.clog 2 (v + 1)) : ℕ) : ℝ)).trans
      (Lib.ForbiddenGraph.share_size_bound hv₄ hK hcomm)⟩

end DesignPIR
