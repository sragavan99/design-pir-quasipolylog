import DesignPIR.Statements.Cds
import DesignPIR.Lib.Legacy.Statements.Cds
import DesignPIR.Lib.ForbiddenGraph.Construction

namespace DesignPIR

theorem lem_graph_from_cds : Statements.lem_graph_from_cds := by
  classical
  intro v hv Γ B hcds
  obtain ⟨P, hcorrect, hprivate, h₀, h₁⟩ := hcds
  have hbase : 1 < (2 : ℕ) := by decide
  let L := Nat.clog 2 v
  let m := Nat.clog 2 (v + 1)
  have hL : 0 < L := Nat.clog_pos hbase (by omega)
  have hm : 0 < m := Nat.clog_pos hbase (by omega)
  let K := GaloisField 2 m
  let _ : Fintype K := Fintype.ofFinite K
  have hK : Fintype.card K = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 m hm.ne'
  have hlabels : Fintype.card (Fin v) ≤ Fintype.card (Fin L → Bool) := by
    simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using Nat.le_pow_clog hbase v
  obtain ⟨labels⟩ := Function.Embedding.nonempty_of_card_le hlabels
  have hbits : Fintype.card (Bits m) = 2 ^ m := by
    simp [Bits, F2]
  let enc : K ≃ Bits m := Fintype.equivOfCardEq (hK.trans hbits.symm)
  have hpoints : Fintype.card (Fin v) ≤ Fintype.card {a : K // a ≠ 0} := by
    rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq, hK]
    have hcard : v + 1 ≤ 2 ^ m := Nat.le_pow_clog hbase (v + 1)
    omega
  obtain ⟨points⟩ := Function.Embedding.nonempty_of_card_le hpoints
  exact Lib.ForbiddenGraph.exists_forbiddenGraphSS_of_labels P Γ points enc labels ⟨0, hL⟩
    hv hcorrect hprivate h₀ h₁

end DesignPIR
