import DesignPIR.Lib.Lagrange.Communication
import DesignPIR.Lib.RTower.Scheme
import DesignPIR.Proofs.lem_shift_identity
import DesignPIR.Proofs.lem_tower

/-! Proof of the Lagrange tower's PIR scheme and communication bounds. -/

namespace DesignPIR

open DesignPIR.Lib.Lagrange DesignPIR.Lib.RTower

theorem cor_lagrange_tower : Statements.cor_lagrange_tower := by
  refine ⟨card_capped_dictionary_le, 15, 4, by norm_num, by decide, ?_⟩
  intro choices n hn J
  obtain ⟨hwidth, hminimal, hlog⟩ := first_tree_stage_bounds hn
  have hscheme (P : PIRScheme n 2) (h : IsLagrangePIRSchemeWith choices J P) :=
    properties_of_is_lagrange_scheme lem_shift_identity lem_tower P h
  refine ⟨hwidth, hminimal, hlog, ?_, hscheme⟩
  have hcard : Fintype.card (Fin n) ≤ Fintype.card (Bits (lagrangeWidth J)) := by
    simpa only [Fintype.card_fin, Fintype.card_fun, ZMod.card] using records_le_width hn
  obtain ⟨encode⟩ := Function.Embedding.nonempty_of_card_le hcard
  let P := lagrangeScheme choices encode
  have hP : IsLagrangePIRSchemeWith choices J P := is_lagrange_scheme choices encode
  obtain ⟨hcorrect, hprivate, hlengths⟩ := hscheme P hP
  refine ⟨P, hP, hcorrect, hprivate, ?_⟩
  intro b
  obtain ⟨hq, ha⟩ := hlengths b
  refine ⟨hq, ha, ?_, ?_⟩
  · rw [hq, ha]
    exact communication_le J
  · intro hn'
    rw [hq, ha]
    exact communication_eventually_le hn'

end DesignPIR
