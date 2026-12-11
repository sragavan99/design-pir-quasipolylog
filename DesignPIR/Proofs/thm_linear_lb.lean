import DesignPIR.Proofs.cor_lb_log_form

namespace DesignPIR

theorem thm_linear_lb : Statements.thm_linear_lb := by
  intro F _ _ n P _ _ _ hn hpriv hrec k hk
  classical
  let _ : Fintype (P.Query 0) := Fintype.ofFinite _
  let i : Fin n := ⟨0, by omega⟩
  let H : Finset (P.Query 0) := Finset.univ
  have hmass : P.queryMass i 0 H = 1 := by
    have hsupport : (P.marginal i 0).support ⊆ (H : Set (P.Query 0)) :=
      fun q _ => Finset.mem_univ q
    rw [LowerBoundScheme.queryMass, (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 hsupport]
    exact ENNReal.toReal_one
  have hcard : H.card = Nat.card (P.Query 0) := by
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_univ
  have hpos : 0 < H.card := by
    obtain ⟨q, _⟩ := (P.marginal i 0).support_nonempty
    exact Finset.card_pos.mpr ⟨q, Finset.mem_univ _⟩
  have hlog : Real.logb 2 H.card ≤ P.queryLogCard := by
    apply Real.logb_le_logb_of_le (by norm_num)
    · exact_mod_cast hpos
    · exact_mod_cast (show H.card ≤ Nat.card (P.Query 0) + Nat.card (P.Query 1) by
        rw [hcard]; exact Nat.le_add_right _ _)
  simpa only [one_mul] using
    (cor_lb_log_form F n P hn hpriv hrec 0 i H 1 one_pos hmass.ge k hk).trans
      (add_le_add_left (add_le_add_left
        (div_le_div_of_nonneg_right hlog (Nat.cast_nonneg k)) _) _)

end DesignPIR
