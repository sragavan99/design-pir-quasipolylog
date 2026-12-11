import DesignPIR.Statements.Finer
import DesignPIR.Lib.FinerInterp.Admissibility
import DesignPIR.Proofs.lem_flag_restrict

namespace DesignPIR

open Lib.FinerInterp

theorem lem_finer_quotient : Statements.lem_finer_quotient := by
  classical
  intro V I _ _ _ _ flag w ν σ hm hw hσ
  let δ : Difference V I := ⟨w, 0, σ⟩
  change ∀ flag' : DualFlag δ.PointQuotient, quotientFlagMatches flag δ.direction flag' →
    is_finer_admissible flag' ν δ.quotientForms
  intro flag' hmatch j hj
  have hδ : δ.direction ≠ 0 := by
    simpa only [δ, Difference.direction, add_zero] using hw
  have hdim := finrank_pointQuotient_add_one hδ
  by_cases htop : Module.finrank F2 δ.PointQuotient ≤ j
  · rw [weightedCount_eq_zero_of_finrank_le flag' _ htop]
    exact (admissibleBound_pos _).le
  let W : Submodule F2 V := F2 ∙ δ.direction
  have hpull : Function.Injective W.mkQ.dualMap :=
    LinearMap.dualMap_injective_of_surjective W.mkQ_surjective
  have hpullForms (i : δ.QuotientIndex) :
      W.mkQ.dualMap (δ.quotientForms i) = δ.forms i := by
    exact W.liftQ_mkQ (δ.forms i)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (LinearMap.mem_ker.mpr i.property)))
  have hann (i : δ.QuotientIndex) : δ.forms i ∈ W.dualAnnihilator := by
    change δ.forms i ∈ (((F2 ∙ δ.direction).dualAnnihilator : Submodule F2 (Dual V)) :
      Set (Dual V))
    rw [Submodule.coe_dualAnnihilator_span]
    exact Set.singleton_subset_iff.mpr (LinearMap.mem_ker.mpr i.property)
  have hmem (a : ℕ) (ha : a ≤ Module.finrank F2 δ.PointQuotient) (i : δ.QuotientIndex) :
      δ.quotientForms i ∈ flag'.subspace a ↔ δ.forms i ∈ restrictFlagSpace flag δ.direction a := by
    rw [← hmatch a ha, ← hpullForms i]
    constructor
    · intro hi
      exact ⟨δ.quotientForms i, hi, rfl⟩
    · rintro ⟨φ, hφ, heq⟩
      rwa [← hpull heq]
  obtain ⟨_, _, hrestrict, _⟩ := lem_flag_restrict V hm flag δ.direction hδ
  have hj' : j + 1 ≤ Module.finrank F2 δ.PointQuotient := by omega
  have hle (a : ℕ) (ha : a ≤ Module.finrank F2 δ.PointQuotient)
      (h : flag.subspace a ≤ W.dualAnnihilator) (i : δ.QuotientIndex) :
      δ.quotientForms i ∈ flag'.subspace a ↔ δ.forms i ∈ flag.subspace a := by
    rw [hmem a ha i, restrictFlagSpace, ite_eq_left h]
  have hnle (a : ℕ) (ha : a ≤ Module.finrank F2 δ.PointQuotient)
      (h : ¬ flag.subspace (a + 1) ≤ W.dualAnnihilator) (i : δ.QuotientIndex) :
      δ.quotientForms i ∈ flag'.subspace a ↔ δ.forms i ∈ flag.subspace (a + 1) := by
    rw [hmem a ha i, (hrestrict a (by omega)).1 h, Submodule.mem_inf]
    exact and_iff_left (hann i)
  by_cases h : flag.subspace (j + 1) ≤ W.dualAnnihilator
  · have hprev := (flag.monotone_subspace (Nat.le_succ j)).trans h
    exact (weightedCount_quotient_le flag δ flag' j j (hle j hj hprev)
      (hle (j + 1) hj' h)).trans (hσ j (by omega))
  · have hnext : ¬ flag.subspace (j + 1 + 1) ≤ W.dualAnnihilator := fun h₂ =>
      h ((flag.monotone_subspace (Nat.le_succ (j + 1))).trans h₂)
    exact (weightedCount_quotient_le flag δ flag' j (j + 1) (hnle j hj h)
      (hnle (j + 1) hj' hnext)).trans
        ((hσ (j + 1) (by omega)).trans (admissibleBound_strictMono.monotone (by omega)))

end DesignPIR
