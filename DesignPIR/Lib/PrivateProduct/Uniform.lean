import DesignPIR.Defs.Cds

/-! Uniform seed relabeling and translations preserving a finite sum. -/

namespace DesignPIR.Lib.PrivateProduct

open Finset

/-- Relabeling uniform seeds preserves the probability of every value. -/
theorem uniformFiberProb_eq_of_equiv {Ω Ψ Out : Type} [Fintype Ω] [Nonempty Ω]
    [Fintype Ψ] [Nonempty Ψ] {f : Ω → Out} {g : Ψ → Out}
    (e : Ω ≃ Ψ) (h : ∀ ρ, f ρ = g (e ρ)) (v : Out) :
    uniformFiberProb f v = uniformFiberProb g v := by
  classical
  have hcard : (univ.filter fun ρ : Ω => f ρ = v).card =
      (univ.filter fun ρ : Ψ => g ρ = v).card :=
    Finset.card_equiv e (by simp [h])
  simp only [uniformFiberProb, hcard, Fintype.card_congr e]

/-- For two maps on the same uniform seed space, equal laws give a
seed permutation matching the maps pointwise. -/
theorem exists_equiv_of_uniformFiberProb_eq {Ω Out : Type} [Fintype Ω] [Nonempty Ω]
    {f g : Ω → Out} (h : ∀ m, uniformFiberProb f m = uniformFiberProb g m) :
    ∃ e : Ω ≃ Ω, ∀ ρ, f ρ = g (e ρ) := by
  classical
  have hnonzero : (Fintype.card Ω : ENNReal) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hnontop : (Fintype.card Ω : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hcard (m : Out) : Fintype.card {ρ // f ρ = m} = Fintype.card {ρ // g ρ = m} := by
    have hm := congrArg (fun x : ENNReal => x * (Fintype.card Ω : ENNReal)) (h m)
    simp only [uniformFiberProb, ENNReal.div_mul_cancel hnonzero hnontop] at hm
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact_mod_cast hm
  let e (m : Out) : {ρ // f ρ = m} ≃ {ρ // g ρ = m} :=
    Fintype.equivOfCardEq (hcard m)
  exact ⟨Equiv.ofFiberEquiv e, fun ρ => (e (f ρ) ⟨ρ, rfl⟩).2.symm⟩

/-- The additive subgroup of vectors whose coordinates sum to zero. -/
def zeroSum (ι A : Type) [Fintype ι] [AddCommGroup A] : AddSubgroup (ι → A) :=
  (AddMonoidHom.mk' (fun f : ι → A => ∑ j, f j) (fun _ _ => Finset.sum_add_distrib)).ker

@[simp]
theorem mem_zeroSum {ι A : Type} [Fintype ι] [AddCommGroup A] (f : ι → A) :
    f ∈ zeroSum ι A ↔ ∑ j, f j = 0 := Iff.rfl

noncomputable instance {ι A : Type} [Fintype ι] [Fintype A] [AddCommGroup A] :
    Fintype (zeroSum ι A) :=
  Fintype.ofFinite _

/-- A fiber of the finite summation map can be shifted to another tuple with the
same sum by translating its zero-sum masks. -/
noncomputable def compensate {ι A : Type} [Fintype ι] [AddCommGroup A]
    (f g : ι → A) (h : ∑ j, f j = ∑ j, g j) : zeroSum ι A ≃ zeroSum ι A :=
  Equiv.addRight ⟨f - g, by simp [h, Finset.sum_sub_distrib]⟩

@[simp]
theorem compensate_apply {ι A : Type} [Fintype ι] [AddCommGroup A]
    (f g : ι → A) (h : ∑ j, f j = ∑ j, g j) (z : zeroSum ι A) (j : ι) :
    g j + (compensate f g h z).1 j = f j + z.1 j := by
  change g j + (z.1 j + (f j - g j)) = _
  abel

end DesignPIR.Lib.PrivateProduct
