import DesignPIR.Statements.LowerBound

/-! Monomial counts for the polynomial restrictions in the transcendence bound. -/

namespace DesignPIR.Lib.TranscendenceBound

open Finset

/-- Exponent vectors for monomials in `m` variables of total degree at most `k`. -/
def BoundedExponents (m k : ℕ) := {s : Fin m →₀ ℕ // s.sum (fun _ e => e) ≤ k}

private def someEmbedding (m : ℕ) : Fin m ↪ Option (Fin m) :=
  ⟨some, Option.some_injective _⟩

/-- Turn an exponent vector of degree at most `k` into a multiset of size `k`
by padding with one additional variable. -/
private noncomputable def paddedExponents {m k : ℕ} (s : BoundedExponents m k) :
    {t : Option (Fin m) →₀ ℕ // t.sum (fun _ e => e) = k} :=
  ⟨s.val.embDomain (someEmbedding m) + Finsupp.single none (k - s.val.sum (fun _ e => e)), by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_embDomain,
      Finsupp.sum_single_index (by rfl)]
    exact Nat.add_sub_of_le s.2⟩

private theorem paddedExponents_injective {m k : ℕ} :
    Function.Injective (@paddedExponents m k) := by
  intro s t h
  have hf := congrArg Subtype.val h
  apply Subtype.ext
  ext j
  have hj := DFunLike.congr_fun hf (someEmbedding m j)
  simpa only [paddedExponents, Finsupp.add_apply, Finsupp.embDomain_apply_self,
    Finsupp.single_eq_of_ne (show someEmbedding m j ≠ none by exact Option.some_ne_none _),
    add_zero] using hj

instance {m k : ℕ} : Finite (BoundedExponents m k) :=
  Finite.of_injective _ ((Sym.equivNatSum (Option (Fin m)) k).symm.injective.comp
    paddedExponents_injective)

noncomputable instance {m k : ℕ} : Fintype (BoundedExponents m k) := Fintype.ofFinite _

/-- There are at most `choose (m+k) k` monomials in `m` variables of total degree at most `k`. -/
theorem card_boundedExponents_le (m k : ℕ) :
    Fintype.card (BoundedExponents m k) ≤ Nat.choose (m + k) k := by
  calc
    _ ≤ Fintype.card (Sym (Option (Fin m)) k) :=
      Fintype.card_le_of_injective _ ((Sym.equivNatSum (Option (Fin m)) k).symm.injective.comp
        paddedExponents_injective)
    _ = _ := by rw [Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_fin]; congr 1; omega

/-- Coefficient counts below the degree bound detect the zero polynomial. -/
theorem eq_zero_of_coeff_boundedExponents_eq_zero {R : Type*} [CommSemiring R] {m k : ℕ}
    (g : MvPolynomial (Fin m) R) (hg : g.totalDegree ≤ k)
    (h : ∀ s : BoundedExponents m k, g.coeff s.val = 0) : g = 0 := by
  ext s
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_contra hs
  exact hs (h ⟨s, (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hs)).trans hg⟩)

end DesignPIR.Lib.TranscendenceBound
