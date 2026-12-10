import DesignPIR.Statements.Main
import DesignPIR.Proofs.lem_boolean_cube
import DesignPIR.Lib.Lowering.Construction

/-! Proof of the answer-set lowering proposition (paper, “Lowering an answer set”). -/

namespace DesignPIR

open Finset Lib.Lowering

section

variable {X K : Type} [Fintype X] [DecidableEq X] [Field K] [Algebra F2 K]

private theorem entryFunction_mem_zero_answerBound (a : Finset X) (g : (Finset X → F2) → K) :
    (fun (_ : X → F2) y => g y) ∈ monomialSpan K (AnswerBound a 0) := by
  have h : (fun (_ : X → F2) y => g y) =
      ∑ S : Finset (Finset X), cubeCoeff g S • fieldMonomial K (∅, S) := by
    funext l y
    simp only [Finset.sum_apply, Pi.smul_apply, fieldMonomial, monomial, Finset.prod_empty, one_mul]
    simpa only [Algebra.smul_def, Algebra.algebraMap_self_apply, cubeMono, smul_eq_mul, mul_comm] using
      (lem_boolean_cube.2.1 (Finset X) K g).1 y
  rw [h]
  apply Submodule.sum_mem
  intro S _
  exact Submodule.smul_mem _ _ (fieldMonomial_mem_span (by simp [AnswerBound]))

private theorem loweredPolynomial_mem_answerBound [CharP K 2] [Fintype K]
    {a : Finset X} {D : ℕ} (ha : 0 < a.card) (hcard : Fintype.card K = 2 ^ a.card)
    (e : Module.Basis a F2 K) (u : Fin D → Finset X) (P : MvPolynomial (Fin D) F2)
    (h : ℕ) (hh : 0 < h) (hu : Function.Injective u)
    (hP : P.totalDegree ≤ 2 ^ a.card - 1) (hrow : IsRowPoly h P) :
    loweredPolynomial e u P ∈ monomialSpan K (AnswerBound a (a.card - h)) := by
  rw [loweredPolynomial_eq_answerExpansion ha hcard e u P h hh hu hP hrow]
  apply Submodule.add_mem
  · exact monomialSpan_mono (fun _ hm => ⟨hm.1, hm.2.trans (Nat.zero_le _)⟩)
      (entryFunction_mem_zero_answerBound a _)
  · apply Submodule.sum_mem
    intro β hβ
    obtain ⟨hdeg, hweight⟩ := mem_gapSupport_degree_weight hβ
    have hdeg_lt : (∑ i, β i) < 2 ^ a.card := by
      have hpos : 0 < 2 ^ a.card := by positivity
      have hle := hdeg.trans hP
      omega
    have hcompl := wt_complement_add a.card (∑ i, β i) hdeg_lt
    have hcap : wt (2 ^ a.card - 1 - ∑ i, β i) ≤ a.card - h := by omega
    have hmul := mul_mem_monomialSpan (packedAnswer_pow_mem_answerBound e (2 ^ a.card - 1 - ∑ i, β i))
      (entryFunction_mem_zero_answerBound a (translatedRowFactor e u P β)) (answerBound_union _ 0)
    exact monomialSpan_mono (fun _ hm => ⟨hm.1, (hm.2.trans_eq (Nat.add_zero _)).trans hcap⟩) hmul

private theorem fieldCoeff_fieldMonomial_eq_zero {m n : CubeMonomial X} (hmn : m ≠ n) :
    fieldCoeff (K := K) m (fieldMonomial K n) = 0 := by
  let f := monomial n.1 n.2
  have ht : f.terms = {n} := (lem_boolean_cube.2.2 X f).2 {n} (by
    funext l y
    exact (Finset.sum_singleton _ _).symm)
  have hcoeff : f.coeff m.1 m.2 = 0 := by
    by_contra hc
    have hm : m ∈ f.terms := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
    rw [ht, Finset.mem_singleton] at hm
    exact hmn hm
  change (∑ a ∈ m.1.powerset, ∑ S ∈ m.2.powerset, algebraMap F2 K (f (ind a) (ind S))) = 0
  simpa only [MLPoly.coeff, map_sum, map_zero] using congrArg (algebraMap F2 K) hcoeff

private theorem projected_term_mem {p : CubeMonomial X → Prop} {f : CubeFn X K}
    (hf : f ∈ monomialSpan K p) (π : K →ₗ[F2] F2) {m : CubeMonomial X}
    (hm : m ∈ MLPoly.terms (fun l y => π (f l y))) : p m := by
  by_contra hp
  have hker : monomialSpan K p ≤ LinearMap.ker (fieldCoeff (K := K) m) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, hn, rfl⟩
    apply fieldCoeff_fieldMonomial_eq_zero
    rintro rfl
    exact hp hn
  have hz : fieldCoeff (K := K) m f = 0 := hker hf
  have hmap : MLPoly.coeff (fun l y => π (f l y)) m.1 m.2 = π (fieldCoeff m f) := by
    change (∑ a ∈ m.1.powerset, ∑ S ∈ m.2.powerset, π (f (ind a) (ind S))) = π
      (∑ a ∈ m.1.powerset, ∑ S ∈ m.2.powerset, f (ind a) (ind S))
    simp only [map_sum]
  rw [hz, map_zero] at hmap
  exact (Finset.mem_filter.mp hm).2 hmap

end

theorem prop_lowering : Statements.prop_lowering := by
  intro X _ _ D a u h P _ hInjective ha hh _ hrow hP
  let K := GaloisField 2 a.card
  let _ : Fintype K := Fintype.ofFinite K
  have ha0 : a.card ≠ 0 := Nat.ne_of_gt ha
  have hcard : Fintype.card K = 2 ^ a.card := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 a.card ha0
  have hdim : Module.finrank F2 K = a.card := GaloisField.finrank 2 ha0
  let e : Module.Basis a F2 K :=
    (Module.finBasisOfFinrankEq F2 K hdim).reindex
      (Fintype.equivFinOfCardEq (Fintype.card_coe a)).symm
  obtain ⟨π, hπ⟩ := Module.Projective.exists_dual_eq_one F2 (one_ne_zero : (1 : K) ≠ 0)
  have hπmap (b : F2) : π (algebraMap F2 K b) = b := by
    rcases bit_eq_zero_or_one b with rfl | rfl <;> simp [hπ]
  let G : MLPoly X := fun l y => π (loweredPolynomial e u P l y)
  refine ⟨G, ?_, ?_⟩
  · funext l y
    simp only [diff, G, loweredPolynomial, Pi.add_apply, map_add, fieldMonomial, hπmap,
      invariantPolynomial_shift]
    let τ := monomial a (univ.image u)
    let c := π (invariantPolynomial e u P l y)
    change (τ l (y + shift l) + c) + (τ l y + c) = τ l (y + shift l) + τ l y
    calc
      _ = τ l (y + shift l) + τ l y + (c + c) := by ac_rfl
      _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]
  · let U : Set (Finset X) := {v | ∃ i, v = u i ∨ ∃ p ∈ a, v = insert p (u i)}
    have hA := loweredPolynomial_mem_answerBound ha hcard e u P h hh hInjective hP hrow
    have hE := loweredPolynomial_mem_entryBound e u P U
      (fun i => ⟨i, Or.inl rfl⟩) (fun i p hp => ⟨i, Or.inr ⟨p, hp, rfl⟩⟩)
    intro m hm
    exact ⟨projected_term_mem hA π hm, projected_term_mem hE π hm⟩

end DesignPIR
