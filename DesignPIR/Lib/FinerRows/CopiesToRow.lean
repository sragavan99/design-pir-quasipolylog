import DesignPIR.Defs.Finer
import DesignPIR.Lib.BooleanCube.Coefficients
import DesignPIR.Lib.RowPoly.BinaryWeight

/-! The binary powers arising from one variable per copy in `lem:copies-to-row`. -/

namespace DesignPIR.Lib.FinerRows

open Finset
open MvPolynomial (aeval C X)
open BooleanCube RowPoly

variable {ℓ D : ℕ}

private theorem exponent_eq_one {F : MvPolynomial (Fin ℓ × Fin D) F2}
    (hF : one_variable_per_block F) {β : (Fin ℓ × Fin D) →₀ ℕ} (hβ : β ∈ F.support)
    {x : Fin ℓ × Fin D} (hx : x ∈ β.support) : β x = 1 := by
  have hne := Finsupp.mem_support_iff.mp hx
  have hle : β x ≤ ∑ i : Fin D, β (x.1, i) :=
    single_le_sum (fun i _ => Nat.zero_le (β (x.1, i))) (mem_univ x.2)
  exact le_antisymm (hle.trans (hF β hβ x.1)) (Nat.pos_of_ne_zero hne)

private theorem block_injective_on_support {F : MvPolynomial (Fin ℓ × Fin D) F2}
    (hF : one_variable_per_block F) {β : (Fin ℓ × Fin D) →₀ ℕ} (hβ : β ∈ F.support) :
    Set.InjOn Prod.fst (↑β.support : Set (Fin ℓ × Fin D)) := by
  rintro ⟨j, i⟩ hi ⟨k, i'⟩ hi' (hjk : j = k)
  subst k
  by_contra hne
  have hinds : i ≠ i' := fun h => hne (congrArg (Prod.mk j) h)
  have hmem : i ∈ (univ : Finset (Fin D)).erase i' := mem_erase.mpr ⟨hinds, mem_univ _⟩
  have hlo : β (j, i) ≤ ∑ u ∈ univ.erase i', β (j, u) :=
    single_le_sum (fun u _ => Nat.zero_le (β (j, u))) hmem
  have hsum := sum_erase_add (univ : Finset (Fin D)) (fun u => β (j, u)) (mem_univ i')
  have hle := hF β hβ j
  have hv := exponent_eq_one hF hβ hi
  have hv' := exponent_eq_one hF hβ hi'
  omega

private noncomputable def shiftedCoeff (F : MvPolynomial (Fin ℓ × Fin D) F2)
    (b : Bits D) (s : Finset (Fin ℓ × Fin D)) : F2 :=
  ∑ β ∈ F.support, if s ⊆ β.support then F.coeff β * ∏ x ∈ β.support \ s, b x.2 else 0

private theorem shiftedCoeff_blocks {F : MvPolynomial (Fin ℓ × Fin D) F2}
    (hF : one_variable_per_block F) {b : Bits D} {s : Finset (Fin ℓ × Fin D)}
    (hs : shiftedCoeff F b s ≠ 0) : Set.InjOn Prod.fst (↑s : Set (Fin ℓ × Fin D)) := by
  classical
  obtain ⟨β, hβ, hne⟩ := exists_ne_zero_of_sum_ne_zero hs
  have hsub : s ⊆ β.support := by
    by_contra h
    simp [h] at hne
  exact (block_injective_on_support hF hβ).mono hsub

private theorem aeval_add_eq_sum {A : Type*} [CommSemiring A] [Algebra F2 A]
    {F : MvPolynomial (Fin ℓ × Fin D) F2} (hF : one_variable_per_block F)
    (b : Bits D) (x : Fin ℓ × Fin D → A) :
    aeval (fun u => x u + algebraMap F2 A (b u.2)) F =
      ∑ s : Finset (Fin ℓ × Fin D), algebraMap F2 A (shiftedCoeff F b s) * ∏ u ∈ s, x u := by
  classical
  have hmon (β : (Fin ℓ × Fin D) →₀ ℕ) (hβ : β ∈ F.support) :
      aeval (fun u => x u + algebraMap F2 A (b u.2)) (MvPolynomial.monomial β (F.coeff β)) =
        algebraMap F2 A (F.coeff β) * ∏ u ∈ β.support, (x u + algebraMap F2 A (b u.2)) := by
    rw [MvPolynomial.aeval_monomial, Finsupp.prod]
    congr 1
    exact prod_congr rfl fun u hu => by rw [exponent_eq_one hF hβ hu, pow_one]
  have hpowerset (s : Finset (Fin ℓ × Fin D)) : s.powerset = univ.filter (fun t => t ⊆ s) := by
    ext t
    simp
  calc
    _ = ∑ β ∈ F.support, algebraMap F2 A (F.coeff β) *
        ∏ u ∈ β.support, (x u + algebraMap F2 A (b u.2)) := by
      conv_lhs => rw [F.as_sum, map_sum]
      exact sum_congr rfl hmon
    _ = ∑ β ∈ F.support, ∑ s : Finset (Fin ℓ × Fin D),
          if s ⊆ β.support then (algebraMap F2 A (F.coeff β) *
            ∏ u ∈ β.support \ s, algebraMap F2 A (b u.2)) * ∏ u ∈ s, x u else 0 := by
      refine sum_congr rfl fun β _ => ?_
      rw [prod_add, hpowerset, sum_filter, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      split_ifs
      · ac_rfl
      · exact mul_zero _
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      simp only [shiftedCoeff, map_sum, sum_mul]
      refine sum_congr rfl fun β _ => ?_
      by_cases h : s ⊆ β.support <;> simp [h, map_prod]

private theorem eval_ind_add {h : ℕ} {F : MvPolynomial (Fin ℓ × Fin D) F2}
    (hrobust : copies_compute_product h F) (b : Bits D) (s : Finset (Fin ℓ × Fin D))
    (hs : (s.image Prod.fst).card ≤ h - 1) :
    MvPolynomial.eval (fun u => ind s u + b u.2) F = ∏ i, b i := by
  classical
  let v : Fin ℓ → Bits D := fun j i => ind s (j, i) + b i
  have hsub : (univ.filter fun j => v j ≠ b) ⊆ s.image Prod.fst := by
    intro j hj
    by_contra hnot
    apply (mem_filter.mp hj).2
    funext i
    have hji : (j, i) ∉ s := fun hm => hnot (mem_image_of_mem Prod.fst hm)
    simp [v, ind, hji]
  exact hrobust b v ((card_le_card hsub).trans hs)

private theorem shiftedCoeff_eq_cubeCoeff
    (hUnique : ∀ (g : (Fin ℓ × Fin D → F2) → F2) (c : Finset (Fin ℓ × Fin D) → F2),
      (∀ x, g x = ∑ s, cubeMono s x • c s) → c = cubeCoeff g)
    {F : MvPolynomial (Fin ℓ × Fin D) F2} (hF : one_variable_per_block F) (b : Bits D) :
    shiftedCoeff F b = cubeCoeff (fun x => MvPolynomial.eval (fun u => x u + b u.2) F) := by
  apply hUnique
  intro x
  simpa only [MvPolynomial.aeval_eq_eval, Algebra.algebraMap_self, RingHom.id_apply,
    cubeMono, smul_eq_mul, mul_comm (shiftedCoeff F b _)] using aeval_add_eq_sum hF b x

private theorem shiftedCoeff_empty
    (hUnique : ∀ (g : (Fin ℓ × Fin D → F2) → F2) (c : Finset (Fin ℓ × Fin D) → F2),
      (∀ x, g x = ∑ s, cubeMono s x • c s) → c = cubeCoeff g)
    {h : ℕ} {F : MvPolynomial (Fin ℓ × Fin D) F2} (hF : one_variable_per_block F)
    (hrobust : copies_compute_product h F) (b : Bits D) :
    shiftedCoeff F b ∅ = ∏ i, b i := by
  rw [shiftedCoeff_eq_cubeCoeff hUnique hF b, cubeCoeff, powerset_empty, sum_singleton]
  exact eval_ind_add hrobust b ∅ (by simp)

private theorem shiftedCoeff_eq_zero
    (hUnique : ∀ (g : (Fin ℓ × Fin D → F2) → F2) (c : Finset (Fin ℓ × Fin D) → F2),
      (∀ x, g x = ∑ s, cubeMono s x • c s) → c = cubeCoeff g)
    {h : ℕ} {F : MvPolynomial (Fin ℓ × Fin D) F2} (hF : one_variable_per_block F)
    (hrobust : copies_compute_product h F) (b : Bits D) {s : Finset (Fin ℓ × Fin D)}
    (hs : s.Nonempty) (hsmall : (s.image Prod.fst).card < h) :
    shiftedCoeff F b s = 0 := by
  rw [shiftedCoeff_eq_cubeCoeff hUnique hF b, cubeCoeff]
  calc
    _ = ∑ _u ∈ s.powerset, ∏ i, b i := by
      refine sum_congr rfl fun u hu => eval_ind_add hrobust b u ?_
      have hu' := card_le_card (image_mono (mem_powerset.mp hu) (f := Prod.fst))
      omega
    _ = 0 := by
      rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow]
      have htwo : ((2 : ℕ) : F2) = 0 := by decide
      rw [htwo, zero_pow hs.card_ne_zero, zero_mul]

private noncomputable def weightedExponent (s : Finset (Fin ℓ × Fin D)) : Fin D →₀ ℕ :=
  ∑ x ∈ s, Finsupp.single x.2 (2 ^ x.1.val)

private theorem sum_weightedExponent (s : Finset (Fin ℓ × Fin D))
    (hs : Set.InjOn Prod.fst (↑s : Set (Fin ℓ × Fin D))) :
    (∑ i : Fin D, weightedExponent s i) = ∑ j ∈ s.image Prod.fst, 2 ^ j.val := by
  rw [sum_image hs]
  simp only [weightedExponent, Finset.sum_apply', Finsupp.single_apply]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true]

private theorem sum_wt_weightedExponent (s : Finset (Fin ℓ × Fin D))
    (hs : Set.InjOn Prod.fst (↑s : Set (Fin ℓ × Fin D))) :
    (∑ i : Fin D, wt (weightedExponent s i)) = s.card := by
  classical
  have hwt (i : Fin D) : wt (weightedExponent s i) = (s.filter fun x => x.2 = i).card := by
    have hj : Set.InjOn Prod.fst (↑(s.filter fun x => x.2 = i) : Set (Fin ℓ × Fin D)) :=
      hs.mono (filter_subset _ _)
    rw [← card_image_of_injOn hj, ← wt_sum_pow_two_finset, sum_image hj]
    simp only [weightedExponent, Finset.sum_apply', Finsupp.single_apply, sum_filter, eq_comm]
  simp only [hwt]
  exact (card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) (fun _ _ => mem_univ _)).symm

private theorem prod_pow_eq_monomial (s : Finset (Fin ℓ × Fin D)) (c : F2) :
    C c * (∏ x ∈ s, X x.2 ^ (2 ^ x.1.val : ℕ) : MvPolynomial (Fin D) F2) =
      MvPolynomial.monomial (weightedExponent s) c := by
  simp only [MvPolynomial.X_pow_eq_monomial,
    show (∀ x : Fin ℓ × Fin D,
      MvPolynomial.monomial (Finsupp.single x.2 (2 ^ x.1.val)) (1 : F2) =
      AddMonoidAlgebra.single (Finsupp.single x.2 (2 ^ x.1.val)) (1 : F2)) from fun _ => rfl]
  rw [AddMonoidAlgebra.prod_single]
  rw [prod_const_one]
  change C c * MvPolynomial.monomial (weightedExponent s) 1 = _
  rw [MvPolynomial.C_mul_monomial, mul_one]

private noncomputable def copySubst (F : MvPolynomial (Fin ℓ × Fin D) F2) :
    MvPolynomial (Fin D) F2 := aeval (fun x => X x.2 ^ (2 ^ x.1.val : ℕ)) F

private theorem translate_copySubst {F : MvPolynomial (Fin ℓ × Fin D) F2}
    (hF : one_variable_per_block F) (b : Bits D) :
    translate (copySubst F) b = ∑ s : Finset (Fin ℓ × Fin D),
      MvPolynomial.monomial (weightedExponent s) (shiftedCoeff F b s) := by
  unfold translate copySubst
  have hcomp : (aeval (fun i => X i + C (b i))).comp
        (aeval (R := F2) (fun x : Fin ℓ × Fin D =>
          (X x.2 : MvPolynomial (Fin D) F2) ^ (2 ^ x.1.val : ℕ))) =
      aeval (fun x : Fin ℓ × Fin D => X x.2 ^ (2 ^ x.1.val : ℕ) + C (b x.2)) := by
    ext x
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, map_pow]
    rw [add_pow_char_pow (p := 2), ← map_pow C, ZMod.pow_card_pow]
  rw [← AlgHom.comp_apply, hcomp]
  simpa only [MvPolynomial.algebraMap_eq, prod_pow_eq_monomial] using
    aeval_add_eq_sum hF b (fun x => (X x.2 : MvPolynomial (Fin D) F2) ^ (2 ^ x.1.val : ℕ))

private theorem mem_support_translate {F : MvPolynomial (Fin ℓ × Fin D) F2}
    (hF : one_variable_per_block F) {b : Bits D} {β : Fin D →₀ ℕ}
    (hβ : β ∈ (translate (copySubst F) b).support) :
    ∃ s : Finset (Fin ℓ × Fin D), shiftedCoeff F b s ≠ 0 ∧ β = weightedExponent s := by
  classical
  rw [translate_copySubst hF b] at hβ
  obtain ⟨s, _, hs⟩ := mem_biUnion.mp (MvPolynomial.support_sum hβ)
  have hne : shiftedCoeff F b s ≠ 0 := by
    intro h
    simp [h] at hs
  exact ⟨s, hne, mem_singleton.mp (MvPolynomial.support_monomial_subset hs)⟩

private theorem translate_zero (P : MvPolynomial (Fin D) F2) : translate P 0 = P := by
  unfold translate
  simp

/-- Substitution of distinct binary places converts the number of used blocks into
the weight of the total degree and the sum of the separate exponent weights. -/
theorem copy_substitution_is_row_poly
    (hUnique : ∀ (g : (Fin ℓ × Fin D → F2) → F2) (c : Finset (Fin ℓ × Fin D) → F2),
      (∀ x, g x = ∑ s, cubeMono s x • c s) → c = cubeCoeff g)
    {h : ℕ} {F : MvPolynomial (Fin ℓ × Fin D) F2}
    (hF : one_variable_per_block F) (hrobust : copies_compute_product h F) :
    let P : MvPolynomial (Fin D) F2 := aeval (fun x => X x.2 ^ (2 ^ x.1.val : ℕ)) F
    IsRowPoly h P ∧ P.totalDegree ≤ 2 ^ ℓ - 1 ∧ entryDeg P ≤ ℓ := by
  classical
  change IsRowPoly h (copySubst F) ∧ _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · intro b
    constructor
    · rw [translate_copySubst hF b, MvPolynomial.coeff_sum, sum_eq_single ∅]
      · rw [show weightedExponent (∅ : Finset (Fin ℓ × Fin D)) = 0 by simp [weightedExponent],
          MvPolynomial.coeff_monomial, ite_eq_left rfl]
        exact shiftedCoeff_empty hUnique hF hrobust b
      · intro s _ hs
        rw [MvPolynomial.coeff_monomial]
        by_cases hc : shiftedCoeff F b s = 0
        · simp [hc]
        · have hb := shiftedCoeff_blocks hF hc
          have hsum := sum_weightedExponent s hb
          have hpos : 0 < (∑ j ∈ s.image Prod.fst, 2 ^ j.val) := by
            obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hs
            exact (Nat.pow_pos (by decide)).trans_le
              (single_le_sum (fun j _ => Nat.zero_le (2 ^ j.val)) (mem_image_of_mem Prod.fst hx))
          have hne : weightedExponent s ≠ 0 := by
            intro heq
            simp [heq] at hsum
            omega
          simp [hne]
      · simp
    · intro β hβ ⟨hpos, hlt⟩
      obtain ⟨s, hs, rfl⟩ := mem_support_translate hF hβ
      rw [sum_weightedExponent s (shiftedCoeff_blocks hF hs), wt_sum_pow_two_finset] at hpos hlt
      have hne : s.Nonempty := (card_pos.mp hpos).of_image
      exact hs (shiftedCoeff_eq_zero hUnique hF hrobust b hne hlt)
  · change (copySubst F).totalDegree ≤ _
    unfold MvPolynomial.totalDegree
    refine Finset.sup_le fun β hβ => ?_
    have ht : β ∈ (translate (copySubst F) 0).support := by rwa [translate_zero]
    obtain ⟨s, hs, rfl⟩ := mem_support_translate hF ht
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), sum_weightedExponent s (shiftedCoeff_blocks hF hs)]
    calc
      _ ≤ ∑ j : Fin ℓ, 2 ^ j.val := sum_le_sum_of_subset (subset_univ _)
      _ = 2 ^ ℓ - 1 := by
        rw [Fin.sum_univ_eq_sum_range]
        simpa using Nat.geomSum_eq (le_refl 2) ℓ
  · change entryDeg (copySubst F) ≤ _
    unfold entryDeg
    refine Finset.sup_le fun β hβ => ?_
    have ht : β ∈ (translate (copySubst F) 0).support := by rwa [translate_zero]
    obtain ⟨s, hs, rfl⟩ := mem_support_translate hF ht
    have hb := shiftedCoeff_blocks hF hs
    rw [sum_wt_weightedExponent s hb, ← card_image_of_injOn hb]
    simpa only [Fintype.card_fin] using card_le_univ (s.image Prod.fst)

end DesignPIR.Lib.FinerRows
