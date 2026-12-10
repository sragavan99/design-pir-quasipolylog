import DesignPIR.Lib.RowPoly.Data
import DesignPIR.Lib.RowPoly.BinaryWeight

/-! Word parity and the placement of code polynomials on blank rows in “Many rows: word families”. -/

namespace DesignPIR.Lib.RowPoly

open Finset MvPolynomial
open scoped Pointwise

noncomputable section

private abbrev RowPolynomial (D : ℕ) := MvPolynomial (Fin D) F2

/-! ### Shifted word monomials -/

private def nonblankRows {D m : ℕ} (θ : Word D m) : Finset (Fin D) :=
  univ \ blankRows θ

private theorem mem_nonblankRows {D m : ℕ} {θ : Word D m} {i : Fin D} :
    i ∈ nonblankRows θ ↔ θ i ≠ none := by
  simp [nonblankRows, blankRows]

private theorem letterExponent_ne_zero {m : ℕ} {a : Option (Fin m)} (ha : a ≠ none) :
    letterExponent a ≠ 0 := by
  cases a with
  | none => exact (ha rfl).elim
  | some j => exact pow_ne_zero _ (by decide)

private theorem letterExponent_injective (m : ℕ) : Function.Injective (@letterExponent m) := by
  intro a b hab
  cases a with
  | none =>
    by_contra h
    exact (letterExponent_ne_zero (Ne.symm h)) hab.symm
  | some j =>
    cases b with
    | none => exact (letterExponent_ne_zero (by simp : some j ≠ none) hab).elim
    | some k =>
      congr
      apply Fin.ext
      exact Nat.pow_right_injective (by decide : 2 ≤ 2) hab

private def wordExponents {D m : ℕ} (ℓ : ℕ) (θ : Word D m) (S : Finset (Fin D)) :
    Fin D →₀ ℕ :=
  Finsupp.indicator S fun i _ => 2 ^ ℓ * letterExponent (θ i)

private theorem wordExponents_apply_of_mem {D m : ℕ} (ℓ : ℕ) (θ : Word D m)
    {S : Finset (Fin D)} {i : Fin D} (hi : i ∈ S) :
    wordExponents ℓ θ S i = 2 ^ ℓ * letterExponent (θ i) :=
  Finsupp.indicator_of_mem hi _

private theorem wordExponents_apply_of_notMem {D m : ℕ} (ℓ : ℕ) (θ : Word D m)
    {S : Finset (Fin D)} {i : Fin D} (hi : i ∉ S) :
    wordExponents ℓ θ S i = 0 :=
  Finsupp.indicator_of_notMem hi _

private theorem wordExponents_support {D m : ℕ} (ℓ : ℕ) (θ : Word D m)
    {S : Finset (Fin D)} (hS : S ⊆ nonblankRows θ) :
    (wordExponents ℓ θ S).support = S := by
  apply Subset.antisymm (Finsupp.support_indicator_subset _ _)
  intro i hi
  change i ∈ (wordExponents ℓ θ S).support
  rw [Finsupp.mem_support_iff, wordExponents_apply_of_mem ℓ θ hi]
  exact mul_ne_zero (pow_ne_zero _ (by decide)) (letterExponent_ne_zero (mem_nonblankRows.mp (hS hi)))

private theorem sum_wordExponents {D m : ℕ} (ℓ : ℕ) (θ : Word D m)
    {S : Finset (Fin D)} (hS : S ⊆ nonblankRows θ) :
    (∑ i, wordExponents ℓ θ S i) = 2 ^ ℓ * ∑ i ∈ S, letterExponent (θ i) := by
  rw [← (wordExponents ℓ θ S).sum_fintype (fun _ e => e) (fun _ => rfl),
    Finsupp.sum, wordExponents_support ℓ θ hS, mul_sum]
  exact sum_congr rfl fun i hi => wordExponents_apply_of_mem ℓ θ hi

private def wordMonomial {D m : ℕ} (ℓ : ℕ) (θ : Word D m) : RowPolynomial D :=
  MvPolynomial.monomial (wordExponents ℓ θ (nonblankRows θ)) 1

private theorem translate_wordMonomial {D m : ℕ} (ℓ : ℕ) (θ : Word D m) (b : Fin D → F2) :
    translate (wordMonomial ℓ θ) b =
      ∑ S ∈ (nonblankRows θ).powerset,
        MvPolynomial.monomial (wordExponents ℓ θ S) (∏ i ∈ nonblankRows θ \ S, b i) := by
  classical
  have hprod : translate (wordMonomial ℓ θ) b =
      ∏ i ∈ nonblankRows θ,
        ((X i : RowPolynomial D) ^ (2 ^ ℓ * letterExponent (θ i)) + C (b i)) := by
    unfold translate wordMonomial wordExponents
    rw [← prod_X_pow, map_prod]
    apply prod_congr rfl
    intro i hi
    rw [map_pow, aeval_X]
    have hθ := mem_nonblankRows.mp hi
    cases hij : θ i with
    | none => exact (hθ hij).elim
    | some j =>
      simp only [letterExponent, Option.elim_some, ← pow_add]
      rw [add_pow_char_pow _ _ 2, ← map_pow, ZMod.pow_card_pow]
  rw [hprod, Finset.prod_add]
  apply sum_congr rfl
  intro S _
  rw [prod_X_pow, ← map_prod, mul_comm, C_mul_monomial, mul_one]
  rfl

private theorem blankProduct_mul_translate_wordMonomial {D m : ℕ} (ℓ : ℕ)
    (θ : Word D m) (b : Fin D → F2) :
    C (∏ i ∈ blankRows θ, b i) * translate (wordMonomial ℓ θ) b =
      ∑ S ∈ (nonblankRows θ).powerset,
        MvPolynomial.monomial (wordExponents ℓ θ S) (∏ i ∈ univ \ S, b i) := by
  rw [translate_wordMonomial, mul_sum]
  apply sum_congr rfl
  intro S hS
  rw [C_mul_monomial]
  congr 1
  have hBS : blankRows θ ⊆ univ \ S := by
    intro i hi
    refine mem_sdiff.mpr ⟨mem_univ _, fun hiS => ?_⟩
    exact (mem_sdiff.mp (mem_powerset.mp hS hiS)).2 hi
  have heq : nonblankRows θ \ S = (univ \ S) \ blankRows θ := by
    ext i
    simp only [nonblankRows, mem_sdiff, mem_univ, true_and]
    exact and_comm
  rw [heq, mul_comm, prod_sdiff hBS]

private theorem coeff_blankProduct_mul_translate_wordMonomial {D m : ℕ} (ℓ : ℕ)
    (θ : Word D m) (b : Fin D → F2) (β : Fin D →₀ ℕ) :
    (C (∏ i ∈ blankRows θ, b i) * translate (wordMonomial ℓ θ) b).coeff β =
      if β.support ⊆ nonblankRows θ ∧ wordExponents ℓ θ β.support = β
      then ∏ i ∈ univ \ β.support, b i else 0 := by
  classical
  rw [blankProduct_mul_translate_wordMonomial, coeff_sum]
  simp only [coeff_monomial]
  by_cases h : β.support ⊆ nonblankRows θ ∧ wordExponents ℓ θ β.support = β
  · rw [ite_eq_left h, sum_eq_single_of_mem β.support (mem_powerset.mpr h.1)]
    · rw [ite_eq_left h.2]
    · intro S hS hne
      refine ite_eq_right fun he => hne ?_
      rw [← he, wordExponents_support ℓ θ (mem_powerset.mp hS)]
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro S hS
    refine ite_eq_right fun he => h ?_
    have heS : β.support = S := by
      rw [← he, wordExponents_support ℓ θ (mem_powerset.mp hS)]
    exact ⟨heS ▸ mem_powerset.mp hS, by rwa [heS]⟩

/-! ### Parity of word coefficients -/

private def parityPart {D m : ℕ} (ℓ : ℕ) (words : Finset (Word D m)) (b : Fin D → F2) :
    RowPolynomial D :=
  ∑ θ ∈ words, C (∏ i ∈ blankRows θ, b i) * translate (wordMonomial ℓ θ) b

private theorem coeff_parityPart {D m : ℕ} (ℓ : ℕ) (words : Finset (Word D m))
    (b : Fin D → F2) (β : Fin D →₀ ℕ) :
    (parityPart ℓ words b).coeff β =
      ((words.filter fun θ =>
        β.support ⊆ nonblankRows θ ∧ wordExponents ℓ θ β.support = β).card : F2) *
        ∏ i ∈ univ \ β.support, b i := by
  classical
  rw [parityPart, coeff_sum]
  simp_rw [coeff_blankProduct_mul_translate_wordMonomial]
  rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul]

private theorem coeff_zero_parityPart {h D m : ℕ} (ℓ : ℕ) (words : Finset (Word D m))
    (hw : is_word_family h words) (b : Fin D → F2) :
    (parityPart ℓ words b).coeff 0 = ∏ i, b i := by
  rw [coeff_parityPart]
  have hexp (θ : Word D m) : wordExponents ℓ θ ∅ = 0 := by
    ext i
    exact wordExponents_apply_of_notMem ℓ θ (notMem_empty i)
  simp only [Finsupp.support_zero, empty_subset, hexp, and_self, filter_true, hw.1,
    sdiff_empty, one_mul]

private theorem coeff_parityPart_of_weight_lt {h D m : ℕ} (ℓ : ℕ) (hm : 1 ≤ m)
    (words : Finset (Word D m)) (hw : is_word_family h words) (b : Fin D → F2)
    (β : Fin D →₀ ℕ) (hβ : β ≠ 0) (hwt : wt (∑ i, β i) < h) :
    (parityPart ℓ words b).coeff β = 0 := by
  classical
  rw [coeff_parityPart]
  let matching := words.filter fun θ => β.support ⊆ nonblankRows θ ∧
    wordExponents ℓ θ β.support = β
  change (matching.card : F2) * _ = 0
  by_cases hn : matching.Nonempty
  · obtain ⟨θ, hθ⟩ := hn
    obtain ⟨_, hS, hexp⟩ := mem_filter.mp hθ
    let c (i : Fin D) : Fin m := (θ i).getD ⟨0, hm⟩
    have hletters {i : Fin D} (hi : i ∈ β.support) : θ i = some (c i) := by
      have hnonblank := mem_nonblankRows.mp (hS hi)
      cases hij : θ i with
      | none => exact (hnonblank hij).elim
      | some j => simp only [c, hij, Option.getD_some]
    have hfilter : matching = words.filter (fun φ => ∀ i ∈ β.support, φ i = some (c i)) := by
      ext φ
      simp only [matching, mem_filter, and_congr_right_iff]
      intro _
      constructor
      · intro ⟨_, hexp'⟩ i hi
        have he := DFunLike.congr_fun (hexp'.trans hexp.symm) i
        rw [wordExponents_apply_of_mem ℓ φ hi, wordExponents_apply_of_mem ℓ θ hi] at he
        have hletter := letterExponent_injective m (mul_left_cancel₀ (pow_ne_zero ℓ (by decide)) he)
        exact hletter.trans (hletters hi)
      · intro hagree
        refine ⟨?_, Eq.trans ?_ hexp⟩
        · intro i hi
          rw [mem_nonblankRows, hagree i hi]
          exact Option.some_ne_none _
        · ext i
          by_cases hi : i ∈ β.support
          · rw [wordExponents_apply_of_mem ℓ φ hi, wordExponents_apply_of_mem ℓ θ hi,
              hagree i hi, hletters hi]
          · rw [wordExponents_apply_of_notMem ℓ φ hi, wordExponents_apply_of_notMem ℓ θ hi]
    have hsum : (∑ i, β i) = 2 ^ ℓ * ∑ i ∈ β.support, letterExponent (some (c i)) := calc
      _ = ∑ i, wordExponents ℓ θ β.support i :=
        congrArg (fun γ : Fin D →₀ ℕ => ∑ i, γ i) hexp.symm
      _ = 2 ^ ℓ * ∑ i ∈ β.support, letterExponent (θ i) := sum_wordExponents ℓ θ hS
      _ = _ := by
        congr 1
        exact sum_congr rfl fun i hi => congrArg letterExponent (hletters hi)
    have hs : β.support.Nonempty := Finsupp.support_nonempty_iff.mpr hβ
    have hweight : wt (∑ i ∈ β.support, letterExponent (some (c i))) < h := by
      simpa only [hsum, wt_two_pow_mul] using hwt
    rw [hfilter, hw.2.2 β.support c hs hweight, zero_mul]
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero, zero_mul]

/-! ### Code polynomials on blank rows -/

private theorem translate_rename {d D : ℕ} (e : Fin d → Fin D) (P : RowPolynomial d)
    (b : Fin D → F2) :
    translate (MvPolynomial.rename e P) b = MvPolynomial.rename e (translate P (b ∘ e)) := by
  unfold translate
  rw [aeval_rename, comp_aeval_apply]
  have he : ((fun i : Fin D => (X i : RowPolynomial D) + C (b i)) ∘ e) =
      (fun i => MvPolynomial.rename e (X i + C ((b ∘ e) i))) := by
    funext i
    simp only [Function.comp_apply, map_add, rename_X, rename_C]
  rw [he]

private theorem totalDegree_translate_le {D : ℕ} (P : RowPolynomial D) (b : Fin D → F2) :
    (translate P b).totalDegree ≤ P.totalDegree := by
  have hsum : translate P b =
      ∑ β ∈ P.support, translate (MvPolynomial.monomial β (P.coeff β)) b := by
    unfold translate
    rw [← map_sum, support_sum_monomial_coeff]
  rw [hsum]
  apply totalDegree_finsetSum_le
  intro β hβ
  rw [translate, aeval_monomial, algebraMap_eq]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans (Finset.sum_le_sum (g := fun i => β i) ?_) (le_totalDegree hβ)
  intro i _
  apply (totalDegree_pow _ _).trans
  have hX : ((X i : RowPolynomial D) + C (b i)).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (by simp)
  simpa only [mul_one] using Nat.mul_le_mul_left (β i) hX

private theorem sum_exponents_pos {D : ℕ} {β : Fin D →₀ ℕ} (hβ : β ≠ 0) :
    0 < ∑ i, β i := by
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hβ
  exact (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)).trans_le
    (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))

private theorem sum_mapDomain_apply {d D : ℕ} (e : Fin d ↪ Fin D) (β : Fin d →₀ ℕ)
    (f : ℕ → ℕ) (hf : f 0 = 0) :
    (∑ i, f ((β.mapDomain e) i)) = ∑ j, f (β j) := by
  rw [← Finsupp.embDomain_eq_mapDomain,
    ← (β.embDomain e).sum_fintype (fun _ n => f n) (fun _ => hf),
    Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (fun _ => hf)]

private structure BlankPolynomial {D : ℕ} (h ℓ : ℕ) (B : Finset (Fin D)) where
  poly : RowPolynomial D
  degree_le : poly.totalDegree ≤ 2 ^ ℓ - 1
  entry_le : entryDeg poly ≤ ℓ
  support_subset : ∀ β ∈ poly.support, β.support ⊆ B
  coeff_translate_zero : ∀ b, (translate poly b).coeff 0 = ∏ i ∈ B, b i
  translate_weight_ge : ∀ b, ∀ β ∈ (translate poly b).support, β ≠ 0 → h ≤ wt (∑ i, β i)

private theorem nonempty_blankPolynomial {D h ℓ : ℕ} (B : Finset (Fin D)) (hB : B.card < h)
    (codePoly : ∀ d : ℕ, 1 ≤ d → d < h → d ≤ D →
      ∃ P : RowPolynomial d, IsRowPoly h P ∧ P.totalDegree ≤ 2 ^ ℓ - 1 ∧ entryDeg P ≤ ℓ) :
    Nonempty (BlankPolynomial h ℓ B) := by
  classical
  by_cases hBe : B = ∅
  · subst B
    refine ⟨⟨1, ?_, ?_, ?_, ?_, ?_⟩⟩
    · simp only [totalDegree_one, zero_le]
    · simp [entryDeg, wt_zero]
    · simp
    · simp [translate]
    · simp [translate]
  · have hBpos : 1 ≤ B.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hBe)
    obtain ⟨P, hP, hdegree, hentry⟩ := codePoly B.card hBpos hB (by simpa using B.card_le_univ)
    let e : Fin B.card ↪ Fin D := B.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
    refine ⟨⟨MvPolynomial.rename e P, (totalDegree_rename_le e P).trans hdegree, ?_, ?_, ?_, ?_⟩⟩
    · unfold entryDeg
      apply Finset.sup_le
      intro β hβ
      rw [support_rename_of_injective e.injective] at hβ
      obtain ⟨γ, hγ, rfl⟩ := mem_image.mp hβ
      rw [sum_mapDomain_apply e γ wt wt_zero]
      have hγentry : (∑ i, wt (γ i)) ≤ entryDeg P :=
        Finset.le_sup (s := P.support) (f := fun (δ : Fin B.card →₀ ℕ) => ∑ i, wt (δ i)) hγ
      exact hγentry.trans hentry
    · intro β hβ i hi
      rw [support_rename_of_injective e.injective] at hβ
      obtain ⟨γ, _, rfl⟩ := mem_image.mp hβ
      rw [← Finsupp.embDomain_eq_mapDomain, Finsupp.support_embDomain] at hi
      obtain ⟨j, _, rfl⟩ := mem_map.mp hi
      exact (B.equivFin.symm j).2
    · intro b
      rw [translate_rename, ← constantCoeff_eq, constantCoeff_rename, constantCoeff_eq, (hP _).1]
      exact (Fintype.prod_equiv B.equivFin.symm (b ∘ e) (fun i : B => b i) (fun _ => rfl)).trans
        (prod_coe_sort B b)
    · intro b β hβ hβ₀
      rw [translate_rename, support_rename_of_injective e.injective] at hβ
      obtain ⟨γ, hγ, rfl⟩ := mem_image.mp hβ
      have hγ₀ : γ ≠ 0 := fun he => hβ₀ (by rw [he, Finsupp.mapDomain_zero])
      rw [sum_mapDomain_apply e γ (fun n => n) rfl]
      exact le_of_not_gt fun hlt =>
        (hP (b ∘ e)).2 γ hγ ⟨wt_pos.mpr (sum_exponents_pos hγ₀), hlt⟩

/-! ### Remainder terms and degree bounds -/

private def blankRemainder {D h ℓ : ℕ} {B : Finset (Fin D)} (M : BlankPolynomial h ℓ B)
    (b : Fin D → F2) : RowPolynomial D :=
  translate M.poly b - C (∏ i ∈ B, b i)

private theorem mem_support_blankRemainder {D h ℓ : ℕ} {B : Finset (Fin D)}
    (M : BlankPolynomial h ℓ B) (b : Fin D → F2) {β : Fin D →₀ ℕ}
    (hβ : β ∈ (blankRemainder M b).support) :
    β ≠ 0 ∧ β ∈ (translate M.poly b).support := by
  have hcoeff := mem_support_iff.mp hβ
  rw [blankRemainder, MvPolynomial.coeff_sub] at hcoeff
  have hz : β ≠ 0 := by
    intro he
    subst β
    exact hcoeff (by rw [M.coeff_translate_zero, coeff_C, ite_eq_left rfl, sub_self])
  rw [coeff_C_of_ne_zero hz, sub_zero] at hcoeff
  exact ⟨hz, mem_support_iff.mpr hcoeff⟩

private theorem support_blankRemainder_mul_word {D m h ℓ : ℕ} (θ : Word D m)
    (M : BlankPolynomial h ℓ (blankRows θ)) (b : Fin D → F2) (β : Fin D →₀ ℕ)
    (hβ : β ∈ (blankRemainder M b * translate (wordMonomial ℓ θ) b).support) :
    h ≤ wt (∑ i, β i) := by
  obtain ⟨γ, hγ, δ, hδ, rfl⟩ := mem_add.mp ((support_mul _ _) hβ)
  obtain ⟨hγ₀, hγmem⟩ := mem_support_blankRemainder M b hγ
  have hwt := M.translate_weight_ge b γ hγmem hγ₀
  have hdeg : (∑ i, γ i) ≤ 2 ^ ℓ - 1 := by
    rw [← γ.sum_fintype (fun _ n => n) (fun _ => rfl)]
    exact (le_totalDegree hγmem).trans ((totalDegree_translate_le M.poly b).trans M.degree_le)
  have hp : 0 < (2 : ℕ) ^ ℓ := by positivity
  have hγdeg : (∑ i, γ i) < 2 ^ ℓ := by omega
  rw [translate_wordMonomial] at hδ
  obtain ⟨S, hS, hSδ⟩ := mem_biUnion.mp (support_sum hδ)
  have hδeq := mem_singleton.mp (support_monomial_subset hSδ)
  subst δ
  simp only [Finsupp.add_apply, sum_add_distrib, sum_wordExponents ℓ θ (mem_powerset.mp hS),
    wt_add_two_pow_mul hγdeg]
  omega

private theorem letterExponent_le_two_pow {m : ℕ} (hm : 1 ≤ m) (a : Option (Fin m)) :
    letterExponent a ≤ 2 ^ (m - 1) := by
  cases a with
  | none => exact Nat.zero_le _
  | some j =>
    change 2 ^ j.val ≤ 2 ^ (m - 1)
    exact Nat.pow_le_pow_right (by decide) (by have := j.isLt; omega)

private theorem totalDegree_wordMonomial_le {D m : ℕ} (hm : 1 ≤ m) (ℓ : ℕ) (θ : Word D m) :
    (wordMonomial ℓ θ).totalDegree ≤ 2 ^ ℓ * (nonblankRows θ).card * 2 ^ (m - 1) := by
  rw [wordMonomial, totalDegree_monomial _ one_ne_zero,
    Finsupp.sum_fintype _ _ (fun _ => rfl), sum_wordExponents ℓ θ Subset.rfl]
  calc
    _ ≤ 2 ^ ℓ * ∑ _ ∈ nonblankRows θ, 2 ^ (m - 1) :=
      Nat.mul_le_mul_left _ (sum_le_sum fun i _ => letterExponent_le_two_pow hm (θ i))
    _ = _ := by rw [sum_const, Nat.nsmul_eq_mul, mul_assoc]

private theorem totalDegree_mul_wordMonomial_le {D m h ℓ : ℕ} (hm : 1 ≤ m)
    (θ : Word D m) (M : BlankPolynomial h ℓ (blankRows θ)) :
    (M.poly * wordMonomial ℓ θ).totalDegree ≤ 2 ^ ℓ * D * 2 ^ (m - 1) := by
  have hcard : (blankRows θ).card + (nonblankRows θ).card = D := by
    rw [add_comm, nonblankRows, card_sdiff_add_card_eq_card (subset_univ _), card_univ,
      Fintype.card_fin]
  have hlow : M.poly.totalDegree ≤ 2 ^ ℓ * (blankRows θ).card * 2 ^ (m - 1) := by
    by_cases hB : blankRows θ = ∅
    · have hBcard : (blankRows θ).card = 0 := card_eq_zero.mpr hB
      rw [hBcard, mul_zero, zero_mul, totalDegree]
      apply Finset.sup_le
      intro β hβ
      have hsub := M.support_subset β hβ
      rw [hB] at hsub
      have hzero : β.support = ∅ := subset_empty.mp hsub
      simp only [Finsupp.sum, hzero, sum_empty, le_refl]
    · have hBpos : 1 ≤ (blankRows θ).card := card_pos.mpr (nonempty_iff_ne_empty.mpr hB)
      have hp : 1 ≤ (2 : ℕ) ^ (m - 1) := Nat.succ_le_of_lt (pow_pos (by decide) _)
      calc
        _ ≤ 2 ^ ℓ - 1 := M.degree_le
        _ ≤ 2 ^ ℓ := Nat.sub_le _ _
        _ = 2 ^ ℓ * 1 * 1 := by rw [mul_one, mul_one]
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hBpos) hp
  calc
    _ ≤ M.poly.totalDegree + (wordMonomial ℓ θ).totalDegree := totalDegree_mul _ _
    _ ≤ 2 ^ ℓ * (blankRows θ).card * 2 ^ (m - 1) +
        2 ^ ℓ * (nonblankRows θ).card * 2 ^ (m - 1) :=
      Nat.add_le_add hlow (totalDegree_wordMonomial_le hm ℓ θ)
    _ = _ := by rw [← add_mul, ← mul_add, hcard]

private theorem entryDeg_mul_wordMonomial_le {D m h ℓ : ℕ} (θ : Word D m)
    (M : BlankPolynomial h ℓ (blankRows θ)) :
    entryDeg (M.poly * wordMonomial ℓ θ) ≤ D + ℓ := by
  classical
  unfold entryDeg
  apply Finset.sup_le
  intro β hβ
  obtain ⟨γ, hγ, δ, hδ, rfl⟩ := mem_add.mp ((support_mul _ _) hβ)
  have hδeq : δ = wordExponents ℓ θ (nonblankRows θ) :=
    mem_singleton.mp (support_monomial_subset hδ)
  subst δ
  have hentry : (∑ i, wt (γ i)) ≤ ℓ := by
    have hsup : (∑ i, wt (γ i)) ≤ entryDeg M.poly :=
      Finset.le_sup (s := M.poly.support) (f := fun (β : Fin D →₀ ℕ) => ∑ i, wt (β i)) hγ
    exact hsup.trans M.entry_le
  have hpoint (i : Fin D) : wt (γ i + wordExponents ℓ θ (nonblankRows θ) i) ≤ wt (γ i) + 1 := by
    by_cases hi : i ∈ nonblankRows θ
    · have hnonblank := mem_nonblankRows.mp hi
      have hγzero : γ i = 0 := by
        by_contra hne
        have hblank := M.support_subset γ hγ (Finsupp.mem_support_iff.mpr hne)
        exact (mem_sdiff.mp hi).2 hblank
      rw [wordExponents_apply_of_mem ℓ θ hi, hγzero, zero_add, wt_zero, zero_add]
      cases hij : θ i with
      | none => exact (hnonblank hij).elim
      | some j => simp only [letterExponent, Option.elim_some, ← pow_add, wt_two_pow, le_refl]
    · rw [wordExponents_apply_of_notMem ℓ θ hi, add_zero]
      exact Nat.le_succ _
  calc
    _ ≤ ∑ i, (wt (γ i) + 1) := sum_le_sum fun i _ => hpoint i
    _ = (∑ i, wt (γ i)) + D := by
      rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, mul_one, card_univ, Fintype.card_fin]
    _ ≤ ℓ + D := Nat.add_le_add_right hentry _
    _ = D + ℓ := add_comm _ _

/-- A word family gives a row polynomial by placing a code polynomial on the blank rows of
each word, as in `prop:table-to-row` in “Many rows: word families”. -/
theorem exists_rowPoly_of_wordFamily {h D m ℓ : ℕ} (hh : 1 ≤ h) (_hD : 1 ≤ D) (hm : 1 ≤ m)
    (words : Finset (Word D m)) (hw : is_word_family h words)
    (codePoly : ∀ d : ℕ, 1 ≤ d → d < h → d ≤ D →
      ∃ P : MvPolynomial (Fin d) F2,
        IsRowPoly h P ∧ P.totalDegree ≤ 2 ^ ℓ - 1 ∧ entryDeg P ≤ ℓ) :
    ∃ P : MvPolynomial (Fin D) F2,
      IsRowPoly h P ∧ P.totalDegree ≤ 2 ^ ℓ * D * 2 ^ (m - 1) ∧ entryDeg P ≤ D + ℓ := by
  classical
  let M (θ : words) : BlankPolynomial h ℓ (blankRows θ.val) :=
    Classical.choice (nonempty_blankPolynomial _ (hw.2.1 θ.val θ.property) codePoly)
  let P := ∑ θ ∈ words.attach, (M θ).poly * wordMonomial ℓ θ.val
  refine ⟨P, ?_, ?_, ?_⟩
  · intro b
    let R := ∑ θ ∈ words.attach, blankRemainder (M θ) b * translate (wordMonomial ℓ θ.val) b
    have hsplit : translate P b = R + parityPart ℓ words b := by
      have hterm (θ : words) : translate ((M θ).poly * wordMonomial ℓ θ.val) b =
          blankRemainder (M θ) b * translate (wordMonomial ℓ θ.val) b +
          C (∏ i ∈ blankRows θ.val, b i) * translate (wordMonomial ℓ θ.val) b := by
        unfold translate
        rw [map_mul, ← add_mul]
        change _ = (blankRemainder (M θ) b + _) * _
        rw [blankRemainder, sub_add_cancel]
        rfl
      dsimp only [P]
      rw [translate, map_sum]
      change (∑ θ ∈ words.attach, translate ((M θ).poly * wordMonomial ℓ θ.val) b) = _
      simp_rw [hterm]
      rw [sum_add_distrib]
      change R + (∑ θ ∈ words.attach,
        C (∏ i ∈ blankRows θ.val, b i) * translate (wordMonomial ℓ θ.val) b) = _
      rw [parityPart, sum_attach words (fun θ =>
        C (∏ i ∈ blankRows θ, b i) * translate (wordMonomial ℓ θ) b)]
    have hcoeff (β : Fin D →₀ ℕ) :
        (translate P b).coeff β = R.coeff β + (parityPart ℓ words b).coeff β := by
      rw [hsplit]
      exact map_add (MvPolynomial.lcoeff F2 β) _ _
    have hR (β : Fin D →₀ ℕ) (hβ : β ∈ R.support) : h ≤ wt (∑ i, β i) := by
      obtain ⟨θ, _, hθ⟩ := mem_biUnion.mp (support_sum hβ)
      exact support_blankRemainder_mul_word θ.val (M θ) b β hθ
    constructor
    · have hzero : R.coeff 0 = 0 := by
        apply notMem_support_iff.mp
        intro hmem
        have hf := hR 0 hmem
        simp only [Finsupp.zero_apply, sum_const_zero, wt_zero] at hf
        omega
      rw [hcoeff, hzero, zero_add, coeff_zero_parityPart ℓ words hw]
    · intro β hβ ⟨hpos, hlt⟩
      have hβ₀ : β ≠ 0 := by
        intro hz
        subst β
        simp only [Finsupp.zero_apply, sum_const_zero, wt_zero, lt_irrefl] at hpos
      have hRzero : R.coeff β = 0 :=
        notMem_support_iff.mp fun hmem => (not_lt_of_ge (hR β hmem)) hlt
      apply (mem_support_iff.mp hβ)
      rw [hcoeff, hRzero, zero_add, coeff_parityPart_of_weight_lt ℓ hm words hw b β hβ₀ hlt]
  · exact totalDegree_finsetSum_le fun θ _ => totalDegree_mul_wordMonomial_le hm θ.val (M θ)
  · unfold entryDeg
    apply Finset.sup_le
    intro β hβ
    obtain ⟨θ, _, hθ⟩ := mem_biUnion.mp (support_sum hβ)
    have hsup : (∑ i, wt (β i)) ≤ entryDeg ((M θ).poly * wordMonomial ℓ θ.val) :=
      Finset.le_sup (s := ((M θ).poly * wordMonomial ℓ θ.val).support)
        (f := fun (γ : Fin D →₀ ℕ) => ∑ i, wt (γ i)) hθ
    exact hsup.trans (entryDeg_mul_wordMonomial_le θ.val (M θ))

end

end DesignPIR.Lib.RowPoly
