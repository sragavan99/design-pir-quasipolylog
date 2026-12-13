import DesignPIR.Defs.DepirTree
import DesignPIR.Lib.BooleanCube.Coefficients

/-! Degree bounds and coefficient expansions for the masked scheme. -/

namespace DesignPIR.Lib.TreeParts

open Finset BooleanCube

variable {S : Type} [Fintype S] [DecidableEq S]

private theorem cubeDeg_le_iff {V : Type} [AddCommMonoid V]
    {g : (S → F2) → V} {d : WithBot ℕ} :
    cubeDeg g ≤ d ↔ ∀ R, cubeCoeff g R ≠ 0 → (R.card : WithBot ℕ) ≤ d := by
  classical
  simp [cubeDeg, Finset.sup_le_iff]

omit [Fintype S] in
private theorem cubeCoeff_sum {I V : Type} [AddCommMonoid V]
    (M : Finset I) (f : I → (S → F2) → V) (T : Finset S) :
    cubeCoeff (fun x => ∑ i ∈ M, f i x) T = ∑ i ∈ M, cubeCoeff (f i) T := by
  unfold cubeCoeff
  exact sum_comm

omit [Fintype S] in
private theorem cubeCoeff_smul_const {V : Type} [AddCommMonoid V] [Module F2 V]
    (f : (S → F2) → F2) (v : V) (T : Finset S) :
    cubeCoeff (fun x => f x • v) T = cubeCoeff f T • v := by
  unfold cubeCoeff
  exact sum_smul.symm

private theorem cubeMono_union (R T : Finset S) (x : S → F2) :
    cubeMono (R ∪ T) x = cubeMono R x * cubeMono T x := by
  obtain ⟨U, rfl⟩ := (indEquiv (S := S)).surjective x
  change cubeMono (R ∪ T) (ind U) = cubeMono R (ind U) * cubeMono T (ind U)
  by_cases hR : R ⊆ U <;> by_cases hT : T ⊆ U <;> simp [cubeMono_ind, union_subset_iff, hR, hT]

/-- Multiplying two expansions unions the variable sets of the monomials. -/
private theorem cubeDeg_mul_le {f g : (S → F2) → F2} {a b : ℕ}
    (hf : cubeDeg f ≤ a) (hg : cubeDeg g ≤ b) :
    cubeDeg (fun x => f x * g x) ≤ ((a + b : ℕ) : WithBot ℕ) := by
  have expand : (fun x => f x * g x) = fun x =>
      ∑ R : Finset S, ∑ U : Finset S, cubeMono (R ∪ U) x • (cubeCoeff f R * cubeCoeff g U) := by
    funext x
    rw [eq_sum_cubeMono_smul_cubeCoeff f x, eq_sum_cubeMono_smul_cubeCoeff g x]
    simp only [smul_eq_mul]
    rw [sum_mul]
    simp only [mul_sum, cubeMono_union]
    exact sum_congr rfl fun R _ => sum_congr rfl fun U _ => by ac_rfl
  refine cubeDeg_le_iff.mpr fun T hT => ?_
  by_contra hbound
  apply hT
  rw [expand]
  simp only [cubeCoeff_sum, cubeCoeff_smul_const, cubeCoeff_cubeMono]
  refine sum_eq_zero fun R _ => sum_eq_zero fun U _ => ?_
  by_cases hR : cubeCoeff f R = 0
  · simp [hR]
  by_cases hU : cubeCoeff g U = 0
  · simp [hU]
  by_cases h : T = R ∪ U
  · subst T
    have hRa := WithBot.coe_le_coe.mp ((card_le_cubeDeg hR).trans hf)
    have hUb := WithBot.coe_le_coe.mp ((card_le_cubeDeg hU).trans hg)
    exact (hbound (WithBot.coe_le_coe.mpr ((card_union_le R U).trans
      (Nat.add_le_add hRa hUb)))).elim
  · simp [h]

private theorem cubeDeg_const_le (v : F2) : cubeDeg (fun _ : S → F2 => v) ≤ (0 : ℕ) := by
  have h : (fun _ : S → F2 => v) = fun x => cubeMono ∅ x • v := by
    funext x
    simp [cubeMono]
  rw [h, cubeDeg_le_iff]
  intro R hR
  rw [cubeCoeff_smul_const, cubeCoeff_cubeMono] at hR
  by_cases hR' : R = ∅
  · simp [hR']
  · simp [hR'] at hR

private theorem cubeDeg_finset_prod_le {ι : Type} (s : Finset ι) (f : ι → (S → F2) → F2) (e : ℕ)
    (h : ∀ i ∈ s, cubeDeg (f i) ≤ (e : WithBot ℕ)) :
    cubeDeg (fun x => ∏ i ∈ s, f i x) ≤ ((e * s.card : ℕ) : WithBot ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (cubeDeg_const_le (S := S) 1)
  | @insert i s hi ih =>
    have hInsert (x : S → F2) : (∏ j ∈ insert i s, f j x) =
        (∏ j ∈ s, f j x) * f i x := by rw [prod_insert hi, mul_comm]
    simp only [hInsert, card_insert_of_notMem hi, Nat.mul_succ]
    exact cubeDeg_mul_le (ih (fun j hj => h j (mem_insert_of_mem hj))) (h i (mem_insert_self _ _))

private theorem cubeDeg_padSelectors_le {DB Alphabet I O : Type} [DecidableEq Alphabet]
    {D w e : ℕ} (task : PolynomialSelectorTask DB Alphabet S I O D) (h : task.hasSelectorDegree e)
    (hD : D ≤ w) (diamond : Alphabet) (κ : I) (p : Fin w) (γ : Alphabet) :
    cubeDeg (fun x => padSelectors hD diamond (task.selectors x κ) p γ) ≤ (e : WithBot ℕ) := by
  obtain ⟨i, rfl⟩ := (finCongr (Nat.add_sub_of_le hD)).surjective p
  induction i using Fin.addCases with
  | left i =>
    simpa only [padSelectors, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self, Fin.addCases_left]
      using h κ i γ
  | right i =>
    simpa only [padSelectors, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self, Fin.addCases_right]
      using ((cubeDeg_const_le (S := S) (pointSelectors (fun _ : Fin (w - D) => diamond) i γ)).trans
        (by exact_mod_cast Nat.zero_le e))

/-- A padded table coordinate is a product of one selector per position in its set. -/
theorem cubeDeg_paddedSelectorVector_le {DB Alphabet I O : Type} [DecidableEq Alphabet]
    {D w e cap : ℕ} (task : PolynomialSelectorTask DB Alphabet S I O D) (h : task.hasSelectorDegree e)
    (hD : D ≤ w) (diamond : Alphabet) (κ : I)
    (a : TableCoordinate Alphabet (cappedDictionary (X := Fin w) cap)) :
    cubeDeg (fun x => selectorVector (padSelectors hD diamond (task.selectors x κ)) a) ≤
      ((e * cap : ℕ) : WithBot ℕ) := by
  let s := (a.1 : Finset (Fin w))
  have hprod (x : S → F2) :
      selectorVector (padSelectors hD diamond (task.selectors x κ)) a =
        ∏ p ∈ s.attach, padSelectors hD diamond (task.selectors x κ) p (a.2 p) := by
    rw [attach_eq_univ]
    rfl
  simp only [hprod]
  refine (cubeDeg_finset_prod_le s.attach _ e (fun p _ =>
    cubeDeg_padSelectors_le task h hD diamond κ p (a.2 p))).trans ?_
  have ha : s.card ≤ cap := (mem_filter.mp a.1.property).2
  rw [card_attach]
  exact_mod_cast Nat.mul_le_mul_left e ha

/-- Multiplying a Boolean-cube polynomial by a fixed bit preserves a degree bound. -/
theorem cubeDeg_const_mul_le {g : (S → F2) → F2} {d : ℕ} (hg : cubeDeg g ≤ (d : WithBot ℕ))
    (v : F2) : cubeDeg (fun x => v * g x) ≤ (d : WithBot ℕ) := by
  rcases bit_eq_zero_or_one v with rfl | rfl
  · simp only [zero_mul]
    exact (cubeDeg_const_le 0).trans (WithBot.coe_le_coe.mpr (Nat.zero_le _))
  · simpa only [one_mul] using hg

/-- Bound the expansion to the monomial coordinates allowed by the degree. -/
theorem eq_sum_maskCoordinate {g : (S → F2) → F2} {e cap : ℕ}
    (hg : cubeDeg g ≤ ((e * cap : ℕ) : WithBot ℕ)) (x : S → F2) :
    g x = ∑ s : MaskCoordinate S e cap, cubeMono s.val x * cubeCoeff g s.val := by
  have hsum : (∑ s : MaskCoordinate S e cap, cubeMono s.val x * cubeCoeff g s.val) =
      ∑ s ∈ univ.filter (fun s : Finset S => s.card ≤ e * cap), cubeMono s x * cubeCoeff g s := by
    rw [← Finset.subtype_univ (fun s : Finset S => s.card ≤ e * cap)]
    exact Finset.sum_subtype_eq_sum_filter (s := univ) (fun s => cubeMono s x * cubeCoeff g s)
  rw [eq_sum_cubeMono_smul_cubeCoeff g x, hsum]
  simp only [smul_eq_mul, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : s.card ≤ e * cap
  · simp [hs]
  · have hz : cubeCoeff g s = 0 := by
      by_contra hn
      exact hs (WithBot.coe_le_coe.mp ((card_le_cubeDeg hn).trans hg))
    simp [hz]

end DesignPIR.Lib.TreeParts
