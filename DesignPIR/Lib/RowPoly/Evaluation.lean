import DesignPIR.Lib.RowPoly.Data
import DesignPIR.Proofs.lem_boolean_cube

/-! Evaluation differences, the quotient along a direction, and Boolean degrees. -/

namespace DesignPIR.Lib.RowPoly

open Finset

variable {V I X : Type} [AddCommGroup V] [Module F2 V]
  [AddCommGroup X] [Module F2 X]

lemma sum_list_flatMap {α β Y : Type} [AddMonoid Y]
    (xs : List α) (f : α → List β) (g : β → Y) :
    ((xs.flatMap f).map g).sum = (xs.map fun x => ((f x).map g).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, ih]

lemma add_self_eq_zero_of_module (a : X) : a + a = 0 := by
  calc
    a + a = ((1 + 1 : F2) • a) := by rw [add_smul, one_smul]
    _ = 0 := by rw [show (1 + 1 : F2) = 0 by decide, zero_smul]

omit [Module F2 X] in
lemma cube_degrees_le_iff_coefficients {J : Type} [Fintype J] [DecidableEq J]
    (g : (J → F2) → X) (k : ℕ) :
    cubeDeg g ≤ (k : WithBot ℕ) ↔ ∀ R : Finset J, k < R.card → cubeCoeff g R = 0 := by
  classical
  constructor
  · intro hd R hR
    by_contra hn
    have hle : (R.card : WithBot ℕ) ≤ cubeDeg g := by
      unfold cubeDeg
      apply Finset.le_sup (f := fun T : Finset J => (T.card : WithBot ℕ))
      exact mem_filter.mpr ⟨mem_univ _, hn⟩
    exact (Nat.not_le_of_lt hR) (WithBot.coe_le_coe.mp (hle.trans hd))
  · intro hc
    apply Finset.sup_le
    intro R hR
    apply WithBot.coe_le_coe.mpr
    exact Nat.le_of_not_lt fun hk => (mem_filter.mp hR).2 (hc R hk)

lemma cube_degree_le_of_representation {J : Type} [Fintype J] [DecidableEq J]
    {g : (J → F2) → X} {k : ℕ} (c : Finset J → X)
    (hc : ∀ x, g x = ∑ R : Finset J, cubeMono R x • c R)
    (hdk : ∀ R : Finset J, k < R.card → c R = 0) :
    cubeDeg g ≤ (k : WithBot ℕ) := by
  rw [cube_degrees_le_iff_coefficients, ← (DesignPIR.lem_boolean_cube.2.1 J X g).2.1 c hc]
  exact hdk

lemma cube_function_eq_of_degree_zero {J : Type} [Fintype J] [DecidableEq J]
    (g : (J → F2) → X) (hg : cubeDeg g ≤ (0 : WithBot ℕ)) (x : J → F2) :
    g x = g 0 := by
  have hre := (DesignPIR.lem_boolean_cube.2.1 J X g).1
  have hone (y : J → F2) : g y = cubeCoeff g ∅ := by
    rw [hre y, Finset.sum_eq_single (∅ : Finset J)]
    · simp [cubeMono]
    · intro R _ hR
      rw [(cube_degrees_le_iff_coefficients g 0).mp (by simpa using hg) R
        (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hR)), smul_zero]
    · exact fun he => (he (mem_univ _)).elim
  rw [hone, hone 0]

lemma point_degree_at_most_of_basis [FiniteDimensional F2 V]
    {J : Type} [Fintype J] [DecidableEq J] (b : Module.Basis J F2 V)
    {k : ℕ} {g : PointFunction V I X}
    (hb : ∀ σ, cubeDeg (fun x => g (b.equivFun.symm x) σ) ≤ (k : WithBot ℕ)) :
    point_degree_at_most k g := by
  intro σ
  let A := (((Module.finBasis F2 V).equivFun.symm.trans b.equivFun).toLinearMap).toAffineMap
  have hcmp := (DesignPIR.lem_boolean_cube.2.1 J X (fun x => g (b.equivFun.symm x) σ)).2.2.2 _ A
  convert hcmp.trans (hb σ) using 2
  simp [A]

lemma point_degree_at_most_in_basis [FiniteDimensional F2 V]
    {J : Type} [Fintype J] [DecidableEq J] (b : Module.Basis J F2 V)
    {k : ℕ} {g : PointFunction V I X} (hg : point_degree_at_most k g)
    (σ : I → Dual V) :
    cubeDeg (fun x => g (b.equivFun.symm x) σ) ≤ (k : WithBot ℕ) := by
  let b' := Module.finBasis F2 V
  let A := ((b.equivFun.symm.trans b'.equivFun).toLinearMap).toAffineMap
  have hcmp := (DesignPIR.lem_boolean_cube.2.1 _ X (fun x => g (b'.equivFun.symm x) σ)).2.2.2 _ A
  convert hcmp.trans (hg σ) using 2
  simp [A]

lemma point_function_eq_of_degree_zero [FiniteDimensional F2 V]
    (g : PointFunction V I X) (hg : point_degree_at_most 0 g) (x : V) (σ : I → Dual V) :
    g x σ = g 0 σ := by
  let b := (Module.finBasis F2 V).equivFun
  simpa only [LinearEquiv.symm_apply_apply, map_zero, b] using
    cube_function_eq_of_degree_zero (fun z => g (b.symm z) σ) (hg σ) (b x)

/-- The conclusion of `lem:general-interp` for an individual evaluation. -/
def is_evaluation_expansion [Fintype I] [FiniteDimensional F2 V]
    (k : ℕ) (e : Evaluation V I) (L : List (Evaluation V I)) : Prop :=
  (∀ t ∈ L, detectionCount t ≤ k) ∧
  ∀ (Y : Type) [AddCommGroup Y] [Module F2 Y] (g : PointFunction V I Y),
    point_degree_at_most k g → g e.1 e.2 = evaluationSum L g

/-- A pair of evaluations with the same tuple of forms, from `def:dual-flag`. -/
structure Difference (V I : Type) [AddCommGroup V] [Module F2 V] where
  x : V
  y : V
  forms : I → Dual V

namespace Difference

def direction (δ : Difference V I) : V := δ.x + δ.y

def count [Fintype I] (δ : Difference V I) : ℕ :=
  hammingWeight fun i => δ.forms i δ.direction

def apply (δ : Difference V I) (g : PointFunction V I X) : X :=
  g δ.x δ.forms + g δ.y δ.forms

/-- Sum the values of a list of differences. -/
def listSum (L : List (Difference V I)) (g : PointFunction V I X) : X :=
  (L.map fun δ => δ.apply g).sum

/-- The forms available for descent to the quotient are those vanishing on the direction. -/
abbrev QuotientIndex (δ : Difference V I) :=
  {i : I // δ.forms i δ.direction = 0}

/-- The quotient of the point space by the span of the direction. -/
abbrev PointQuotient (δ : Difference V I) :=
  V ⧸ (F2 ∙ δ.direction)

/-- A form in a surviving slot descends along the quotient projection. -/
noncomputable def quotientForms (δ : Difference V I) (i : δ.QuotientIndex) :
    Dual δ.PointQuotient :=
  (F2 ∙ δ.direction).liftQ (δ.forms i) (Submodule.span_le.mpr (by
    rw [Set.singleton_subset_iff]
    exact LinearMap.mem_ker.mpr i.property))

/-- The evaluation used by the induction on the quotient. -/
noncomputable def quotientEvaluation (δ : Difference V I) :
    Evaluation δ.PointQuotient δ.QuotientIndex :=
  ⟨(F2 ∙ δ.direction).mkQ δ.x, δ.quotientForms⟩

end Difference

end DesignPIR.Lib.RowPoly
