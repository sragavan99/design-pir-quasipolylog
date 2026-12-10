import DesignPIR.Defs.Designs

/-! The subset transform over `F₂`, and the representation of functions on the Boolean cube. -/

namespace DesignPIR.Lib.BooleanCube

open Finset

variable {S V : Type} [DecidableEq S] [AddCommGroup V] [Module F2 V]

theorem bit_eq_zero_or_one (x : F2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem ind_injective : Function.Injective (ind : Finset S → S → F2) := by
  intro R T h
  ext i
  have hi := congrFun h i
  by_cases hR : i ∈ R <;> by_cases hT : i ∈ T <;> simp [ind, hR, hT] at hi ⊢

/-- Subsets of a finite coordinate set correspond to the Boolean vectors. -/
noncomputable def indEquiv [Fintype S] : Finset S ≃ (S → F2) :=
  Equiv.ofBijective ind ⟨ind_injective, by
    intro x
    refine ⟨univ.filter (fun i => x i = 1), ?_⟩
    funext i
    rcases bit_eq_zero_or_one (x i) with hi | hi <;> simp [ind, hi]⟩

theorem cubeMono_ind (R T : Finset S) :
    cubeMono R (ind T) = if R ⊆ T then 1 else 0 := by
  by_cases h : R ⊆ T
  · rw [ite_eq_left h, cubeMono]
    exact prod_eq_one fun i hi => ite_eq_left (h hi)
  · rw [ite_eq_right h, cubeMono]
    obtain ⟨i, hiR, hiT⟩ := not_subset.mp h
    exact prod_eq_zero hiR (ite_eq_right hiT)

private theorem sum_powerset_sum_powerset (f : Finset S → V) (R : Finset S) :
    ∑ U ∈ R.powerset, ∑ T ∈ U.powerset, f T = f R := by
  induction R using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i R hi ih =>
    rw [sum_powerset_insert hi]
    have expand :
        (∑ U ∈ R.powerset, ∑ T ∈ (insert i U).powerset, f T) =
          ∑ U ∈ R.powerset, ((∑ T ∈ U.powerset, f T) + ∑ T ∈ U.powerset, f (insert i T)) :=
      sum_congr rfl fun U hU => sum_powerset_insert (notMem_mono (mem_powerset.mp hU) hi) f
    rw [expand, sum_add_distrib, ih f, ih (fun T => f (insert i T)),
      ← add_assoc, ZModModule.add_self, zero_add]

private theorem sum_cubeMono_ind_smul [Fintype S] (R : Finset S) (c : Finset S → V) :
    ∑ T : Finset S, cubeMono T (ind R) • c T = ∑ T ∈ R.powerset, c T := by
  simp_rw [cubeMono_ind, ite_smul, one_smul, zero_smul, ← mem_powerset]
  rw [← sum_filter]
  congr 1
  ext T
  simp

/-- The subset transform gives the coefficients of the multilinear expansion. -/
theorem eq_sum_cubeMono_smul_cubeCoeff [Fintype S] (g : (S → F2) → V) (x : S → F2) :
    g x = ∑ R : Finset S, cubeMono R x • cubeCoeff g R := by
  obtain ⟨R, rfl⟩ := (indEquiv (S := S)).surjective x
  change g (ind R) = ∑ T : Finset S, cubeMono T (ind R) • cubeCoeff g T
  rw [sum_cubeMono_ind_smul]
  exact (sum_powerset_sum_powerset (fun T => g (ind T)) R).symm

/-- The coefficients are determined by the values on the cube. -/
theorem eq_cubeCoeff_of_eq_sum [Fintype S] {g : (S → F2) → V} (c : Finset S → V)
    (h : ∀ x, g x = ∑ R : Finset S, cubeMono R x • c R) : c = cubeCoeff g := by
  funext R
  unfold cubeCoeff
  simp_rw [h, sum_cubeMono_ind_smul]
  exact (sum_powerset_sum_powerset c R).symm

omit [Module F2 V] in
theorem cubeCoeff_univ [Fintype S] (g : (S → F2) → V) :
    cubeCoeff g univ = ∑ x, g x := by
  unfold cubeCoeff
  rw [powerset_univ]
  exact Fintype.sum_equiv indEquiv _ _ (fun _ => rfl)

omit [Module F2 V] in
theorem card_le_cubeDeg [Fintype S] {g : (S → F2) → V} {R : Finset S}
    (h : cubeCoeff g R ≠ 0) : (R.card : WithBot ℕ) ≤ cubeDeg g := by
  classical
  unfold cubeDeg
  apply le_sup (b := R)
  exact mem_filter.mpr ⟨mem_univ R, h⟩

omit [Module F2 V] in
theorem sum_eq_zero_of_cubeDeg_lt [Fintype S] {g : (S → F2) → V}
    (h : cubeDeg g < (Fintype.card S : WithBot ℕ)) : ∑ x, g x = 0 := by
  rw [← cubeCoeff_univ]
  by_contra hne
  have hle := card_le_cubeDeg hne
  rw [card_univ] at hle
  exact (not_le_of_gt h) hle

theorem sum_cubeMono_univ [Fintype S] :
    (∑ x : S → F2, cubeMono univ x) = 1 := by
  rw [← cubeCoeff_univ, cubeCoeff]
  simp_rw [cubeMono_ind, univ_subset_iff]
  rw [sum_eq_single univ]
  · simp
  · intro R _ hR
    simp [hR]
  · simp

theorem cubeCoeff_cubeMono {S : Type} [DecidableEq S] [Fintype S] (R T : Finset S) :
    cubeCoeff (cubeMono R) T = if T = R then 1 else 0 := by
  let c (U : Finset S) : F2 := if U = R then 1 else 0
  have h : ∀ x, cubeMono R x = ∑ U : Finset S, cubeMono U x • c U := by
    intro x
    simp [c, smul_eq_mul, mul_ite]
  exact (congrFun (eq_cubeCoeff_of_eq_sum c h) T).symm

end DesignPIR.Lib.BooleanCube
