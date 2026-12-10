import DesignPIR.Lib.RowPoly.Data

/-! Complete flags and the direction of a split in “Interpolation identities from flags”. -/

namespace DesignPIR.Lib.RowPoly

open Finset

variable {V I : Type} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]

lemma DualFlag.subspace_zero (flag : DualFlag V) : flag.subspace 0 = ⊥ :=
  Submodule.finrank_eq_zero.mp (by simpa using flag.finrank_subspace 0)

lemma DualFlag.subspace_eq_top (flag : DualFlag V) {j : ℕ}
    (hj : Module.finrank F2 V ≤ j) : flag.subspace j = ⊤ := by
  by_contra h
  have hlt := Submodule.finrank_lt h
  rw [flag.finrank_subspace, min_eq_right hj, Subspace.dual_finrank_eq] at hlt
  exact (lt_irrefl _ hlt)

lemma outsideCount_eq_zero_of_finrank_le [Fintype I] (flag : DualFlag V)
    (σ : I → Dual V) {j : ℕ} (hj : Module.finrank F2 V ≤ j) :
    outsideCount flag j σ = 0 := by
  classical
  simp [outsideCount, flag.subspace_eq_top hj]

lemma outsideCount_antitone [Fintype I] (flag : DualFlag V) (σ : I → Dual V) :
    Antitone fun j => outsideCount flag j σ := by
  classical
  intro j l hjl
  apply card_le_card
  intro i hi
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  exact fun hj => hi (flag.monotone_subspace hjl hj)

private noncomputable def DualFlag.ofBasis
    (b : Module.Basis (Fin (Module.finrank F2 V)) F2 (Dual V)) : DualFlag V where
  subspace j := Submodule.span F2 (Set.range fun i : Fin (min j (Module.finrank F2 V)) =>
    b (Fin.castLE (min_le_right _ _) i))
  monotone_subspace := by
    intro j l hjl
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨Fin.castLE (min_le_min_right _ hjl) i, rfl⟩
  finrank_subspace j := by
    simpa only [Fintype.card_fin, Function.comp_def] using
      finrank_span_eq_card (b.linearIndependent.comp _ (Fin.castLE_injective (min_le_right j _)))

/-- Start a flag with a prescribed nonzero form, as in `cor:hd-exists`. -/
lemma exists_flag_mem_one (e : V) (φ : Dual V) (hφ : φ e = 1) :
    ∃ flag : DualFlag V, φ ∈ flag.subspace 1 := by
  classical
  have heval : Module.Dual.eval F2 V e φ ≠ 0 := by
    change φ e ≠ 0
    rw [hφ]
    exact one_ne_zero
  obtain ⟨S, b, i, hi, _⟩ := exists_basis_of_pairing_ne_zero heval
  let _ : Finite S := Module.Finite.finite_basis b
  let _ : Fintype S := Fintype.ofFinite S
  have hcard : Fintype.card S = Module.finrank F2 V :=
    (Module.finrank_eq_card_basis b).symm.trans Subspace.dual_finrank_eq
  let f := Fintype.equivFinOfCardEq hcard
  have hdim : 0 < Module.finrank F2 V := Nat.zero_lt_of_lt (f i).isLt
  let zero : Fin (Module.finrank F2 V) := ⟨0, hdim⟩
  let g := f.trans (Equiv.swap (f i) zero)
  have hgi : g i = zero := by simp [g]
  refine ⟨DualFlag.ofBasis (b.reindex g), Submodule.subset_span ?_⟩
  have hmin : 0 < min 1 (Module.finrank F2 V) := lt_min (by decide) hdim
  refine ⟨⟨0, hmin⟩, ?_⟩
  change (b.reindex g) zero = φ
  rw [Module.Basis.reindex_apply]
  rw [← hgi, Equiv.symm_apply_apply, ← hi]

private lemma f2_zero_or_one : ∀ a : F2, a = 0 ∨ a = 1 := by decide

lemma f2_eq_one_of_ne_zero {a : F2} (ha : a ≠ 0) : a = 1 :=
  (f2_zero_or_one a).resolve_left ha

/-- Choose the new direction and perturbing form of `lem:split-direction`. -/
lemma exists_split_direction [Fintype I] (flag : DualFlag V) (σ : I → Dual V)
    (w : V) {p : ℕ} (hp : p < Module.finrank F2 V)
    (hc : outsideCount flag p σ < hammingWeight fun i => σ i w) :
    ∃ (v : V) (μ : Dual V), μ ∈ flag.subspace (p + 1) ∧ μ v = 1 ∧ μ w = 0 ∧
      ∀ η ∈ flag.subspace p, η v = 0 := by
  classical
  have hlt : flag.subspace p < flag.subspace (p + 1) := by
    apply Submodule.lt_of_le_of_finrank_lt_finrank (flag.monotone_subspace (Nat.le_succ p))
    rw [flag.finrank_subspace, flag.finrank_subspace, min_eq_left hp.le,
      min_eq_left (Nat.succ_le_of_lt hp)]
    exact Nat.lt_succ_self _
  obtain ⟨η, hηnext, hη⟩ := IsConcreteLE.not_le_iff_exists.mp (not_le_of_gt hlt)
  obtain ⟨eval, hevalη, heval⟩ := Submodule.exists_le_ker_of_notMem hη
  let v := (Module.evalEquiv F2 V).symm eval
  have hv (ρ : Dual V) : ρ v = eval ρ := Module.apply_evalEquiv_symm_apply F2 V ρ eval
  have hvη : η v = 1 := f2_eq_one_of_ne_zero (by rwa [hv])
  have hvzero (ρ : Dual V) (hρ : ρ ∈ flag.subspace p) : ρ v = 0 := by
    rw [hv]
    exact heval hρ
  obtain ⟨i, hiw, hip⟩ : ∃ i, σ i w = 1 ∧ σ i ∈ flag.subspace p := by
    by_contra! h
    apply (not_le_of_gt hc)
    apply card_le_card
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact h i (f2_eq_one_of_ne_zero hi)
  by_cases hηw : η w = 0
  · exact ⟨v, η, hηnext, hvη, hηw, hvzero⟩
  · refine ⟨v, η + σ i, (flag.subspace (p + 1)).add_mem hηnext
      (flag.monotone_subspace (Nat.le_succ p) hip), ?_, ?_, hvzero⟩
    · simp only [LinearMap.add_apply, hvη, hvzero _ hip, add_zero]
    · simp only [LinearMap.add_apply, f2_eq_one_of_ne_zero hηw, hiw]
      decide

end DesignPIR.Lib.RowPoly
