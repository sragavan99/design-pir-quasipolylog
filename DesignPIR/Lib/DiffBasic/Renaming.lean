import DesignPIR.Defs.Designs

/-! Injective renaming of the difference operator and its monomial terms (paper, “Designs and the difference operator”). -/

namespace DesignPIR.Lib.DiffBasic

open Finset

private theorem ind_image_comp {α β : Type} [DecidableEq α] [DecidableEq β]
    {e : α → β} (he : Function.Injective e) (s : Finset α) :
    ind (s.image e) ∘ e = ind s := by
  funext x
  simp [Function.comp_apply, ind, mem_image, he.eq_iff]

private theorem sum_powerset_image_comp_ind {α β : Type} [DecidableEq α] [DecidableEq β]
    {e : α → β} (he : Function.Injective e) (s : Finset α) (g : (α → F2) → F2) :
    ∑ t ∈ (s.image e).powerset, g (ind t ∘ e) = ∑ t ∈ s.powerset, g (ind t) := by
  rw [powerset_image, sum_image (image_injective he).injOn]
  simp only [ind_image_comp he]

/-- Pair the subsets that differ only on a coordinate outside the image of the substitution. -/
private theorem sum_powerset_comp_ind_eq_zero {α β : Type} [DecidableEq β]
    {e : α → β} {s : Finset β} {x : β} (hx : x ∈ s) (hxe : x ∉ Set.range e)
    (g : (α → F2) → F2) :
    ∑ t ∈ s.powerset, g (ind t ∘ e) = 0 := by
  have hind (t : Finset β) : ind (insert x t) ∘ e = ind t ∘ e := by
    funext a
    have hne : e a ≠ x := fun h => hxe ⟨a, h⟩
    simp [Function.comp_apply, ind, hne]
  rw [← insert_erase hx, sum_powerset_insert (notMem_erase _ _) (fun t => g (ind t ∘ e))]
  simp only [hind, ZModModule.add_self]

private theorem exists_image_eq_of_subset_range {α β : Type} [DecidableEq β]
    {e : α → β} (he : Function.Injective e) {s : Finset β}
    (hs : ∀ x ∈ s, x ∈ Set.range e) :
    ∃ t : Finset α, t.image e = s := by
  classical
  refine ⟨s.preimage e he.injOn, ?_⟩
  rw [image_preimage]
  exact filter_eq_self.mpr hs

variable {X Y : Type} [DecidableEq Y] {φ : X → Y}

/-- The shift of an image set is the shift of the original set evaluated at the renamed bits. -/
theorem diff_rename (hφ : Function.Injective φ) (F : MLPoly X) :
    diff (rename φ F) = rename φ (diff F) := by
  funext l y
  have hshift : (fun u => (y + shift l) (u.image φ)) =
      (fun u => y (u.image φ)) + shift (l ∘ φ) := by
    funext u
    simp only [Pi.add_apply, shift, prod_image hφ.injOn, Function.comp_apply]
  change F (l ∘ φ) (fun u => (y + shift l) (u.image φ)) + F (l ∘ φ) (fun u => y (u.image φ)) =
    F (l ∘ φ) ((fun u => y (u.image φ)) + shift (l ∘ φ)) + F (l ∘ φ) (fun u => y (u.image φ))
  rw [hshift]

variable [DecidableEq X]

private theorem coeff_rename_image (hφ : Function.Injective φ)
    (F : MLPoly X) (a : Finset X) (S : Finset (Finset X)) :
    (rename φ F).coeff (a.image φ) (S.image (image φ)) = F.coeff a S := by
  change (∑ t ∈ (a.image φ).powerset, ∑ U ∈ (S.image (image φ)).powerset,
      F (ind t ∘ φ) (ind U ∘ image φ)) = ∑ t ∈ a.powerset, ∑ U ∈ S.powerset, F (ind t) (ind U)
  rw [sum_powerset_image_comp_ind hφ a
    (fun l => ∑ U ∈ (S.image (image φ)).powerset, F l (ind U ∘ image φ))]
  exact sum_congr rfl fun t _ =>
    sum_powerset_image_comp_ind (image_injective hφ) S (F (ind t))

/-- Renaming maps precisely the monomials with nonzero coefficients to their images. -/
theorem terms_rename [Fintype X] [Fintype Y] (hφ : Function.Injective φ) (F : MLPoly X) :
    (rename φ F).terms = F.terms.image fun m => (m.1.image φ, m.2.image (image φ)) := by
  ext ⟨a, S⟩
  simp only [MLPoly.terms, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · intro hcoeff
    have ha : ∀ x ∈ a, x ∈ Set.range φ := by
      intro x hx
      by_contra hxe
      apply hcoeff
      exact sum_powerset_comp_ind_eq_zero hx hxe
        (fun l => ∑ U ∈ S.powerset, F l (ind U ∘ image φ))
    have hS : ∀ u ∈ S, u ∈ Set.range (image φ) := by
      intro u hu
      by_contra hue
      apply hcoeff
      exact sum_eq_zero fun t _ => sum_powerset_comp_ind_eq_zero hu hue (F (ind t ∘ φ))
    obtain ⟨a₀, rfl⟩ := exists_image_eq_of_subset_range hφ ha
    obtain ⟨S₀, rfl⟩ := exists_image_eq_of_subset_range (image_injective hφ) hS
    exact ⟨(a₀, S₀), coeff_rename_image hφ F a₀ S₀ ▸ hcoeff, rfl⟩
  · rintro ⟨⟨a₀, S₀⟩, hcoeff, h⟩
    cases h
    rwa [coeff_rename_image hφ]

/-- A bijection of positions preserves the design identity in both directions. -/
theorem isDesign_rename_iff [Fintype X] [Fintype Y] (e : X ≃ Y) (F : MLPoly X) :
    IsDesign (rename e F) ↔ IsDesign F := by
  have hprod (l : Y → F2) : (∏ x : X, (l ∘ e) x) = ∏ y : Y, l y :=
    Fintype.prod_equiv e (l ∘ e) l (fun _ => rfl)
  unfold IsDesign
  rw [diff_rename e.injective]
  constructor
  · intro h
    funext l y
    let l' := l ∘ e.symm
    let y' : Finset Y → F2 := fun u => y (u.image e.symm)
    have hl : l' ∘ e = l := by
      funext x
      simp [l', Function.comp_apply]
    have hy : (fun u => y' (u.image e)) = y := by
      funext u
      simp [y', image_image]
    have h' : diff F (l' ∘ e) (fun u => y' (u.image e)) = ∏ p : Y, l' p :=
      congrFun (congrFun h l') y'
    rwa [← hprod l', hl, hy] at h'
  · intro h
    funext l y
    unfold rename
    rw [h]
    exact hprod l

end DesignPIR.Lib.DiffBasic
