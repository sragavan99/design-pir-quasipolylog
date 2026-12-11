import DesignPIR.Statements.MultiServer
import DesignPIR.Lib.DesignToPir.Coefficients
import DesignPIR.Lib.BooleanCube.Coefficients

/-! # Placing monomials and lowering their degree using a design -/

namespace DesignPIR.Lib.SServers

open Finset

/-- The positions of the original monomial represented in a placed set. -/
noncomputable def placedPreimage {w w' : ℕ} {s : Finset (Fin w)}
    (place : s ↪ Fin w') (u : Finset (Fin w')) : Finset (Fin w) :=
  (u.preimage place place.injective.injOn).map (Function.Embedding.subtype (· ∈ s))

private theorem card_placedPreimage_le {w w' : ℕ} {s : Finset (Fin w)}
    (place : s ↪ Fin w') (u : Finset (Fin w')) :
    (placedPreimage place u).card ≤ u.card := by
  rw [placedPreimage, card_map, card_preimage]
  exact card_filter_le _ _

private theorem placedPreimage_univ {w w' : ℕ} {s : Finset (Fin w)}
    (place : s ↪ Fin w') : placedPreimage place univ = s := by
  rw [placedPreimage, preimage_univ]
  ext p
  simp

private theorem cubeMono_placedVariables {w w' : ℕ} {s : Finset (Fin w)}
    (place : s ↪ Fin w') (x : Bits w) (u : Finset (Fin w')) :
    cubeMono u (placedVariables place x) = cubeMono (placedPreimage place u) x := by
  classical
  unfold cubeMono placedVariables
  rw [Finset.prod_comm, placedPreimage, Finset.prod_map]
  have hpre : u.preimage place place.injective.injOn =
      univ.filter (fun p : s => place p ∈ u) := by
    ext p
    simp
  rw [hpre, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro p _
  by_cases hp : place p ∈ u
  · rw [ite_eq_left hp, Finset.prod_eq_single (place p)]
    · rw [ite_eq_left rfl]
      rfl
    · intro q _ hq
      exact ite_eq_right (Ne.symm hq)
    · intro h
      exact (h hp).elim
  · rw [ite_eq_right hp]
    apply Finset.prod_eq_one
    intro q hq
    exact ite_eq_right (fun h : place p = q => hp (h.symm ▸ hq))

/-- The two identities of `lem:placing`: placement substitutes a monomial of no larger
degree, and commutes with table shifts at all query sets of size at most `k`. -/
theorem placing {w w' k : ℕ} {s : Finset (Fin w)} (place : s ↪ Fin w')
    (x : Bits w) (Y : RecursionTable w k) :
    (∀ u : Finset (Fin w'), cubeMono u (placedVariables place x) =
      cubeMono (placedPreimage place u) x ∧ (placedPreimage place u).card ≤ u.card) ∧
    cubeMono univ (placedVariables place x) = cubeMono s x ∧
    ∀ u : Finset (Fin w'), u.card ≤ k →
      placedEntries place (Y + monomialTable x) u =
        (placedEntries place Y + shift (placedVariables place x)) u := by
  refine ⟨fun u => ⟨cubeMono_placedVariables place x u, card_placedPreimage_le place u⟩,
    ?_, ?_⟩
  · rw [cubeMono_placedVariables, placedPreimage_univ]
  · intro u hu
    simp only [placedEntries, dite_eq_left hu, Pi.add_apply, monomialTable]
    change _ + cubeMono (placedPreimage place u) x = _ + cubeMono u (placedVariables place x)
    rw [cubeMono_placedVariables]

private theorem cubeCoeff_sum {I : Type} {w : ℕ} (S : Finset I)
    (f : I → Bits w → F2) (a : Finset (Fin w)) :
    cubeCoeff (fun x => ∑ i ∈ S, f i x) a = ∑ i ∈ S, cubeCoeff (f i) a := by
  unfold cubeCoeff
  exact Finset.sum_comm

private theorem cubeCoeff_const_mul {w : ℕ} (r : F2) (f : Bits w → F2)
    (a : Finset (Fin w)) :
    cubeCoeff (fun x => r * f x) a = r * cubeCoeff f a := by
  unfold cubeCoeff
  exact (Finset.mul_sum _ _ _).symm

private theorem cubeDeg_le_iff {w T : ℕ} {f : Bits w → F2} :
    cubeDeg f ≤ (T : WithBot ℕ) ↔ ∀ a : Finset (Fin w), T < a.card → cubeCoeff f a = 0 := by
  classical
  constructor
  · intro h a ha
    by_contra hne
    have hh := (BooleanCube.card_le_cubeDeg hne).trans h
    exact (not_le_of_gt ha) (WithBot.coe_le_coe.mp hh)
  · intro h
    apply Finset.sup_le
    intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha
    exact WithBot.coe_le_coe.mpr (le_of_not_gt (fun hn => ha (h a hn)))

theorem answer_recursion_step_linear {w w' k : ℕ} (F : MLPoly (Fin w'))
    (place : (s : BoundedSubset w w') → s.val ↪ Fin w') (Y : RecursionTable w k) :
    IsLinearMap F2 (fun c : RecursionTable w w' =>
      fun a : Finset (Fin w) => cubeCoeff (answerRecursionStep F place Y c) a) := by
  have heq (c : RecursionTable w w') (a : Finset (Fin w)) :
      cubeCoeff (answerRecursionStep F place Y c) a =
        ∑ s, c s * cubeCoeff (fun x => F (placedVariables (place s) x)
          (placedEntries (place s) Y)) a := by
    unfold answerRecursionStep
    rw [cubeCoeff_sum]
    exact Finset.sum_congr rfl (fun _ _ => cubeCoeff_const_mul _ _ _)
  constructor
  · intro c d
    funext a
    simp only [Pi.add_apply, heq, add_mul, Finset.sum_add_distrib]
  · intro c d
    funext a
    simp only [Pi.smul_apply, smul_eq_mul, heq, Finset.mul_sum, mul_assoc]

theorem answer_recursion_step_degree {w w' k T : ℕ} (F : MLPoly (Fin w'))
    (hT : F.HasAnswerCap T)
    (place : (s : BoundedSubset w w') → s.val ↪ Fin w') (Y : RecursionTable w k)
    (c : RecursionTable w w') :
    cubeDeg (answerRecursionStep F place Y c) ≤ (T : WithBot ℕ) := by
  apply cubeDeg_le_iff.mpr
  intro a ha
  unfold answerRecursionStep
  rw [cubeCoeff_sum]
  simp_rw [cubeCoeff_const_mul]
  apply Finset.sum_eq_zero
  intro s _
  suffices hz : cubeCoeff (fun x => F (placedVariables (place s) x)
      (placedEntries (place s) Y)) a = 0 by rw [hz, mul_zero]
  have heq : (fun x => F (placedVariables (place s) x) (placedEntries (place s) Y)) =
      fun x => ∑ u ∈ F.answerSets, DesignToPir.answerCoeff F u (placedEntries (place s) Y) *
        cubeMono (placedPreimage (place s) u) x := by
    funext x
    rw [← DesignToPir.sum_cubeMono_mul_answerCoeff F F.answerSets (Subset.refl _)]
    apply Finset.sum_congr rfl
    intro u _
    rw [cubeMono_placedVariables, mul_comm]
  rw [heq, cubeCoeff_sum]
  apply Finset.sum_eq_zero
  intro u hu
  have hne : a ≠ placedPreimage (place s) u := by
    intro h
    exact (not_le_of_gt ha) (h ▸ (card_placedPreimage_le (place s) u).trans (hT u hu))
  rw [cubeCoeff_const_mul, BooleanCube.cubeCoeff_cubeMono, ite_eq_right hne, mul_zero]

theorem answer_recursion_step_add {w w' k : ℕ} (F : MLPoly (Fin w')) (hF : IsDesign F)
    (hk : F.HasQueryCap k)
    (place : (s : BoundedSubset w w') → s.val ↪ Fin w')
    (Y : RecursionTable w k) (c : RecursionTable w w') (x : Bits w) :
    answerRecursionStep F place Y c x + answerRecursionStep F place (Y + monomialTable x) c x =
      ∑ s, c s * cubeMono s.val x := by
  simp only [answerRecursionStep, ← Finset.sum_add_distrib, ← mul_add]
  apply Finset.sum_congr rfl
  intro s _
  obtain ⟨_, hwhole, hshift⟩ := placing (place s) x Y
  rw [DesignToPir.eval_eq_of_eq_on_querySets F (placedVariables (place s) x)
    (fun u hu => hshift u (hk u hu))]
  rw [add_comm (F _ _), ← diff, hF, ← hwhole]
  rfl

end DesignPIR.Lib.SServers
