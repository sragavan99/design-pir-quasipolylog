import DesignPIR.Lib.Rotation.Classes
import DesignPIR.Proofs.lem_boolean_cube
import DesignPIR.Proofs.lem_cycle_lift

/-! Query sets that survive a cycle lift come from the rotated block copies. -/

namespace DesignPIR.Lib.Rotation

open Finset

private theorem terms_rename {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {φ : X → Y} (hφ : Function.Injective φ) (F : MLPoly X) :
    (rename φ F).terms = F.terms.image (fun m => (m.1.image φ, m.2.image (Finset.image φ))) := by
  let renameTerm (m : Finset X × Finset (Finset X)) :=
    (m.1.image φ, m.2.image (Finset.image φ))
  have hinj : Function.Injective renameTerm := by
    intro a b h
    exact Prod.ext (image_injective hφ (congrArg Prod.fst h))
      (image_injective (image_injective hφ) (congrArg Prod.snd h))
  have hF := (lem_boolean_cube.2.2 X F).1
  refine (lem_boolean_cube.2.2 Y (rename φ F)).2 (F.terms.image renameTerm) ?_
  funext l y
  change F (l ∘ φ) (fun u => y (u.image φ)) =
    ∑ m ∈ F.terms.image renameTerm, monomial m.1 m.2 l y
  calc
    _ = ∑ m ∈ F.terms, monomial m.1 m.2 (l ∘ φ) (fun u => y (u.image φ)) :=
      congrFun (congrFun hF _) _
    _ = ∑ m ∈ F.terms, monomial (renameTerm m).1 (renameTerm m).2 l y := by
      apply sum_congr rfl
      intro m _
      simp only [monomial, renameTerm, prod_image hφ.injOn, prod_image (image_injective hφ).injOn,
        Function.comp_def]
    _ = _ := (sum_image (s := F.terms) (f := fun m => monomial m.1 m.2 l y) hinj.injOn).symm

private theorem exists_query_rotateSet_of_mem_blockCopy {w : ℕ} {F : MLPoly (Fin w)}
    {p : CyclePos w} {m : Finset (CyclePos w) × Finset (Finset (CyclePos w))}
    (hm : m ∈ (blockCopy p F).terms) {v : Finset (CyclePos w)} (hv : v ∈ m.2) :
    ∃ u ∈ F.querySets, ∃ c, v = rotateSet (u.image embedPos) c := by
  change m ∈ (rename (blockMap w p) F).terms at hm
  rw [terms_rename (blockMap_injective p)] at hm
  obtain ⟨m₀, hm₀, rfl⟩ := mem_image.mp hm
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
  exact ⟨u, mem_biUnion.mpr ⟨m₀, hm₀, hu⟩, cycAdd p 1, image_blockMap_eq_rotateSet p u⟩

private theorem exists_query_rotateSet_of_mem_lift {w k : ℕ} {F : MLPoly (Fin w)}
    (hF : IsDesign F) (hcap : F.HasQueryCap k) {v : Finset (CyclePos w)} (hv : v ∈ (lift F).querySets) :
    ∃ u ∈ F.querySets, ∃ c, v = rotateSet (u.image embedPos) c := by
  have hanswer : F.HasAnswerCap w := by
    intro a _
    simpa only [Fintype.card_fin] using a.card_le_univ
  have hdegree : F.HasTableDegree (Fintype.card (Finset (Fin w))) := fun m _ => m.2.card_le_univ
  obtain ⟨_, _, _, _, hterms, _⟩ := lem_cycle_lift w F k _ _ hF hcap hanswer hdegree
  obtain ⟨m, hm, hvm⟩ := mem_biUnion.mp hv
  obtain ⟨_, μ, hμ, μ', hμ', rfl⟩ := hterms m hm
  rcases mem_union.mp hvm with h | h
  · exact exists_query_rotateSet_of_mem_blockCopy hμ h
  · exact exists_query_rotateSet_of_mem_blockCopy hμ' h

/-- A cycle lift multiplies the number of rotation classes by at most the query cap,
with a factor of one for the empty-set case. -/
theorem rot_lift_le {m k : ℕ} {F : MLPoly (Fin (m + 1))}
    (hF : IsDesign F) (hcap : F.HasQueryCap k) : rot (lift F) ≤ max 1 k * rot F :=
  card_rotClasses_le_of_embed hcap (fun _ => exists_query_rotateSet_of_mem_lift hF hcap)

end DesignPIR.Lib.Rotation
