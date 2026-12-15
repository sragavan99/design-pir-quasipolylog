import DesignPIR.Statements.Tower
import DesignPIR.Lib.Legacy.Statements.Tower
import DesignPIR.Statements.Designs
import DesignPIR.Lib.Legacy.Statements.Designs
import DesignPIR.Lib.CycleLift.Blocks
import DesignPIR.Lib.DiffBasic.Renaming

/-! Term shape and size bounds for the lifted polynomials in the Lagrange tower. -/

namespace DesignPIR.Lib.Lagrange

open Finset

private theorem has_isolated_positions_image {X Y : Type} [DecidableEq X] [DecidableEq Y]
    {f : X → Y} (hf : Function.Injective f) {a : Finset X} {S : Finset (Finset X)}
    (h : HasIsolatedPositions a S) :
    HasIsolatedPositions (a.image f) (S.image (image f)) := by
  intro v hv
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
  obtain ⟨p, _, hp, hpa, hS⟩ := h u hu
  refine ⟨f p, hv, mem_image_of_mem f hp, ?_, ?_⟩
  · intro ha
    obtain ⟨q, hq, he⟩ := mem_image.mp ha
    exact hpa (hf he ▸ hq)
  · intro v hv' hne hmem
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hv'
    obtain ⟨q, hq, he⟩ := mem_image.mp hmem
    exact hS s hs (fun hsu => hne (congrArg (image f) hsu)) (hf he ▸ hq)

/-- Relabeling positions bijectively preserves a design, both caps, and the entire term shape. -/
theorem properties_rename_equiv {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (e : X ≃ Y) (F : MLPoly X) {k a d : ℕ}
    (hd : IsDesign F) (hq : F.HasQueryCap k) (ha : F.HasAnswerCap a)
    (hm : ∀ m ∈ F.terms, m.2.card = d ∧ HasIsolatedPositions m.1 m.2) :
    let G := rename e F
    IsDesign G ∧ G.HasQueryCap k ∧ G.HasAnswerCap a ∧
      ∀ m ∈ G.terms, m.2.card = d ∧ HasIsolatedPositions m.1 m.2 := by
  intro G
  have hterms : G.terms = F.terms.image fun m => (m.1.image e, m.2.image (image e)) :=
    DiffBasic.terms_rename e.injective F
  refine ⟨(DiffBasic.isDesign_rename_iff e F).2 hd, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨m, hGm, hum⟩ := mem_biUnion.mp hu
    rw [hterms] at hGm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hGm
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hum
    rw [card_image_of_injective _ e.injective]
    exact hq v (mem_biUnion.mpr ⟨n, hn, hv⟩)
  · intro u hu
    obtain ⟨m, hGm, rfl⟩ := mem_image.mp hu
    rw [hterms] at hGm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hGm
    rw [Prod.fst, card_image_of_injective _ e.injective]
    exact ha n.1 (mem_image_of_mem Prod.fst hn)
  · intro m hGm
    rw [hterms] at hGm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hGm
    refine ⟨?_, has_isolated_positions_image e.injective (hm n hn).2⟩
    rw [Prod.snd, card_image_of_injective _ (image_injective e.injective)]
    exact (hm n hn).1

open CycleLift

private theorem pivot_notMem_shifted_block {w : ℕ} (p : CyclePos w) {k : ℕ} (hk : k ≤ w) :
    p ∉ block (cycAdd p k) := by
  intro hp
  obtain ⟨r, hr⟩ := mem_block.mp hp
  have hrl := r.isLt
  have hadd : blockMap w (cycAdd p k) r = cycAdd p (k + r.val + 1) := by
    apply Fin.ext
    simp [blockMap, cycAdd, Nat.add_assoc]
  rw [hadd, cycAdd_eq_add _ _ (by omega)] at hr
  have he := congrArg Fin.val (add_left_cancel (hr.trans (add_zero p).symm))
  change k + r.val + 1 = 0 at he
  omega

private theorem pivot_notMem_own_block {w : ℕ} (p : CyclePos w) : p ∉ block p := by
  have hp : cycAdd p 0 = p := by
    apply Fin.ext
    simpa [cycAdd] using Nat.mod_eq_of_lt p.isLt
  simpa only [hp] using pivot_notMem_shifted_block p (Nat.zero_le w)

private theorem properties_block_copy {w d : ℕ} (F : MLPoly (Fin w))
    (hm : ∀ m ∈ F.terms, m.2.card = d ∧ HasIsolatedPositions m.1 m.2) (p : CyclePos w)
    (m : Finset (CyclePos w) × Finset (Finset (CyclePos w))) (h : m ∈ (blockCopy p F).terms) :
    m.2.card = d ∧ HasIsolatedPositions m.1 m.2 ∧
    m.1 ⊆ block p ∧ ∀ u ∈ m.2, u ⊆ block p := by
  change m ∈ (rename (blockMap w p) F).terms at h
  rw [DiffBasic.terms_rename (blockMap_injective p) F] at h
  obtain ⟨n, hn, rfl⟩ := mem_image.mp h
  have hsubset (s : Finset (Fin w)) : s.image (blockMap w p) ⊆ block p :=
    image_subset_image (subset_univ s)
  refine ⟨?_, has_isolated_positions_image (blockMap_injective p) (hm n hn).2, hsubset _, ?_⟩
  · rw [Prod.snd, card_image_of_injective _ (image_injective (blockMap_injective p))]
    exact (hm n hn).1
  · intro u hu
    obtain ⟨v, _, rfl⟩ := mem_image.mp hu
    exact hsubset v

private theorem is_isolated_position_insert_union {X : Type} [DecidableEq X]
    {a b A B : Finset X} {S T : Finset (Finset X)} {u : Finset X} {p o : X}
    (h : IsIsolatedPosition a S u o) (hu : u ⊆ A) (hb : b ⊆ B) (ht : ∀ v ∈ T, v ⊆ B)
    (hp : p ∉ A) (hd : Disjoint A B) :
    IsIsolatedPosition (insert p (a ∪ b)) (S ∪ T) u o := by
  obtain ⟨hus, hou, hoa, hS⟩ := h
  have hoA := hu hou
  have hoB : o ∉ B := fun hmem => disjoint_left.mp hd hoA hmem
  refine ⟨mem_union_left _ hus, hou, ?_, ?_⟩
  · intro ho
    rcases mem_insert.mp ho with rfl | ho
    · exact hp hoA
    · rcases mem_union.mp ho with ho | ho
      · exact hoa ho
      · exact hoB (hb ho)
  · intro v hv hne ho
    rcases mem_union.mp hv with hv | hv
    · exact hS v hv hne ho
    · exact hoB (ht v hv ho)

private theorem empty_notMem_querySets {X : Type} [Fintype X] [DecidableEq X] (F : MLPoly X)
    (hF : ∀ m ∈ F.terms, HasIsolatedPositions m.1 m.2) : ∅ ∉ F.querySets := by
  intro h
  obtain ⟨m, hm, hempty⟩ := mem_biUnion.mp h
  obtain ⟨p, _, hp, _⟩ := hF m hm ∅ hempty
  exact notMem_empty p hp

/-- The lift doubles the exact number of entries. Each isolated position in either block
stays outside the pivot, the opposite block and the other query sets in its own block. -/
theorem properties_cycle_lift (hLift : Statements.lem_cycle_lift) {w j k : ℕ}
    (F : MLPoly (Fin w)) (hd : IsDesign F) (hq : F.HasQueryCap k) (ha : F.HasAnswerCap j)
    (hm : ∀ m ∈ F.terms, m.2.card = 2 ^ j ∧ HasIsolatedPositions m.1 m.2) :
    IsDesign (lift F) ∧ (lift F).HasQueryCap k ∧ (lift F).HasAnswerCap (2 * j + 1) ∧
      ∀ m ∈ (lift F).terms, m.2.card = 2 ^ (j + 1) ∧ HasIsolatedPositions m.1 m.2 := by
  obtain ⟨hd', hq', ha', _, hterms, hcard⟩ :=
    hLift w F k j (2 ^ j) hd hq ha (fun m hm' => (hm m hm').1.le)
  have hEmpty := empty_notMem_querySets F (fun m hm' => (hm m hm').2)
  refine ⟨hd', hq', ha', ?_⟩
  intro m hm'
  obtain ⟨p, μ, hμ, ν, hν, rfl⟩ := hterms m hm'
  obtain ⟨hμcard, hμi, hμa, hμq⟩ := properties_block_copy F hm p μ hμ
  obtain ⟨hνcard, hνi, hνa, hνq⟩ := properties_block_copy F hm (cycAdd p w) ν hν
  refine ⟨?_, ?_⟩
  · rw [Prod.snd, hcard hEmpty p μ hμ ν hν, hμcard, hνcard, pow_succ, mul_two]
  · intro u hu
    rcases mem_union.mp hu with hu | hu
    · obtain ⟨o, ho⟩ := hμi u hu
      exact ⟨o, is_isolated_position_insert_union ho (hμq u hu) hνa hνq
        (pivot_notMem_own_block p) (disjoint_blocks p)⟩
    · obtain ⟨o, ho⟩ := hνi u hu
      refine ⟨o, ?_⟩
      simpa only [Prod.fst, Prod.snd, union_comm ν.1 μ.1, union_comm ν.2 μ.2]
        using is_isolated_position_insert_union ho (hνq u hu) hμa hμq
          (pivot_notMem_shifted_block p le_rfl) (disjoint_blocks p).symm

end DesignPIR.Lib.Lagrange
