import DesignPIR.Defs.Schedule

/-! Finite rotation classes and their size bounds from “A schedule for any slope”. -/

namespace DesignPIR.Lib.Rotation

open Finset

private theorem rotateSet_rotateSet {m : ℕ} (s : Finset (Fin (m + 1))) (c d : Fin (m + 1)) :
    rotateSet (rotateSet s c) d = rotateSet s (c + d) := by
  simp only [rotateSet, image_image, Function.comp_def, add_assoc]

theorem rotClass_rotateSet {m : ℕ} (s : Finset (Fin (m + 1))) (c : Fin (m + 1)) :
    rotClass (rotateSet s c) = rotClass s := by
  ext t
  simp only [rotClass, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨c + d, (rotateSet_rotateSet s c d).symm⟩
  · rintro ⟨d, rfl⟩
    refine ⟨d - c, ?_⟩
    rw [rotateSet_rotateSet, add_comm c, sub_add_cancel]

private theorem exists_rotateSet_eq_of_rotClass_eq {m : ℕ} {s t : Finset (Fin (m + 1))}
    (h : rotClass t = rotClass s) : ∃ c, rotateSet s c = t := by
  have ht : t ∈ rotClass t := by
    apply mem_image.mpr
    exact ⟨0, mem_univ _, by simp only [rotateSet, add_zero, image_id']⟩
  rw [h] at ht
  obtain ⟨c, -, hc⟩ := mem_image.mp ht
  exact ⟨c, hc⟩

/-- Bound the classes of `V` by choosing a representative in each class of `U`.
Every representative supplies at most `b` classes and any choice covers `V`. -/
private theorem card_rotClasses_le_of_cover {m n b : ℕ}
    {U : Finset (Finset (Fin (m + 1)))} {V : Finset (Finset (Fin (n + 1)))}
    (candidates : Finset (Fin (m + 1)) → Finset (Finset (Finset (Fin (n + 1)))))
    (hcard : ∀ u ∈ U, (candidates u).card ≤ b)
    (hcover : ∀ v ∈ V, ∃ u ∈ U, ∀ u' ∈ U,
      rotClass u' = rotClass u → rotClass v ∈ candidates u') :
    (V.image rotClass).card ≤ b * (U.image rotClass).card := by
  classical
  let classes := U.image rotClass
  have existsRep (C : classes) : ∃ u ∈ U, rotClass u = C.val :=
    mem_image.mp C.property
  choose rep hmem hclass using existsRep
  have hsub : V.image rotClass ⊆ classes.attach.biUnion (fun C => candidates (rep C)) := by
    intro C hC
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hC
    obtain ⟨u, hu, hc⟩ := hcover v hv
    let C : classes := ⟨rotClass u, mem_image.mpr ⟨u, hu, rfl⟩⟩
    exact mem_biUnion.mpr ⟨C, mem_attach _ _, hc (rep C) (hmem C) (hclass C)⟩
  calc
    (V.image rotClass).card ≤ (classes.attach.biUnion (fun C => candidates (rep C))).card :=
      card_le_card hsub
    _ ≤ ∑ C ∈ classes.attach, (candidates (rep C)).card := card_biUnion_le
    _ ≤ ∑ _C ∈ classes.attach, b := sum_le_sum fun C _ => hcard (rep C) (hmem C)
    _ = b * classes.card := by rw [sum_const, Nat.nsmul_eq_mul, card_attach, Nat.mul_comm]

private def insertionClasses {m : ℕ} (u : Finset (Fin (m + 1))) :
    Finset (Finset (Finset (Fin (m + 1)))) :=
  insert (rotClass u) (univ.image fun p => rotClass (insert p u))

/-- Adding at most one position to each original set gives at most `m + 2` classes per
original class on the cycle of size `m + 1` (part (2) of `lem:rotation`). -/
theorem card_rotClasses_le_of_insert {m : ℕ} {U V : Finset (Finset (Fin (m + 1)))}
    (hv : ∀ v ∈ V, ∃ u ∈ U, v = u ∨ ∃ p, v = insert p u) :
    (V.image rotClass).card ≤ (m + 1 + 1) * (U.image rotClass).card := by
  apply card_rotClasses_le_of_cover insertionClasses
  · intro u _
    calc
      (insertionClasses u).card ≤ (univ.image fun p => rotClass (insert p u)).card + 1 :=
        card_insert_le _ _
      _ ≤ (univ : Finset (Fin (m + 1))).card + 1 := Nat.add_le_add_right card_image_le _
      _ = m + 1 + 1 := by rw [card_univ, Fintype.card_fin]
  · intro v hv'
    obtain ⟨u, hu, hvu⟩ := hv v hv'
    refine ⟨u, hu, ?_⟩
    intro u' _ hclass
    rcases hvu with rfl | ⟨p, rfl⟩
    · exact mem_insert.mpr (Or.inl hclass.symm)
    · obtain ⟨c, rfl⟩ := exists_rotateSet_eq_of_rotClass_eq hclass.symm
      have hi : insert p (rotateSet u' c) = rotateSet (insert (p - c) u') c := by
        simp only [rotateSet, image_insert, sub_add_cancel]
      rw [hi, rotClass_rotateSet]
      exact mem_insert_of_mem (mem_image.mpr ⟨p - c, mem_univ _, rfl⟩)

/-- Embed the original cycle into the first `w` positions of the cycle lift. -/
def embedPos {w : ℕ} : Fin w → CyclePos w :=
  Fin.castLE (by omega)

private theorem blockMap_eq_add_embedPos {w : ℕ} (p : CyclePos w) (r : Fin w) :
    blockMap w p r = embedPos r + cycAdd p 1 := by
  apply Fin.ext
  change (p.val + (r.val + 1)) % (2 * w + 1) =
    (r.val + ((p.val + 1) % (2 * w + 1))) % (2 * w + 1)
  rw [Nat.add_mod_mod]
  congr 1
  omega

theorem blockMap_injective {w : ℕ} (p : CyclePos w) : Function.Injective (blockMap w p) := by
  intro x y h
  simp only [blockMap_eq_add_embedPos] at h
  have h' : embedPos x = embedPos y := add_right_cancel h
  exact Fin.castLE_injective (by omega : w ≤ 2 * w + 1) h'

theorem image_blockMap_eq_rotateSet {w : ℕ} (p : CyclePos w) (s : Finset (Fin w)) :
    s.image (blockMap w p) = rotateSet (s.image embedPos) (cycAdd p 1) := by
  simp only [rotateSet, image_image, Function.comp_def]
  exact image_congr (fun x _ => blockMap_eq_add_embedPos p x)

private theorem image_rotateSet_neg_min {m : ℕ} (s : Finset (Fin (m + 1))) (a : Fin (m + 1))
    (ha : ∀ x ∈ s, a ≤ x) :
    (rotateSet s (-a)).image embedPos = rotateSet (s.image embedPos) (-embedPos a) := by
  simp only [rotateSet, image_image, Function.comp_def]
  apply image_congr
  intro x hx
  have hax : a ≤ x := ha x hx
  have hax' : embedPos a ≤ embedPos x := hax
  apply Fin.ext
  simp only [← sub_eq_add_neg, Fin.coe_sub_iff_le.mpr hax']
  simp only [embedPos, Fin.val_castLE, Fin.coe_sub_iff_le.mpr hax]

/-- For each possible first element of the set around the small cycle, rotate it to zero
and embed the resulting set. An empty set contributes just its own class. -/
private def embeddedClasses {m : ℕ} (s : Finset (Fin (m + 1))) :
    Finset (Finset (Finset (CyclePos (m + 1)))) :=
  if s.Nonempty then s.image (fun a => rotClass ((rotateSet s (-a)).image embedPos))
  else {rotClass (s.image embedPos)}

private theorem card_embeddedClasses_le {m : ℕ} (s : Finset (Fin (m + 1))) :
    (embeddedClasses s).card ≤ max 1 s.card := by
  by_cases hs : s.Nonempty
  · rw [embeddedClasses, ite_eq_left hs]
    exact card_image_le.trans (le_max_right 1 s.card)
  · rw [embeddedClasses, ite_eq_right hs, card_singleton]
    exact le_max_left 1 s.card

private theorem mem_embeddedClasses {m : ℕ} {s t : Finset (Fin (m + 1))}
    (hclass : rotClass t = rotClass s) : rotClass (t.image embedPos) ∈ embeddedClasses s := by
  obtain ⟨c, hc⟩ := exists_rotateSet_eq_of_rotClass_eq hclass
  by_cases hs : s.Nonempty
  · have ht : t.Nonempty := hc ▸ hs.image _
    let b := t.min' ht
    have hb : b ∈ t := min'_mem _ _
    obtain ⟨a, ha, hab⟩ := mem_image.mp (show b ∈ rotateSet s c from hc.symm ▸ hb)
    have hcenter : rotateSet t (-b) = rotateSet s (-a) := by
      rw [← hc, rotateSet_rotateSet, ← hab]
      congr 1
      abel
    rw [embeddedClasses, ite_eq_left hs]
    refine mem_image.mpr ⟨a, ha, ?_⟩
    rw [← hcenter, image_rotateSet_neg_min t b (fun _ => min'_le _ _), rotClass_rotateSet]
  · rw [embeddedClasses, ite_eq_right hs]
    have he : s = ∅ := not_nonempty_iff_eq_empty.mp hs
    have ht : t = ∅ := by rw [← hc, he, rotateSet, image_empty]
    simp only [he, ht, mem_singleton]

/-- The embeddings of one class of small sets contribute at most their size to the
large-cycle orbit count, or one class for an empty set (part (1) of `lem:rotation`). -/
theorem card_rotClasses_le_of_embed {m k : ℕ} {U : Finset (Finset (Fin (m + 1)))}
    {V : Finset (Finset (CyclePos (m + 1)))}
    (hcap : ∀ u ∈ U, u.card ≤ k)
    (hv : ∀ v ∈ V, ∃ u ∈ U, ∃ c, v = rotateSet (u.image embedPos) c) :
    (V.image rotClass).card ≤ max 1 k * (U.image rotClass).card := by
  apply card_rotClasses_le_of_cover embeddedClasses
  · intro u hu
    exact (card_embeddedClasses_le u).trans (max_le_max le_rfl (hcap u hu))
  · intro v hv'
    obtain ⟨u, hu, c, rfl⟩ := hv v hv'
    refine ⟨u, hu, ?_⟩
    intro u' _ hclass
    rw [rotClass_rotateSet]
    exact mem_embeddedClasses hclass.symm

end DesignPIR.Lib.Rotation
