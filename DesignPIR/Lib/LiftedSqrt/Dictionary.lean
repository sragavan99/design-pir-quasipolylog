import DesignPIR.Lib.LiftedSqrt.Iteration
import DesignPIR.Lib.CycleLift.Terms
import DesignPIR.Lib.DiffBasic.Renaming

/-! Query and answer dictionary bounds for one lift and for its iteration. -/

namespace DesignPIR.Lib.LiftedSqrt

open Finset

private theorem querySets_rename {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (F : MLPoly X) {f : X → Y} (hf : Function.Injective f) :
    (rename f F).querySets = F.querySets.image (image f) := by
  simp only [MLPoly.querySets, DiffBasic.terms_rename hf, image_biUnion, biUnion_image]

private theorem answerSets_rename {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (F : MLPoly X) {f : X → Y} (hf : Function.Injective f) :
    (rename f F).answerSets = F.answerSets.image (image f) := by
  simp only [MLPoly.answerSets, DiffBasic.terms_rename hf, image_image, Function.comp_def]

private theorem card_querySets_lift {w : ℕ} (F : MLPoly (Fin w)) :
    (lift F).querySets.card ≤ (2 * w + 1) * F.querySets.card := by
  let source := (univ : Finset (CyclePos w)) ×ˢ F.querySets
  let copies : CyclePos w × Finset (Fin w) → Finset (CyclePos w) :=
    fun (p, u) => u.image (blockMap w p)
  have hmem (p : CyclePos w) (u : Finset (CyclePos w))
      (hu : u ∈ (blockCopy p F).querySets) : u ∈ source.image copies := by
    rw [blockCopy, querySets_rename F (CycleLift.blockMap_injective p)] at hu
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hu
    exact mem_image.mpr ⟨(p, v), mem_product.mpr ⟨mem_univ _, hv⟩, rfl⟩
  have hsub : (lift F).querySets ⊆ source.image copies := by
    intro u hu
    obtain ⟨m, hm, hum⟩ := mem_biUnion.mp hu
    obtain ⟨p, μ, hμ, μ', hμ', rfl⟩ := CycleLift.mem_terms_lift F m hm
    rcases mem_union.mp hum with hu | hu
    · exact hmem p u (mem_biUnion.mpr ⟨μ, hμ, hu⟩)
    · exact hmem (cycAdd p w) u (mem_biUnion.mpr ⟨μ', hμ', hu⟩)
  calc
    _ ≤ (source.image copies).card := card_le_card hsub
    _ ≤ source.card := card_image_le
    _ = _ := by simp [source]

private theorem card_answerSets_lift {w : ℕ} (F : MLPoly (Fin w)) :
    (lift F).answerSets.card ≤ (2 * w + 1) * F.answerSets.card ^ 2 := by
  let source := (univ : Finset (CyclePos w)) ×ˢ (F.answerSets ×ˢ F.answerSets)
  let combine : CyclePos w × Finset (Fin w) × Finset (Fin w) → Finset (CyclePos w) :=
    fun (p, a, a') => insert p (a.image (blockMap w p) ∪ a'.image (blockMap w (cycAdd p w)))
  have hpre (p : CyclePos w) (μ : Finset (CyclePos w) × Finset (Finset (CyclePos w)))
      (hμ : μ ∈ (blockCopy p F).terms) :
      ∃ a ∈ F.answerSets, a.image (blockMap w p) = μ.1 := by
    have ha : μ.1 ∈ (blockCopy p F).answerSets := mem_image_of_mem Prod.fst hμ
    rw [blockCopy, answerSets_rename F (CycleLift.blockMap_injective p)] at ha
    exact mem_image.mp ha
  have hsub : (lift F).answerSets ⊆ source.image combine := by
    intro a ha
    obtain ⟨m, hm, rfl⟩ := mem_image.mp ha
    obtain ⟨p, μ, hμ, μ', hμ', rfl⟩ := CycleLift.mem_terms_lift F m hm
    obtain ⟨v, hv, hvμ⟩ := hpre p μ hμ
    obtain ⟨v', hv', hvμ'⟩ := hpre (cycAdd p w) μ' hμ'
    exact mem_image.mpr ⟨(p, v, v'), by simp [source, hv, hv'], by simp [combine, hvμ, hvμ']⟩
  calc
    _ ≤ (source.image combine).card := card_le_card hsub
    _ ≤ source.card := card_image_le
    _ = _ := by simp [source, pow_two]

private theorem dictionary_cards_rename_finCast {w w' : ℕ} (h : w = w') (F : MLPoly (Fin w)) :
    (rename (Fin.cast h) F).querySets.card = F.querySets.card ∧
      (rename (Fin.cast h) F).answerSets.card = F.answerSets.card := by
  subst w'
  simp only [rename_finCast_self, and_self]

/-- In the answer recurrence the factor `4d` absorbs the pivot count at the next
level. The query recurrence uses the largest width as a bound at every level. -/
theorem card_dictionaries_iteratedLift {w : ℕ} (F : MLPoly (Fin w))
    (hq : F.querySets.card ≤ 1) (ha : F.answerSets.card ≤ 1) (ℓ : ℕ) :
    let d : ℕ := 2 ^ ℓ
    let G := iteratedLift F ℓ
    G.querySets.card ≤ (d * (w + 1)) ^ ℓ ∧ G.answerSets.card ≤ 4 ^ d * (w + 1) ^ (d - 1) := by
  suffices h :
      (iteratedLift F ℓ).querySets.card ≤ (2 ^ ℓ * (w + 1)) ^ ℓ ∧
      (iteratedLift F ℓ).answerSets.card * (4 * 2 ^ ℓ) ≤ 4 ^ (2 ^ ℓ) * (w + 1) ^ (2 ^ ℓ - 1) by
    refine ⟨h.1, ?_⟩
    exact (Nat.le_mul_of_pos_right _ (by positivity)).trans h.2
  induction ℓ with
  | zero =>
    rw [iteratedLift, (dictionary_cards_rename_finCast _ F).1, (dictionary_cards_rename_finCast _ F).2]
    exact ⟨hq, by simpa only [pow_zero, pow_one, Nat.reduceSub, mul_one] using
      Nat.mul_le_mul_right 4 ha⟩
  | succ ℓ ih =>
    let d : ℕ := 2 ^ ℓ
    let G := iteratedLift F ℓ
    have hd : 0 < d := by dsimp [d]; positivity
    have hwpos : 0 < (w + 1) * d := by positivity
    have hw : 2 * ((w + 1) * d - 1) + 1 ≤ (2 * d) * (w + 1) := by
      rw [show (2 * d) * (w + 1) = 2 * ((w + 1) * d) by ring]
      omega
    have hp : (2 : ℕ) ^ (ℓ + 1) = 2 * d := pow_succ' 2 ℓ
    change G.querySets.card ≤ (d * (w + 1)) ^ ℓ ∧
      G.answerSets.card * (4 * d) ≤ 4 ^ d * (w + 1) ^ (d - 1) at ih
    rw [iteratedLift, (dictionary_cards_rename_finCast _ (lift G)).1,
      (dictionary_cards_rename_finCast _ (lift G)).2, hp]
    constructor
    · calc
        _ ≤ (2 * ((w + 1) * d - 1) + 1) * G.querySets.card := card_querySets_lift G
        _ ≤ ((2 * d) * (w + 1)) * (((2 * d) * (w + 1)) ^ ℓ) := by
          apply Nat.mul_le_mul hw (ih.1.trans ?_)
          apply Nat.pow_le_pow_left _ ℓ
          exact Nat.mul_le_mul_right _ (by omega)
        _ = _ := (pow_succ' _ _).symm
    · have he : 2 * d - 1 = (d - 1) + (d - 1) + 1 := by omega
      calc
        _ ≤ ((2 * d) * (w + 1)) * G.answerSets.card ^ 2 * (4 * (2 * d)) :=
          Nat.mul_le_mul_right _ ((card_answerSets_lift G).trans (Nat.mul_le_mul_right _ hw))
        _ = (w + 1) * (G.answerSets.card * (4 * d)) ^ 2 := by ring
        _ ≤ (w + 1) * (4 ^ d * (w + 1) ^ (d - 1)) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ih.2 _)
        _ = _ := by
          rw [show (4 : ℕ) ^ (2 * d) = (4 ^ d) ^ 2 by rw [Nat.mul_comm 2 d, pow_mul],
            he, pow_succ, pow_add]
          ring

end DesignPIR.Lib.LiftedSqrt
