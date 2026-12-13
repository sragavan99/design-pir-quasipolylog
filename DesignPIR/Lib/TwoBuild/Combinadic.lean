import DesignPIR.Lib.TwoBuild.Ranking

/-! # The combinadic formula for colexicographic ranks -/

namespace DesignPIR.Lib.TwoBuild

open Finset

/-- Sets of the same size as the reference set whose greatest disagreement is the given
position, which is required to belong to the reference set. -/
private def colexFiber {w : ℕ} (s : Finset (Fin w)) (p : Fin w) : Finset (Finset (Fin w)) :=
  ((univ : Finset (Fin w)).powersetCard s.card).filter fun t =>
    p ∉ t ∧ t.filter (fun a => p < a) = s.filter (fun a => p < a)

private theorem card_colexFiber {w : ℕ} (s : Finset (Fin w)) (p : Fin w) :
    (colexFiber s p).card = p.val.choose (s.card - (s.filter (fun a => p < a)).card) := by
  let tail := s.filter (fun a => p < a)
  let leftSize := s.card - tail.card
  let small := (Iio p).powersetCard leftSize
  have apart {a : Finset (Fin w)} (ha : a ⊆ Iio p) : Disjoint a tail := by
    apply disjoint_left.2
    intro x hxa hxt
    exact (not_lt_of_gt (mem_Iio.mp (ha hxa))) (mem_filter.mp hxt).2
  have extract {a : Finset (Fin w)} (ha : a ⊆ Iio p) :
      (a ∪ tail).filter (fun x => x < p) = a := by
    ext x
    simp only [tail, mem_union, mem_filter]
    constructor
    · rintro ⟨hx | ⟨_, hp⟩, hxp⟩
      · exact hx
      · exact (hp.asymm hxp).elim
    · intro hx
      exact ⟨Or.inl hx, mem_Iio.mp (ha hx)⟩
  have hf : colexFiber s p = small.image (fun a => a ∪ tail) := by
    ext t
    constructor
    · intro ht
      obtain ⟨hsize, hp, htail⟩ := mem_filter.mp ht
      change t.filter (fun x => p < x) = tail at htail
      let a := t.filter fun x => x < p
      have hsub : a ⊆ Iio p := fun x hx => mem_Iio.mpr (mem_filter.mp hx).2
      have hunion : a ∪ tail = t := by
        rw [← htail]
        ext x
        simp only [a, mem_union, mem_filter]
        constructor
        · exact fun h => h.elim And.left And.left
        · intro hx
          have hxp : x ≠ p := fun he => hp (he ▸ hx)
          exact (lt_or_gt_of_ne hxp).elim (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩)
      have hc := card_union_of_disjoint (apart hsub)
      rw [hunion, (mem_powersetCard.mp hsize).2] at hc
      apply mem_image.mpr
      exact ⟨a, mem_powersetCard.mpr ⟨hsub, by dsimp [leftSize]; omega⟩, hunion⟩
    · intro ht
      obtain ⟨a, ha, rfl⟩ := mem_image.mp ht
      have hsub := (mem_powersetCard.mp ha).1
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_, ?_⟩
      · rw [card_union_of_disjoint (apart hsub), (mem_powersetCard.mp ha).2]
        exact Nat.sub_add_cancel (card_filter_le _ _)
      · rw [mem_union]
        rintro (h | h)
        · exact lt_irrefl _ (mem_Iio.mp (hsub h))
        · exact lt_irrefl _ (mem_filter.mp h).2
      · ext x
        simp only [mem_filter, mem_union, tail]
        constructor
        · rintro ⟨hxa | hxt, hp⟩
          · exact ((mem_Iio.mp (hsub hxa)).asymm hp).elim
          · exact hxt
        · intro hx
          exact ⟨Or.inr hx, hx.2⟩
  rw [hf, card_image_of_injOn, card_powersetCard, Fin.card_Iio]
  intro a ha b hb he
  change a ∪ tail = b ∪ tail at he
  rw [← extract (mem_powersetCard.mp ha).1, he, extract (mem_powersetCard.mp hb).1]

private theorem colexFibers_disjoint {w : ℕ} (s : Finset (Fin w)) :
    (s : Set (Fin w)).PairwiseDisjoint (colexFiber s) := by
  intro a ha b hb hab
  apply disjoint_left.2
  intro t hta htb
  obtain ⟨_, hna, hfa⟩ := mem_filter.mp hta
  obtain ⟨_, hnb, hfb⟩ := mem_filter.mp htb
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · apply hnb
    have he := mem_filter.mpr (⟨hb, hlt⟩ : b ∈ s ∧ a < b)
    rw [← hfa] at he
    exact (mem_filter.mp he).1
  · apply hna
    have he := mem_filter.mpr (⟨ha, hlt⟩ : a ∈ s ∧ b < a)
    rw [← hfb] at he
    exact (mem_filter.mp he).1

/-- The colex rank counts each possible largest disagreement separately. -/
theorem sameSizeColexRank_eq_sum {w : ℕ} (s : Finset (Fin w)) :
    sameSizeColexRank s = ∑ p ∈ s, p.val.choose (s.card - (s.filter (fun a => p < a)).card) := by
  have hf : ((univ : Finset (Fin w)).powersetCard s.card).filter (fun t => toColex t < toColex s) =
      s.biUnion (colexFiber s) := by
    ext t
    simp only [mem_filter, mem_biUnion, colexFiber, Finset.Colex.lt_iff_exists_filter_lt, mem_sdiff]
    aesop
  rw [sameSizeColexRank, hf, card_biUnion (colexFibers_disjoint s)]
  exact sum_congr rfl (fun p _ => card_colexFiber s p)

private theorem card_filter_lt_orderEmb {w : ℕ} (s : Finset (Fin w)) (i : Fin s.card) :
    (s.filter (fun p => p < s.orderEmbOfFin rfl i)).card = i.val := by
  let e := s.orderEmbOfFin rfl
  have hset : s.filter (fun p => p < e i) = (Iio i).map e.toEmbedding := by
    ext p
    simp only [mem_filter, mem_map, mem_Iio]
    constructor
    · rintro ⟨hp, hlt⟩
      let j := (s.orderIsoOfFin rfl).symm ⟨p, hp⟩
      have hval : e j = p :=
        congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply ⟨p, hp⟩)
      exact ⟨j, e.lt_iff_lt.mp (hval.symm ▸ hlt), hval⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨s.orderEmbOfFin_mem rfl j, e.strictMono hj⟩
  rw [← Fin.card_Iio i, ← card_map e.toEmbedding (s := Iio i), ← hset]

private theorem card_sub_filter_gt_orderEmb {w : ℕ} (s : Finset (Fin w)) (i : Fin s.card) :
    s.card - (s.filter (fun p => s.orderEmbOfFin rfl i < p)).card = i.val + 1 := by
  let p := s.orderEmbOfFin rfl i
  have hp : p ∈ s := s.orderEmbOfFin_mem rfl i
  have hcard := card_filter_add_card_filter_not (s := s) (fun x => p < x)
  have hset : s.filter (fun x => ¬ p < x) = insert p (s.filter (fun x => x < p)) := by
    ext x
    simp only [mem_filter, mem_insert, not_lt, le_iff_lt_or_eq]
    constructor
    · rintro ⟨hx, hlt | he⟩
      · exact Or.inr ⟨hx, hlt⟩
      · exact Or.inl he
    · rintro (rfl | ⟨hx, hlt⟩)
      · exact ⟨hp, Or.inr rfl⟩
      · exact ⟨hx, Or.inl hlt⟩
  rw [hset, card_insert_of_notMem (by simp), card_filter_lt_orderEmb] at hcard
  change s.card - (s.filter (fun x => p < x)).card = i.val + 1
  omega

/-- With the positions listed increasingly, the equal-size colex rank is the sum of their
binomial contributions. Positions are zero based, while the binomial lower index starts
at one. -/
theorem sameSizeColexRank_eq_combinadic {w : ℕ} (s : Finset (Fin w)) :
    sameSizeColexRank s = ∑ i : Fin s.card, (s.orderEmbOfFin rfl i).val.choose (i.val + 1) := by
  let e := s.orderIsoOfFin (k := s.card) rfl
  let f (p : Fin w) := p.val.choose (s.card - (s.filter (fun a => p < a)).card)
  rw [sameSizeColexRank_eq_sum]
  change ∑ p ∈ s, f p = _
  rw [← sum_coe_sort s f, ← e.toEquiv.sum_comp (fun p : s => f p.val)]
  refine sum_congr rfl (fun i _ => ?_)
  change (s.orderEmbOfFin rfl i).val.choose
    (s.card - (s.filter (fun p => s.orderEmbOfFin rfl i < p)).card) = _
  rw [card_sub_filter_gt_orderEmb]

/-- The numerical table address is a binomial size offset followed by the colex rank
and the base-alphabet word index. -/
theorem tableCoord_capped_combinadic {Alphabet : Type} [Fintype Alphabet] {w k : ℕ}
    (letterCode : Alphabet ≃ Fin (Fintype.card Alphabet))
    (x : TableCoordinate Alphabet (cappedDictionary (X := Fin w) k)) :
    (tableCoord _ letterCode x).val =
      (∑ i ∈ range x.1.val.card, w.choose i * Fintype.card Alphabet ^ i) +
        (∑ i : Fin x.1.val.card, (x.1.val.orderEmbOfFin rfl i).val.choose (i.val + 1)) *
          Fintype.card Alphabet ^ x.1.val.card +
        (wordCode letterCode x.1.val x.2).val := by
  rw [tableCoord_capped_val, sameSizeColexRank_eq_combinadic]

end DesignPIR.Lib.TwoBuild
