import DesignPIR.Defs.DepirTree

namespace DesignPIR.Lib.TreeClient

open Finset

/-- Number of subsets of `Fin N` with at most `cap` elements. -/
def maskLength (N cap : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (min N cap + 1), N.choose k

theorem maskLength_eq_card (N e cap : ℕ) :
    maskLength N (e * cap) = Fintype.card (MaskCoordinate (Fin N) e cap) := by
  classical
  let sets : Finset (Finset (Fin N)) := univ.filter fun s => s.card ≤ e * cap
  have heq : Fintype.card (MaskCoordinate (Fin N) e cap) = sets.card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl _) (by
      intro s
      simp [sets]))
  rw [heq]
  unfold maskLength
  rw [card_eq_sum_card_fiberwise (s := sets) (f := Finset.card)
      (t := range (min N (e * cap) + 1))]
  · apply sum_congr rfl
    intro k hk
    have hk' : k ≤ e * cap := (Nat.le_of_lt_succ (mem_range.mp hk)).trans (min_le_right ..)
    have hfilter : sets.filter (fun s => s.card = k) = (univ : Finset (Fin N)).powersetCard k := by
      ext s
      simp only [sets, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
      exact ⟨And.right, fun h => ⟨h ▸ hk', h⟩⟩
    rw [hfilter, card_powersetCard, card_univ, Fintype.card_fin]
  · intro s hs
    have hN : s.card ≤ N := by
      simpa using Finset.card_le_univ s
    have hcap : s.card ≤ e * cap := by simpa [sets] using hs
    exact mem_range.mpr (Nat.lt_succ_of_le (le_min hN hcap))

private def maskKey {N e cap : ℕ} (s : MaskCoordinate (Fin N) e cap) :
    ℕ ×ₗ Colex (Finset (Fin N)) :=
  toLex (s.val.card, toColex s.val)

private theorem maskKey_injective {N e cap : ℕ} :
    Function.Injective (@maskKey N e cap) := by
  intro s t h
  apply Subtype.ext
  exact (Equiv.injective toColex) (congrArg (fun a => (ofLex a).2) h)

private def maskKeys (N e cap : ℕ) : Finset (ℕ ×ₗ Colex (Finset (Fin N))) :=
  (univ : Finset (MaskCoordinate (Fin N) e cap)).map ⟨maskKey, maskKey_injective⟩

private noncomputable def maskKeyEquiv (N e cap : ℕ) :
    MaskCoordinate (Fin N) e cap ≃ maskKeys N e cap :=
  Equiv.ofBijective (fun s => ⟨maskKey s, mem_map.mpr ⟨s, mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h => maskKey_injective (congrArg Subtype.val h), fun s => by
      obtain ⟨a, _, h⟩ := mem_map.mp s.property
      exact ⟨a, Subtype.ext h⟩⟩

private theorem card_maskKey (N e cap : ℕ) :
    (maskKeys N e cap).card = maskLength N (e * cap) := by
  rw [maskKeys, card_map, card_univ, maskLength_eq_card]

/-- Order subsets first by size and then colexicographically within each size. -/
noncomputable def maskCoord (N e cap : ℕ) :
    MaskCoordinate (Fin N) e cap ≃ Fin (maskLength N (e * cap)) :=
  (maskKeyEquiv N e cap).trans ((maskKeys N e cap).orderIsoOfFin
    (card_maskKey N e cap)).symm.toEquiv

theorem maskCoord_lt_maskCoord_iff {N e cap : ℕ}
    (s t : MaskCoordinate (Fin N) e cap) :
    maskCoord N e cap s < maskCoord N e cap t ↔
      s.val.card < t.val.card ∨ s.val.card = t.val.card ∧ toColex s.val < toColex t.val := by
  let order := (maskKeys N e cap).orderIsoOfFin (card_maskKey N e cap)
  change order.symm (maskKeyEquiv N e cap s) < order.symm (maskKeyEquiv N e cap t) ↔ _
  rw [OrderIso.lt_iff_lt]
  change maskKey s < maskKey t ↔ _
  exact Prod.Lex.toLex_lt_toLex

end DesignPIR.Lib.TreeClient
