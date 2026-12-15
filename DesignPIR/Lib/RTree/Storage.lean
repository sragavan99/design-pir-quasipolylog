import DesignPIR.Defs.MaskedTreeWithGenerators

/-! Reading a leaf's table at its offset in the common stored string. -/

namespace DesignPIR.Lib.RTree

open Finset

/-- Selecting a global address recovers the bit in that leaf's table. -/
theorem concatenate_at_address {n s : ℕ} (L : LeafTableLayout n s) (x : Bits n)
    (b : Fin s) (i : Fin (L.length b)) : L.concatenate x (L.address b i) = L.table b x i := by
  unfold LeafTableLayout.concatenate LeafTableLayout.address
  rw [Equiv.symm_apply_apply]

/-- Reading a leaf address from the concatenation gives the leaf's tabulated bit. -/
theorem readLeafAddress {n s : ℕ} {P : CommonPreprocessedPIRScheme n s}
    {L : LeafTableLayout n s} {h : P.dlen = L.storageLength}
    (stored : ∀ db, P.prep db = L.concatenate db ∘ Fin.cast h)
    (b : Fin s) (db : Bits n) (i : Fin (L.length b)) :
    P.prep db (Fin.cast h.symm (L.address b i)) = L.table b db i := by
  rw [stored db]
  simpa only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]
    using concatenate_at_address L db b i

/-- A local set of possibly nonzero bits gives a set of the same size in the common string. -/
theorem transportLeafSupport {n s : ℕ} {P : CommonPreprocessedPIRScheme n s}
    {L : LeafTableLayout n s} {h : P.dlen = L.storageLength}
    (stored : ∀ db, P.prep db = L.concatenate db ∘ Fin.cast h)
    (b : Fin s) (S : Finset (Fin (L.length b))) (bound : ℕ) (hcard : S.card ≤ bound)
    (hzero : ∀ db i, i ∉ S → L.table b db i = 0) : P.LeafSupportBound L h b bound := by
  classical
  let address := fun i : Fin (L.length b) => Fin.cast h.symm (L.address b i)
  have hinj : Function.Injective address := by
    intro i k hik
    have haddr : L.address b i = L.address b k := Fin.cast_injective h.symm hik
    have hpair : (⟨b, i⟩ : Σ b, Fin (L.length b)) = ⟨b, k⟩ :=
      finSigmaFinEquiv.injective haddr
    exact eq_of_heq (Sigma.mk.inj_iff.mp hpair).2
  refine ⟨S.image address, image_subset_image (subset_univ S), ?_, ?_⟩
  · simpa only [card_image_of_injective _ hinj] using hcard
  · intro db i hi
    rw [readLeafAddress stored]
    exact hzero db i fun hin => hi (mem_image_of_mem address hin)

end DesignPIR.Lib.RTree
