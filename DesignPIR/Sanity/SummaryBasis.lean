import DesignPIR.Defs.BlockSummaryWithGenerators

/-!
Sanity checks for the basis of a block summary (`lem:block-summary`): `BlockSummaryLayout.readIn`
decodes the coordinates of a field element in the supplied basis, and a different basis decodes
the same summary string differently.
-/

namespace DesignPIR.Sanity

variable {Alphabet : Type} [Fintype Alphabet] {jStar : ℕ}

/-- A summary listing the coordinates of `x` in `basis` at the slots of `c` reads back `x`. -/
theorem readIn_of_coords (layout : BlockSummaryLayout Alphabet jStar)
    (basis : Module.Basis (Fin (stageFieldDegree jStar)) F2 (StageField jStar))
    (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar)) (x : StageField jStar)
    (h : Bits (summaryLength jStar (Fintype.card Alphabet)))
    (hx : ∀ i, h (layout (c, i)) = basis.equivFun x i) :
    layout.readIn basis h c = x := by
  unfold BlockSummaryLayout.readIn
  rw [show (fun i => h (layout (c, i))) = basis.equivFun x from funext hx]
  exact basis.equivFun.symm_apply_apply x

open Classical in
/-- The summary string with a single one, at the slot of coordinate `i₀` of `c`. -/
noncomputable def singleSlot (layout : BlockSummaryLayout Alphabet jStar)
    (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar))
    (i₀ : Fin (stageFieldDegree jStar)) : Bits (summaryLength jStar (Fintype.card Alphabet)) :=
  fun s => if s = layout (c, i₀) then 1 else 0

/-- Reading the single-slot string gives the basis vector of that slot. -/
theorem readIn_singleSlot (layout : BlockSummaryLayout Alphabet jStar)
    (basis : Module.Basis (Fin (stageFieldDegree jStar)) F2 (StageField jStar))
    (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar))
    (i₀ : Fin (stageFieldDegree jStar)) :
    layout.readIn basis (singleSlot layout c i₀) c = basis i₀ := by
  classical
  unfold BlockSummaryLayout.readIn singleSlot
  rw [Module.Basis.equivFun_symm_apply]
  rw [Finset.sum_eq_single i₀]
  · simp
  · intro i _ hi
    have : layout (c, i) ≠ layout (c, i₀) := fun h => hi (by simpa using layout.injective h)
    simp [this]
  · simp

/-- Swapping the first two vectors of a basis changes what a summary string decodes to: the
string with a single one at the first slot reads as the first basis vector in `basis` and as the
second in the swapped basis, and these differ. So `readIn` uses the supplied basis. -/
theorem readIn_depends_on_basis (layout : BlockSummaryLayout Alphabet jStar)
    (basis : Module.Basis (Fin (stageFieldDegree jStar)) F2 (StageField jStar))
    (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar)) :
    let i₀ : Fin (stageFieldDegree jStar) := ⟨0, by unfold stageFieldDegree; omega⟩
    let i₁ : Fin (stageFieldDegree jStar) := ⟨1, by unfold stageFieldDegree; omega⟩
    layout.readIn (basis.reindex (Equiv.swap i₀ i₁)) (singleSlot layout c i₀) c ≠
      layout.readIn basis (singleSlot layout c i₀) c := by
  intro i₀ i₁
  rw [readIn_singleSlot, readIn_singleSlot, Module.Basis.reindex_apply, Equiv.symm_swap,
    Equiv.swap_apply_left]
  intro h
  have := basis.injective h
  simp [i₀, i₁, Fin.ext_iff] at this

end DesignPIR.Sanity
