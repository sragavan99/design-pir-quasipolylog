import DesignPIR.Defs.DepirTree

/-! The common masked answer as a weighted sum of its tabulated bits. -/

namespace DesignPIR.Lib.TreeTasks

open Finset

variable {DB Alphabet X I O : Type} [Fintype X] [DecidableEq X]
  [DecidableEq Alphabet] {D w e k : ℕ}

/-- The padded shift table is linear in the mask coordinates. -/
def maskedTableLinear (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ w) (diamond : Alphabet) (U : Finset (Finset (Fin w))) (κ : I) :
    (MaskCoordinate X e k → F2) →ₗ[F2] TableFamily Alphabet U where
  toFun := task.maskedTable hD diamond U κ
  map_add' x y := by
    funext u
    simp only [PolynomialSelectorTask.maskedTable, Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' a x := by
    funext u
    simp only [PolynomialSelectorTask.maskedTable, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, mul_sum, mul_assoc]

variable [Fintype Alphabet] [Fintype I] {j jStar : ℕ}
  {labels : TruncationLabels j jStar}

/-- The masked answer expands to one weighted tabulated bit per component and pair. -/
theorem maskedAnswer_eq_sum_tabulated
    (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (hLabels : labels.Valid)
    (S : BlockSummaryFamily Alphabet labels)
    (answer : DB → (MaskCoordinate X e (lagrangeQueryCap j) → F2) →
      (O × MaskCoordinate X e j → F2))
    (hAnswer : task.isMaskedAnswer (lagrangeTower j) hD diamond
      (lagrangeQueryDictionary j) (lagrangeAnswerDictionary j) answer)
    (hTab : ∀ ξ (Y : TableFamily Alphabet (lagrangeQueryDictionary j))
        (c : TableCoordinate Alphabet (lagrangeAnswerDictionary j)),
      designAnswer (lagrangeTower j) ξ Y c =
        ∑ p ∈ univ.filter (fun p => tabulationCoordinate hLabels p = c),
          tabulatedDatabase S ξ (tabulationReadAddress S Y p))
    (db : DB) (query : MaskCoordinate X e (lagrangeQueryCap j) → F2)
    (o : O) (s : MaskCoordinate X e j) :
    answer db query (o, s) = ∑ κ, ∑ p : TabulationPair Alphabet labels,
      task.decodingCoefficient hD diamond o κ (tabulationCoordinate hLabels p) s.val *
        tabulatedDatabase S (padArray hD diamond (task.arrays db κ))
          (tabulationReadAddress S
            (task.maskedTable hD diamond (lagrangeQueryDictionary j) κ query) p) := by
  classical
  rw [hAnswer db query o s]
  apply sum_congr rfl
  intro κ _
  let bit : TabulationPair Alphabet labels → F2 := fun p =>
    tabulatedDatabase S (padArray hD diamond (task.arrays db κ))
      (tabulationReadAddress S
        (task.maskedTable hD diamond (lagrangeQueryDictionary j) κ query) p)
  let weight : TableCoordinate Alphabet (lagrangeAnswerDictionary j) → F2 :=
    fun a => task.decodingCoefficient hD diamond o κ a s.val
  calc
    _ = ∑ a, ∑ p ∈ univ.filter (fun p => tabulationCoordinate hLabels p = a),
        weight a * bit p := by
      apply sum_congr rfl
      intro a _
      rw [hTab, mul_sum]
    _ = ∑ a, ∑ p ∈ univ.filter (fun p => tabulationCoordinate hLabels p = a),
        weight (tabulationCoordinate hLabels p) * bit p := by
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro p hp
      rw [(mem_filter.mp hp).2]
    _ = _ := sum_fiberwise_of_maps_to (g := tabulationCoordinate hLabels) (by simp) _

end DesignPIR.Lib.TreeTasks
