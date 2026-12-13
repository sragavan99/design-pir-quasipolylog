import DesignPIR.Lib.BooleanCube.Affine
import DesignPIR.Lib.Tasks.Padding
import DesignPIR.Lib.TreeTasks.MaskedAnswer

/-! The polynomial-selector task induced on a child by a masked answer. -/

namespace DesignPIR.Lib.TreeTasks

open Finset

variable {DB Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
  {D e j jStar : ℕ} {labels : TruncationLabels j jStar}

open Classical in
/-- Group the zero-padded arrays by the shared word and the tuple of terminal words. -/
noncomputable def groupedArrays (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) :
    ProductArrays Alphabet D I →ₗ[F2]
      ProductArrays (Fin (lagrangeWidth jStar) → Alphabet) (truncationBlocks j jStar)
        (I × TabulationPair Alphabet labels) :=
  LinearMap.pi fun kp =>
    (LinearMap.pi fun σ =>
      ∑ z ∈ univ.filter (fun z : Fin (lagrangeWidth j) → Alphabet =>
        (fun i : (labels.path kp.2.1).sharedPositions => z i) = kp.2.2 ∧
        ∀ ν, z ∘ (labels.path kp.2.1).terminalEmbedding ν = σ ν),
        LinearMap.proj z).comp
      ((Lib.Tasks.padArrayLinear hD diamond).comp (LinearMap.proj kp.1))

open Classical in
theorem groupedArrays_apply (hD : D ≤ lagrangeWidth j) (diamond : Alphabet)
    (ξ : ProductArrays Alphabet D I) (κ : I) (p : TabulationPair Alphabet labels)
    (σ : Fin (truncationBlocks j jStar) → Fin (lagrangeWidth jStar) → Alphabet) :
    groupedArrays hD diamond ξ (κ, p) σ =
      ∑ z ∈ univ.filter (fun z : Fin (lagrangeWidth j) → Alphabet =>
        (fun i : (labels.path p.1).sharedPositions => z i) = p.2 ∧
        ∀ ν, z ∘ (labels.path p.1).terminalEmbedding ν = σ ν),
        padArray hD diamond (ξ κ) z := by
  simp only [groupedArrays, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.proj_apply, Lib.Tasks.padArrayLinear, LinearMap.coe_mk, AddHom.coe_mk]

open Classical in
/-- The child uses grouped arrays, block evaluation selectors, and the parent decoding
weights. -/
noncomputable def maskedChild (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (hLabels : labels.Valid)
    (S : BlockSummaryFamily Alphabet labels) :
    PolynomialSelectorTask DB (Fin (lagrangeWidth jStar) → Alphabet)
      (MaskCoordinate X e (lagrangeQueryCap j)) (I × TabulationPair Alphabet labels)
      (O × MaskCoordinate X e j) (truncationBlocks j jStar) where
  arityPositive := by
    unfold truncationBlocks
    exact one_le_pow₀ (by decide)
  arrays := groupedArrays hD diamond ∘ task.arrays
  selectors x kp ν σ := (S kp.2 ν).evaluate
    ((S kp.2 ν).summarize
      (task.maskedTable hD diamond (lagrangeQueryDictionary j) kp.1 x)) σ
  coefficients os kp :=
    task.decodingCoefficient hD diamond os.1 kp.1 (tabulationCoordinate hLabels kp.2) os.2.val

open Classical in
/-- At the child selectors, summing over terminal words computes the bit read at the
corresponding tabulation address. -/
theorem groupedArrays_value (hD : D ≤ lagrangeWidth j) (diamond : Alphabet)
    (S : BlockSummaryFamily Alphabet labels)
    (ξ : ProductArrays Alphabet D I) (κ : I) (p : TabulationPair Alphabet labels)
    (Y : TableFamily Alphabet (lagrangeQueryDictionary j)) :
    (∑ σ : Fin (truncationBlocks j jStar) → Fin (lagrangeWidth jStar) → Alphabet,
      groupedArrays hD diamond ξ (κ, p) σ *
        ∏ ν, (S p ν).evaluate ((S p ν).summarize Y) (σ ν)) =
    tabulatedDatabase S (padArray hD diamond (ξ κ)) (tabulationReadAddress S Y p) := by
  let shared : Finset (Fin (lagrangeWidth j) → Alphabet) :=
    univ.filter (fun z => (fun i : (labels.path p.1).sharedPositions => z i) = p.2)
  let words (z : Fin (lagrangeWidth j) → Alphabet)
      (ν : Fin (truncationBlocks j jStar)) := z ∘ (labels.path p.1).terminalEmbedding ν
  let eval (σ : Fin (truncationBlocks j jStar) → Fin (lagrangeWidth jStar) → Alphabet) :=
    ∏ ν, (S p ν).evaluate ((S p ν).summarize Y) (σ ν)
  calc
    _ = ∑ σ, ∑ z ∈ shared.filter (fun z => words z = σ),
          padArray hD diamond (ξ κ) z * eval σ := by
      apply sum_congr rfl
      intro σ _
      rw [groupedArrays_apply, sum_mul]
      congr 1
      ext z
      simp only [shared, filter_filter, mem_filter, mem_univ, true_and, words, funext_iff]
    _ = ∑ σ, ∑ z ∈ shared.filter (fun z => words z = σ),
          padArray hD diamond (ξ κ) z * eval (words z) := by
      apply sum_congr rfl
      intro σ _
      apply sum_congr rfl
      intro z hz
      rw [(mem_filter.mp hz).2]
    _ = _ := sum_fiberwise_of_maps_to (g := words) (by simp) _

open Classical in
theorem maskedChild_hasSelectorDegree
    (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet)
    {data : TruncationData labels} (hLabels : labels.Valid)
    {S : BlockSummaryFamily Alphabet labels} (hS : S.Valid data) :
    (maskedChild (e := e) task hD diamond hLabels S).hasSelectorDegree (2 ^ jStar) := by
  rintro ⟨κ, p⟩ ν σ
  let L : (MaskCoordinate X e (lagrangeQueryCap j) → F2) →ₗ[F2]
      TableFamily Alphabet (lagrangeQueryDictionary j) :=
    maskedTableLinear task hD diamond (lagrangeQueryDictionary j) κ
  let g : TableFamily Alphabet (lagrangeQueryDictionary j) → F2 :=
    fun Y => (S p ν).evaluate ((S p ν).summarize Y) σ
  exact (Lib.BooleanCube.cubeDeg_affine g L.toAffineMap).trans ((hS p ν).2.2 σ)

open Classical in
theorem maskedChild_value_eq_sum_tabulated [Finite DB] [Fintype I]
    (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (hLabels : labels.Valid)
    (S : BlockSummaryFamily Alphabet labels)
    (db : DB) (query : MaskCoordinate X e (lagrangeQueryCap j) → F2)
    (o : O) (s : MaskCoordinate X e j) :
    (maskedChild task hD diamond hLabels S).value db query (o, s) =
      ∑ κ, ∑ p : TabulationPair Alphabet labels,
        task.decodingCoefficient hD diamond o κ (tabulationCoordinate hLabels p) s.val *
          tabulatedDatabase S (padArray hD diamond (task.arrays db κ))
            (tabulationReadAddress S
              (task.maskedTable hD diamond (lagrangeQueryDictionary j) κ query) p) := by
  rw [PolynomialSelectorTask.value, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro κ _
  apply sum_congr rfl
  intro p _
  apply congrArg (_ * ·)
  exact groupedArrays_value hD diamond S (task.arrays db) κ p
    (task.maskedTable hD diamond (lagrangeQueryDictionary j) κ query)

end DesignPIR.Lib.TreeTasks
