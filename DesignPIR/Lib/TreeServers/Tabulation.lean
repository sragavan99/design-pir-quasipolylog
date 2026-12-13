import DesignPIR.Defs.TimeTables

/-! The input tables for one padded region of a tabulated server. -/

namespace DesignPIR.Lib.TreeServers

open Finset

/-- The tuple of terminal words of a padded record, in block order. -/
def terminalRecord {Alphabet : Type} {j jStar : ℕ} (path : TruncationPath j jStar)
    (z : Fin (lagrangeWidth j) → Alphabet) :
    Fin (truncationBlocks j jStar) → Fin (lagrangeWidth jStar) → Alphabet :=
  fun ν => z ∘ path.terminalEmbedding ν

/-- A record is determined by its shared word and its terminal words. -/
theorem record_eq_of_shared_terminal_eq {Alphabet : Type} {j jStar : ℕ}
    {path : TruncationPath j jStar} (hpath : path.Valid) {z z' : Fin (lagrangeWidth j) → Alphabet}
    (hshared : (fun p : path.sharedPositions => z p) = fun p : path.sharedPositions => z' p)
    (hterminal : terminalRecord path z = terminalRecord path z') : z = z' := by
  funext i
  have hi : i ∈ path.sharedPositions ∪ univ.biUnion path.terminalBlock := by
    rw [hpath.cover]
    exact mem_univ _
  rcases mem_union.1 hi with hi | hi
  · exact congrFun hshared ⟨i, hi⟩
  · obtain ⟨ν, -, hν⟩ := mem_biUnion.1 hi
    obtain ⟨p, -, rfl⟩ := mem_map.1 hν
    exact congrFun (congrFun hterminal ν) p

/-- The array input to a region's tabulation is the restriction to its shared word,
collected by tuples of terminal words. -/
noncomputable def fiberArray {Alphabet : Type} [Fintype Alphabet] [DecidableEq Alphabet]
    {j jStar : ℕ} {labels : TruncationLabels j jStar}
    (p : TabulationPair Alphabet labels) (ξ : (Fin (lagrangeWidth j) → Alphabet) → F2)
    (σ : Fin (truncationBlocks j jStar) → Fin (lagrangeWidth jStar) → Alphabet) : F2 :=
  ∑ z ∈ univ.filter (fun z : Fin (lagrangeWidth j) → Alphabet =>
    (fun i : (labels.path p.1).sharedPositions => z i) = p.2 ∧
      terminalRecord (labels.path p.1) z = σ), ξ z

/-- A valid record in the specified fiber gives the input array bit by one source lookup. -/
theorem fiber_array_eq_of_record {Alphabet : Type} [Fintype Alphabet] [DecidableEq Alphabet]
    {j jStar : ℕ} {labels : TruncationLabels j jStar} (p : TabulationPair Alphabet labels)
    (hpath : (labels.path p.1).Valid) (ξ : (Fin (lagrangeWidth j) → Alphabet) → F2)
    {z : Fin (lagrangeWidth j) → Alphabet}
    (hz : (fun i : (labels.path p.1).sharedPositions => z i) = p.2) :
    fiberArray p ξ (terminalRecord (labels.path p.1) z) = ξ z := by
  unfold fiberArray
  refine sum_eq_single_of_mem z (mem_filter.2 ⟨mem_univ _, hz, rfl⟩) ?_
  intro z' hz' hne
  have h := (mem_filter.1 hz').2
  exact (hne (record_eq_of_shared_terminal_eq hpath (h.1.trans hz.symm) h.2)).elim

/-- An incompatible shared and terminal word combination gives a zero array bit. -/
theorem fiber_array_eq_zero_of_no_record {Alphabet : Type} [Fintype Alphabet] [DecidableEq Alphabet]
    {j jStar : ℕ} {labels : TruncationLabels j jStar} (p : TabulationPair Alphabet labels)
    (ξ : (Fin (lagrangeWidth j) → Alphabet) → F2)
    (σ : Fin (truncationBlocks j jStar) → Fin (lagrangeWidth jStar) → Alphabet)
    (h : ¬ ∃ z : Fin (lagrangeWidth j) → Alphabet,
      (fun i : (labels.path p.1).sharedPositions => z i) = p.2 ∧
        terminalRecord (labels.path p.1) z = σ) : fiberArray p ξ σ = 0 := by
  unfold fiberArray
  exact sum_eq_zero fun z hz => (h ⟨z, (mem_filter.1 hz).2⟩).elim

/-- Encode the region's array and block evaluations as the input tables of `lem:tabulate`. -/
noncomputable def regionTables {Alphabet : Type} [Fintype Alphabet] [DecidableEq Alphabet]
    {j jStar q : ℕ} {labels : TruncationLabels j jStar}
    (S : BlockSummaryFamily Alphabet labels) (p : TabulationPair Alphabet labels)
    (ξ : (Fin (lagrangeWidth j) → Alphabet) → F2)
    (letter : (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin q)
    (summary : Bits (summaryLength jStar (Fintype.card Alphabet)) ≃
      Fin (2 ^ summaryLength jStar (Fintype.card Alphabet))) :
    let d := truncationBlocks j jStar
    let μ := summaryLength jStar (Fintype.card Alphabet)
    Bits (q ^ d) × (Fin d → Bits (2 ^ μ * q)) :=
  (fun a => fiberArray p ξ (fun ν => letter.symm (finFunctionFinEquiv.symm a ν)),
    fun ν b =>
      let (h, σ) := finProdFinEquiv.symm b
      (S p ν).evaluate (summary.symm h) (letter.symm σ))

/-- The address of a region entry in the output order of the tabulation routine. -/
def regionIndex {d μ : ℕ} (summary : Bits μ ≃ Fin (2 ^ μ)) (h : Fin d → Bits μ) :
    Fin (2 ^ (μ * d)) :=
  Fin.cast (pow_mul 2 μ d).symm (finFunctionFinEquiv (summary ∘ h))

/-- Tabulating the region's array and block evaluations yields its stored string in the
same mixed-radix order. The fiber formula also applies when the positions overlap. -/
theorem tabulate_result_eq_tabulated_database {Alphabet : Type} [Fintype Alphabet]
    [DecidableEq Alphabet] {j jStar q : ℕ} {labels : TruncationLabels j jStar}
    (S : BlockSummaryFamily Alphabet labels) (p : TabulationPair Alphabet labels)
    (ξ : (Fin (lagrangeWidth j) → Alphabet) → F2)
    (letter : (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin q)
    (summary : Bits (summaryLength jStar (Fintype.card Alphabet)) ≃
      Fin (2 ^ summaryLength jStar (Fintype.card Alphabet)))
    (h : Fin (truncationBlocks j jStar) → Bits (summaryLength jStar (Fintype.card Alphabet))) :
    tabulateResult (regionTables S p ξ letter summary) (regionIndex summary h) =
      tabulatedDatabase S ξ (p, h) := by
  classical
  let path := labels.path p.1
  let wordCode : (Fin (truncationBlocks j jStar) → Fin (lagrangeWidth jStar) → Alphabet) ≃
      (Fin (truncationBlocks j jStar) → Fin q) := Equiv.arrowCongr (Equiv.refl _) letter
  let vals := fun σ : Fin (truncationBlocks j jStar) → Fin (lagrangeWidth jStar) → Alphabet =>
    ∏ ν, (S p ν).evaluate (h ν) (σ ν)
  have hcode : ∀ σ ν, letter.symm (wordCode σ ν) = σ ν := by
    intro σ ν
    change letter.symm (letter (σ ν)) = σ ν
    exact letter.symm_apply_apply _
  have hidx : finFunctionFinEquiv.symm (Fin.cast (pow_mul 2 _ _) (regionIndex summary h)) =
      summary ∘ h := by simp [regionIndex]
  unfold tabulateResult
  dsimp only
  rw [hidx]
  rw [← wordCode.sum_comp]
  simp only [regionTables, Equiv.symm_apply_apply, hcode, Function.comp_apply]
  change (∑ σ, fiberArray p ξ σ * vals σ) = _
  simp only [fiberArray, sum_mul, tabulatedDatabase]
  rw [← sum_fiberwise_of_maps_to (g := terminalRecord path)
    (s := univ.filter (fun z : Fin (lagrangeWidth j) → Alphabet =>
      (fun i : path.sharedPositions => z i) = p.2)) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun σ _ => ?_
  rw [filter_filter]
  refine sum_congr rfl fun z hz => ?_
  change ξ z * vals σ = ξ z * vals (terminalRecord path z)
  rw [(mem_filter.1 hz).2.2]

end DesignPIR.Lib.TreeServers
