import DesignPIR.Statements.TimeTables
import DesignPIR.Lib.Legacy.Statements.TimeTables

/-! Correctness of accumulating a tabulated probe directly from database occurrences. -/

namespace DesignPIR.Lib.TreeServers

open Finset

open Classical in
private theorem sum_count_mul_eq_sum_occurrences {I Z : Type} [Fintype Z]
    [BEq (I × Z)] [LawfulBEq (I × Z)]
    (entries : List (I × Z)) (κ : I) (eligible : Z → Prop) (weight : Z → F2) :
    (∑ z ∈ univ.filter eligible, (entries.count (κ, z) : F2) * weight z) =
      (entries.map fun entry => if entry.1 = κ ∧ eligible entry.2 then weight entry.2 else 0).sum := by
  induction entries with
  | nil => simp
  | cons entry entries ih =>
    obtain ⟨κ', z'⟩ := entry
    simp only [List.count_cons, Nat.cast_add, add_mul, sum_add_distrib, List.map_cons, List.sum_cons, ih]
    conv_lhs => rw [add_comm]
    congr 1
    by_cases he : κ' = κ ∧ eligible z'
    · rcases he with ⟨rfl, hz⟩
      rw [ite_eq_left ⟨rfl, hz⟩, sum_eq_single_of_mem z' (mem_filter.2 ⟨mem_univ _, hz⟩)]
      · simp
      · intro b _ hb
        have hne : (κ', z') ≠ (κ', b) := fun h => hb (congrArg Prod.snd h).symm
        simp [hne]
    · rw [ite_eq_right he]
      apply sum_eq_zero
      intro b hb
      have hne : (κ', z') ≠ (κ, b) := by
        intro hh
        obtain ⟨hκ, hz⟩ := Prod.mk.inj hh
        exact he ⟨hκ, hz ▸ (mem_filter.1 hb).2⟩
      simp [hne]

set_option maxHeartbeats 500000 in
/-- Enumerate the array occurrences in depth-first order, with the accumulator as the
only state shared across branches. The root tests the database bits in increasing order. -/
def foldTreeArrays {n J jStar : ℕ} {Acc : Type} :
    {j e : ℕ} → {Alphabet X I O : Type} → {D : ℕ} →
    {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} → {diamond : Alphabet} →
    TreeArrayPath n J jStar j e task diamond → Bits n → Acc →
      (Acc → I × (Fin (lagrangeWidth j) → Alphabet) → Acc) → Acc
  | _, _, _, _, _, _, _, _, _, .root record _ _, db, init, step =>
    (List.finRange n).foldl (fun acc i => if db i = 1 then step acc ((), record i) else acc) init
  | _, _, _, _, _, _, _, _, _,
      @TreeArrayPath.child _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ diamond parent _ stage _ _ _ _,
      db, init, step =>
    foldTreeArrays parent db init fun acc (κ, z) =>
      (List.finRange stage.labels.count).foldl (fun acc η =>
        let path := stage.labels.path η
        step acc ((κ, ⟨η, fun i => z i⟩), fun p =>
          if hp : p.val < truncationBlocks _ jStar then
            z ∘ path.terminalEmbedding ⟨p.val, hp⟩
          else fun _ => diamond)) acc

/-- The streaming traversal preserves the order and multiplicity of the frozen occurrence list. -/
theorem fold_tree_arrays_eq_foldl_entries {n J jStar j e : ℕ} {Alphabet X I O Acc : Type}
    {D : ℕ} {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} {diamond : Alphabet}
    (path : TreeArrayPath n J jStar j e task diamond) (db : Bits n) (init : Acc)
    (step : Acc → I × (Fin (lagrangeWidth j) → Alphabet) → Acc) :
    foldTreeArrays path db init step = (path.entries db).foldl step init := by
  induction path with
  | root record task harray =>
    simp only [foldTreeArrays, TreeArrayPath.entries, treeArrayRootList, List.foldl_filterMap]
    congr 1
    funext a i
    split <;> rfl
  | child parent _ stage _ _ _ _ ih =>
    rw [foldTreeArrays, ih]
    simp only [TreeArrayPath.entries, treeArrayChildList, List.foldl_flatMap, List.foldl_map]

open Classical in
/-- A tabulated probe is the sum of one contribution per occurrence in the node's
array traversal. A record contributes only at its own component and shared word. -/
theorem tabulated_database_eq_fold_tree_arrays (harrays : Statements.lem_tree_arrays)
    {n J jStar j e : ℕ} {Alphabet X I O : Type} [Fintype Alphabet]
    {D : ℕ} {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} {diamond : Alphabet}
    (path : TreeArrayPath n J jStar j e task diamond) (hD : D ≤ lagrangeWidth j)
    {labels : TruncationLabels j jStar} (S : BlockSummaryFamily Alphabet labels) (db : Bits n)
    (κ : I) (a : TabulationAddress Alphabet labels) :
    tabulatedDatabase S (padArray hD diamond (task.arrays db κ)) a =
      foldTreeArrays path db 0 (fun acc (κ', z) => acc +
        (if κ' = κ ∧ (fun i : (labels.path a.1.1).sharedPositions => z i) = a.1.2 then
          ∏ ν, (S a.1 ν).evaluate (a.2 ν) (z ∘ (labels.path a.1.1).terminalEmbedding ν)
        else 0)) := by
  rw [fold_tree_arrays_eq_foldl_entries]
  unfold tabulatedDatabase
  dsimp only
  simp_rw [harrays n J jStar j e Alphabet X I O D task diamond path hD db κ]
  let eligible := fun z : Fin (lagrangeWidth j) → Alphabet =>
    (fun i : (labels.path a.1.1).sharedPositions => z i) = a.1.2
  let weight := fun z : Fin (lagrangeWidth j) → Alphabet =>
    ∏ ν, (S a.1 ν).evaluate (a.2 ν) (z ∘ (labels.path a.1.1).terminalEmbedding ν)
  have hsum := sum_count_mul_eq_sum_occurrences (path.entries db) κ eligible weight
  rw [List.sum_eq_foldl, List.foldl_map] at hsum
  calc
    _ = ∑ z ∈ @Finset.filter _ eligible (fun z => Classical.propDecidable (eligible z)) univ,
        ((path.entries db).count (κ, z) : F2) * weight z := by
      refine sum_congr ?_ (fun _ _ => rfl)
      ext z
      simp [eligible]
    _ = _ := by
      rw [hsum]
      congr 1
      funext acc entry
      dsimp only [eligible, weight]
      split <;> simp_all

end DesignPIR.Lib.TreeServers
