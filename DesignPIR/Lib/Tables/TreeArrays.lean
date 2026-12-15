import DesignPIR.Statements.TimeTables
import DesignPIR.Lib.Legacy.Statements.TimeTables

/-!
# The parity identity of `lem:tree-arrays`

`tree_arrays` proves `lem:tree-arrays` by induction along the root-to-node chain: at the root
the array counts the listed records, and at a child the masked child's fibre sum counts the
occurrences emitted into the child list, padding and multiplicity included.
`root_path_of_scheme` and `child_path_of_follows` build such chains from a scheme that follows
the masked tree, as the proof of `lem:depir-no-prep-t-time` needs.
-/

namespace DesignPIR.Lib.Tables

open Finset

/-- Fitness: the root of a scheme that follows the masked tree gives a root chain. -/
theorem root_path_of_scheme {n s : ℕ} (P : PreprocessedPIRScheme n s) (T : ServerTree)
    (leaves : Fin s ≃ Fin T.numLeaves) (J jStar : ℕ) (h : P.followsMaskedTree T leaves J jStar) :
    let servers := fun b : Fin T.numLeaves =>
      let i := leaves.symm b
      (⟨P.dlen i, P.qlen i, P.alen i, P.prep i, P.answer i⟩ : DepirStoredServer (Bits n))
    ∃ (task : PolynomialSelectorTask (Bits n) F2 (Fin (lagrangeWidth J)) Unit Unit
        (lagrangeWidth J)) (stages : (j : ℕ) → Option (DepirStageData j jStar))
      (run : DepirSubtreeExecution servers (Fin (lagrangeWidth J)) Unit),
      Nonempty (TreeArrayPath n J jStar J 1 task 0) ∧
      DesignPIR.followsMaskedTree jStar stages T J 1 task 0 (fun _ _ => False) run := by
  obtain ⟨record, task, run, _, stages, harray, _, _, _, _, hfollow⟩ := h
  exact ⟨task, stages, run, ⟨.root record task harray⟩, hfollow⟩

/-- Fitness: one internal node of `followsMaskedTree` extends a chain to its child task, with
the instances that `followsMaskedTree` itself uses. -/
theorem child_path_of_follows {n J jStar j e : ℕ} {Alphabet X I O : Type} [Fintype Alphabet]
    [Fintype X] [DecidableEq X] [Fintype I] [Fintype O] {D : ℕ}
    {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} {diamond : Alphabet}
    (path : TreeArrayPath n J jStar j e task diamond)
    (stages : (j : ℕ) → Option (DepirStageData j jStar)) (u : Unit) (left right : ServerTree)
    {servers : Fin (BinaryTree.numLeaves (.node u left right)) → DepirStoredServer (Bits n)}
    (leaf : (S : Fin 1 → DepirStoredServer (Bits n)) → DepirSubtreeExecution S X O → Prop)
    (run : DepirSubtreeExecution servers X O)
    (h : DesignPIR.followsMaskedTree jStar stages (.node u left right) j e task diamond leaf run) :
    ∃ (stage : DepirStageData j jStar)
      (child : PolynomialSelectorTask (Bits n) (Fin (lagrangeWidth jStar) → Alphabet)
        (MaskCoordinate X e (lagrangeQueryCap j)) (I × TabulationPair Alphabet stage.labels)
        (O × MaskCoordinate X e j) (truncationBlocks j jStar)),
      stages j = some stage ∧
      Nonempty (TreeArrayPath n J jStar (j - jStar) (2 ^ jStar) child (fun _ => diamond)) := by
  rw [DesignPIR.followsMaskedTree] at h
  obtain ⟨_, _, _, _, _, _, _, hD, stage, summaries, answer, child, _, _, _, hstage, _, _, _,
    hchild, _⟩ := h
  exact ⟨stage, child, hstage, ⟨.child path hD stage summaries answer child hchild⟩⟩

/-- The root case of `lem_tree_arrays`, for every root chain (injectivity is not even used). -/
theorem tree_arrays_root {n J jStar : ℕ} (instB : BEq (Unit × (Fin (lagrangeWidth J) → F2)))
    [LawfulBEq (Unit × (Fin (lagrangeWidth J) → F2))]
    (record : Fin n ↪ Bits (lagrangeWidth J))
    (task : PolynomialSelectorTask (Bits n) F2 (Fin (lagrangeWidth J)) Unit Unit (lagrangeWidth J))
    (harray : ∀ db z, task.arrays db () z = ∑ i, if record i = z then db i else 0)
    (hD : lagrangeWidth J ≤ lagrangeWidth J) (db : Bits n) (z : Fin (lagrangeWidth J) → F2) :
    padArray hD (0 : F2) (task.arrays db ()) z =
      (((TreeArrayPath.root (jStar := jStar) record task harray).entries db).count ((), z) : F2) := by
  have hpad : padArray hD (0 : F2) (task.arrays db ()) z = task.arrays db () z := by
    unfold padArray
    rw [ite_eq_left (fun p => absurd p.isLt (by simp))]
    rfl
  rw [hpad, harray]
  simp only [TreeArrayPath.entries, treeArrayRootList]
  rw [List.count_eq_countP, List.countP_filterMap]
  have hsum : (∑ i, if record i = z then db i else (0 : F2)) =
      ∑ i, if (db i = 1 ∧ record i = z) then (1 : F2) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hr : record i = z
    · have h01 : ∀ b : F2, b = 0 ∨ b = 1 := by decide
      rcases h01 (db i) with h | h <;> simp [hr, h]
    · simp [hr]
  rw [hsum, Finset.sum_boole]
  have hpred : (fun a => (Option.map (fun x => x == ((), z))
      (if db a = 1 then some ((), record a) else none)).getD false) =
      fun a => decide (db a = 1 ∧ record a = z) := by
    funext a
    by_cases h : db a = 1
    · simp only [h, ite_true, Option.map_some, Option.getD_some, true_and]
      rw [Bool.eq_iff_iff, beq_iff_eq]; simp
    · simp [h]
  have hcount : ∀ (p : Fin n → Prop) [DecidablePred p],
      List.countP (fun a => decide (p a)) (List.finRange n) = #{x | p x} := by
    intro p _
    rw [Finset.card_def, Finset.filter_val, Fin.univ_def]
    simp [List.countP_eq_length_filter]
  rw [hpred, hcount]

/-- The child record that `treeArrayChildList` builds from a record and a path label. -/
def childRec {Alphabet : Type} {j jStar : ℕ} (diamond : Alphabet)
    (labels : TruncationLabels j jStar) (η : Fin labels.count)
    (z : Fin (lagrangeWidth j) → Alphabet) :
    Fin (lagrangeWidth (j - jStar)) → Fin (lagrangeWidth jStar) → Alphabet :=
  fun q => if hq : q.val < truncationBlocks j jStar then
    z ∘ (labels.path η).terminalEmbedding ⟨q.val, hq⟩ else fun _ => diamond

theorem count_finRange' {c : ℕ} (g : Fin c → Bool) :
    List.countP g (List.finRange c) = #{x | g x = true} := by
  rw [Finset.card_def, Finset.filter_val, Fin.univ_def]
  simp [List.countP_eq_length_filter]

/-- Occurrences in a child list: one for each parent occurrence with the right component,
shared word and child record. Any lawful equality test, any Boolean test of the condition. -/
theorem count_childList {Alphabet I : Type} {j jStar : ℕ} (diamond : Alphabet)
    (labels : TruncationLabels j jStar)
    {instB : BEq ((I × TabulationPair Alphabet labels) ×
      (Fin (lagrangeWidth (j - jStar)) → Fin (lagrangeWidth jStar) → Alphabet))}
    (L : List (I × (Fin (lagrangeWidth j) → Alphabet)))
    (κ : I) (p : TabulationPair Alphabet labels)
    (zh : Fin (lagrangeWidth (j - jStar)) → Fin (lagrangeWidth jStar) → Alphabet)
    (f : I × (Fin (lagrangeWidth j) → Alphabet) → Bool)
    (hf : ∀ y, f y = true ↔ (y.1 = κ ∧
        (fun i : (labels.path p.1).sharedPositions => y.2 i) = p.2 ∧
        childRec diamond labels p.1 y.2 = zh))
    (hB : ∀ a b : (I × TabulationPair Alphabet labels) ×
      (Fin (lagrangeWidth (j - jStar)) → Fin (lagrangeWidth jStar) → Alphabet),
      (a == b) = true ↔ a = b) :
    (treeArrayChildList diamond labels L).count ((κ, p), zh) = L.countP f := by
  induction L with
  | nil => simp [treeArrayChildList]
  | cons y L ih =>
    obtain ⟨κ', z⟩ := y
    rw [List.countP_cons, ← ih]
    simp only [treeArrayChildList, List.flatMap_cons, List.count_append]
    rw [Nat.add_comm]
    congr 1
    rw [List.count_eq_countP, List.countP_map, count_finRange']
    obtain ⟨η0, γ⟩ := p
    have hg : ∀ η : Fin labels.count,
        (((fun a => a == ((κ, (⟨η0, γ⟩ : TabulationPair Alphabet labels)), zh)) ∘ fun η =>
          let path := labels.path η
          ((κ', (⟨η, fun i => z i⟩ : TabulationPair Alphabet labels)), fun q =>
            if hq : q.val < truncationBlocks j jStar then
              z ∘ path.terminalEmbedding ⟨q.val, hq⟩ else fun _ => diamond)) η = true ↔
          (η = η0 ∧ f (κ', z) = true)) := by
      intro η
      rw [Function.comp_apply, hB, hf (κ', z)]
      by_cases hη : η = η0
      · subst hη
        simp only [Prod.mk.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and]
        exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩
      · simp [hη]
    by_cases hfz : f (κ', z) = true
    · rw [ite_eq_left hfz, Finset.card_eq_one]
      refine ⟨η0, ?_⟩
      ext η
      rw [Finset.mem_filter, Finset.mem_singleton, hg η]
      simp [hfz]
    · rw [ite_eq_right hfz, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro η _ hη
      exact hfz ((hg η).1 hη).2

/-- A count of pairs by a predicate is the sum of the occurrence counts over the fiber. -/
theorem countP_eq_sum_count {I Z : Type} [Fintype Z] [BEq (I × Z)] [LawfulBEq (I × Z)]
    (L : List (I × Z)) (κ : I) (F : Z → Prop) (instF : DecidablePred F) (f : I × Z → Bool)
    (hf : ∀ y, f y = true ↔ (y.1 = κ ∧ F y.2)) :
    L.countP f = ∑ z ∈ univ.filter F, L.count (κ, z) := by
  induction L with
  | nil => simp
  | cons y L ih =>
    rw [List.countP_cons, ih]
    simp only [List.count_cons, Finset.sum_add_distrib]
    congr 1
    obtain ⟨κ', z'⟩ := y
    by_cases hC : κ' = κ ∧ F z'
    · obtain ⟨rfl, hF⟩ := hC
      rw [ite_eq_left ((hf _).2 ⟨rfl, hF⟩)]
      rw [Finset.sum_eq_single_of_mem z' (by simp [hF])]
      · simp
      · intro b _ hb
        rw [ite_eq_right]
        rw [beq_iff_eq, Prod.mk.injEq]
        exact fun h => hb h.2.symm
    · rw [ite_eq_right (fun h => hC ((hf _).1 h))]
      symm
      apply Finset.sum_eq_zero
      intro b hb
      rw [Finset.mem_filter] at hb
      rw [ite_eq_right]
      rw [beq_iff_eq, Prod.mk.injEq]
      intro h
      exact hC ⟨h.1, h.2 ▸ hb.2⟩

open Classical in
theorem tree_arrays : Statements.lem_tree_arrays := by
  intro n J jStar j e Alphabet X I O D task diamond path
  induction path with
  | root record task harray =>
    intro hD db κ z
    cases κ
    convert tree_arrays_root _ record task harray hD db z using 2
    infer_instance
  | @child j e Alphabet X I O _ _ _ _ _ D task diamond parent hD' stage summaries answer
      childTask hchild ih =>
    intro hD db κp zh
    obtain ⟨-, ⟨arrays, harr, hform⟩, -, -, -⟩ := hchild
    obtain ⟨κ, p⟩ := κp
    simp only [TreeArrayPath.entries]
    have hrec : ∀ z, childRec diamond stage.labels p.1 z = zh ↔
        ((∀ q : Fin (lagrangeWidth (j - jStar) - truncationBlocks j jStar),
          zh (Fin.cast (Nat.add_sub_of_le hD) (Fin.natAdd (truncationBlocks j jStar) q)) =
            fun _ => diamond) ∧
        ∀ ν, z ∘ (stage.labels.path p.1).terminalEmbedding ν = zh (Fin.castLE hD ν)) := by
      intro z
      constructor
      · rintro rfl
        refine ⟨fun q => ?_, fun ν => ?_⟩
        · unfold childRec
          rw [dite_eq_right]
          simp
        · unfold childRec
          rw [dite_eq_left (by simp)]
          rfl
      · rintro ⟨hpad, h⟩
        funext q
        unfold childRec
        split_ifs with hq
        · rw [h ⟨q.val, hq⟩]; rfl
        · have hq' : truncationBlocks j jStar ≤ q.val := Nat.le_of_not_lt hq
          rw [← hpad ⟨q.val - truncationBlocks j jStar, by have := q.isLt; omega⟩]
          congr 1
          ext; simp; omega
    let f : I × (Fin (lagrangeWidth j) → Alphabet) → Bool := fun y => decide (y.1 = κ ∧
        (fun i : (stage.labels.path p.1).sharedPositions => y.2 i) = p.2 ∧
        ((∀ q : Fin (lagrangeWidth (j - jStar) - truncationBlocks j jStar),
          zh (Fin.cast (Nat.add_sub_of_le hD) (Fin.natAdd (truncationBlocks j jStar) q)) =
            fun _ => diamond) ∧
        ∀ ν, y.2 ∘ (stage.labels.path p.1).terminalEmbedding ν = zh (Fin.castLE hD ν)))
    have hf : ∀ y, f y = true ↔ (y.1 = κ ∧
        (fun i : (stage.labels.path p.1).sharedPositions => y.2 i) = p.2 ∧
        childRec diamond stage.labels p.1 y.2 = zh) := by
      intro y; simp only [f]; rw [decide_eq_true_iff, hrec]
    refine (?_ : _ = (((parent.entries db).countP f : ℕ) : F2)).trans
      (congrArg Nat.cast (count_childList diamond stage.labels _ κ p zh f hf ?_).symm)
    rotate_left
    · intro a b
      rcases a with ⟨a1, a2⟩
      rcases b with ⟨b1, b2⟩
      simp only [BEq.beq, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
    rw [harr]
    unfold padArray
    split_ifs with hpad
    · rw [Function.comp_apply, hform]
      rw [Finset.sum_congr rfl (fun z _ => ih hD' db κ z)]
      rw [← Nat.cast_sum]
      congr 1
      refine (countP_eq_sum_count _ κ _ _ f ?_).symm
      intro y
      simp only [f]
      rw [decide_eq_true_iff]
      exact ⟨fun ⟨a, b, _, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, hpad, c⟩⟩
    · have h0 : (parent.entries db).countP f = 0 := by
        rw [List.countP_eq_zero]
        intro y _ hy
        simp only [f] at hy
        rw [decide_eq_true_iff] at hy
        exact hpad hy.2.2.1
      rw [h0, Nat.cast_zero]

end DesignPIR.Lib.Tables

