import DesignPIR.Lib.TreeBuild.Tasks
import DesignPIR.Lib.TreeServers.Tabulation
import DesignPIR.Lib.TwoBuild.Binary

/-! Invert the record coordinates used to form one component array. -/

namespace DesignPIR.Lib.TreeMain

open Finset

/-- The writes to the parent record, in shared-position and terminal-block order. -/
def parentWordAssignments {Alphabet : Type} {j jStar : ℕ} (path : TruncationPath j jStar)
    (shared : path.sharedPositions → Alphabet)
    (terminal : Fin (truncationBlocks j jStar) → Fin (lagrangeWidth jStar) → Alphabet) :
    List (Fin (lagrangeWidth j) × Alphabet) :=
  ((List.finRange (lagrangeWidth j)).filterMap fun p =>
    if hp : p ∈ path.sharedPositions then some (p, shared ⟨p, hp⟩) else none) ++
  ((List.finRange (truncationBlocks j jStar)).flatMap fun ν =>
    (List.finRange (lagrangeWidth jStar)).map fun p =>
      (path.terminalEmbedding ν p, terminal ν p))

/-- Apply the ordered assignments to a word initially filled with `diamond`.
Earlier assignments have priority at positions visited more than once. -/
def assembleParentWord {Alphabet : Type} (diamond : Alphabet) {j jStar : ℕ}
    (path : TruncationPath j jStar) (shared : path.sharedPositions → Alphabet)
    (terminal : Fin (truncationBlocks j jStar) → Fin (lagrangeWidth jStar) → Alphabet) :
    Fin (lagrangeWidth j) → Alphabet :=
  (parentWordAssignments path shared terminal).foldr
    (fun (p, a) word => Function.update word p a) fun _ => diamond

private theorem foldr_update_apply_of_mem {I A : Type} [DecidableEq I]
    (assignments : List (I × A)) (default word : I → A) (p : I)
    (has : (p, word p) ∈ assignments) (hagrees : ∀ a ∈ assignments, a.2 = word a.1) :
    (assignments.foldr (fun (q, a) f => Function.update f q a) default) p = word p := by
  induction assignments with
  | nil => simp at has
  | cons a tail ih =>
    obtain ⟨q, a⟩ := a
    simp only [List.foldr_cons]
    by_cases hq : p = q
    · subst q
      exact (Function.update_self _ _ _).trans (hagrees _ (List.mem_cons_self ..))
    · rw [Function.update_of_ne hq]
      apply ih _ (fun x hx => hagrees x (List.mem_cons_of_mem _ hx))
      exact (List.mem_cons.1 has).resolve_left (fun he => hq (congrArg Prod.fst he))

/-- When the supplied coordinates arise from a record, scattering them recovers that record. -/
theorem assembleParentWord_of_matches {Alphabet : Type} (diamond : Alphabet) {j jStar : ℕ}
    {path : TruncationPath j jStar} (hpath : path.Valid)
    {shared : path.sharedPositions → Alphabet}
    {terminal : Fin (truncationBlocks j jStar) → Fin (lagrangeWidth jStar) → Alphabet}
    {z : Fin (lagrangeWidth j) → Alphabet}
    (hshared : (fun p : path.sharedPositions => z p) = shared)
    (hterminal : TreeServers.terminalRecord path z = terminal) :
    assembleParentWord diamond path shared terminal = z := by
  subst shared terminal
  funext p
  apply foldr_update_apply_of_mem
  · have hp : p ∈ path.sharedPositions ∪ univ.biUnion path.terminalBlock := by
      rw [hpath.cover]
      exact mem_univ _
    rcases mem_union.1 hp with hs | ht
    · apply List.mem_append_left
      exact List.mem_filterMap.2 ⟨p, List.mem_finRange p, by simp [hs]⟩
    · obtain ⟨ν, -, hν⟩ := mem_biUnion.1 ht
      obtain ⟨q, -, rfl⟩ := mem_map.1 hν
      apply List.mem_append_right
      exact List.mem_flatMap.2 ⟨ν, List.mem_finRange ν, List.mem_map.2 ⟨q, List.mem_finRange q, rfl⟩⟩
  · intro a ha
    rcases List.mem_append.1 ha with hs | ht
    · obtain ⟨p, -, hp⟩ := List.mem_filterMap.1 hs
      split at hp
      · cases Option.some.inj hp
        rfl
      · contradiction
    · obtain ⟨ν, -, hν⟩ := List.mem_flatMap.1 ht
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hν
      rfl

/-- Recover a parent word by scattering coordinates and validating all assignments. -/
def recoverParentWord {Alphabet : Type} [DecidableEq Alphabet] (diamond : Alphabet)
    {j jStar : ℕ} (path : TruncationPath j jStar) (shared : path.sharedPositions → Alphabet)
    (terminal : Fin (truncationBlocks j jStar) → Fin (lagrangeWidth jStar) → Alphabet) :
    Option (Fin (lagrangeWidth j) → Alphabet) :=
  let z := assembleParentWord diamond path shared terminal
  if (fun p : path.sharedPositions => z p) = shared ∧ TreeServers.terminalRecord path z = terminal
  then some z
  else none

/-- Recovery succeeds exactly for a parent satisfying both supplied coordinate restrictions. -/
theorem recoverParentWord_eq_some_iff {Alphabet : Type} [DecidableEq Alphabet] (diamond : Alphabet)
    {j jStar : ℕ} {path : TruncationPath j jStar} (hpath : path.Valid)
    (shared : path.sharedPositions → Alphabet)
    (terminal : Fin (truncationBlocks j jStar) → Fin (lagrangeWidth jStar) → Alphabet)
    (z : Fin (lagrangeWidth j) → Alphabet) :
    recoverParentWord diamond path shared terminal = some z ↔
      (fun p : path.sharedPositions => z p) = shared ∧ TreeServers.terminalRecord path z = terminal := by
  constructor
  · unfold recoverParentWord
    dsimp only
    split
    · rename_i h
      intro he
      rw [← Option.some.inj he]
      exact h
    · simp
  · rintro ⟨hshared, hterminal⟩
    unfold recoverParentWord
    dsimp only
    rw [assembleParentWord_of_matches diamond hpath hshared hterminal, ite_eq_left ⟨hshared, hterminal⟩]

/-- Inverting the component coordinates reduces the region array entry to a parent lookup. -/
theorem fiberArray_eq_recoverParentWord {Alphabet : Type} [Fintype Alphabet] [DecidableEq Alphabet]
    {j jStar : ℕ} {labels : TruncationLabels j jStar} (diamond : Alphabet)
    (p : TabulationPair Alphabet labels) (hpath : (labels.path p.1).Valid)
    (ξ : (Fin (lagrangeWidth j) → Alphabet) → F2)
    (terminal : Fin (truncationBlocks j jStar) → Fin (lagrangeWidth jStar) → Alphabet) :
    TreeServers.fiberArray p ξ terminal =
      ((recoverParentWord diamond (labels.path p.1) p.2 terminal).map ξ).getD 0 := by
  cases he : recoverParentWord diamond (labels.path p.1) p.2 terminal with
  | none =>
    apply TreeServers.fiber_array_eq_zero_of_no_record
    rintro ⟨z, hz⟩
    have hh := (recoverParentWord_eq_some_iff diamond hpath p.2 terminal z).2 hz
    rw [he] at hh
    contradiction
  | some z =>
    obtain ⟨hshared, hterminal⟩ := (recoverParentWord_eq_some_iff diamond hpath p.2 terminal z).1 he
    rw [← hterminal]
    exact TreeServers.fiber_array_eq_of_record p hpath ξ hshared

/-- Read a binary root record by its zero-based index, or return zero for an unused word. -/
def readRootWord {n w : ℕ} (db : Bits n) (z : Bits w) : F2 :=
  let a := (TwoBuild.bitCode z).val
  if ha : a < n then db ⟨a, ha⟩ else 0

/-- Binary root records select exactly the in-range database index. -/
theorem rootArray_eq_readRootWord {n w : ℕ} (record : Fin n ↪ Bits w)
    (hrecord : ∀ i, (TwoBuild.bitCode (record i)).val = i.val) (db : Bits n) (z : Bits w) :
    (∑ i, if record i = z then db i else 0) = readRootWord db z := by
  unfold readRootWord
  dsimp only
  split
  · rename_i ha
    let i : Fin n := ⟨(TwoBuild.bitCode z).val, ha⟩
    have hi : record i = z := TwoBuild.bitCode.injective (Fin.ext (hrecord i))
    rw [sum_eq_single_of_mem i (mem_univ i)]
    · exact ite_eq_left hi
    · intro b _ hb
      exact ite_eq_right (fun he => hb (record.injective (he.trans hi.symm)))
  · rename_i ha
    apply sum_eq_zero
    intro i _
    apply ite_eq_right
    intro he
    exact ha ((congrArg (fun w => (TwoBuild.bitCode w).val) he).symm ▸ (hrecord i).symm ▸ i.isLt)

/-- The embedding at the root uses the binary code of each database index. -/
def hasBinaryRoot {n J jStar : ℕ} :
    {j e : ℕ} → {Alphabet X I O : Type} → {D : ℕ} →
    {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} → {diamond : Alphabet} →
    TreeArrayPath n J jStar j e task diamond → Prop
  | _, _, _, _, _, _, _, _, _, .root record _ _ =>
    ∀ i, (TwoBuild.bitCode (record i)).val = i.val
  | _, _, _, _, _, _, _, _, _,
      @TreeArrayPath.child _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ parent _ _ _ _ _ _ =>
    hasBinaryRoot parent

/-- The canonical root uses the binary embedding. -/
theorem hasBinaryRoot_root (n jStar : ℕ) : hasBinaryRoot (TreeBuild.root n jStar).path :=
  TwoBuild.bitCode_record_val

/-- Extending a path in the canonical construction preserves the binary embedding. -/
theorem hasBinaryRoot_child {n J jStar level j : ℕ} (u : TreeBuild.TaskAt n J jStar level j)
    (cfg : TreeBuild.Configuration jStar) (h : jStar < j) (hu : hasBinaryRoot u.path) :
    hasBinaryRoot (u.child cfg h).path := hu

open Classical in
/-- Check padding and invert component coordinates level by level, then read one root bit. -/
noncomputable def paddedArrayLookup {n J jStar : ℕ} :
    {j e : ℕ} → {Alphabet X I O : Type} → {D : ℕ} →
    {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} → {diamond : Alphabet} →
    TreeArrayPath n J jStar j e task diamond → D ≤ lagrangeWidth j → Bits n → I →
      (Fin (lagrangeWidth j) → Alphabet) → F2
  | _, _, _, _, _, _, _, _, _, .root _ _ _, _, db, _, z => readRootWord db z
  | _, _, _, _, _, _, _, _, _,
      @TreeArrayPath.child _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ diamond parent hD stage _ _ _ _,
      hchildD, db, κ, z =>
    @padArray _ (fun a b => Classical.propDecidable (a = b)) _ _ hchildD (fun _ => diamond) (fun terminal =>
      ((recoverParentWord diamond (stage.labels.path κ.2.1) κ.2.2 terminal).map
        (paddedArrayLookup parent hD db κ.1)).getD 0) z

open Classical in
/-- The inverse traversal computes exactly the padded array defined by the masked task. -/
theorem paddedArray_eq_lookup {n J jStar j e : ℕ} {Alphabet X I O : Type} {D : ℕ}
    {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} {diamond : Alphabet}
    (path : TreeArrayPath n J jStar j e task diamond) (hD : D ≤ lagrangeWidth j)
    (hroot : hasBinaryRoot path) (db : Bits n) (κ : I) (z : Fin (lagrangeWidth j) → Alphabet) :
    padArray hD diamond (task.arrays db κ) z = paddedArrayLookup path hD db κ z := by
  induction path with
  | root record task harray =>
    cases κ
    have hpad : ∀ p : Fin (lagrangeWidth J - lagrangeWidth J),
        z (Fin.cast (Nat.add_sub_of_le hD) (Fin.natAdd (lagrangeWidth J) p)) = 0 := by
      intro p
      have he : (lagrangeWidth J - lagrangeWidth J) = 0 := Nat.sub_self _
      exact (Fin.cast he p).elim0
    unfold padArray
    rw [ite_eq_left hpad, paddedArrayLookup]
    change task.arrays db () z = readRootWord db z
    rw [harray]
    exact rootArray_eq_readRootWord record hroot db z
  | child parent hp stage _ _ child hchild ih =>
    obtain ⟨arrays, harrays, hfiber⟩ := hchild.2.1
    obtain ⟨κ, p⟩ := κ
    rw [paddedArrayLookup]
    apply congrArg (fun ξ => @padArray _ (fun a b => Classical.propDecidable (a = b)) _ _ hD _ ξ z)
    funext terminal
    rw [harrays, Function.comp_apply, hfiber]
    have hset : (univ.filter (fun w : Fin (lagrangeWidth _) → _ =>
        (fun i : (stage.labels.path p.1).sharedPositions => w i) = p.2 ∧
          ∀ ν, w ∘ (stage.labels.path p.1).terminalEmbedding ν = terminal ν)) =
        (univ.filter (fun w => (fun i : (stage.labels.path p.1).sharedPositions => w i) = p.2 ∧
          TreeServers.terminalRecord (stage.labels.path p.1) w = terminal)) := by
      ext w
      simp only [mem_filter, mem_univ, true_and, funext_iff, TreeServers.terminalRecord]
    rw [hset]
    change TreeServers.fiberArray p (padArray hp _ _) terminal = _
    rw [fiberArray_eq_recoverParentWord _ p (stage.valid.labels_valid.path_valid p.1)]
    congr 2
    funext w
    exact ih hp hroot κ w

end DesignPIR.Lib.TreeMain
