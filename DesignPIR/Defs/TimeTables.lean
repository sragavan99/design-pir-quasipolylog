import DesignPIR.Defs.DepirTree
import DesignPIR.Defs.WordRAM

/-! # Table encodings and lists of records for “Running times” -/

namespace DesignPIR

open Finset

/-- `lem:tabulate`. The input gives `d`, `q'` and `μ` as words, then the packed table of `A`
and the packed tables of `Φ₀, …, Φ_{d−1}`, each starting a new word (`pack` puts entry `0` of a
table in the low bit of its first word). How the entries of each table are indexed is fixed by
`tabulateResult`. -/
def tabulateInput {d q μ : ℕ} (W : ℕ)
    (tables : Bits (q ^ d) × (Fin d → Bits (2 ^ μ * q))) : List ℕ :=
  [d, q, μ] ++ WordRAM.pack W tables.1 ++ WordRAM.packAll W tables.2

/-- `lem:tabulate`. The result bit for `(h₀, …, h_{d−1})` is the sum of the contributions
of all `q'^d` letter words, with one `Φ` value per block. The table of `A` is indexed in
base-`q'` order with the first letter the low digit, and entry `h · q' + σ` of a `Φ` table holds
its value at summary `h` and letter `σ` (summaries major, letters minor). The result is indexed
by tuples read as base-`2^μ` numbers with the first summary the low digit. A summary is a number
in `Fin (2^μ)` and a letter one in `Fin q'`; how a caller identifies `{0,1}^μ` and `Σ'` with
them is the caller's choice. -/
def tabulateResult {d q μ : ℕ}
    (tables : Bits (q ^ d) × (Fin d → Bits (2 ^ μ * q))) : Bits (2 ^ (μ * d)) :=
  fun index =>
    let h : Fin d → Fin (2 ^ μ) := finFunctionFinEquiv.symm (Fin.cast (pow_mul 2 μ d) index)
    ∑ σ : Fin d → Fin q,
      tables.1 (finFunctionFinEquiv σ) *
        ∏ ν : Fin d, tables.2 ν (finProdFinEquiv (h ν, σ ν))

/-- `lem:tree-arrays`. The root list `L₀` has one record in increasing index order for each
database bit equal to `1`. The root has the single component `()`. -/
def treeArrayRootList {n w : ℕ} (record : Fin n ↪ Bits w) (db : Bits n) : List (Unit × Bits w) :=
  (List.finRange n).filterMap fun i => if db i = 1 then some ((), record i) else none

/-- `lem:tree-arrays`. Visit every occurrence of `(κ, z)` and every path `η`, in label order.
The child component records `η` and the restriction of `z` to its shared positions. The
first `d` letters are the terminal words in block order, and subsequent letters are `diamond`. -/
def treeArrayChildList {Alphabet I : Type} {j jStar : ℕ} (diamond : Alphabet)
    (labels : TruncationLabels j jStar) (parent : List (I × (Fin (lagrangeWidth j) → Alphabet))) :
    List ((I × TabulationPair Alphabet labels) ×
      (Fin (lagrangeWidth (j - jStar)) → Fin (lagrangeWidth jStar) → Alphabet)) :=
  parent.flatMap fun (κ, z) => (List.finRange labels.count).map fun η =>
    let path := labels.path η
    ((κ, ⟨η, fun i => z i⟩), fun p =>
      if hp : p.val < truncationBlocks j jStar then
        z ∘ path.terminalEmbedding ⟨p.val, hp⟩
      else fun _ => diamond)

/-- The root-to-node chain of component arrays in `lem:tree-arrays`. Its indices carry the
stage, selector degree, task and padding letter of the current node. At a child the stage data
give the parent's path labels and the child is exactly the task of `lem:child-task`. -/
inductive TreeArrayPath (n J jStar : ℕ) :
    (j e : ℕ) → {Alphabet X I O : Type} → {D : ℕ} →
      PolynomialSelectorTask (Bits n) Alphabet X I O D → Alphabet → Type 1
  | root (record : Fin n ↪ Bits (lagrangeWidth J))
      (task : PolynomialSelectorTask (Bits n) F2 (Fin (lagrangeWidth J)) Unit Unit (lagrangeWidth J))
      (harray : ∀ db z, task.arrays db () z = ∑ i, if record i = z then db i else 0) :
      TreeArrayPath n J jStar J 1 task 0
  | child {j e : ℕ} {Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
      [Fintype I] [Fintype O] {D : ℕ} {task : PolynomialSelectorTask (Bits n) Alphabet X I O D}
      {diamond : Alphabet} (parent : TreeArrayPath n J jStar j e task diamond)
      (hD : D ≤ lagrangeWidth j) (stage : DepirStageData j jStar)
      (summaries : BlockSummaryFamily Alphabet stage.labels)
      (answer : Bits n → (MaskCoordinate X e (lagrangeQueryCap j) → F2) →
        (O × MaskCoordinate X e j → F2))
      (childTask : PolynomialSelectorTask (Bits n) (Fin (lagrangeWidth jStar) → Alphabet)
        (MaskCoordinate X e (lagrangeQueryCap j)) (I × TabulationPair Alphabet stage.labels)
        (O × MaskCoordinate X e j) (truncationBlocks j jStar))
      (hchild : task.isMaskedChild hD diamond stage.valid.labels_valid summaries answer childTask) :
      TreeArrayPath n J jStar (j - jStar) (2 ^ jStar) childTask (fun _ => diamond)

/-- `Lᵢ` for the node reached by a `TreeArrayPath`. Each step uses the actual path labels
of its parent. The list construction preserves occurrences with equal values. -/
def TreeArrayPath.entries {n J jStar : ℕ} :
    {j e : ℕ} → {Alphabet X I O : Type} → {D : ℕ} →
    {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} → {diamond : Alphabet} →
    TreeArrayPath n J jStar j e task diamond → Bits n →
      List (I × (Fin (lagrangeWidth j) → Alphabet))
  | _, _, _, _, _, _, _, _, _, .root record _ _, db => treeArrayRootList record db
  | _, _, _, _, _, _, _, _, _,
      @TreeArrayPath.child _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ diamond parent _ stage _ _ _ _, db =>
      treeArrayChildList diamond stage.labels (parent.entries db)

end DesignPIR
