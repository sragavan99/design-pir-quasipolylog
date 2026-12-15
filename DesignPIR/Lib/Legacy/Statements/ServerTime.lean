import DesignPIR.Defs.DepirTree
import DesignPIR.Defs.WordRAM

/-! # Server and preprocessing time in doubly-efficient PIR -/

/-!
Earlier forms of some statements, kept with their proofs so that later proofs can reuse
them. The current statements are in `DesignPIR/Statements/`.
-/

namespace DesignPIR.Legacy.Statements

open Cslib.WordRAM DesignPIR.WordRAM
open scoped BigOperators

/-- `lem:depir-two-time`. For sufficiently large `n` there is a scheme with the probe bounds
of `thm:depir-two` and the queries and answers of the scheme of `H_J`, with `jStar` the stage of
the proof of `thm:depir-two`. Both servers store one common string and answer within
`O_ε(n^ε)`. The length of the stored string is fixed: the size of the table of answers to all
queries for `J ≤ jStar`, and the padded tabulation size otherwise. The statement fixes this
length; the order of the stored bits is the witness's. Preprocessing and the lengths program describe the same scheme. -/
def lem_depir_two_time : Prop :=
  ∃ Cα Ccomm Cclient : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ (α Kstorage Kanswer Kserver Kprep : ℝ) (jStar rS rP rL : ℕ)
      (pS : Program Basis.standard rS) (pP : Program Basis.standard rP)
      (pL : Program Basis.standard rL) (k n₀ : ℕ),
      IsLeast {j : ℕ | 1 ≤ j ∧ (truncationConstant j : ℝ) + 2 * j + 3 ≤ ε * 2 ^ j} jStar ∧
      α ≤ (2 : ℝ) ^ (Cα * Real.logb 2 (2 / ε) ^ 3) ∧ 2 ≤ n₀ ∧
      ∀ n ≥ n₀, ∃ P : PreprocessedPIRScheme n 2,
        let J := firstTreeStage n
        let d := truncationBlocks J jStar
        P.DepirTwoConclusion α ε Ccomm Kstorage Kanswer ∧
        IsLagrangePIRScheme J P.toPIRScheme ∧
        (∀ b : Fin 2, P.dlen b = if J ≤ jStar then 2 ^ P.qlen b * P.alen b else
          tabulationPairBound J jStar 2 * 2 ^ (d * summaryLength jStar 2)) ∧
        (∃ hlen : ∀ b, P.dlen b = P.dlen 0,
          ∀ b x, P.prep b x = P.prep 0 x ∘ Fin.cast (hlen b)) ∧
        ServerWithin pS k P ⌊Kserver * (n : ℝ) ^ ε⌋₊ ∧
        PrepWithin pP k P ⌊Kprep * (P.dlen 0 : ℝ) * Real.logb 2 n⌋₊ ∧
        LengthsWithin pL k P ⌊(2 : ℝ) ^ (Cclient * loglog n ^ 3)⌋₊

/-- `lem:depir-t-time`. For the tree range of `thm:depir-t`, there is a per-leaf variant of
`lem:depir-tree`: every leaf stores its own padded tabulation. With `ℓ + 1` the depth of a leaf,
the server program answers there within `I_(ℓ+1) · 2^{O_{t,ε}(J^{2ℓ+3})}` steps. `RunsWithin`
uses the input and answer of `ServerWithin` for that leaf, so the allowance can vary with its
depth. Each server's preprocessing runs within `O(|DB'_b| log₂ n)` for its own stored string
`DB'_b`, and the lengths program describes the same scheme. -/
def lem_depir_t_time : Prop :=
  ∃ Klengths : ℝ, ∀ t : ℕ, 2 ≤ t → ∀ ε : ℝ, 0 < ε →
    let r := Nat.clog 2 (t + 1)
    ∃ (jStar : ℕ) (T : ServerTree) (leaves : Fin (t + 1) ≃ Fin T.numLeaves)
      (Cserver Kprep : ℝ) (rS rP rL : ℕ)
      (pS : Program Basis.standard rS) (pP : Program Basis.standard rP)
      (pL : Program Basis.standard rL) (k n₀ : ℕ),
      IsLeast {j : ℕ | 1 ≤ j ∧
        (r : ℝ) * ((truncationConstant j : ℝ) + 2 ^ r * (2 * j + 3)) ≤ min 1 ε / 8 * 2 ^ j} jStar ∧
      T.numLeaves = t + 1 ∧ T.height ≤ r ∧ (∀ b, (leaves b).val = b.val) ∧ 2 ≤ n₀ ∧
      ∀ n ≥ n₀,
        let J := firstTreeStage n
        let c₀ := r + 1 + (r + 2) * 2 ^ ((jStar + 1) * r)
        r * jStar < J ∧
        (r : ℝ) * 2 ^ ((jStar + 1) * r) * (J : ℝ) ^ (2 * r) ≤
          min 1 ε / 4 * (2 ^ J - 1) ∧
        c₀ * J ^ (2 * r + 1) ≤ J ^ (3 * r) ∧
        ∃ P : PreprocessedPIRScheme n (t + 1),
          P.toPIRScheme.Correct (pirTask n) ∧ P.toPIRScheme.TPrivate t ∧
          P.followsMaskedTree T leaves J jStar ∧
          (∀ b : Fin (t + 1), RunsWithin pP k n (prepInput P b) (fun W x => pack W (P.prep b x))
            ⌊Kprep * (P.dlen b : ℝ) * Real.logb 2 n⌋₊) ∧
          LengthsWithin pL k P ⌊Klengths * t * (2 : ℝ) ^ jStar * (J : ℝ) ^ 2 *
            P.toPIRScheme.comm⌋₊ ∧
          ∀ b : Fin (t + 1), ∃ ℓ : Fin r, T.leafDepth (leaves b) = ℓ.val + 1 ∧
            let prev := depirLevelBounds J jStar ℓ.val
            let next := depirLevelBounds J jStar (ℓ.val + 1)
            let d := truncationBlocks (J - ℓ.val * jStar) jStar
            P.qlen b ≤ next.targetLength ∧ P.alen b ≤ next.outputCount ∧
            P.dlen b = next.componentCount * 2 ^ (d * summaryLength jStar (2 ^ prev.alphabetLog)) ∧
            (∃ p g : ℕ, p ≤ next.componentCount ∧ g ≤ next.outputCount * next.componentCount ∧
              ReadsWithXor (P.prep b) (P.toPIRScheme.answer b) p g) ∧
            RunsWithin pS k n (serverInput P b) (fun W a => pack W (P.answer b (P.prep b a.1) a.2))
              ⌊(next.componentCount : ℝ) * (2 : ℝ) ^ (Cserver * (J : ℝ) ^ (2 * ℓ.val + 3))⌋₊

/-- `lem:preprocess-time`. At sufficiently large database lengths, the preprocessing of the
schemes of `thm:depir-two` and `thm:depir-t` runs in `O(|DB'| log₂ n)` steps, where `|DB'|` is the
exact length of the layouts of “Running times”. For two servers the scheme is that of
`lem:depir-two-time`: the composite scheme is the scheme of `H_J`, both servers store one common
string, and its length is the size of the table of answers to all queries for `J ≤ jStar` and
the padded tabulation size otherwise. For `t ≥ 2` it is the per-leaf variant of `lem:depir-t-time`:
the scheme follows the masked tree, each leaf stores exactly its own padded tabulation, and
`|DB'|` is the sum of these lengths (`t = 1` is the two-server clause at `min 1 ε`). Each server
prepares its own leaf within `O(|DB'_b| log₂ n)`. The lengths program uses
the client time bound. -/
def lem_preprocess_time : Prop :=
  (∃ Cα Ccomm Cclient : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ (α Kstorage Kanswer Kprep : ℝ) (jStar rP rL : ℕ)
      (pP : Program Basis.standard rP) (pL : Program Basis.standard rL) (k n₀ : ℕ),
      IsLeast {j : ℕ | 1 ≤ j ∧ (truncationConstant j : ℝ) + 2 * j + 3 ≤ ε * 2 ^ j} jStar ∧
      α ≤ (2 : ℝ) ^ (Cα * Real.logb 2 (2 / ε) ^ 3) ∧ 2 ≤ n₀ ∧
      ∀ n ≥ n₀, ∃ P : PreprocessedPIRScheme n 2,
        let J := firstTreeStage n
        let d := truncationBlocks J jStar
        P.DepirTwoConclusion α ε Ccomm Kstorage Kanswer ∧
        IsLagrangePIRScheme J P.toPIRScheme ∧
        (∀ b : Fin 2, P.dlen b = if J ≤ jStar then 2 ^ P.qlen b * P.alen b else
          tabulationPairBound J jStar 2 * 2 ^ (d * summaryLength jStar 2)) ∧
        (∃ hlen : ∀ b, P.dlen b = P.dlen 0,
          ∀ b x, P.prep b x = P.prep 0 x ∘ Fin.cast (hlen b)) ∧
        PrepWithin pP k P ⌊Kprep * (P.dlen 0 : ℝ) * Real.logb 2 n⌋₊ ∧
        LengthsWithin pL k P ⌊(2 : ℝ) ^ (Cclient * loglog n ^ 3)⌋₊) ∧
  (∃ Klengths : ℝ, ∀ t : ℕ, 2 ≤ t → ∀ ε : ℝ, 0 < ε →
    let r := Nat.clog 2 (t + 1)
    ∃ (α Ccomm Kstorage Kanswer : ℝ) (jStar : ℕ) (T : ServerTree)
      (leaves : Fin (t + 1) ≃ Fin T.numLeaves) (Kprep : ℝ) (rP rL : ℕ)
      (pP : Program Basis.standard rP) (pL : Program Basis.standard rL) (k n₀ : ℕ),
      IsLeast {j : ℕ | 1 ≤ j ∧
        (r : ℝ) * ((truncationConstant j : ℝ) + 2 ^ r * (2 * j + 3)) ≤ min 1 ε / 8 * 2 ^ j} jStar ∧
      T.numLeaves = t + 1 ∧ T.height ≤ r ∧ (∀ b, (leaves b).val = b.val) ∧ 2 ≤ n₀ ∧
      ∀ n ≥ n₀,
        let J := firstTreeStage n
        ∃ P : PreprocessedPIRScheme n (t + 1),
          P.DepirTConclusion α ε Ccomm Kstorage Kanswer ∧
          P.followsMaskedTree T leaves J jStar ∧
          (∀ b : Fin (t + 1), ∃ ℓ : Fin r, T.leafDepth (leaves b) = ℓ.val + 1 ∧
            let prev := depirLevelBounds J jStar ℓ.val
            let next := depirLevelBounds J jStar (ℓ.val + 1)
            let d := truncationBlocks (J - ℓ.val * jStar) jStar
            P.dlen b = next.componentCount * 2 ^ (d * summaryLength jStar (2 ^ prev.alphabetLog))) ∧
          (∀ b : Fin (t + 1), RunsWithin pP k n (prepInput P b) (fun W x => pack W (P.prep b x))
            ⌊Kprep * (P.dlen b : ℝ) * Real.logb 2 n⌋₊) ∧
          LengthsWithin pL k P ⌊Klengths * t * (2 : ℝ) ^ jStar * (J : ℝ) ^ 2 *
            P.toPIRScheme.comm⌋₊)

/-- `lem:depir-no-prep-time`. For the scheme of `lem:depir-two-time` (the probe bounds of
`thm:depir-two`, the queries and composed answers of the scheme of `H_J`, the stage `jStar` and
the stored length of the layouts), the same answer can be computed from the query and the
database in `O_ε(n^{1+ε})` time using addresses below `O_ε(n)`. The bound is for sufficiently
large `n`. Preprocessing and the lengths program describe the same scheme. -/
def lem_depir_no_prep_time : Prop :=
  ∃ Cα Ccomm Cclient : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ (α Kstorage Kanswer Kserver Kaddr Kprep : ℝ) (jStar rS rP rL : ℕ)
      (pS : Program Basis.standard rS) (pP : Program Basis.standard rP)
      (pL : Program Basis.standard rL) (k n₀ : ℕ),
      IsLeast {j : ℕ | 1 ≤ j ∧ (truncationConstant j : ℝ) + 2 * j + 3 ≤ ε * 2 ^ j} jStar ∧
      α ≤ (2 : ℝ) ^ (Cα * Real.logb 2 (2 / ε) ^ 3) ∧ 2 ≤ n₀ ∧
      ∀ n ≥ n₀, ∃ P : PreprocessedPIRScheme n 2,
        let J := firstTreeStage n
        let d := truncationBlocks J jStar
        P.DepirTwoConclusion α ε Ccomm Kstorage Kanswer ∧
        IsLagrangePIRScheme J P.toPIRScheme ∧
        (∀ b : Fin 2, P.dlen b = if J ≤ jStar then 2 ^ P.qlen b * P.alen b else
          tabulationPairBound J jStar 2 * 2 ^ (d * summaryLength jStar 2)) ∧
        (∃ hlen : ∀ b, P.dlen b = P.dlen 0,
          ∀ b x, P.prep b x = P.prep 0 x ∘ Fin.cast (hlen b)) ∧
        ServerFromDBWithin pS k P ⌊Kserver * (n : ℝ) ^ (1 + ε)⌋₊ ⌊Kaddr * (n : ℝ)⌋₊ ∧
        PrepWithin pP k P ⌊Kprep * (P.dlen 0 : ℝ) * Real.logb 2 n⌋₊ ∧
        LengthsWithin pL k P ⌊(2 : ℝ) ^ (Cclient * loglog n ^ 3)⌋₊

/-- `lem:depir-no-prep-t-time`. For `t ≥ 2` and `ε > 0`, each server of the scheme of
`thm:depir-t`, in the per-leaf variant of `lem:depir-t-time` (the scheme follows the masked tree
and each leaf stores exactly its own padded tabulation), has a program that returns the same
composed answer from the query and the database. It runs in `O_{t,ε}(n^{1+ε})` steps with
addresses below `O_{t,ε}(n)`, for sufficiently large `n`. Preprocessing and the lengths program
describe the same scheme. For `t = 1` the scheme of `thm:depir-t` is that of `thm:depir-two` at
`min 1 ε`, and `lem:depir-no-prep-time` applies. -/
def lem_depir_no_prep_t_time : Prop :=
  ∃ Klengths : ℝ, ∀ t : ℕ, 2 ≤ t → ∀ ε : ℝ, 0 < ε →
    let r := Nat.clog 2 (t + 1)
    ∃ (α Ccomm Kstorage Kanswer Kserver Kaddr Kprep : ℝ) (jStar : ℕ) (T : ServerTree)
      (leaves : Fin (t + 1) ≃ Fin T.numLeaves) (rS rP rL : ℕ)
      (pS : Program Basis.standard rS) (pP : Program Basis.standard rP)
      (pL : Program Basis.standard rL) (k n₀ : ℕ),
      IsLeast {j : ℕ | 1 ≤ j ∧
        (r : ℝ) * ((truncationConstant j : ℝ) + 2 ^ r * (2 * j + 3)) ≤ min 1 ε / 8 * 2 ^ j} jStar ∧
      T.numLeaves = t + 1 ∧ T.height ≤ r ∧ (∀ b, (leaves b).val = b.val) ∧ 2 ≤ n₀ ∧
      ∀ n ≥ n₀,
        let J := firstTreeStage n
        ∃ P : PreprocessedPIRScheme n (t + 1),
          P.DepirTConclusion α ε Ccomm Kstorage Kanswer ∧
          P.followsMaskedTree T leaves J jStar ∧
          (∀ b : Fin (t + 1), ∃ ℓ : Fin r, T.leafDepth (leaves b) = ℓ.val + 1 ∧
            let prev := depirLevelBounds J jStar ℓ.val
            let next := depirLevelBounds J jStar (ℓ.val + 1)
            let d := truncationBlocks (J - ℓ.val * jStar) jStar
            P.dlen b = next.componentCount * 2 ^ (d * summaryLength jStar (2 ^ prev.alphabetLog))) ∧
          ServerFromDBWithin pS k P ⌊Kserver * (n : ℝ) ^ (1 + ε)⌋₊ ⌊Kaddr * (n : ℝ)⌋₊ ∧
          (∀ b : Fin (t + 1), RunsWithin pP k n (prepInput P b) (fun W x => pack W (P.prep b x))
            ⌊Kprep * (P.dlen b : ℝ) * Real.logb 2 n⌋₊) ∧
          LengthsWithin pL k P ⌊Klengths * t * (2 : ℝ) ^ jStar * (J : ℝ) ^ 2 *
            P.toPIRScheme.comm⌋₊

end DesignPIR.Legacy.Statements
