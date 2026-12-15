import DesignPIR.Defs.TimeTables

/-! # Tabulation and component arrays in “Running times” -/

/-!
Earlier forms of some statements, kept with their proofs so that later proofs can reuse
them. The current statements are in `DesignPIR/Statements/`.
-/

namespace DesignPIR.Legacy.Statements

open Cslib.WordRAM

/-- `lem:tabulate`. A single program tabulates the product-sum from the packed tables of
`A` and `Φ` (packed as in `tabulateInput`, indexed as in `tabulateResult`), for every summary
width `μ`, every alphabet size `1 ≤ q' ≤ 2^μ` and every `d ≥ 1`. The bound is `O(d q' 2^(μd))`
steps, and the word-length constant `k` is absolute. The parameter `n` counts the input table
bits and the output bits, `q'^d + d 2^μ q' + 2^(μd)`, so that, as in `def:word-ram`, the word
length can address the output. A caller whose output is a region of a string of `poly(N)` bits
still runs with words of `O(log N)` bits. -/
def lem_tabulate : Prop :=
  ∃ (K : ℝ) (k r : ℕ) (p : Program Basis.standard r),
    ∀ (μ q d : ℕ), 1 ≤ q → q ≤ 2 ^ μ → 1 ≤ d →
      let n := q ^ d + d * (2 ^ μ * q) + 2 ^ (μ * d)
      WordRAM.RunsWithin p k n (tabulateInput (d := d) (q := q) (μ := μ))
        (fun W tables => WordRAM.pack W (tabulateResult tables))
        ⌊K * ((d * q * 2 ^ (μ * d) : ℕ) : ℝ)⌋₊

open Classical in
/-- `lem:tree-arrays`. The padded array at the node reached by a root-to-node chain has at
`(κ, z)` the parity of its occurrences in the corresponding list. The chain uses the
zero-extended root array and the masked child tasks with their common stage labels. The
identity holds for every such chain, in particular throughout the tree of `thm:depir-t`. -/
def lem_tree_arrays : Prop :=
  ∀ (n J jStar j e : ℕ) (Alphabet X I O : Type) (D : ℕ)
    (task : PolynomialSelectorTask (Bits n) Alphabet X I O D) (diamond : Alphabet)
    (path : TreeArrayPath n J jStar j e task diamond) (hD : D ≤ lagrangeWidth j)
    (db : Bits n) (κ : I) (z : Fin (lagrangeWidth j) → Alphabet),
    padArray hD diamond (task.arrays db κ) z = ((path.entries db).count (κ, z) : F2)

end DesignPIR.Legacy.Statements
