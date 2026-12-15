import DesignPIR.Defs.TimeTables
import DesignPIR.Defs.AddressBoundedRAM

/-! # Tabulation and component arrays in “Running times” -/

namespace DesignPIR.Statements

open Cslib.WordRAM

/-- `lem:tabulate`. A single program tabulates the product-sum from the packed tables of
`A` and `Φ` for every summary width `μ`, alphabet size `1 ≤ q' ≤ 2^μ` and `d ≥ 1`.
It uses `O(n)` addresses for `n = q'^d + d 2^μ q' + 2^(μd)`, the total input and output bit
count, and takes `O(d q' 2^(μd))` steps. The tabulation interface numbers its input and
output entries as in `tabulateInput` and `tabulateResult`. -/
def lem_tabulate : Prop :=
  ∃ (K Kaddr : ℝ) (r : ℕ) (p : Program Basis.standard r),
    ∀ (μ q d : ℕ), 1 ≤ q → q ≤ 2 ^ μ → 1 ≤ d →
      let n := q ^ d + d * (2 ^ μ * q) + 2 ^ (μ * d)
      WordRAM.RunsWithinAddressBound p n ⌊Kaddr * (n : ℝ)⌋₊
        (tabulateInput (d := d) (q := q) (μ := μ))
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

end DesignPIR.Statements
