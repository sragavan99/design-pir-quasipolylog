import DesignPIR.Defs.RowPolyMore

/-!
# The finer row polynomials of “A finer row polynomial”

The slope uses the root `Λ`. The leading communication coefficient is `c*`.
-/

namespace DesignPIR

open Finset

/-- In `eq:finer-c` and `thm:main-sharp`, `Λ` is the real root greater than `2` of
`2^(Λ - 1) (Λ - 1)^(Λ - 1) = Λ^Λ`. -/
noncomputable def finerLambda : ℝ :=
  sInf {x : ℝ | 2 < x ∧ (2 : ℝ) ^ (x - 1) * (x - 1) ^ (x - 1) = x ^ x}

/-- The leading communication coefficient `c* = γ_(7 + Λ) / 2` of `thm:main-sharp`. -/
noncomputable def cStar : ℝ := gamma (7 + finerLambda) / 2

/-- In `lem:copies-to-row` and `lem:adaptive-tree`, each monomial has degree at most one in the
variables of each block. -/
def one_variable_per_block {ℓ D : ℕ} (F : MvPolynomial (Fin ℓ × Fin D) F2) : Prop :=
  ∀ β ∈ F.support, ∀ j : Fin ℓ, (∑ i : Fin D, β (j, i)) ≤ 1

/-- The robustness identity of `eq:finer-robust` requires that if at most `h - 1` copies differ from `b`, evaluating `F` on the copies
returns the product of the coordinates of `b`. -/
def copies_compute_product {ℓ D : ℕ} (h : ℕ) (F : MvPolynomial (Fin ℓ × Fin D) F2) : Prop :=
  ∀ (b : Bits D) (v : Fin ℓ → Bits D), hammingDist v (fun _ => b) ≤ h - 1 →
    MvPolynomial.eval (fun ji => v ji.1 ji.2) F = ∏ i, b i

/-- In `def:admissible`, `Ξ(i)` is `(5/36) 2^(i/2)` for even `i` and `(2/9) 2^((i-1)/2)` for
odd `i`. The integer exponents include negative values. -/
noncomputable def admissibleBound (i : ℤ) : ℝ :=
  if Even i then (5 / 36) * (2 : ℝ) ^ (i / 2) else (2 / 9) * (2 : ℝ) ^ ((i - 1) / 2)

section Flags

variable {V I : Type} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V] [Fintype I]

/-- The weighted count of `def:admissible` is `χ_j(σ) = κ_j(σ) - κ_(j+1)(σ)/2`.
The flag is full from level `dim V` onwards, so the count at the top is zero. -/
noncomputable def weightedCount (flag : DualFlag V) (j : ℕ) (σ : I → Dual V) : ℝ :=
  (outsideCount flag j σ : ℝ) - (outsideCount flag (j + 1) σ : ℝ) / 2

/-- In `def:admissible`, `σ` is `ν`-admissible when `χ_j(σ) ≤ Ξ(ν - j)` at each flag level. -/
def is_finer_admissible (flag : DualFlag V) (ν : ℤ) (σ : I → Dual V) : Prop :=
  ∀ j ≤ Module.finrank F2 V, weightedCount flag j σ ≤ admissibleBound (ν - j)

/-- The premises of `lem:finer-split` for a difference at flag level `p` with power `d`. -/
def finer_split_allowed (flag : DualFlag V) (p d : ℕ) (δ : Difference V I) : Prop :=
  p < Module.finrank F2 V ∧ (∃ a : ℕ, d = 2 ^ a) ∧
  (d : ℝ) + weightedCount flag p δ.forms ≤ δ.count ∧
  ∃ i ∈ δ.detectedRows, δ.forms i ∈ flag.subspace p

open Classical in
/-- A splitting sum from `lem:finer-split` is valid on every `𝓕_k`. Child directions and counts
satisfy (1), the changed slots satisfy (2), and their new forms satisfy (3). -/
def is_finer_split_sum (flag : DualFlag V) (p d : ℕ) (δ : Difference V I)
    (children : List (Difference V I)) : Prop :=
  ∃ v ∈ (flag.subspace p).dualCoannihilator, ∃ μ ∈ flag.subspace (p + 1),
    (∀ (k : ℕ) (X : Type) [AddCommGroup X] [Module F2 X] (g : PointFunction V I X),
      point_degree_at_most k g → δ.apply g = Difference.listSum children g) ∧
    ∀ child ∈ children,
      (child.direction = δ.direction ∨ child.direction = v ∨ child.direction = δ.direction + v) ∧
      (child.count : ℝ) ≤ (max d (δ.count - d) : ℕ) + weightedCount flag p δ.forms ∧
      (univ.filter fun i => child.forms i ≠ δ.forms i).card ≤ d ∧
      ∀ i, child.forms i ≠ δ.forms i → i ∈ δ.detectedRows ∧
        (child.forms i = μ ∨ child.forms i = δ.forms i + μ) ∧
        child.forms i ∉ flag.subspace p

end Flags

/-- The finite rooted trees used in `lem:finer-leaf` and `lem:finer-chain`. A branch records
the flag level and power of a split, and orders its summands by child index. -/
inductive FinerSplitTree (V I : Type) [AddCommGroup V] [Module F2 V] where
  | leaf (δ : Difference V I)
  | branch (δ : Difference V I) (p d : ℕ) (children : List (FinerSplitTree V I))

namespace FinerSplitTree

variable {V I : Type} [AddCommGroup V] [Module F2 V]

/-- The root difference of a finer split tree (`lem:finer-leaf`). -/
def root : FinerSplitTree V I → Difference V I
  | .leaf δ | .branch δ _ _ _ => δ

/-- The subtree at a path of child indices in `lem:finer-leaf`. -/
def subtree (tree : FinerSplitTree V I) : List ℕ → Option (FinerSplitTree V I)
  | [] => some tree
  | i :: path => match tree with
    | .leaf _ => none
    | .branch _ _ _ children => (children[i]?).bind (fun child => child.subtree path)

/-- The parent differences, flag levels and powers traversed along a path in `lem:finer-leaf`,
in order from the root, including the split used to reach the node at the path. -/
def pathSplits (tree : FinerSplitTree V I) : List ℕ → List (Difference V I × ℕ × ℕ)
  | [] => []
  | i :: path => match tree with
    | .leaf _ => []
    | .branch δ p d children => match children[i]? with
      | none => []
      | some child => (δ, p, d) :: child.pathSplits path

/-- The split levels strictly increase along every path, as in `lem:finer-leaf` and
`lem:finer-chain`. -/
def levels_increase (tree : FinerSplitTree V I) : Prop :=
  ∀ path node, tree.subtree path = some node →
    ((tree.pathSplits path).map fun ⟨_, p, _⟩ => p).Pairwise (· < ·)

/-- The split tree in `lem:finer-leaf` uses a fixed splitting sum for each parent, level and
power. Every branch uses this sum as its children, and satisfies the split premises. -/
def is_split_tree [FiniteDimensional F2 V] [Fintype I] (tree : FinerSplitTree V I)
    (flag : DualFlag V) : Prop :=
  ∃ splitSum : Difference V I → ℕ → ℕ → List (Difference V I),
    ∀ path δ p d children, tree.subtree path = some (.branch δ p d children) →
      children ≠ [] ∧ finer_split_allowed flag p d δ ∧
      is_finer_split_sum flag p d δ (splitSum δ p d) ∧
      children.map root = splitSum δ p d

end FinerSplitTree

/-- For `U ≥ 2`, the rule in `lem:finer-chain` uses the power `M` with `M/2 < U ≤ M` to
determine the level and power of the split. The identity for `M` in terms of the level holds
in both cases. -/
def finer_split_rule (ν : ℤ) (U p d : ℕ) : Prop :=
  2 ≤ U ∧ ∃ a : ℕ, let M : ℕ := 2 ^ a
    ((M : ℝ) / 2 < U ∧ U ≤ M) ∧
    (if 36 * U > 23 * M then (p : ℤ) = ν - 2 * (a : ℤ) ∧ d = M / 2
      else (p : ℤ) = ν - 2 * (a : ℤ) + 1 ∧ d = M / 4) ∧
    (M : ℝ) = (2 : ℝ) ^ ⌈((ν : ℝ) - p) / 2⌉

end DesignPIR
