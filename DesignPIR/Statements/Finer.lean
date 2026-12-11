import DesignPIR.Defs.Finer

/-!
# “A finer row polynomial” and the sharper bound of “Two-server PIR”
-/

namespace DesignPIR.Statements

open Finset Filter Asymptotics MvPolynomial

/-- `thm:row-poly-finer` gives a row polynomial of gap `h` in `D` variables for all
`h, D ≥ 1`, with `log deg P ≤ (7 + Λ)h + 3 log D` and entry degree at most `D + 8h`. -/
def thm_row_poly_finer : Prop := RowPolySlope (7 + finerLambda) 0

/-- `lem:copies-to-row` asserts that substituting `X_(j,i) = Z_i^(2^j)` in a polynomial using at most
one variable per block and satisfying the robustness identity gives a row polynomial of gap `h`,
degree at most `2^ℓ - 1`, and entry degree at most `ℓ`. -/
def lem_copies_to_row : Prop :=
  ∀ (h D ℓ : ℕ) (F : MvPolynomial (Fin ℓ × Fin D) F2),
    1 ≤ h → 1 ≤ D → 1 ≤ ℓ → one_variable_per_block F → copies_compute_product h F →
    let P : MvPolynomial (Fin D) F2 := aeval (fun ji => X ji.2 ^ (2 ^ ji.1.val : ℕ)) F
    IsRowPoly h P ∧ P.totalDegree ≤ 2 ^ ℓ - 1 ∧ entryDeg P ≤ ℓ

/-- `lem:adaptive-tree` gives a robust one-variable-per-block polynomial on `ℓ₀ + h - 1`
copies from a binary matrix with `ℓ₀` rows and image weight at least `h` on every nonzero input. -/
def lem_adaptive_tree : Prop :=
  ∀ (h D ℓ₀ : ℕ) (B : Matrix (Fin ℓ₀) (Fin D) F2), 2 ≤ h → 1 ≤ D →
    (∀ z, z ≠ 0 → h ≤ hammingWeight (B.mulVec z)) →
    ∃ F : MvPolynomial (Fin (ℓ₀ + h - 1) × Fin D) F2,
      one_variable_per_block F ∧ copies_compute_product h F

/-- `lem:distance-matrix` gives a binary matrix with `⌈Λ h⌉` rows and `D` columns for
`h ≥ 2` and `1 ≤ D ≤ h - 1`. The image of each nonzero vector has Hamming weight at least `h`. -/
def lem_distance_matrix : Prop :=
  ∀ h D : ℕ, 2 ≤ h → 1 ≤ D → D ≤ h - 1 →
    ∃ B : Matrix (Fin ⌈finerLambda * h⌉₊) (Fin D) F2,
      ∀ z, z ≠ 0 → h ≤ hammingWeight (B.mulVec z)

/-- `lem:small-rows` gives a gap-`h` row polynomial for `h ≥ 2` and `1 ≤ D ≤ h - 1`.
With `ℓ = ⌈Λh⌉ + h - 1`, its degree is at most `2^ℓ - 1` and its entry degree is at most `ℓ`.
Moreover `ℓ < (Λ + 1)h`. -/
def lem_small_rows : Prop :=
  ∀ h D : ℕ, 2 ≤ h → 1 ≤ D → D ≤ h - 1 →
    let ℓ := ⌈finerLambda * h⌉₊ + h - 1
    (ℓ : ℝ) < (finerLambda + 1) * h ∧
      ∃ P : MvPolynomial (Fin D) F2, IsRowPoly h P ∧
        P.totalDegree ≤ 2 ^ ℓ - 1 ∧ entryDeg P ≤ ℓ

/-- `lem:admissible-counts` bounds the unweighted count of a `ν`-admissible tuple `ρ` at
level `j` by `(2/9) 2^(i/2)` for even `i = ν - j` and `(1/6) 2^((i+1)/2)` for odd `i`. -/
def lem_admissible_counts : Prop :=
  ∀ (V I : Type) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V] [Fintype I]
    (flag : DualFlag V) (ν : ℤ) (ρ : I → Dual V), is_finer_admissible flag ν ρ →
    ∀ j ≤ Module.finrank F2 V,
      let i := ν - (j : ℤ)
      (outsideCount flag j ρ : ℝ) ≤
        if Even i then (2 / 9) * (2 : ℝ) ^ (i / 2) else (1 / 6) * (2 : ℝ) ^ ((i + 1) / 2)

/-- `lem:shell` gives a set of points and a family of `d`-subsets for a power of two `d`
and `r ≥ d`. The evaluation formula holds for every multilinear polynomial with coefficients
in any `F₂`-vector space. Every point has weight at most `d` and co-weight at most `max d (r-d)`. -/
def lem_shell : Prop :=
  ∀ r d : ℕ, (∃ a : ℕ, d = 2 ^ a) → d ≤ r →
    ∃ (Z : Finset (Bits r)) (S : Finset (Finset (Fin r))),
      (∀ z ∈ Z, hammingWeight z ≤ d ∧ r - hammingWeight z ≤ max d (r - d)) ∧
      (∀ s ∈ S, s.card = d) ∧
      ∀ (Y : Type) [AddCommGroup Y] [Module F2 Y] (coeff : Finset (Fin r) → Y),
        let f := fun z : Bits r => ∑ s, cubeMono s z • coeff s
        f 0 = (∑ z ∈ Z, f z) + ∑ s ∈ S, coeff s

/-- `lem:finer-direction` gives a vector in `E_p^⊥ \ E_(p+1)^⊥` that at most `χ_p(σ)`
forms of `σ` detect. -/
def lem_finer_direction : Prop :=
  ∀ (V I : Type) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V] [Fintype I]
    (flag : DualFlag V) (p : ℕ) (σ : I → Dual V), p < Module.finrank F2 V →
    ∃ v ∈ (flag.subspace p).dualCoannihilator, v ∉ (flag.subspace (p + 1)).dualCoannihilator ∧
      (detectionCount (v, σ) : ℝ) ≤ weightedCount flag p σ

/-- `lem:finer-split` asserts that a permitted split expresses the parent difference by one
nonempty list of children on all `𝓕_k`. The list has the direction, count and change bounds in
parts (1)–(3). (The paper's list is nonempty: by `lem:shell` it has an odd number of pairs.) -/
def lem_finer_split : Prop :=
  ∀ (V I : Type) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V] [Fintype I]
    (flag : DualFlag V) (p d : ℕ) (δ : Difference V I), finer_split_allowed flag p d δ →
    ∃ children, children ≠ [] ∧ is_finer_split_sum flag p d δ children

/-- `lem:finer-leaf` asserts that below level `j`, splits do not increase the ordinary or weighted counts
at `j`. At a leaf of a tree with increasing split levels, the first split at level `p ≥ j`,
of power `d` and parent count `U`, bounds the increase of the weighted count by
`U/2 + (d/2) 1[p = j]`. -/
def lem_finer_leaf : Prop :=
  ∀ (V I : Type) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V] [Fintype I]
    (flag : DualFlag V) (tree : FinerSplitTree V I), tree.is_split_tree flag →
    ∀ (path : List ℕ) (node : FinerSplitTree V I) (j : ℕ),
      tree.subtree path = some node → j ≤ Module.finrank F2 V →
      let ρ := tree.root.forms
      let σ := node.root.forms
      let splits := tree.pathSplits path
      ((∀ s ∈ splits, s.2.1 < j) → outsideCount flag j σ ≤ outsideCount flag j ρ ∧
        weightedCount flag j σ ≤ weightedCount flag j ρ) ∧
      (tree.levels_increase → node = .leaf node.root →
        ∀ (δ : Difference V I) (p d : ℕ),
          splits.find? (fun s => decide (j ≤ s.2.1)) = some (δ, p, d) →
          weightedCount flag j σ ≤ weightedCount flag j ρ + (δ.count : ℝ) / 2 +
            if p = j then (d : ℝ) / 2 else 0)

/-- `lem:finer-chain` shows that the prescribed rule permits a further split at every leaf
of count at least two, at a level above its ancestors. The rule gives a split tree of `δ(x, 0; ρ)`
with increasing split levels and leaves of count at most one. -/
def lem_finer_chain : Prop :=
  ∀ (V I : Type) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V] [Fintype I]
    (flag : DualFlag V) (ν : ℤ) (ρ : I → Dual V), ν ≤ (Module.finrank F2 V : ℤ) + 1 →
    is_finer_admissible flag ν ρ → ∀ x : V,
    let followsRule := fun tree : FinerSplitTree V I =>
      tree.root = ⟨x, 0, ρ⟩ ∧ tree.is_split_tree flag ∧
      ∀ path δ p d children, tree.subtree path = some (.branch δ p d children) →
        finer_split_rule ν δ.count p d
    (∀ tree, followsRule tree → tree.levels_increase ∧
      ∀ path δ, tree.subtree path = some (.leaf δ) → 2 ≤ δ.count →
        ∃ p d, finer_split_rule ν δ.count p d ∧ finer_split_allowed flag p d δ ∧
          ∀ s ∈ tree.pathSplits path, s.2.1 < p) ∧
    ∃ tree, followsRule tree ∧ tree.levels_increase ∧
      ∀ path δ, tree.subtree path = some (.leaf δ) → δ.count ≤ 1

/-- `lem:finer-tree` expresses `δ(x, 0; ρ)` as a sum on all `𝓕_k` of differences of count at
most one and with `(ν + 5)`-admissible tuples, given `ν`-admissible `ρ` and `ν ≤ m + 1`. -/
def lem_finer_tree : Prop :=
  ∀ (V I : Type) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V] [Fintype I]
    (flag : DualFlag V) (ν : ℤ) (ρ : I → Dual V), ν ≤ (Module.finrank F2 V : ℤ) + 1 →
    is_finer_admissible flag ν ρ → ∀ x : V,
    ∃ children : List (Difference V I),
      (∀ child ∈ children, child.count ≤ 1 ∧ is_finer_admissible flag (ν + 5) child.forms) ∧
      ∀ (k : ℕ) (Y : Type) [AddCommGroup Y] [Module F2 Y] (g : PointFunction V I Y),
        point_degree_at_most k g → (Difference.mk x 0 ρ).apply g = Difference.listSum children g

/-- `lem:finer-quotient` says that the tuple of forms vanishing at a nonzero `w` is still
`ν`-admissible in the dual of the quotient by `w`, with the flag of `lem:flag-restrict`. -/
def lem_finer_quotient : Prop :=
  ∀ (V I : Type) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V] [Fintype I]
    (flag : DualFlag V) (w : V) (ν : ℤ) (σ : I → Dual V),
    1 ≤ Module.finrank F2 V → w ≠ 0 → is_finer_admissible flag ν σ →
    let δ : Difference V I := ⟨w, 0, σ⟩
    ∀ flag' : DualFlag δ.PointQuotient, quotientFlagMatches flag δ.direction flag' →
      is_finer_admissible flag' ν δ.quotientForms

/-- `lem:finer-interp` expands each evaluation at `(x; ρ)` on `𝓕_k` as a sum of evaluations
with at most `k` forms detecting their point, given `ν`-admissible `ρ` and, when `k ≥ 1`,
`m ≥ ν + 6k - 7`. -/
def lem_finer_interp : Prop :=
  ∀ (V I : Type) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V] [Fintype I]
    (flag : DualFlag V) (k : ℕ) (ν : ℤ) (ρ : I → Dual V),
    is_finer_admissible flag ν ρ → (1 ≤ k → ν + 6 * (k : ℤ) - 7 ≤ Module.finrank F2 V) →
    ∀ x : V, ∃ L : List (Evaluation V I), is_evaluation_expansion k (x, ρ) L

/-- `cor:finer-identity` uses `ν₀ = 2⌈log(36D/5)⌉`. For `h ≥ 2` and `D ≥ 1`, dimension
`m ≥ ν₀ + 6h - 13` suffices for every interpolation identity target `(V, e, φ)` with `φ(e)=1`.
At equality the dimension satisfies `m - 1 < 6h - 6 + 2 log D`. -/
def cor_finer_identity : Prop :=
  ∀ h D m : ℕ, 2 ≤ h → 1 ≤ D →
    let ν₀ : ℤ := 2 * ⌈Real.logb 2 (36 * (D : ℝ) / 5)⌉
    (ν₀ + 6 * (h : ℤ) - 13 ≤ m →
      ∀ (V : Type) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V],
        Module.finrank F2 V = m → ∀ (e : V) (φ : Dual V), φ e = 1 →
        ∃ L : List (Evaluation V (Fin D)), is_interpolation_identity h e φ L) ∧
    ((m : ℤ) = ν₀ + 6 * (h : ℤ) - 13 → (m : ℝ) - 1 < 6 * (h : ℝ) - 6 + 2 * Real.logb 2 D)

/-- `thm:main-sharp` gives a correct, 1-private, one-round 2-server PIR scheme for all
sufficiently large `n`, with linear answers, linear reconstruction, and
`log C ≤ c* (log log n)^2 + o((log log n)^2)`, where `c* = γ_(7 + Λ)/2 < 3.777`. -/
def thm_main_sharp : Prop :=
  cStar < 3.777 ∧
    ∃ (f : ℕ → ℝ) (n₀ : ℕ), f =o[atTop] (fun n => loglog n ^ 2) ∧
      ∀ n ≥ n₀, ∃ P : PIRScheme n 2,
        P.Correct (pirTask n) ∧ P.TPrivate 1 ∧ P.LinearAnswers ∧ P.LinearReconstruction ∧
        Real.logb 2 P.comm ≤ cStar * loglog n ^ 2 + f n

end DesignPIR.Statements
