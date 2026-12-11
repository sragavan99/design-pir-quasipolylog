import DesignPIR.Defs.DesignsMore
import DesignPIR.Defs.RowPoly

/-! # Further statements of “Two-server PIR” (lowering and stage designs) -/

namespace DesignPIR.Statements

open Finset MvPolynomial

/-- `lem:homogeneous`. For arbitrary natural numbers `D` and `Q`, homogenizing
`P(Z+b)` to degree `Q` for a polynomial `P` in `D` variables of degree at most `Q`
gives the degree-`Q` homogenization of `P` with each `Z_i` replaced by `Z_i + b_i Z_0`.
The sums use the supports of `P` and its translate. The lowering setup takes
`D ≥ 1` and `Q = 2^r - 1`. -/
def lem_homogeneous : Prop :=
  ∀ (D Q : ℕ) (P : MvPolynomial (Fin D) F2) (b : Fin D → F2), P.totalDegree ≤ Q →
    let Z₀ : MvPolynomial (Fin (D + 1)) F2 := X 0
    let Z := fun i : Fin D => (X i.succ : MvPolynomial (Fin (D + 1)) F2)
    let P' := translate P b
    (∑ β ∈ P.support, C (P.coeff β) * Z₀ ^ (Q - (∑ i, β i)) *
      ∏ i, (Z i + C (b i) * Z₀) ^ β i) =
    ∑ β ∈ P'.support, C (P'.coeff β) * Z₀ ^ (Q - (∑ i, β i)) * ∏ i, Z i ^ β i

/-- `lem:one-per-row`. Suppose an invariant polynomial `H` takes its query sets from
pairwise disjoint rows and has at most one entry per row in every term. In the sum of
terms that use every row, replacing every entry `y_v` from row `i₀` by `λ^v` gives zero. -/
def lem_one_per_row : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (D : ℕ) (R : Fin D → Finset (Finset X)),
    Pairwise (fun i j => Disjoint (R i) (R j)) →
    ∀ H : MLPoly X, diff H = 0 →
    (∀ m ∈ H.terms, ∀ v ∈ m.2, ∃ i, v ∈ R i) →
    (∀ m ∈ H.terms, ∀ i, (m.2.filter fun v => v ∈ R i).card ≤ 1) →
    ∀ i₀ : Fin D,
      (fun l y => H.sumTerms (fun m => ∀ i, ∃ v ∈ m.2, v ∈ R i) l
        (fun v => if v ∈ R i₀ then shift l v else y v)) = (0 : MLPoly X)

/-- `thm:row-barrier`. Suppose the rows `R_i = {u_i ∪ s | s ⊆ a, |s| ≤ g}` of a term
`τ = λ^a ∏ᵢ y_{u_i}` are pairwise disjoint. (1) If `ΔG = Δτ` and every query set of
`G` belongs to a row, with at most one entry per row in every term, some term has at
least `|a| - g - min_i |u_i ∩ a|` answer positions. (2) If `g = 1`, some `u_i` is
disjoint from `a`, and `h ≥ 2`, every `G` with `ΔG = Δτ` satisfying points (1) and
(2) of `prop:lowering` for gap `h` has a term with two entries in one row. -/
def thm_row_barrier : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (D : ℕ) (a : Finset X) (u : Fin D → Finset X)
      (g : ℕ) (hD : 1 ≤ D), a.Nonempty →
    let R := fun i => loweringRow (u i) a g
    Pairwise (fun i j => Disjoint (R i) (R j)) →
    let τ := DesignPIR.monomial a (univ.image u)
    let minOverlap := univ.inf' ⟨⟨0, hD⟩, mem_univ _⟩ fun i => (u i ∩ a).card
    (∀ G : MLPoly X, diff G = diff τ →
      (∀ m ∈ G.terms, ∀ v ∈ m.2, ∃ i, v ∈ R i) →
      (∀ m ∈ G.terms, ∀ i, (m.2.filter fun v => v ∈ R i).card ≤ 1) →
      ∃ m ∈ G.terms, a.card ≤ m.1.card + g + minOverlap) ∧
    (g = 1 → (∃ i, Disjoint (u i) a) →
      ∀ h : ℕ, 2 ≤ h → ∀ G : MLPoly X, diff G = diff τ →
      (∀ m ∈ G.terms, (m.1 ⊆ a ∧ m.1.card + h ≤ a.card) ∧
        (∀ v ∈ m.2, ∃ i, v = u i ∨ ∃ p ∈ a, v = insert p (u i))) →
      ∃ m ∈ G.terms, ∃ i, 2 ≤ (m.2.filter fun v => v ∈ R i).card)

/-- `thm:stages`. At every stage `j ≥ 0` there is a design on `2^(j+1)-1` positions
with query cap `1 + 64j`, answer cap `64(j+1)` and table degree at most `d_j`, where
`d_0 = 1` and `d_{j+1} = 2 d_j + 512(j+1)`. The bound satisfies `d_j < 2^(j+11)`. -/
def thm_stages : Prop :=
  ∀ j : ℕ,
    (∃ G : MLPoly (Fin (2 ^ (j + 1) - 1)),
      IsDesign G ∧ G.HasQueryCap (1 + 64 * j) ∧ G.HasAnswerCap (64 * (j + 1)) ∧
        G.HasTableDegree (stageTableDegree j)) ∧
    stageTableDegree j < 2 ^ (j + 11)

end DesignPIR.Statements
