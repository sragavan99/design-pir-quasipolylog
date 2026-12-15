import DesignPIR.Defs.Tower
import DesignPIR.Defs.TowerWithGenerators

/-! # Statements for the Lagrange tower and the row forms used to lower its terms -/

namespace DesignPIR.Statements

open Finset
open Lib.Lowering (invariantRow packedAnswer rowSum)

/-- `lem:row-forms`. The packed answer gives the full answer monomial. Both the packed answer
and the row form `ξ` are invariant under shifts. Frobenius powers raise the basis coefficients
of these forms to the corresponding power. -/
def lem_row_forms : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (a : Finset X) (S : Finset (Finset X))
    (e : Module.Basis a F2 (GaloisField 2 a.card)),
    0 < a.card → 0 < S.card →
    let K := GaloisField 2 a.card
    let bit := algebraMap F2 K
    let α := packedAnswer e
    let ζ := rowSum e
    let ξ := invariantRow e
    (∀ l y, bit (shift l a) = 1 + α l y ^ (2 ^ a.card - 1)) ∧
    (∀ l y, α l (y + shift l) = α l y) ∧
    (∀ u ∈ S, ∀ l y,
      ξ u l y = ζ u l y + α l y * bit (y u) ∧
      ξ u l y = ∑ p : a, e p * (bit (y (insert p.1 u)) + bit (l p.1) * bit (y u)) ∧
      ξ u l (y + shift l) = ξ u l y) ∧
    ∀ (t : ℕ) l y,
      α l y ^ (2 ^ t : ℕ) = ∑ p : a, e p ^ (2 ^ t : ℕ) * (1 + bit (l p.1)) ∧
      ∀ u ∈ S, ξ u l y ^ (2 ^ t : ℕ) =
        ∑ p : a, e p ^ (2 ^ t : ℕ) * (bit (y (insert p.1 u)) + bit (l p.1) * bit (y u))

/-- `lem:gap-one`. For every primitive generator, gap-one lowering in its increasing power basis preserves the
difference of the original term. Its original rows are pairwise disjoint. Each resulting term
has a proper subset of the original answer set and exactly one query set from each original
row. Every original isolated position stays isolated in the corresponding new query set. -/
def lem_gap_one : Prop :=
  ∀ (w : ℕ) (a : Finset (Fin w)) (S : Finset (Finset (Fin w))) (ha : 0 < a.card)
    (B : PrimitivePowerBasis a.card),
    1 ≤ S.card → S.card ≤ 2 ^ a.card - 1 → HasIsolatedPositions a S →
    let G := gapOneLoweringWith a ha B S
    diff G = diff (monomial a S) ∧
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v → Disjoint (loweringRow u a 1) (loweringRow v a 1)) ∧
    ∀ m ∈ G.terms, m.1 ⊂ a ∧ m.2.card = S.card ∧
      ∃ v : S → Finset (Fin w),
        univ.image v = m.2 ∧
        (∀ u : S, v u = u.1 ∨ ∃ p ∈ a, v u = insert p u.1) ∧
        ∀ (u : S) p, IsIsolatedPosition a S u.1 p → IsIsolatedPosition m.1 m.2 (v u) p

/-- `lem:tower`. For every choice of generators, the stage-`j` polynomial is a design with query cap `k_j` and answer cap `j`.
Each term of the design and of every intermediate polynomial has exactly `2^j` entries,
each with an isolated position. The coefficient of an answer monomial is the sum of the
entry monomials of all the terms with that answer set. -/
def lem_tower : Prop :=
  ∀ (choices : LagrangeFieldChoices) (j : ℕ),
    let H := lagrangeTowerWith choices j
    IsDesign H ∧ H.HasQueryCap (lagrangeQueryCap j) ∧ H.HasAnswerCap j ∧
    (∀ m ∈ H.terms, m.2.card = 2 ^ j ∧ HasIsolatedPositions m.1 m.2) ∧
    (0 < j → ∀ steps ≤ j - 1, ∀ m ∈ (lagrangeStagePolynomialWith choices j steps).terms,
      m.2.card = 2 ^ j ∧ HasIsolatedPositions m.1 m.2) ∧
    ∀ a y, H.answerCoefficient a y =
      ∑ m ∈ H.terms.filter (fun m => m.1 = a), ∏ u ∈ m.2, y u

/-- `cor:lagrange-tower`. For every choice of generators, the first stage with width at least `log₂ n` gives a two-server
PIR scheme for `n ≥ 2` with the full capped dictionaries. Its per-server communication is
at most `2^((J^3 + J^2)/2 + 3)` and, eventually, `2^O((log₂ log₂ n)^3)` with an absolute
constant. The bounds on `J` are those used in the proofs of `thm:depir-two` and `thm:depir-t`.
The capped-set count is the general estimate used in `lem:stage-expansion`,
`lem:block-summary` and `lem:joint-mask`. The last part says that every scheme of `H_J`
(`IsLagrangePIRSchemeWith`), whatever its record encoding and coordinate bijections, is correct
and `1`-private with these lengths; the subsection "Running times" fixes the encoding. -/
def cor_lagrange_tower : Prop :=
  (∀ w k : ℕ, (cappedDictionary (X := Fin w) k).card ≤ (w + 1) ^ k) ∧
  ∃ (K : ℝ) (n₀ : ℕ), 0 < K ∧ 2 ≤ n₀ ∧
    ∀ (choices : LagrangeFieldChoices) (n : ℕ), 2 ≤ n →
      let J := firstTreeStage n
      Real.logb 2 (n : ℝ) ≤ lagrangeWidth J ∧
      (2 : ℝ) ^ J < 1 + Real.logb 2 (n : ℝ) ∧
      (J : ℝ) < 1 + loglog n ∧
      (∃ P : PIRScheme n 2,
        IsLagrangePIRSchemeWith choices J P ∧ P.Correct (pirTask n) ∧ P.TPrivate 1 ∧
        ∀ b : Fin 2,
          P.qlen b = cost 2 (lagrangeQueryDictionary J) ∧
          P.alen b = cost 2 (lagrangeAnswerDictionary J) ∧
          P.qlen b + P.alen b ≤ 2 ^ ((J ^ 3 + J ^ 2) / 2 + 3) ∧
          (n₀ ≤ n → ((P.qlen b + P.alen b : ℕ) : ℝ) ≤ (2 : ℝ) ^ (K * loglog n ^ 3))) ∧
      ∀ P : PIRScheme n 2, IsLagrangePIRSchemeWith choices J P →
        P.Correct (pirTask n) ∧ P.TPrivate 1 ∧
        ∀ b : Fin 2,
          P.qlen b = cost 2 (lagrangeQueryDictionary J) ∧
          P.alen b = cost 2 (lagrangeAnswerDictionary J)

end DesignPIR.Statements
