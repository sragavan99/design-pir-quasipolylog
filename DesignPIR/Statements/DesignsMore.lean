import DesignPIR.Defs.DesignsMore
import DesignPIR.Defs.RowPoly

/-! # Further statements of “Designs” (designs and lifting) -/

namespace DesignPIR.Statements

open Finset

open Classical in
/-- `lem:normalise`. (1) The covering terms of a design with at least one entry sum to a
design. (2) In the inclusion–exclusion sieve, each monomial of `g` together with `a`
covers the positions outside `s`. Summing the substitutions that zero entries meeting
`v ⊆ s ∖ a` retains exactly the monomials that together with `a` cover all positions. -/
def lem_normalise : Prop :=
  (∀ (X : Type) [Fintype X] [DecidableEq X] (F : MLPoly X), IsDesign F →
    IsDesign (F.sumTerms fun m => IsCovering m.1 m.2 ∧ m.2.Nonempty)) ∧
  ∀ (X : Type) [Fintype X] [DecidableEq X] (a s : Finset X)
      (M : Finset (Finset (Finset X))),
    a ⊆ s → (∀ S ∈ M, univ \ s ⊆ a ∪ S.biUnion id) →
    let g := fun y : Finset X → F2 => ∑ S ∈ M, cubeMono S y
    ∀ y : Finset X → F2,
      (∑ v ∈ (s \ a).powerset, g (fun u => if Disjoint u v then y u else 0)) =
        ∑ S ∈ M.filter (IsCovering a), cubeMono S y

/-- `lem:shift-identity`. With a design and dictionaries containing its query and answer
sets, the answers to `Y + σ δ(τ)` and `Y`, summed and paired with `sel(τ)`, give `σ`
times the selector-weighted sum of the array. Point selectors give `σ ξ_i`. -/
def lem_shift_identity : Prop :=
  ∀ (w : ℕ) (F : MLPoly (Fin w)), IsDesign F →
    ∀ (Alphabet : Type) [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet]
      (U A : Finset (Finset (Fin w))), F.querySets ⊆ U → F.answerSets ⊆ A →
    ∀ (ξ : (Fin w → Alphabet) → F2) (Y : TableCoordinate Alphabet U → F2) (σ : F2),
      (∀ τ : Fin w → Alphabet → F2,
        dotProduct
          (designAnswer (A := A) F ξ (Y + σ • selectorVector (S := U) τ) +
            designAnswer (A := A) F ξ Y) (selectorVector (S := A) τ) =
          σ * ∑ z, ξ z * ∏ p, τ p (z p)) ∧
      ∀ i : Fin w → Alphabet,
        let τ := pointSelectors i
        dotProduct
          (designAnswer (A := A) F ξ (Y + σ • selectorVector (S := U) τ) +
            designAnswer (A := A) F ξ Y) (selectorVector (S := A) τ) = σ * ξ i

/-- `cor:lifted-seed`. The `ℓ`-fold lift of `y_[k]`, for `k ≥ 1`, is a design on
`(k + 1)2^ℓ - 1` positions with query cap `k`, answer cap `2^ℓ - 1` and table degree
`2^ℓ`. -/
def cor_lifted_seed : Prop :=
  ∀ k ℓ : ℕ, 1 ≤ k →
    let G := iteratedLift (fun _ y => y (univ : Finset (Fin k))) ℓ
    IsDesign G ∧ G.HasQueryCap k ∧ G.HasAnswerCap (2 ^ ℓ - 1) ∧ G.HasTableDegree (2 ^ ℓ)

/-- `prop:lifted-sqrt`. (1) The lifted seed design `G` with `d = 2^ℓ` has at most
`(d(k+1))^ℓ` query sets and `4^d(k+1)^(d-1)` answer sets. For all sufficiently large
`n`, its scheme with binary alphabet and dictionaries `𝒰(G), 𝒜(G)` achieves total
communication `2^{O(√(log n log log n))}` with correctness and privacy. (2) Every
design with query cap `k`, answer cap `T` and table degree `d` has `w ≤ dk + T`.
For the lifted seed parameters this is an equality, and `w = (k+1)(T+1)-1`. -/
def prop_lifted_sqrt : Prop :=
  (∀ k ℓ : ℕ, 1 ≤ k →
    let d : ℕ := 2 ^ ℓ
    let G := iteratedLift (fun _ y => y (univ : Finset (Fin k))) ℓ
    G.querySets.card ≤ (d * (k + 1)) ^ ℓ ∧ G.answerSets.card ≤ 4 ^ d * (k + 1) ^ (d - 1)) ∧
  (∃ (K : ℝ) (n₀ : ℕ), ∀ n ≥ n₀, ∃ k ℓ : ℕ,
    1 ≤ k ∧ n ≤ 2 ^ ((k + 1) * 2 ^ ℓ - 1) ∧
    let G := iteratedLift (fun _ y => y (univ : Finset (Fin k))) ℓ
    ∃ P : PIRScheme n 2,
      P.Correct (pirTask n) ∧ P.TPrivate 1 ∧
      (∀ b, P.qlen b = cost 2 G.querySets ∧ P.alen b = cost 2 G.answerSets) ∧
      (P.comm : ℝ) ≤ Real.rpow 2 (K * Real.sqrt (Real.logb 2 n * loglog n))) ∧
  (∀ (w k T d : ℕ) (F : MLPoly (Fin w)),
    IsDesign F → F.HasQueryCap k → F.HasAnswerCap T → F.HasTableDegree d → w ≤ d * k + T) ∧
  ∀ k ℓ : ℕ, 1 ≤ k →
    let d : ℕ := 2 ^ ℓ
    let T := d - 1
    let w := (k + 1) * 2 ^ ℓ - 1
    w = d * k + T ∧ w = (k + 1) * (T + 1) - 1

end DesignPIR.Statements
