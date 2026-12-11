import DesignPIR.Defs.RowPoly

/-! # Statements from “Preliminaries” -/

namespace DesignPIR.Statements

open Finset Polynomial

/-- `lem:char2-fields`. Finite fields of size `2^m` have dimension `m` and a cyclic group
of units, whose generators give power bases. Frobenius powers in characteristic two are
`F₂`-linear and binary expansion factors any power into `wt(e)` such maps. Over any field,
Lagrange interpolation gives the polynomial and, with at least one node, its top possible
coefficient. The trace
of a finite field of characteristic two is the sum of the Frobenius powers, is nonzero,
and gives the unique trace representation of every linear functional. -/
def lem_char2_fields : Prop :=
  (∀ m : ℕ, 1 ≤ m →
    let K := GaloisField 2 m
    Nat.card K = 2 ^ m ∧ Module.finrank F2 K = m ∧
    IsCyclic Kˣ ∧ Nat.card Kˣ = 2 ^ m - 1 ∧
    (∀ z : K, z ≠ 0 → z ^ (2 ^ m - 1) = 1) ∧
    ∀ θ : Kˣ, (∀ u : Kˣ, u ∈ Subgroup.zpowers θ) →
      ∃ B : Module.Basis (Fin m) F2 K, ∀ j : Fin m, B j = (θ : K) ^ (j : ℕ)) ∧
  (∀ (K : Type) [Field K] [CharP K 2],
    letI : Algebra F2 K := ZMod.algebra K 2
    (∀ j : ℕ, IsLinearMap F2 (fun z : K => z ^ (2 ^ j : ℕ))) ∧
    ∀ e : ℕ,
      e.bitIndices.length = wt e ∧
      ∀ z : K, z ^ e = (e.bitIndices.map fun j => z ^ (2 ^ j : ℕ)).prod) ∧
  (∀ (K : Type) [Field K] (N : ℕ) (x : Fin N → K) (Q : Polynomial K),
    Function.Injective x → Q.degree < (N : WithBot ℕ) →
    Q = Lagrange.interpolate univ x (fun k => Q.eval (x k)) ∧
    (1 ≤ N → Q.coeff (N - 1) = ∑ k : Fin N, Q.eval (x k) * ∏ l ∈ univ.erase k, (x k - x l)⁻¹)) ∧
  (∀ m : ℕ, 1 ≤ m →
    let K := GaloisField 2 m
    (∀ z : K, algebraMap F2 K (Algebra.trace F2 K z) = ∑ j : Fin m, z ^ (2 ^ (j : ℕ) : ℕ)) ∧
    Algebra.trace F2 K ≠ 0 ∧
    ∀ μ : K →ₗ[F2] F2, ∃! c : K, ∀ z : K, μ z = Algebra.trace F2 K (c * z))

/-- `lem:min-servers`. If all `s` servers can collude, the answers of a correct,
`t`-private PIR scheme must contain at least `n` bits in total. -/
def lem_min_servers : Prop :=
  ∀ (n s t : ℕ) (P : PIRScheme n s), 2 ≤ n → 1 ≤ t → 1 ≤ s → s ≤ t →
    P.Correct (pirTask n) → P.TPrivate t → n ≤ ∑ b, P.alen b

end DesignPIR.Statements
