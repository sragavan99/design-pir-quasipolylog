import DesignPIR.Defs.Tasks

/-! # Tables and steps for the multi-server schemes (“More servers”) -/

namespace DesignPIR

/-- The coordinate family `𝒫_k` of `prop:binary-recursion` comprises the subsets of `[w]`
of size at most `k`, including the empty set. -/
abbrev BoundedSubset (w k : ℕ) := {u : Finset (Fin w) // u.card ≤ k}

/-- The tables `F₂^{𝒫_k}` of `prop:binary-recursion`. -/
abbrev RecursionTable (w k : ℕ) := BoundedSubset w k → F2

/-- The monomial table `μ(x)` of `lem:one-step-deg` and `prop:binary-recursion`, with entry
`x^u` at `u ∈ 𝒫_k`. -/
def monomialTable {w k : ℕ} (x : Bits w) : RecursionTable w k :=
  fun u => shift x u.val

/-- The vector `λ_s(x)` in `lem:one-step-deg` places the variables of `x^s` at the positions
specified by `φ_s`. Each factor in the product is `1` unless its variable is placed at `q`.
Injectivity gives at most one variable at each position. -/
def placedVariables {w w' : ℕ} {s : Finset (Fin w)} (place : s ↪ Fin w') (x : Bits w) : Bits w' :=
  fun q => ∏ p : s, if place p = q then x p.val else 1

open Classical in
/-- The entries `y_s(Y)` in `lem:one-step-deg`. At a set `u` of size at most `k` the entry
is `Y_{φ_s⁻¹(u)}`, and at all other sets the entry is zero. -/
noncomputable def placedEntries {w w' k : ℕ} {s : Finset (Fin w)} (place : s ↪ Fin w')
    (Y : RecursionTable w k) : Finset (Fin w') → F2 :=
  fun u => if hu : u.card ≤ k then
    Y ⟨(u.preimage place place.injective.injOn).map (Function.Embedding.subtype (· ∈ s)), by
      rw [Finset.card_map, Finset.card_preimage]
      exact (Finset.card_filter_le _ _).trans hu⟩
  else 0

/-- The polynomial `g_Y` in `lem:one-step-deg` for a coefficient vector supported on subsets
of size at most `w'`, a placement of each monomial, and a table `Y`. -/
noncomputable def answerRecursionStep {w w' k : ℕ} (F : MLPoly (Fin w'))
    (place : (s : BoundedSubset w w') → s.val ↪ Fin w')
    (Y : RecursionTable w k) (coeff : RecursionTable w w') : Bits w → F2 :=
  fun x => ∑ s, coeff s * F (placedVariables (place s) x) (placedEntries (place s) Y)

/-- The starting exponent `x₀` in `thm:s-servers`. For `n ≥ 2`, this is the least positive
integer `x` with `2^x - 1 ≥ log₂ n`. Equivalently, `2^x ≥ ⌈log₂ n⌉ + 1`. -/
def binaryRecursionStart (n : ℕ) : ℕ :=
  Nat.clog 2 (Nat.clog 2 n + 1)

/-- The quadratic tables `F₂^{𝒬_w}` of `def:onesided`. The coordinates are the subsets of
`[w]` of size one or two. -/
abbrev QuadraticTable (w : ℕ) := {u : Finset (Fin w) // 1 ≤ u.card ∧ u.card ≤ 2} → F2

/-- `def:onesided`. A one-sided step of answer cap `T` on `w ≥ 1` positions is a function `f`
on quadratic tables such that for every fixed table `y`, the function
`λ ↦ f(y + δ(λ)) + λ^[w]` has Boolean cube degree at most `T`. -/
def IsOneSidedStep {w : ℕ} (f : QuadraticTable w → F2) (T : ℕ) : Prop :=
  1 ≤ w ∧ ∀ y : QuadraticTable w,
    cubeDeg (fun x : Bits w => f (y + fun u => shift x u.val) + shift x Finset.univ) ≤
      (T : WithBot ℕ)

namespace Scheme

variable {DB Tgt : Type} {s : ℕ}

/-- XOR reconstruction (“Schemes with one-bit answers” and `prop:binary-recursion`). Each server
returns one bit and for every state the client outputs the sum of the supplied answer bits. -/
def XorReconstruction (P : Scheme DB Tgt F2 s) : Prop :=
  (∀ b, P.alen b = 1) ∧
    ∀ (st : P.State) (a : (b : Fin s) → Bits (P.alen b)), P.reconstruct st a = ∑ b, ∑ j, a b j

/-- Identical answer algorithms for one-bit replies in `prop:binary-recursion` and
`lem:smooth-code-compile`(b). Every server takes an `M`-bit query and returns the bit
computed by the given algorithm. -/
def HasCommonBitAnswer (P : Scheme DB Tgt F2 s) (M : ℕ) (answer : DB → Bits M → F2) : Prop :=
  ∃ (hQ : ∀ b, P.qlen b = M) (hA : ∀ b, P.alen b = 1),
    ∀ (b : Fin s) (db : DB) (q : Bits M),
      P.answer b db (q ∘ Fin.cast (hQ b)) (Fin.cast (hA b).symm 0) = answer db q

end Scheme

end DesignPIR
