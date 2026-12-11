import DesignPIR.Defs.Tasks

/-! # Further definitions for designs, lifting and lowering (“Designs” and “Two-server PIR”) -/

namespace DesignPIR

open Finset

variable {X : Type} [Fintype X] [DecidableEq X]

/-- A term is covering when its answer set and query sets together cover the positions
(`def:design`, `lem:normalise`). -/
def IsCovering (a : Finset X) (S : Finset (Finset X)) : Prop :=
  a ∪ S.biUnion id = univ

namespace MLPoly

open Classical in
/-- The sum of the terms of `F` satisfying a predicate (`lem:normalise`, `lem:one-per-row`). -/
noncomputable def sumTerms (F : MLPoly X) (keeps : Finset X × Finset (Finset X) → Prop) :
    MLPoly X :=
  fun l y => ∑ m ∈ F.terms.filter keeps, monomial m.1 m.2 l y

/-- The coefficient `f_a(y)` of `λ^a` with the entries fixed at `y`
(`def:design`, `lem:shift-identity`). -/
def answerCoefficient (F : MLPoly X) (a : Finset X) (y : Finset X → F2) : F2 :=
  cubeCoeff (fun l => F l y) a

end MLPoly

/-- The entries `Y[z]` read by a record `z` (`lem:shift-identity`).
A coordinate outside the query dictionary is read as zero. -/
def tableRead {Alphabet : Type} {U : Finset (Finset X)}
    (Y : TableCoordinate Alphabet U → F2) (z : X → Alphabet) : Finset X → F2 :=
  fun u => if h : u ∈ U then Y ⟨⟨u, h⟩, fun p => z p⟩ else 0

/-- The answer vector `Ans(ξ, Y)` (`lem:shift-identity`). Its entry at `(a, γ)` is the
sum of `ξ_z f_a(Y[z])` over the records whose restriction to `a` equals `γ`. -/
def designAnswer {Alphabet : Type} [Fintype Alphabet] [DecidableEq Alphabet]
    (F : MLPoly X) {U A : Finset (Finset X)} (ξ : (X → Alphabet) → F2)
    (Y : TableCoordinate Alphabet U → F2) (c : TableCoordinate Alphabet A) : F2 :=
  ∑ z ∈ univ.filter (fun z : X → Alphabet => (fun p : (c.1 : Finset X) => z p) = c.2),
    ξ z * F.answerCoefficient c.1 (tableRead Y z)

/-- The `ℓ`-fold cycle lift on `(w+1)2^ℓ-1` positions (“The seed design and the cycle lift”,
`cor:lifted-seed`). The renaming maps are the order-preserving identifications of equal position counts. -/
def iteratedLift {w : ℕ} (F : MLPoly (Fin w)) :
    (ℓ : ℕ) → MLPoly (Fin ((w + 1) * 2 ^ ℓ - 1))
  | 0 => rename (Fin.cast (by simp)) F
  | ℓ + 1 => rename (Fin.cast (by
      rw [pow_succ, ← Nat.mul_assoc]
      have h : 0 < (w + 1) * 2 ^ ℓ := by positivity
      omega)) (lift (iteratedLift F ℓ))

/-- The row `{u ∪ s | s ⊆ a, |s| ≤ g}` of an original query set `u` for
`thm:row-barrier`. -/
def loweringRow (u a : Finset X) (g : ℕ) : Finset (Finset X) :=
  (a.powerset.filter fun s => s.card ≤ g).image fun s => u ∪ s

/-- The stage table-degree bound `d_j` of `thm:stages`. -/
def stageTableDegree : ℕ → ℕ
  | 0 => 1
  | j + 1 => 2 * stageTableDegree j + 512 * (j + 1)

end DesignPIR
