import DesignPIR.Defs.Designs

/-! # Product tasks and the scheme of a design (“Preliminaries” and “The scheme of a design”) -/

namespace DesignPIR

/-- `def:product-task`. A collection of bit arrays `ξ_κ`, each indexed by words of length `D`
over `Σ`, with one array for each component `κ ∈ I`. -/
abbrev ProductArrays (Alphabet : Type) (D : ℕ) (I : Type) := I → (Fin D → Alphabet) → F2

/-- `def:product-task`. A family `τ` with one selector `Σ → F₂` for each component and
position. -/
abbrev ProductSelectors (Alphabet : Type) (D : ℕ) (I : Type) := I → Fin D → Alphabet → F2

/-- `def:product-task`. The `κ`-th value is the sum of the corresponding array entries weighted
by the products of the selectors at the letters of each word. -/
def productTask (Alphabet : Type) [Fintype Alphabet] (D : ℕ) (I : Type) [Finite I]
    {DB : Type} [Finite DB] (_arity : 1 ≤ D) (ξ : I → DB → (Fin D → Alphabet) → F2) : DB → ProductSelectors Alphabet D I → (I → F2) :=
  fun db τ κ => ∑ z : Fin D → Alphabet, ξ κ db z * ∏ p, τ κ p (z p)

/-- `def:product-task`. An `s`-server scheme with a family of selectors as target and one bit
value per component. -/
abbrev ProductScheme (DB Alphabet : Type) [Finite DB] [Fintype Alphabet]
    (D : ℕ) (I : Type) [Finite I] (_arity : 1 ≤ D) (s : ℕ) :=
  Scheme DB (ProductSelectors Alphabet D I) (I → F2) s

/-- `def:product-task` and `thm:design-to-pir`. The point selector at position `p` is the
indicator of the letter `i_p`. -/
def pointSelectors {X Alphabet : Type} [DecidableEq Alphabet] (i : X → Alphabet) : X → Alphabet → F2 :=
  fun p γ => if γ = i p then 1 else 0

/-- `thm:design-to-pir`. Extend selectors from `D` to `w` positions by the indicator of the
padding letter `diamond` at each new position. -/
def padSelectors {Alphabet : Type} [DecidableEq Alphabet] {D w : ℕ} (h : D ≤ w)
    (diamond : Alphabet) (τ : Fin D → Alphabet → F2) : Fin w → Alphabet → F2 :=
  fun p => Fin.addCases τ (pointSelectors (fun _ : Fin (w - D) => diamond))
    (Fin.cast (Nat.add_sub_of_le h).symm p)

/-- `thm:design-to-pir`. The padded array agrees with the original array on words whose
new positions all contain `diamond`. Its entries on the other words are zero. -/
def padArray {Alphabet : Type} [DecidableEq Alphabet] {D w : ℕ} (h : D ≤ w)
    (diamond : Alphabet) (ξ : (Fin D → Alphabet) → F2) (z : Fin w → Alphabet) : F2 :=
  if ∀ p : Fin (w - D), z (Fin.cast (Nat.add_sub_of_le h) (Fin.natAdd D p)) = diamond then
    ξ (fun p => z (Fin.castLE h p))
  else 0

/-- `lem:shift-identity` and `thm:design-to-pir`. The coordinates of a table family for a
dictionary `S` are the pairs of a dictionary set and a word on that set. -/
abbrev TableCoordinate (Alphabet : Type) {X : Type} (S : Finset (Finset X)) :=
  (u : S) × ((p : (u : Finset X)) → Alphabet)

/-- `lem:shift-identity` and `thm:design-to-pir`. The entry of `sel(τ)` at `(a, γ)` is the
product of the selectors at the letters of `γ` on `a`. For a query dictionary the same formula
gives the shift table `δ(τ)`. -/
def selectorVector {Alphabet X : Type} {S : Finset (Finset X)} (τ : X → Alphabet → F2)
    (c : TableCoordinate Alphabet S) : F2 :=
  ∏ p : (c.1 : Finset X), τ p (c.2 p)

namespace Scheme

variable {DB Tgt Val A : Type} {s : ℕ}

open Classical in
/-- `thm:design-to-pir`(1). For each target and server, the query is uniform over the entire
space of strings of that server's query length. Each string accounts for `1 / 2^qlen` of the
seeds, written by cross multiplication. -/
def UniformQueries (P : Scheme DB Tgt Val s) : Prop :=
  ∀ (b : Fin s) (i : Tgt) (q : Bits (P.qlen b)),
    Fintype.card (Bits (P.qlen b)) * (Finset.univ.filter fun ω => (P.query i ω).2 b = q).card =
      Fintype.card P.Seed

/-- `thm:design-to-pir`(2). For each server and each query, a linear map on the space of arrays
computes the answer from the arrays of every database. -/
def AnswersLinearIn [AddCommGroup A] [Module F2 A] (P : Scheme DB Tgt Val s)
    (encode : DB → A) : Prop :=
  ∀ (b : Fin s) (q : Bits (P.qlen b)), ∃ L : A →ₗ[F2] Bits (P.alen b),
    ∀ db, P.answer b db q = L (encode db)

/-- `thm:design-to-pir`(2). For every state, reconstruction into the value space is linear in
the full tuple of answer strings. -/
def LinearReconstructionVector [AddCommGroup Val] [Module F2 Val]
    (P : Scheme DB Tgt Val s) : Prop :=
  ∀ st : P.State, IsLinearMap F2 (P.reconstruct st)

end Scheme

end DesignPIR
