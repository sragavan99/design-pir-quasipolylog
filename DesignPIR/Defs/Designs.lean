import DesignPIR.Defs.Schemes

/-!
# Designs (`def:design`) and the cycle lift (“Designs”)

## Representation

`def:design` takes `𝓡_X`, the multilinear polynomials over `F_2` in variables `λ_p` (`p ∈ X`)
and entries `y_u` (`u ⊆ X`), and by `lem:boolean-cube` identifies them with functions
`{0,1}^X × {0,1}^{2^X} → F_2`. Here an element of `𝓡_X` **is** such a function (`MLPoly X`).
Its terms are read off by the coefficient formula of `lem:boolean-cube`,
`c_R = ∑_{R' ⊆ R} g(1_{R'})`, applied to the variables `(λ, y)`: the coefficient of
`λ^a y^S` is `∑_{a' ⊆ a} ∑_{S' ⊆ S} F(1_{a'}, 1_{S'})` (`MLPoly.coeff`). The terms are the
monomials with coefficient `1` (`MLPoly.terms`). By `lem:boolean-cube` these are exactly the
monomials of the unique multilinear polynomial that represents the function.

Positions `[w] = {1, …, w}` are `Fin w = {0, …, w-1}`. The cycle lift reads positions modulo
`2w + 1`; `Fin (2w+1)` has that arithmetic.
-/

namespace DesignPIR

open Finset

variable {X : Type} [Fintype X] [DecidableEq X]

variable (X) in
/-- `𝓡_X`, identified with functions on the cube (`def:design`, `lem:boolean-cube`): a value
`F l y` for every `λ ∈ {0,1}^X` and `y ∈ {0,1}^{2^X}`. -/
abbrev MLPoly := (X → F2) → (Finset X → F2) → F2

/-- The indicator vector `1_R` of a set `R`. -/
def ind {α : Type} [DecidableEq α] (R : Finset α) : α → F2 :=
  fun a => if a ∈ R then 1 else 0

/-! ### Polynomials on the Boolean cube (`lem:boolean-cube`)

A map `g : {0,1}^S → V` into a vector space over `F_2` is given by the multilinear polynomial
`∑_{R ⊆ S} c_R x^R` with `c_R = ∑_{R' ⊆ R} g(1_{R'})`. These are the objects of the lemma's
statement; `𝓡_X` below is the case `S = X ⊔ 2^X`, `V = F_2`, written with two arguments. -/

/-- The monomial `x^R = ∏_{i ∈ R} x_i` on the cube `{0,1}^S` (`lem:boolean-cube`). -/
def cubeMono {S : Type} (R : Finset S) (x : S → F2) : F2 :=
  ∏ i ∈ R, x i

/-- The coefficient `c_R = ∑_{R' ⊆ R} g(1_{R'})` of `x^R` in `g` (`lem:boolean-cube`). It is the
coefficient only when `V` is a vector space over `F_2` (characteristic two), as in the lemma; the
signature asks for less, and for other `V` the sum has no coefficient meaning. -/
def cubeCoeff {S V : Type} [DecidableEq S] [AddCommMonoid V] (g : (S → F2) → V)
    (R : Finset S) : V :=
  ∑ R' ∈ R.powerset, g (ind R')

open Classical in
/-- `deg g = max{|R| : c_R ≠ 0}`, with `deg 0 = -∞` (here `⊥`) (`lem:boolean-cube`). Meaningful
when `V` is a vector space over `F_2`, as for `cubeCoeff`. -/
noncomputable def cubeDeg {S V : Type} [Fintype S] [DecidableEq S] [AddCommMonoid V]
    (g : (S → F2) → V) : WithBot ℕ :=
  (univ.filter fun R : Finset S => cubeCoeff g R ≠ 0).sup fun R => (R.card : WithBot ℕ)

/-! ### `𝓡_X` -/

/-- The monomial `λ^a y^S = ∏_{p ∈ a} λ_p ∏_{u ∈ S} y_u`, as a function. -/
def monomial (a : Finset X) (S : Finset (Finset X)) : MLPoly X :=
  fun l y => (∏ p ∈ a, l p) * ∏ u ∈ S, y u

namespace MLPoly

/-- The coefficient of `λ^a y^S` in `F` (`lem:boolean-cube`):
`∑_{a' ⊆ a} ∑_{S' ⊆ S} F(1_{a'}, 1_{S'})`. -/
def coeff (F : MLPoly X) (a : Finset X) (S : Finset (Finset X)) : F2 :=
  ∑ a' ∈ a.powerset, ∑ S' ∈ S.powerset, F (ind a') (ind S')

/-- The terms of `F` (`def:design`): the monomials `λ^a y^S`, written `(a, S)`, that occur in
`F`. The term `(a, S)` has answer set `a`, query sets `u ∈ S`, and `|S|` entries. -/
def terms (F : MLPoly X) : Finset (Finset X × Finset (Finset X)) :=
  univ.filter fun m => F.coeff m.1 m.2 ≠ 0

/-- `𝒰(F)`, the family of query sets of the terms of `F`. -/
def querySets (F : MLPoly X) : Finset (Finset X) :=
  F.terms.biUnion Prod.snd

/-- `𝒜(F)`, the family of answer sets of the terms of `F`. -/
def answerSets (F : MLPoly X) : Finset (Finset X) :=
  F.terms.image Prod.fst

/-- `F` has query cap `k`: `|u| ≤ k` for every `u ∈ 𝒰(F)`. -/
def HasQueryCap (F : MLPoly X) (k : ℕ) : Prop :=
  ∀ u ∈ F.querySets, u.card ≤ k

/-- `F` has answer cap `T`: `|a| ≤ T` for every `a ∈ 𝒜(F)`. -/
def HasAnswerCap (F : MLPoly X) (T : ℕ) : Prop :=
  ∀ a ∈ F.answerSets, a.card ≤ T

/-- `F` has table degree `d`: every term of `F` has at most `d` entries. -/
def HasTableDegree (F : MLPoly X) (d : ℕ) : Prop :=
  ∀ m ∈ F.terms, m.2.card ≤ d

end MLPoly

/-- `cost_q(𝒮) = ∑_{s ∈ 𝒮} q^{|s|}` (“The scheme of a design”). -/
def cost (q : ℕ) (S : Finset (Finset X)) : ℕ :=
  ∑ s ∈ S, q ^ s.card

/-- The shift `δ(λ)`, with `δ(λ)_u = λ^u = ∏_{p ∈ u} λ_p`. -/
def shift (l : X → F2) : Finset X → F2 :=
  fun u => ∏ p ∈ u, l p

/-- The difference operator `(ΔF)(λ, y) = F(λ, y + δ(λ)) + F(λ, y)`. -/
def diff (F : MLPoly X) : MLPoly X :=
  fun l y => F l (y + shift l) + F l y

/-- `def:design`: `F` is a design on `X` if `ΔF = λ^X`, that is,
`F(λ, y + δ(λ)) + F(λ, y) = ∏_{p ∈ X} λ_p` for all `λ` and `y` (`eq:design`). -/
def IsDesign (F : MLPoly X) : Prop :=
  diff F = fun l _ => ∏ p, l p

/-- Renaming along a map `φ : X → X'` (`lem:diff-basic`(2)): every term `λ^a y^S` of `F` becomes
`λ^{φ(a)} ∏_{u ∈ S} y_{φ(u)}`. As a function, `(φF)(λ', y') = F(λ' ∘ φ, u ↦ y'_{φ(u)})`. The
paper renames along bijections and along the inclusion of blocks; both are injective. -/
def rename {X' : Type} [DecidableEq X'] (φ : X → X') (F : MLPoly X) : MLPoly X' :=
  fun l' y' => F (l' ∘ φ) (fun u => y' (u.image φ))

/-- The positions of the cycle lift of a design on `w` positions: `Fin (2w+1)`, read modulo
`2w + 1`. -/
abbrev CyclePos (w : ℕ) := Fin (2 * w + 1)

/-- `p + k` in `CyclePos w`, modulo `2w + 1`. -/
def cycAdd {w : ℕ} (p : CyclePos w) (k : ℕ) : CyclePos w :=
  ⟨(p.val + k) % (2 * w + 1), Nat.mod_lt _ (by omega)⟩

/-- `φ_p : [w] → B_p`, `φ_p(r) = p + r`, onto the block `B_p = {p+1, …, p+w}` of the `w`
positions after the pivot `p`. With `[w]` as `Fin w = {0, …, w-1}`, the position `r` goes to
`p + r + 1`. -/
def blockMap (w : ℕ) (p : CyclePos w) (r : Fin w) : CyclePos w :=
  cycAdd p (r.val + 1)

/-- `F_p = φ_p F`, the copy of `F` on the block `B_p`. -/
def blockCopy {w : ℕ} (p : CyclePos w) (F : MLPoly (Fin w)) : MLPoly (CyclePos w) :=
  rename (blockMap w p) F

/-- The cycle lift `F↑ = ∑_{p ∈ [2w+1]} λ_p F_p F_{p+w}` (“The seed design and the cycle lift”). -/
def lift {w : ℕ} (F : MLPoly (Fin w)) : MLPoly (CyclePos w) :=
  fun l y => ∑ p : CyclePos w,
    l p * blockCopy p F l y * blockCopy (cycAdd p w) F l y

end DesignPIR
