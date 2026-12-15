import DesignPIR.Defs.Designs
import DesignPIR.Defs.DesignSchemeMaps

/-!
# Statements of “Preliminaries” and “Designs” used in the proof of `thm:main`

Each statement is a `Prop` named after its label (`lem:boolean-cube` → `lem_boolean_cube`). The
proof of a label `L` is `DesignPIR.L : DesignPIR.Statements.L`, in `DesignPIR/Proofs/`.
-/

namespace DesignPIR.Statements

open Finset

/-- `lem:boolean-cube`. Let `S` be a finite set and `V` a vector space over `F_2`.
* Every `g : {0,1}^S → V` is `g(x) = ∑_{R ⊆ S} c_R x^R` with `c_R = ∑_{R' ⊆ R} g(1_{R'})`
  (`cubeCoeff`), and these are the only coefficients that represent `g`.
* (1) If `deg g < |S|`, then `∑_x g(x) = 0`; and `∑_x x^S = 1`.
* (2) If `A : {0,1}^{S'} → {0,1}^S` is affine over `F_2`, then `deg(g ∘ A) ≤ deg g`.
* The case used for designs, `𝓡_X` with variables `λ_p` and `y_u` (`def:design`): every `F` is
  the sum of its terms, and a sum of distinct monomials has exactly those monomials as its terms.
  This is the first item for `S = X ⊔ 2^X` and `V = F_2`, stated in the two-argument form of
  `MLPoly`, so that proofs about designs do not redo the identification. -/
def lem_boolean_cube : Prop :=
  (∀ (S : Type) [Fintype S] [DecidableEq S], ∑ x : S → F2, cubeMono univ x = 1) ∧
  (∀ (S : Type) [Fintype S] [DecidableEq S] (V : Type) [AddCommGroup V] [Module F2 V]
      (g : (S → F2) → V),
    (∀ x, g x = ∑ R : Finset S, cubeMono R x • cubeCoeff g R) ∧
    (∀ c : Finset S → V, (∀ x, g x = ∑ R : Finset S, cubeMono R x • c R) → c = cubeCoeff g) ∧
    (cubeDeg g < (Fintype.card S : WithBot ℕ) → ∑ x, g x = 0) ∧
    ∀ (S' : Type) [Fintype S'] [DecidableEq S'] (A : (S' → F2) →ᵃ[F2] (S → F2)),
      cubeDeg (fun x => g (A x)) ≤ cubeDeg g) ∧
  ∀ (X : Type) [Fintype X] [DecidableEq X] (F : MLPoly X),
    (F = fun l y => ∑ m ∈ F.terms, monomial m.1 m.2 l y) ∧
    ∀ M : Finset (Finset X × Finset (Finset X)),
      (F = fun l y => ∑ m ∈ M, monomial m.1 m.2 l y) → F.terms = M

/-- `lem:diff-basic`. (1) `Δ(λ^a y^S) = ∑_{∅ ≠ S' ⊆ S} λ^{a ∪ ⋃_{u ∈ S'} u} y^{S ∖ S'}`; in
particular `Δ(λ^a) = 0`. (2) Renaming along an injective map `φ` commutes with `Δ`; it moves every
term `λ^a y^S` to `λ^{φ(a)} ∏_{u ∈ S} y_{φ(u)}` and creates no others, so it preserves the caps
and the number of entries of each term (and, when `φ` is a bijection, covering terms); and it maps
designs on `X` to designs on `X'` when it is a bijection. The paper states (2) for bijections; the injective case also covers
its last sentence (the difference does not depend on the set of positions in which it is computed),
which is built into `rename`, and the blocks of the cycle lift. -/
def lem_diff_basic : Prop :=
  (∀ (X : Type) [Fintype X] [DecidableEq X] (a : Finset X) (S : Finset (Finset X)),
    diff (monomial a S) = fun l y =>
      ∑ S' ∈ S.powerset.filter (· ≠ ∅), monomial (a ∪ S'.biUnion id) (S \ S') l y) ∧
  (∀ (X X' : Type) [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] (φ : X → X'),
    Function.Injective φ → ∀ F : MLPoly X, diff (rename φ F) = rename φ (diff F)) ∧
  (∀ (X X' : Type) [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] (φ : X → X'),
    Function.Injective φ → ∀ F : MLPoly X,
      (rename φ F).terms = F.terms.image fun m => (m.1.image φ, m.2.image (Finset.image φ))) ∧
  (∀ (X X' : Type) [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] (φ : X ≃ X')
    (F : MLPoly X), IsDesign (rename φ F) ↔ IsDesign F)

/-- `thm:design-to-pir`, the PIR case ("In particular"): for a design `F` on `[w]` with
dictionaries `𝒰* ⊇ 𝒰(F)` and `𝒜* ⊇ 𝒜(F)` and every `n ≤ 2^w`, there is a correct, private and
linear two-server PIR scheme for `n` records with `F_2`-linear reconstruction, in which each server
receives `cost_2(𝒰*)` bits and sends `cost_2(𝒜*)` bits. The database is extended by zero away
from the embedded records. The queries are the uniform seed tables and their point-selector
shift. Both answers are design answers, and reconstruction adds their selected coordinates. -/
def thm_design_to_pir : Prop :=
  ∀ (w : ℕ) (F : MLPoly (Fin w)), IsDesign F →
    ∀ U A : Finset (Finset (Fin w)), F.querySets ⊆ U → F.answerSets ⊆ A →
    ∀ n : ℕ, n ≤ 2 ^ w → ∃ P : PIRScheme n 2,
      P.Correct (pirTask n) ∧ P.TPrivate 1 ∧ P.LinearAnswers ∧ P.LinearReconstruction ∧
      (∀ b, P.qlen b = cost 2 U ∧ P.alen b = cost 2 A) ∧
      ∃ (record : Fin n ↪ Bits w) (state : Fin n → P.State)
        (seed : P.Seed ≃ (TableCoordinate F2 U → F2))
        (queryCoord : (b : Fin 2) → TableCoordinate F2 U ≃ Fin (P.qlen b))
        (answerCoord : (b : Fin 2) → TableCoordinate F2 A ≃ Fin (P.alen b)),
        (∀ i ω, (P.query i ω).1 = state i) ∧
        P.ShiftedTableQueries seed queryCoord (fun i => selectorVector (pointSelectors (record i))) ∧
        (∀ b db (q : Bits (P.qlen b)) c,
          P.answer b db q (answerCoord b c) = designAnswer F
            (fun z => ∑ i : Fin n, if record i = z then db i else 0)
            (fun u => q (queryCoord b u)) c) ∧
        ∀ i (x : (b : Fin 2) → Bits (P.alen b)), P.reconstruct (state i) x =
          ∑ b : Fin 2, ∑ c : TableCoordinate F2 A,
            x b (answerCoord b c) * selectorVector (pointSelectors (record i)) c

/-- `lem:seed-design`: for every set `X` of `k ≥ 1` positions, `y_X` is a design on `X` with query
cap `k`, answer cap `0` and table degree `1`. Its only term is `y_X`: answer set `∅` and one entry,
with query set `X`. -/
def lem_seed_design : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X], 1 ≤ Fintype.card X →
    let F : MLPoly X := fun _ y => y univ
    IsDesign F ∧ F.HasQueryCap (Fintype.card X) ∧ F.HasAnswerCap 0 ∧ F.HasTableDegree 1 ∧
      F.terms = {(∅, {univ})}

/-- `lem:cycle-lift`: for a design `F` on `[w]` with query cap `k`, answer cap `T` and table
degree `d`, the lift `F↑` is a design on `[2w+1]` with query cap `k`, answer cap `2T + 1` and table
degree `2d`; every term of `F↑` is `λ_p μ μ'` for a pivot `p`, a term `μ` of `F_p` and a term `μ'`
of `F_{p+w}`; and if `∅ ∉ 𝒰(F)`, the entries of `λ_p μ μ'` number those of `μ` plus those of
`μ'`. -/
def lem_cycle_lift : Prop :=
  ∀ (w : ℕ) (F : MLPoly (Fin w)) (k T d : ℕ),
    IsDesign F → F.HasQueryCap k → F.HasAnswerCap T → F.HasTableDegree d →
    IsDesign (lift F) ∧ (lift F).HasQueryCap k ∧ (lift F).HasAnswerCap (2 * T + 1) ∧
    (lift F).HasTableDegree (2 * d) ∧
    (∀ m ∈ (lift F).terms, ∃ p : CyclePos w,
      ∃ μ ∈ (blockCopy p F).terms, ∃ μ' ∈ (blockCopy (cycAdd p w) F).terms,
        m = (insert p (μ.1 ∪ μ'.1), μ.2 ∪ μ'.2)) ∧
    (∅ ∉ F.querySets → ∀ p : CyclePos w,
      ∀ μ ∈ (blockCopy p F).terms, ∀ μ' ∈ (blockCopy (cycAdd p w) F).terms,
        (μ.2 ∪ μ'.2).card = μ.2.card + μ'.2.card)

end DesignPIR.Statements
