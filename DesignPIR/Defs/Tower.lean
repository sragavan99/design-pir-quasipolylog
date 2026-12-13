import DesignPIR.Defs.TPrivate
import DesignPIR.Lib.Lowering.PackedRows
import DesignPIR.Lib.Prelims.FiniteFields

/-! # The Lagrange tower and its coefficient fields -/

namespace DesignPIR

open Finset
open Lib.Lowering (CubeFn fieldMonomial invariantRow packedAnswer)

noncomputable section

/-- `lem:char2-fields` and `lem:gap-one`. Fix a generator of the units of `GaloisField 2 m`. -/
private def fieldUnitsGenerator (m : ℕ) :
    {θ : (GaloisField 2 m)ˣ // ∀ u : (GaloisField 2 m)ˣ, u ∈ Subgroup.zpowers θ} :=
  ⟨(IsCyclic.exists_generator (α := (GaloisField 2 m)ˣ)).choose,
    (IsCyclic.exists_generator (α := (GaloisField 2 m)ˣ)).choose_spec⟩

/-- The field convention for `lem:gap-one` and the stage fields uses the coefficient vector as
a binary number, with the constant coefficient as its low bit. -/
def binaryPolynomialCode (P : Polynomial F2) : ℕ :=
  ∑ i ∈ P.support, 2 ^ i

/-- `lem:char2-fields`. An element whose unit generates the field's multiplicative group. -/
def GeneratesFieldUnits {K : Type} [Field K] (z : K) : Prop :=
  ∃ θ : Kˣ, z = (θ : K) ∧ ∀ u : Kˣ, u ∈ Subgroup.zpowers θ

open Classical in
/-- `lem:char2-fields` and the field convention for `lem:gap-one` and the stage fields. The
generator's minimal polynomial has the least binary coefficient code among generators of
the units. For positive `m` these are the primitive polynomials of degree `m`. -/
def galoisPowerBasis (m : ℕ) : {B : PowerBasis F2 (GaloisField 2 m) //
    GeneratesFieldUnits B.gen ∧
    ∀ B' : PowerBasis F2 (GaloisField 2 m), GeneratesFieldUnits B'.gen →
      binaryPolynomialCode (minpoly F2 B.gen) ≤ binaryPolynomialCode (minpoly F2 B'.gen)} :=
  let θ := fieldUnitsGenerator m
  let h := Lib.Prelims.exists_powerBasis_of_units_generator (F := F2) θ.1 θ.2
  let hasCode := fun k : ℕ => ∃ B : PowerBasis F2 (GaloisField 2 m),
    GeneratesFieldUnits B.gen ∧ binaryPolynomialCode (minpoly F2 B.gen) = k
  let existsCode : ∃ k, hasCode k := ⟨_, h.choose, ⟨θ.1, h.choose_spec, θ.2⟩, rfl⟩
  let least := (Nat.find_spec existsCode).choose
  let hleast := (Nat.find_spec existsCode).choose_spec
  ⟨least, hleast.1, fun B' hB' =>
    hleast.2.le.trans (Nat.find_min' existsCode ⟨B', hB', rfl⟩)⟩

/-- `lem:char2-fields`. The powers `1, θ, …, θ^(m−1)` as a basis indexed by `Fin m`. -/
def galoisBasis (m : ℕ) (hm : 0 < m) : Module.Basis (Fin m) F2 (GaloisField 2 m) :=
  let B := (galoisPowerBasis m).1
  B.basis.reindex (finCongr (B.finrank.symm.trans (GaloisField.finrank 2 hm.ne')))

/-- “Stage fields”. The exponent `m_j = 4(j + 1)` in the order of `E_j`. -/
def stageFieldDegree (j : ℕ) : ℕ := 4 * (j + 1)

/-- “Stage fields”. The field `E_j` has `2^m_j` elements. -/
abbrev StageField (j : ℕ) := GaloisField 2 (stageFieldDegree j)

/-- “Stage fields”. The generator `θ_j` of the multiplicative group of `E_j`. -/
def stageFieldGenerator (j : ℕ) : StageField j :=
  (galoisPowerBasis (stageFieldDegree j)).1.gen

/-- “Stage fields”. The powers of `θ_j` below `m_j` form the ordered basis of `E_j`. -/
def stageFieldBasis (j : ℕ) : Module.Basis (Fin (stageFieldDegree j)) F2 (StageField j) :=
  galoisBasis (stageFieldDegree j) (by
    unfold stageFieldDegree
    omega)

/-- “Stage fields”. The functional `π_j` extracts the coordinate of `1` in that basis. -/
def stageProjection (j : ℕ) : StageField j →ₗ[F2] F2 :=
  (stageFieldBasis j).coord ⟨0, by
    unfold stageFieldDegree
    omega⟩

/-- `lem:gap-one`. The generator `θ` chosen for the lowering field of an answer set `a`. -/
def loweringGenerator {w : ℕ} (a : Finset (Fin w)) : GaloisField 2 a.card :=
  (galoisPowerBasis a.card).1.gen

/-- `lem:gap-one`. The lowering basis `e_p` assigns consecutive powers of `θ` to the
positions in `a` in increasing order. -/
def loweringBasis {w : ℕ} (a : Finset (Fin w)) (ha : 0 < a.card) :
    Module.Basis a F2 (GaloisField 2 a.card) :=
  (galoisBasis a.card ha).reindex (a.orderIsoOfFin rfl).toEquiv

/-- `lem:gap-one`. The projection `π` onto the coefficient of the first basis element, `1`. -/
def loweringProjection {w : ℕ} (a : Finset (Fin w)) (ha : 0 < a.card) :
    GaloisField 2 a.card →ₗ[F2] F2 :=
  (loweringBasis a ha).coord (a.orderIsoOfFin rfl ⟨0, ha⟩)

/-- `lem:gap-one`. In a term with answer set `a` and query family `S`, position `p` of the query
set `u` is isolated if it belongs neither to `a` nor to another member of `S`. -/
def IsIsolatedPosition {X : Type} [DecidableEq X] (a : Finset X) (S : Finset (Finset X))
    (u : Finset X) (p : X) : Prop :=
  u ∈ S ∧ p ∈ u ∧ p ∉ a ∧ ∀ v ∈ S, v ≠ u → p ∉ v

/-- `lem:tower`. A term has an isolated position in each of its query sets. -/
def HasIsolatedPositions {X : Type} [DecidableEq X] (a : Finset X)
    (S : Finset (Finset X)) : Prop :=
  ∀ u ∈ S, ∃ p, IsIsolatedPosition a S u p

/-- `lem:gap-one`. The polynomial `Ĝ` on the Boolean cube, before projecting its coefficients.
The second summand is the homogenization of the row polynomial `∏ᵢ Zᵢ` evaluated on the
packed answer and the invariant rows. -/
def gapOneFieldPolynomial {w : ℕ} (a : Finset (Fin w)) (ha : 0 < a.card)
    (S : Finset (Finset (Fin w))) : CubeFn (Fin w) (GaloisField 2 a.card) :=
  let e := loweringBasis a ha
  fieldMonomial (GaloisField 2 a.card) (a, S) +
    packedAnswer e ^ (2 ^ a.card - 1 - S.card) * ∏ u ∈ S, invariantRow e u

/-- `lem:gap-one`. Applying the linear projection to `Ĝ` on the Boolean cube also applies it
to every multilinear coefficient, since the coefficient formula is an `F₂`-linear sum. -/
def gapOneLowering {w : ℕ} (a : Finset (Fin w)) (ha : 0 < a.card)
    (S : Finset (Finset (Fin w))) : MLPoly (Fin w) :=
  fun l y => loweringProjection a ha (gapOneFieldPolynomial a ha S l y)

/-- `def:lagrange-tower`. The width `w_j = 2^(j+1) − 1`. -/
def lagrangeWidth (j : ℕ) : ℕ := 2 ^ (j + 1) - 1

/-- `def:lagrange-tower`. The query cap `k_j = 1 + binom(j, 2)`. -/
def lagrangeQueryCap (j : ℕ) : ℕ := 1 + j.choose 2

/-- `def:lagrange-tower`. The order-preserving identification of the cycle lift's positions
with the positions of the next stage. -/
def lagrangeLiftPosition (j : ℕ) : CyclePos (lagrangeWidth j) ≃ Fin (lagrangeWidth (j + 1)) :=
  finCongr (by
    unfold lagrangeWidth
    rw [show 2 ^ (j + 1 + 1) = 2 ^ (j + 1) * 2 by rw [pow_succ]]
    have h : 0 < 2 ^ (j + 1) := by positivity
    omega)

/-- `def:lagrange-tower`. In step `ℓ`, lower simultaneously the terms whose answer sets have
the positive size `ℓ` and keep the other terms. -/
def lagrangeLoweringStep {w : ℕ} (ℓ : ℕ) (F : MLPoly (Fin w)) : MLPoly (Fin w) :=
  fun l y => ∑ m ∈ F.terms, if h : m.1.card = ℓ ∧ 0 < ℓ then
    gapOneLowering m.1 (h.1 ▸ h.2) m.2 l y else monomial m.1 m.2 l y

/-- `def:lagrange-tower`. Apply the first `steps` scheduled lowerings at stage `j`, in order
from `2j−1` down to `j+1`. -/
def applyLagrangeLowerings {w : ℕ} (j steps : ℕ) (F : MLPoly (Fin w)) : MLPoly (Fin w) :=
  ((List.range' (j + 1) (j - 1)).reverse.take steps).foldl
    (fun G ℓ => lagrangeLoweringStep ℓ G) F

/-- `def:lagrange-tower`. The polynomial at stage `j`, starting from the seed `y_[1]` and
applying the cycle lift and then the full schedule of gap-one lowerings at each new stage. -/
def lagrangeTower : (j : ℕ) → MLPoly (Fin (lagrangeWidth j))
  | 0 => fun _ y => y univ
  | j + 1 => applyLagrangeLowerings (j + 1) j
      (rename (lagrangeLiftPosition j) (lift (lagrangeTower j)))

/-- `def:lagrange-tower`. The stage-`j` polynomial after the cycle lift and the first `steps`
scheduled lowerings. At stage zero this is the seed. -/
def lagrangeStagePolynomial : (j steps : ℕ) → MLPoly (Fin (lagrangeWidth j))
  | 0, _ => lagrangeTower 0
  | j + 1, steps => applyLagrangeLowerings (j + 1) steps
      (rename (lagrangeLiftPosition j) (lift (lagrangeTower j)))

/-- `cor:lagrange-tower`. The full dictionary of subsets of size at most a given cap. -/
def cappedDictionary {X : Type} [Fintype X] [DecidableEq X] (k : ℕ) : Finset (Finset X) :=
  univ.filter fun s => s.card ≤ k

/-- `cor:lagrange-tower`. The query dictionary `𝒰*` at stage `j`. -/
def lagrangeQueryDictionary (j : ℕ) : Finset (Finset (Fin (lagrangeWidth j))) :=
  cappedDictionary (lagrangeQueryCap j)

/-- `cor:lagrange-tower`. The answer dictionary `𝒜*` at stage `j`. -/
def lagrangeAnswerDictionary (j : ℕ) : Finset (Finset (Fin (lagrangeWidth j))) :=
  cappedDictionary j

/-- `cor:lagrange-tower`. A scheme of `H_j` identifies its seed with a uniform query table
family. It sends this family to the first server and its point-selector translate to the
second. Both servers use the design answer on the zero-extended database. The client sums
the answer coordinates selected by its target. The coordinate equivalences interpret the bit
strings as tables on the full dictionaries. -/
def IsLagrangePIRScheme {n : ℕ} (j : ℕ) (P : PIRScheme n 2) : Prop :=
  let Query := TableCoordinate F2 (lagrangeQueryDictionary j)
  let Answer := TableCoordinate F2 (lagrangeAnswerDictionary j)
  ∃ (encode : Fin n ↪ Bits (lagrangeWidth j)) (seedTables : P.Seed ≃ (Query → F2))
    (queryCoord : (b : Fin 2) → Query ≃ Fin (P.qlen b))
    (answerCoord : (b : Fin 2) → Answer ≃ Fin (P.alen b)),
    (∀ i ω b c, (P.query i ω).2 b (queryCoord b c) = seedTables ω c +
      if b = 0 then 0 else selectorVector (pointSelectors (encode i)) c) ∧
    (∀ b db (q : Bits (P.qlen b)) c,
      P.answer b db q (answerCoord b c) = designAnswer (lagrangeTower j)
        (fun z => ∑ i : Fin n, if encode i = z then db i else 0)
        (fun u => q (queryCoord b u)) c) ∧
    ∀ i ω (x : (b : Fin 2) → Bits (P.alen b)),
      P.reconstruct (P.query i ω).1 x = ∑ b : Fin 2, ∑ c : Answer,
        x b (answerCoord b c) * selectorVector (pointSelectors (encode i)) c

end

end DesignPIR
