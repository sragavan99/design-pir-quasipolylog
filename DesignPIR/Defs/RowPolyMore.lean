import DesignPIR.Defs.Designs
import DesignPIR.Defs.RowPoly

/-! The words, evaluation identities and dual flags of the section “Row polynomials”. -/

namespace DesignPIR

open Finset

/-- `def:hdm-table`. A word on `D` rows uses a blank or a binary place below `m` in each row. -/
abbrev Word (D m : ℕ) := Fin D → Option (Fin m)

/-- `def:hdm-table`. The exponent represented by a letter is zero for a blank and `2^j` for
place `j`. -/
def letterExponent {m : ℕ} (letter : Option (Fin m)) : ℕ :=
  letter.elim 0 fun j => 2 ^ j.val

/-- `def:hdm-table`. The rows in which a word is blank. -/
def blankRows {D m : ℕ} (word : Word D m) : Finset (Fin D) :=
  univ.filter fun i => word i = none

/-- `def:hdm-table`. For positive `h`, `D` and `m`, a word family has odd size, fewer than `h`
blanks in each word, and even multiplicity of every nonempty prescription of powers of two
whose sum has weight below `h`. -/
def is_word_family {D m : ℕ} (h : ℕ) (words : Finset (Word D m)) : Prop :=
  1 ≤ h ∧ 1 ≤ D ∧ 1 ≤ m ∧
  (words.card : F2) = 1 ∧
  (∀ θ ∈ words, (blankRows θ).card < h) ∧
  ∀ (S : Finset (Fin D)) (c : Fin D → Fin m), S.Nonempty →
    wt (∑ i ∈ S, letterExponent (some (c i))) < h →
    ((words.filter fun θ => ∀ i ∈ S, θ i = some (c i)).card : F2) = 0

/-- The Hamming weight of a binary vector in `lem:code-poly` and `lem:layer-interp`. -/
abbrev hammingWeight {I : Type} [Fintype I] (b : I → F2) : ℕ := hammingNorm b

/-- `def:function-class`. The space of linear forms on the point space `V`. -/
abbrev Dual (V : Type) [AddCommGroup V] [Module F2 V] := Module.Dual F2 V

/-- `def:function-class`. An evaluation uses one point and a tuple of forms indexed by the
slots `I`. -/
abbrev Evaluation (V I : Type) [AddCommGroup V] [Module F2 V] := V × (I → Dual V)

/-- `def:function-class`. The number of slots whose form detects the point, that is, evaluates
to `1` there. -/
def detectionCount {V I : Type} [AddCommGroup V] [Module F2 V] [Fintype I]
    (e : Evaluation V I) : ℕ :=
  hammingWeight fun i => e.2 i e.1

/-- `def:function-class`. At each point, a point function is linear in each form separately. -/
abbrev PointFunction (V I X : Type) [AddCommGroup V] [Module F2 V]
    [AddCommGroup X] [Module F2 X] :=
  V → MultilinearMap (RingHom.id F2) (fun _ : I => Dual V) X

/-- `def:function-class`. For each tuple of forms, the point function has Boolean cube degree
at most `k` in the coordinates of a basis. Together with `PointFunction` this gives `𝓕_k`. -/
noncomputable def point_degree_at_most {V I X : Type} [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V] [AddCommGroup X] [Module F2 X]
    (k : ℕ) (g : PointFunction V I X) : Prop :=
  ∀ σ, cubeDeg (fun t => g ((Module.finBasis F2 V).equivFun.symm t) σ) ≤ (k : WithBot ℕ)

/-- `def:function-class`. Apply a finite list of evaluations to a point function. -/
def evaluationSum {V I X : Type} [AddCommGroup V] [Module F2 V]
    [AddCommGroup X] [Module F2 X] (L : List (Evaluation V I))
    (g : PointFunction V I X) : X :=
  (L.map fun e => g e.1 e.2).sum

/-- `def:function-class`. Two lists of evaluations agree on `𝓕_k` if they give the same sum
for every point function of degree at most `k`, for every target space `X`. -/
def evaluations_agree_on {V I : Type} [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V] (k : ℕ) (L L' : List (Evaluation V I)) : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Module F2 X] (g : PointFunction V I X),
    point_degree_at_most k g → evaluationSum L g = evaluationSum L' g

/-- In `lem:general-interp`, an evaluation is expressed on `𝓕_k` as a list of evaluations
in each of which at most `k` forms detect the point. -/
def is_evaluation_expansion {V I : Type} [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V] [Fintype I] (k : ℕ) (e : Evaluation V I)
    (L : List (Evaluation V I)) : Prop :=
  (∀ t ∈ L, detectionCount t ≤ k) ∧ evaluations_agree_on k [e] L

/-- `def:hd-identity`. An interpolation identity for `(h, D)` expresses the evaluation at `e`
with the constant tuple of forms `φ` on `𝓕_{h-1}` using evaluations with at most `h - 1`
detecting slots each. The gap and number of slots are positive, and `φ e = 1`. -/
def is_interpolation_identity {V I : Type} [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V] [Fintype I] (h : ℕ) (e : V) (φ : Dual V)
    (L : List (Evaluation V I)) : Prop :=
  1 ≤ h ∧ 1 ≤ Fintype.card I ∧ φ e = 1 ∧
    is_evaluation_expansion (h - 1) (e, fun _ => φ) L

/-- In the setup of `lem:word-weights`, with `m ≥ 1`, the representative `μ̂` of a form `μ`
is obtained by inverting Mathlib's linear equivalence for the nondegenerate trace pairing. -/
noncomputable def traceDual (m : ℕ) (_hm : 1 ≤ m) :
    Dual (GaloisField 2 m) ≃ₗ[F2] GaloisField 2 m :=
  ((Algebra.traceForm F2 (GaloisField 2 m)).toDual
    (traceForm_nondegenerate F2 (GaloisField 2 m))).symm

/-- In the setup of `lem:word-weights`, the blank has weight `μ(t)` and place `j` has weight
`(μ̂ (1 + t))^(2^j)`. -/
noncomputable def letterWeight {m : ℕ} (hm : 1 ≤ m) (t : GaloisField 2 m)
    (μ : Dual (GaloisField 2 m)) : Option (Fin m) → GaloisField 2 m
  | none => algebraMap F2 (GaloisField 2 m) (μ t)
  | some j => (traceDual m hm μ * (1 + t)) ^ (2 ^ j.val)

/-- In the setup of `lem:word-weights`, a word's weight is the product of its letter weights. -/
noncomputable def wordWeight {D m : ℕ} (hm : 1 ≤ m) (e : Evaluation (GaloisField 2 m) (Fin D))
    (θ : Word D m) : GaloisField 2 m :=
  ∏ i, letterWeight hm e.1 (e.2 i) (θ i)

/-- `def:dual-flag`. A complete flag on the dual point space, extended by the full dual space
past the dimension. The subspaces up to the dimension have ranks `0, 1, …, dim V`. -/
structure DualFlag (V : Type) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V] where
  /-- The subspace `E_j` at index `j`. -/
  subspace : ℕ → Submodule F2 (Dual V)
  /-- The flag subspaces increase with the index. -/
  monotone_subspace : Monotone subspace
  /-- The rank grows with the index up to the dimension of the ambient space. -/
  finrank_subspace : ∀ j, Module.finrank F2 (subspace j) = min j (Module.finrank F2 V)

/-- `def:dual-flag`. The number `κ_j(σ)` of forms outside the flag subspace `E_j`. -/
noncomputable def outsideCount {V I : Type} [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V] [Fintype I] (flag : DualFlag V) (j : ℕ) (σ : I → Dual V) : ℕ := by
  classical
  exact (univ.filter fun i => σ i ∉ flag.subspace j).card

/-- `def:dual-flag`. The profile `L(ρ)` is the maximum of `2^(j/2) κ_j(ρ)` over the flag. -/
noncomputable def flagProfile {V I : Type} [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V] [Fintype I] (flag : DualFlag V) (ρ : I → Dual V) : ℝ :=
  (range (Module.finrank F2 V + 1)).sup' nonempty_range_add_one fun j =>
    (Real.sqrt 2) ^ j * (outsideCount flag j ρ : ℝ)

/-- `def:dual-flag`. A difference is a pair of evaluations at two points with the same forms. -/
structure Difference (V I : Type) [AddCommGroup V] [Module F2 V] where
  /-- The first point. -/
  x : V
  /-- The second point. -/
  y : V
  /-- The tuple of forms shared by the two evaluations. -/
  forms : I → Dual V

namespace Difference

variable {V I : Type} [AddCommGroup V] [Module F2 V]
variable {X : Type} [AddCommGroup X] [Module F2 X]

/-- `def:dual-flag`. The direction of a difference is the sum of its two points. -/
def direction (δ : Difference V I) : V := δ.x + δ.y

/-- `def:dual-flag`. The count of a difference is the number of forms detecting its direction. -/
def count [Fintype I] (δ : Difference V I) : ℕ := detectionCount (δ.direction, δ.forms)

/-- `lem:one-split`. The slots whose forms detect the direction of the difference. -/
def detectedRows [Fintype I] (δ : Difference V I) : Finset I :=
  univ.filter fun i => δ.forms i δ.direction = 1

/-- `def:dual-flag`. The value of a difference on a point function is the sum of the values
at its two evaluations. -/
def apply (δ : Difference V I) (g : PointFunction V I X) : X :=
  g δ.x δ.forms + g δ.y δ.forms

/-- `lem:one-split`. Evaluate and sum a finite list of differences. -/
def listSum (L : List (Difference V I)) (g : PointFunction V I X) : X :=
  (L.map fun δ => δ.apply g).sum

/-- `lem:quotient-step`. The slots whose forms vanish on the direction survive in the quotient. -/
abbrev QuotientIndex (δ : Difference V I) := {i : I // δ.forms i δ.direction = 0}

/-- `lem:quotient-step`. The quotient of the point space by the span of the direction. -/
abbrev PointQuotient (δ : Difference V I) := V ⧸ (F2 ∙ δ.direction)

/-- `lem:quotient-step`. A form in a surviving slot descends to the point quotient. -/
noncomputable def quotientForms (δ : Difference V I) (i : δ.QuotientIndex) :
    Dual δ.PointQuotient :=
  (F2 ∙ δ.direction).liftQ (δ.forms i) (Submodule.span_le.mpr (by
    rw [Set.singleton_subset_iff]
    exact LinearMap.mem_ker.mpr i.property))

/-- `lem:quotient-step`. In the quotient, evaluate at the class of the first point using the
forms in the surviving slots. -/
noncomputable def quotientEvaluation (δ : Difference V I) :
    Evaluation δ.PointQuotient δ.QuotientIndex :=
  ⟨(F2 ∙ δ.direction).mkQ δ.x, δ.quotientForms⟩

end Difference

/-- `lem:flag-restrict`. The `j`-th space of the restricted flag is `E_j` if it lies in the
annihilator of `w` and otherwise `E_{j+1} ∩ w^⊥`, as a subspace of the original dual. -/
noncomputable def restrictFlagSpace {V : Type} [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V] (flag : DualFlag V) (w : V) (j : ℕ) :
    Submodule F2 (Dual V) := by
  classical
  let annihilator := (F2 ∙ w).dualAnnihilator
  exact if flag.subspace j ≤ annihilator then flag.subspace j
    else flag.subspace (j + 1) ⊓ annihilator

/-- `lem:flag-restrict`. The flag on the dual of the quotient corresponds to the restricted
flag if the pullback of each of its spaces gives the corresponding restricted space. -/
def quotientFlagMatches {V : Type} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (flag : DualFlag V) (w : V) (flag' : DualFlag (V ⧸ (F2 ∙ w))) : Prop :=
  ∀ j ≤ Module.finrank F2 (V ⧸ (F2 ∙ w)),
    (flag'.subspace j).map (F2 ∙ w).mkQ.dualMap = restrictFlagSpace flag w j

/-- `def:dual-flag`. The upper bound `U' = 1 + ⌊(U - 1)/√2⌋` on the count after one split. -/
noncomputable def splitCount (U : ℕ) (_hU : 2 ≤ U) : ℕ :=
  1 + ⌊((U - 1 : ℕ) : ℝ) / Real.sqrt 2⌋₊

/-- `def:dual-flag`. The maximum allowed number `a = ⌊(U - 1)/17⌋` of forms outside the level
of a split. -/
def splitAllowance (U : ℕ) (_hU : 2 ≤ U) : ℕ := (U - 1) / 17

/-- `def:dual-flag`. The interpolation width `d = U - U'` for one split. -/
noncomputable def splitWidth (U : ℕ) (hU : 2 ≤ U) : ℕ := U - splitCount U hU

/-- `def:dual-flag`. The integer level `p = ⌈log_{√2}(17 L/(U - 1))⌉` of a split.
`lem:chain-inv` bounds it before it is used as a flag index. -/
noncomputable def splitLevel (L : ℝ) (U : ℕ) (_hL : 0 < L) (_hU : 2 ≤ U) : ℤ :=
  ⌈Real.logb (Real.sqrt 2) (17 * L / ((U - 1 : ℕ) : ℝ))⌉

/-- `lem:one-split`. The sum of children agrees with the parent difference on `𝓕_k` for all
`k`. Each child meets the count bound and changes the forms only as authorized by `μ`. -/
def is_split_sum {V I : Type} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    [Fintype I] (δ : Difference V I) (hU : 2 ≤ δ.count) (μ : Dual V)
    (children : List (Difference V I)) : Prop :=
  (∀ k (X : Type) [AddCommGroup X] [Module F2 X] (g : PointFunction V I X),
    point_degree_at_most k g → δ.apply g = Difference.listSum children g) ∧
  ∀ child ∈ children, child.count ≤ splitCount δ.count hU ∧
    (∀ i ∉ δ.detectedRows, child.forms i = δ.forms i) ∧
    (∀ i ∈ δ.detectedRows, child.forms i = δ.forms i ∨
      child.forms i = δ.forms i + μ ∨ child.forms i = μ)

/-- In the split trees of `lem:chain-inv`, a chain starts at `δ(x, 0; ρ)`. Each next difference
belongs to a splitting sum for its predecessor, taken at the level for the root profile `L`. -/
def is_split_chain {V I : Type} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    [Fintype I] {r : ℕ} (flag : DualFlag V) (x : V) (ρ : I → Dual V)
    (hL : 0 < flagProfile flag ρ) (chain : Fin (r + 1) → Difference V I) : Prop :=
  chain 0 = ⟨x, 0, ρ⟩ ∧
  ∀ s : Fin r,
    let δ := chain s.castSucc
    ∃ hU : 2 ≤ δ.count,
      let p := splitLevel (flagProfile flag ρ) δ.count hL hU
      0 ≤ p ∧ p.toNat < Module.finrank F2 V ∧
        outsideCount flag p.toNat δ.forms ≤ splitAllowance δ.count hU ∧
        ∃ μ ∈ flag.subspace (p.toNat + 1), ∃ children : List (Difference V I),
          is_split_sum δ hU μ children ∧ chain s.succ ∈ children

end DesignPIR
