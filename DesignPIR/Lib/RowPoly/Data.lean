import DesignPIR.Defs.RowPoly
import DesignPIR.Defs.Designs

/-! The words, evaluation identities and flags of the section “Row polynomials” of the paper. -/

namespace DesignPIR.Lib.RowPoly

open Finset

/-- The alphabet consists of a blank and one letter for each binary place below `m`. -/
abbrev Word (D m : ℕ) := Fin D → Option (Fin m)

/-- The blank stands for exponent zero. Every other letter stands for a power of two. -/
def letterExponent {m : ℕ} (letter : Option (Fin m)) : ℕ :=
  letter.elim 0 fun j => 2 ^ j.val

/-- The rows to which a word assigns a blank. -/
def blankRows {D m : ℕ} (word : Word D m) : Finset (Fin D) :=
  univ.filter fun i => word i = none

/-- Conditions (T1)–(T3) in `def:hdm-table`. The casts to `F2` record parity. -/
def is_word_family {D m : ℕ} (h : ℕ) (words : Finset (Word D m)) : Prop :=
  (words.card : F2) = 1 ∧
  (∀ θ ∈ words, (blankRows θ).card < h) ∧
  ∀ (S : Finset (Fin D)) (c : Fin D → Fin m), S.Nonempty →
    wt (∑ i ∈ S, letterExponent (some (c i))) < h →
    ((words.filter fun θ => ∀ i ∈ S, θ i = some (c i)).card : F2) = 0

/-- The number of nonzero coordinates of a binary vector. -/
def hammingWeight {I : Type} [Fintype I] (b : I → F2) : ℕ :=
  (univ.filter fun i => b i ≠ 0).card

/-- Linear forms on the point space `V`. -/
abbrev Dual (V : Type) [AddCommGroup V] [Module F2 V] := Module.Dual F2 V

/-- An evaluation uses one point and a tuple of forms, indexed by the rows. -/
abbrev Evaluation (V I : Type) [AddCommGroup V] [Module F2 V] :=
  V × (I → Dual V)

/-- The number of forms in an evaluation that detect its point. -/
def detectionCount {V I : Type} [AddCommGroup V] [Module F2 V] [Fintype I]
    (evaluation : Evaluation V I) : ℕ :=
  hammingWeight fun i => evaluation.2 i evaluation.1

/-- The pointwise multilinear maps of `def:function-class`. The degree condition is separate. -/
abbrev PointFunction (V I X : Type) [AddCommGroup V] [Module F2 V]
    [AddCommGroup X] [Module F2 X] :=
  V → MultilinearMap (RingHom.id F2) (fun _ : I => Dual V) X

/-- Degree in the point, measured in the coordinates of a finite basis. -/
noncomputable def point_degree_at_most {V I X : Type} [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V] [AddCommGroup X] [Module F2 X]
    (k : ℕ) (g : PointFunction V I X) : Prop :=
  ∀ σ, cubeDeg (fun x => g ((Module.finBasis F2 V).equivFun.symm x) σ) ≤
    (k : WithBot ℕ)

/-- Apply a finite list of evaluations to a pointwise multilinear map. -/
def evaluationSum {V I X : Type} [AddCommGroup V] [Module F2 V]
    [AddCommGroup X] [Module F2 X] (L : List (Evaluation V I))
    (g : PointFunction V I X) : X :=
  (L.map fun e => g e.1 e.2).sum

/-- The evaluation at `e` and the constant tuple of forms `φ`, reduced to tests of degree
`h - 1` where at most `h - 1` forms detect each point (`def:hd-identity`). -/
def is_interpolation_identity {V I : Type} [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V] [Fintype I] (h : ℕ) (e : V) (φ : Dual V)
    (L : List (Evaluation V I)) : Prop :=
  (∀ t ∈ L, detectionCount t ≤ h - 1) ∧
  ∀ (X : Type) [AddCommGroup X] [Module F2 X] (g : PointFunction V I X),
    point_degree_at_most (h - 1) g → g e (fun _ => φ) = evaluationSum L g

/-- A complete flag on the dual point space, extended by the top subspace past the dimension. -/
structure DualFlag (V : Type) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V] where
  subspace : ℕ → Submodule F2 (Dual V)
  monotone_subspace : Monotone subspace
  finrank_subspace : ∀ j, Module.finrank F2 (subspace j) = min j (Module.finrank F2 V)

/-- The number of forms outside the `j`-th subspace of the flag. -/
noncomputable def outsideCount {V I : Type} [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V] [Fintype I]
    (flag : DualFlag V) (j : ℕ) (σ : I → Dual V) : ℕ := by
  classical
  exact (univ.filter fun i => σ i ∉ flag.subspace j).card

/-- The geometric profile bound of `def:dual-flag`. -/
def has_profile_bound {V I : Type} [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V] [Fintype I]
    (flag : DualFlag V) (σ : I → Dual V) (L : ℝ) : Prop :=
  ∀ j, (outsideCount flag j σ : ℝ) * (Real.sqrt 2) ^ j ≤ L

end DesignPIR.Lib.RowPoly
