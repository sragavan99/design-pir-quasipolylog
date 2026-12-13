import DesignPIR.Defs.DepirTree
import DesignPIR.Lib.BooleanCube.Coefficients
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! Selector polynomial primitives for `lem:selector-data`. -/

namespace DesignPIR.Lib.Summaries

open Finset Cslib.WordRAM

/-- The two potentially nonzero coefficients of a root selector. -/
def rootSelectorPolynomial {X : Type} [DecidableEq X] (p : X) (σ : F2) (a : Finset X) : F2 :=
  (if a = ∅ then 1 + σ else 0) + (if a = {p} then 1 else 0)

/-- This is exactly the coefficient vector of the point selector used by the root task. -/
theorem rootSelectorPolynomial_eq {X : Type} [Fintype X] [DecidableEq X] (p : X) (σ : F2) :
    rootSelectorPolynomial p σ = cubeCoeff (fun x => pointSelectors x p σ) := by
  apply BooleanCube.eq_cubeCoeff_of_eq_sum
  intro x
  simp only [rootSelectorPolynomial, smul_eq_mul, mul_add, sum_add_distrib, mul_ite, mul_zero,
    sum_ite_eq', mem_univ, ite_true, cubeMono, prod_empty, prod_singleton, one_mul, mul_one]
  have hσ : σ = 0 ∨ σ = 1 := by
    have h : σ.val < 2 := σ.isLt
    rcases (show σ.val = 0 ∨ σ.val = 1 by omega) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  have hx : x p = 0 ∨ x p = 1 := by
    have h : (x p).val < 2 := (x p).isLt
    rcases (show (x p).val = 0 ∨ (x p).val = 1 by omega) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  rcases hσ with h | h <;> rcases hx with e | e <;> simp [pointSelectors, h, e, ZModModule.add_self]

/-- Given the alphabet bit in register `1`, return the constant coefficient in register `0`,
the singleton coefficient in register `3`, and the task output weight in register `4`. -/
def rootSelectorCode : Code Basis.standard 5 :=
  .seq (.op (.const 2 1)) <|
  .seq (.op (Op.bin .xor 0 2 1)) <|
  .seq (.op (.const 3 1)) (.op (.const 4 1))

/-- The root selector polynomial and its output weight take four instructions. -/
theorem rootSelectorCode_exec {W : ℕ} (hW : 0 < W) (x : Data 5) (σ : F2)
    (hσ : x.regs 1 = σ.val) :
    ∃ y, Exec W rootSelectorCode x y 4 ∧ y.regs 0 = (1 + σ).val ∧
      y.regs 1 = x.regs 1 ∧ y.regs 3 = 1 ∧ y.regs 4 = 1 ∧ y.mem = x.mem := by
  have h1 : Fits W 1 := Nat.one_lt_two_pow (by omega)
  have hσ' : Fits W σ.val := h1.of_le (Nat.le_of_lt_succ σ.isLt)
  have hx : Fits W (1 ^^^ σ.val) := Nat.xor_lt_two_pow h1 hσ'
  unfold rootSelectorCode
  wram_exec [h1, hσ, hx]
  wram_simp [hσ]
  have h : σ.val < 2 := σ.isLt
  rcases (show σ.val = 0 ∨ σ.val = 1 by omega) with h | h
  · have e : σ = 0 := Fin.ext h
    subst σ
    rfl
  · have e : σ = 1 := Fin.ext h
    subst σ
    rfl

private theorem cubeMono_union {X : Type} [Fintype X] [DecidableEq X]
    (a b : Finset X) (x : X → F2) : cubeMono (a ∪ b) x = cubeMono a x * cubeMono b x := by
  obtain ⟨s, rfl⟩ := (BooleanCube.indEquiv (S := X)).surjective x
  change cubeMono (a ∪ b) (ind s) = cubeMono a (ind s) * cubeMono b (ind s)
  by_cases ha : a ⊆ s <;> by_cases hb : b ⊆ s <;>
    simp [BooleanCube.cubeMono_ind, union_subset_iff, ha, hb]

/-- Loop over pairs of available monomials and add each coefficient product into the slot for
its union. The union reduces repeated Boolean variables without adding a degree. -/
def selectorConvolution {X : Type} [DecidableEq X] (A B : Finset (Finset X))
    (a b : Finset X → F2) (t : Finset X) : F2 :=
  ∑ u ∈ A, ∑ v ∈ B, if u ∪ v = t then a u * b v else 0

/-- Boolean reduction in the convolution preserves the pointwise product on every target. -/
theorem eval_selectorConvolution {X : Type} [Fintype X] [DecidableEq X] (A B : Finset (Finset X))
    (a b : Finset X → F2) (x : X → F2) :
    (∑ t : Finset X, cubeMono t x * selectorConvolution A B a b t) =
      (∑ u ∈ A, cubeMono u x * a u) * (∑ v ∈ B, cubeMono v x * b v) := by
  calc
    _ = ∑ u ∈ A, ∑ v ∈ B, ∑ t : Finset X,
        if u ∪ v = t then cubeMono t x * (a u * b v) else 0 := by
      simp only [selectorConvolution, mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
      exact sum_congr rfl fun u _ => sum_comm
    _ = ∑ u ∈ A, ∑ v ∈ B, cubeMono (u ∪ v) x * (a u * b v) := by
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by simp
    _ = _ := by
      rw [sum_mul]
      simp only [mul_sum, cubeMono_union]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ac_rfl

/-- If the input rows describe two selectors, a pair accumulation yields the coefficients
of their product. This is the arithmetic used for masked entries and decoding weights. -/
theorem selectorConvolution_eq_cubeCoeff {X : Type} [Fintype X] [DecidableEq X]
    (A B : Finset (Finset X)) (a b : Finset X → F2) (f g : (X → F2) → F2)
    (ha : ∀ x, f x = ∑ u ∈ A, cubeMono u x * a u)
    (hb : ∀ x, g x = ∑ v ∈ B, cubeMono v x * b v) :
    selectorConvolution A B a b = cubeCoeff (fun x => f x * g x) := by
  apply BooleanCube.eq_cubeCoeff_of_eq_sum
  intro x
  simpa only [smul_eq_mul, ← ha x, ← hb x] using (eval_selectorConvolution A B a b x).symm

/-- Above the sum of the two row degrees, every accumulation has zero coefficient. -/
theorem selectorConvolution_eq_zero_of_lt_card {X : Type} [DecidableEq X]
    (A B : Finset (Finset X)) (a b : Finset X → F2) (d e : ℕ)
    (hA : ∀ u ∈ A, u.card ≤ d) (hB : ∀ v ∈ B, v.card ≤ e)
    (t : Finset X) (ht : d + e < t.card) : selectorConvolution A B a b t = 0 := by
  unfold selectorConvolution
  refine sum_eq_zero fun u hu => sum_eq_zero fun v hv => ?_
  apply ite_eq_right
  intro h
  have hcard := (card_union_le u v).trans (Nat.add_le_add (hA _ hu) (hB _ hv))
  rw [h] at hcard
  omega

end DesignPIR.Lib.Summaries
