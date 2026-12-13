import DesignPIR.Lib.DepirTwo.XorCircuit
import DesignPIR.Lib.BooleanCube.Coefficients

/-! Fixed XOR circuits for binary weighted sums. -/

namespace DesignPIR.Lib.TreeTasks

open Finset

variable {p q g a b : ℕ}

private def remapCircuit (C : XorCircuit q g b) (src : Fin q → Fin p) (out : Fin a → Fin b) :
    XorCircuit p g a where
  gateInputs i := (Sum.map src id (C.gateInputs i).1, Sum.map src id (C.gateInputs i).2)
  outputs o := (C.outputs (out o)).map (Sum.map src id)

private theorem remapCircuit_gateValue (C : XorCircuit q g b) (src : Fin q → Fin p)
    (out : Fin a → Fin b) (input : Bits p) (i : Fin g) :
    (remapCircuit C src out).gateValue input i = C.gateValue (input ∘ src) i := by
  rw [XorCircuit.gateValue.eq_1 (remapCircuit C src out) input i,
    XorCircuit.gateValue.eq_1 C (input ∘ src) i]
  simp only [remapCircuit]
  apply congrArg₂ (· + ·)
  · generalize (C.gateInputs i).1 = u
    cases u with
    | inl j => rfl
    | inr j => exact remapCircuit_gateValue C src out input ⟨j.val, j.isLt.trans i.isLt⟩
  · generalize (C.gateInputs i).2 = u
    cases u with
    | inl j => rfl
    | inr j => exact remapCircuit_gateValue C src out input ⟨j.val, j.isLt.trans i.isLt⟩
termination_by i.val

private theorem remapCircuit_eval (C : XorCircuit q g b) (src : Fin q → Fin p)
    (out : Fin a → Fin b) (input : Bits p) (o : Fin a) :
    (remapCircuit C src out).eval input o = C.eval (input ∘ src) (out o) := by
  unfold XorCircuit.eval
  change (match (C.outputs (out o)).map (Sum.map src id) with
    | none => 0
    | some (.inl j) => input j
    | some (.inr i) => (remapCircuit C src out).gateValue input i) = _
  cases C.outputs (out o) with
  | none => rfl
  | some source =>
    cases source with
    | inl j => rfl
    | inr i => exact remapCircuit_gateValue C src out input i

private def weightDestination (w : Fin a → Fin p → F2) (k : Fin (a * p)) : Fin (a + 1) :=
  let (i, j) := finProdFinEquiv.symm k
  if w i j = 0 then Fin.last a else i.castSucc

/-- Route one copy of each input per output to its weighted sum or to an extra discarded
output, then use one gate per copy. -/
def weightedSumCircuit (w : Fin a → Fin p → F2) : XorCircuit p (a * p) a :=
  remapCircuit (Lib.DepirTwo.sumCircuit (weightDestination w))
    (fun k => (finProdFinEquiv.symm k).2) Fin.castSucc

/-- On every input tuple, the circuit computes the fixed weighted sums. -/
theorem weightedSumCircuit_eval (w : Fin a → Fin p → F2) (input : Bits p) (o : Fin a) :
    (weightedSumCircuit w).eval input o = ∑ j, w o j * input j := by
  rw [weightedSumCircuit, remapCircuit_eval, Lib.DepirTwo.sumCircuit_eval, sum_filter]
  calc
    _ = ∑ ij : Fin a × Fin p, if ij.1 = o then w ij.1 ij.2 * input ij.2 else 0 := by
      symm
      apply Fintype.sum_equiv finProdFinEquiv
      rintro ⟨i, j⟩
      simp only [weightDestination, Equiv.symm_apply_apply, Function.comp_apply]
      by_cases h : w i j = 0
      · simp [h, Ne.symm (Fin.castSucc_ne_last o)]
      · simp [(Lib.BooleanCube.bit_eq_zero_or_one _).resolve_left h]
    _ = ∑ i : Fin a, if i = o then ∑ j, w i j * input j else 0 := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro i _
      by_cases h : i = o <;> simp [h]
    _ = _ := by simp

end DesignPIR.Lib.TreeTasks
