import DesignPIR.Defs.Probes

/-! # Fixed XOR circuits for sums over disjoint fibers -/

namespace DesignPIR.Lib.DepirTwo

open Finset

private def liftSource {p g : ℕ} : Fin p ⊕ Fin g → Fin (p + 1) ⊕ Fin (g + 1) :=
  Sum.map Fin.castSucc Fin.castSucc

private def appendGateInputs {p a : ℕ} (C : XorCircuit p p a) (c : Fin a) :
    (i : Fin (p + 1)) → (Fin (p + 1) ⊕ Fin i.val) × (Fin (p + 1) ⊕ Fin i.val) :=
  Fin.lastCases
    (⟨.inl (Fin.last p), (C.outputs c).elim (.inl (Fin.last p)) (Sum.map Fin.castSucc id)⟩)
    (fun i =>
      (Sum.map Fin.castSucc id (C.gateInputs i).1, Sum.map Fin.castSucc id (C.gateInputs i).2))

/-- Append a probe to the sum at coordinate `c`. At a first probe the output can use the input
directly, leaving an unused gate. -/
private def appendProbe {p a : ℕ} (C : XorCircuit p p a) (c : Fin a) : XorCircuit (p + 1) (p + 1) a where
  gateInputs := appendGateInputs C c
  outputs b :=
    if b = c then
      match C.outputs b with
      | none => some (.inl (Fin.last p))
      | some _ => some (.inr (Fin.last p))
    else (C.outputs b).map liftSource

private theorem appendProbe_gateValue_castSucc {p a : ℕ} (C : XorCircuit p p a) (c : Fin a)
    (input : Bits (p + 1)) (i : Fin p) :
    (appendProbe C c).gateValue input i.castSucc = C.gateValue (input ∘ Fin.castSucc) i := by
  rw [XorCircuit.gateValue.eq_1 (appendProbe C c) input i.castSucc,
    XorCircuit.gateValue.eq_1 C (input ∘ Fin.castSucc) i]
  have hg : (appendProbe C c).gateInputs i.castSucc =
      (Sum.map Fin.castSucc id (C.gateInputs i).1,
        Sum.map Fin.castSucc id (C.gateInputs i).2) := by
    simp [appendProbe, appendGateInputs]
  rw [hg]
  apply congrArg₂ (· + ·)
  · generalize (C.gateInputs i).1 = u
    cases u with
    | inl j => rfl
    | inr j => exact appendProbe_gateValue_castSucc C c input ⟨j.val, j.isLt.trans i.isLt⟩
  · generalize (C.gateInputs i).2 = u
    cases u with
    | inl j => rfl
    | inr j => exact appendProbe_gateValue_castSucc C c input ⟨j.val, j.isLt.trans i.isLt⟩
termination_by i.val

private theorem appendProbe_eval {p a : ℕ} (C : XorCircuit p p a) (c : Fin a)
    (input : Bits (p + 1)) (b : Fin a) :
    (appendProbe C c).eval input b =
      C.eval (input ∘ Fin.castSucc) b + if b = c then input (Fin.last p) else 0 := by
  by_cases h : b = c
  · subst b
    cases hc : C.outputs c with
    | none => simp [appendProbe, XorCircuit.eval, hc]
    | some source =>
      cases source with
      | inl i =>
        simp only [XorCircuit.eval, appendProbe, hc, ite_true, Function.comp_apply]
        change (appendProbe C c).gateValue input (Fin.last p) = _
        rw [XorCircuit.gateValue.eq_1]
        simp [appendProbe, appendGateInputs, hc, add_comm]
      | inr i =>
        simp only [XorCircuit.eval, appendProbe, hc, ite_true]
        change (appendProbe C c).gateValue input (Fin.last p) = _
        rw [XorCircuit.gateValue.eq_1]
        have hg : (appendProbe C c).gateInputs (Fin.last p) = (.inl (Fin.last p), .inr i) := by
          simp [appendProbe, appendGateInputs, hc]
        rw [hg]
        change input (Fin.last p) + (appendProbe C c).gateValue input i.castSucc = _
        rw [appendProbe_gateValue_castSucc, add_comm]
  · cases hc : C.outputs b with
    | none => simp [appendProbe, XorCircuit.eval, h, hc]
    | some source =>
      cases source with
      | inl i => simp [appendProbe, XorCircuit.eval, liftSource, Function.comp_apply, h, hc]
      | inr i =>
        simp only [appendProbe, XorCircuit.eval, liftSource, h, hc, ite_false, Option.map_some,
          Sum.map_inr, add_zero]
        exact appendProbe_gateValue_castSucc C c input i

/-- One gate per probe suffices to sum the probe bits into disjoint output fibers. -/
def sumCircuit {a : ℕ} : {p : ℕ} → (Fin p → Fin a) → XorCircuit p p a
  | 0, _ => ⟨fun i => i.elim0, fun _ => none⟩
  | p + 1, f => appendProbe (sumCircuit (f ∘ Fin.castSucc)) (f (Fin.last p))

/-- Each output of `sumCircuit f` sums the input bits in its fiber. -/
theorem sumCircuit_eval {p a : ℕ} (f : Fin p → Fin a) (input : Bits p) (c : Fin a) :
    (sumCircuit f).eval input c = ∑ i ∈ univ.filter (fun i => f i = c), input i := by
  induction p with
  | zero => simp [sumCircuit, XorCircuit.eval]
  | succ p ih =>
    rw [sumCircuit, appendProbe_eval, ih]
    simp only [sum_filter]
    rw [Fin.sum_univ_castSucc]
    simp [Function.comp_apply, eq_comm]

end DesignPIR.Lib.DepirTwo
