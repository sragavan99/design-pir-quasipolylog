import DesignPIR.Statements.Tasks
import DesignPIR.Lib.Legacy.Statements.Tasks
import DesignPIR.Lib.Tasks.Shift

namespace DesignPIR

open Finset Lib.Tasks

theorem def_product_task_claim : Statements.def_product_task_claim := by
  intro Alphabet _ _ n D s t hD e ξ P hP
  classical
  let τ : Fin n → ProductSelectors Alphabet D Unit := fun i _ => pointSelectors (e i)
  let Q : PIRScheme n s := {
    Seed := P.Seed
    State := P.State
    qlen := P.qlen
    alen := P.alen
    query := fun i => P.query (τ i)
    answer := P.answer
    reconstruct := fun st x => P.reconstruct st x () }
  refine ⟨Q, ?_, ?_, ?_, rfl, rfl, Equiv.refl _, ?_, ?_⟩
  · intro K hK i i' v
    exact hP K hK (τ i) (τ i') v
  · intro h db i ω
    have hcorrect := congrFun (h db (τ i) ω) ()
    change Q.reconstruct (Q.query i ω).1 (fun b => Q.answer b db ((Q.query i ω).2 b)) = db i
    rw [show Q.reconstruct (Q.query i ω).1 (fun b => Q.answer b db ((Q.query i ω).2 b)) =
      productTask Alphabet D Unit hD ξ db (τ i) () from hcorrect]
    simp only [productTask, τ, prod_pointSelectors, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp [ξ, e.injective.eq_iff]
  · intro hAns hRec
    constructor
    · have hξ : IsLinearMap F2 (fun db κ => (ξ κ db : (Fin D → Alphabet) → F2)) := by
        constructor
        · intro x y
          funext κ z
          change (∑ i : Fin n, if e i = z then x i + y i else 0) =
            (∑ i : Fin n, if e i = z then x i else 0) + ∑ i : Fin n, if e i = z then y i else 0
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by by_cases h : e i = z <;> simp [h]
        · intro a x
          funext κ z
          change (∑ i : Fin n, if e i = z then a * x i else 0) =
            a * ∑ i : Fin n, if e i = z then x i else 0
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by by_cases h : e i = z <;> simp [h]
      intro b q
      obtain ⟨L, hL⟩ := hAns b q
      have hComp : (fun x : Bits n => Q.answer b x q) = L ∘ hξ.mk' _ := funext hL
      rw [hComp]
      exact (L.comp (hξ.mk' _)).isLinear
    · intro st
      let L := (LinearMap.proj () : (Unit → F2) →ₗ[F2] F2).comp ((hRec st).mk' _)
      let u (b : Fin s) (j : Fin (Q.alen b)) : (c : Fin s) → Bits (Q.alen c) :=
        Pi.single b (Pi.single j 1)
      refine ⟨fun b j => L (u b j), fun x => ?_⟩
      change L x = _
      have hs (b : Fin s) : (∑ j, x b j • u b j) = Pi.single b (x b) := by
        calc
          _ = ∑ j, Pi.single b (Pi.single j (x b j)) := by
            apply Finset.sum_congr rfl
            intro j _
            simp only [u, ← Pi.single_smul, smul_eq_mul, mul_one]
          _ = _ := by
            change (∑ j, LinearMap.single F2 (fun b : Fin s => Bits (Q.alen b)) b
              (Pi.single j (x b j))) = LinearMap.single F2 _ b (x b)
            rw [← map_sum, Finset.univ_sum_single]
      have hx : (∑ b, ∑ j, x b j • u b j) = x := by
        rw [Finset.sum_congr rfl fun b _ => hs b, Finset.univ_sum_single]
      calc
        L x = L (∑ b, ∑ j, x b j • u b j) := congrArg L hx.symm
        _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  · intro i ω b j
    rfl
  · intro b db q
    rfl

end DesignPIR
