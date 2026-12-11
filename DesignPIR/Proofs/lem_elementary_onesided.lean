import DesignPIR.Statements.MultiServer
import DesignPIR.Lib.LoglogServers.CubeDegree

namespace DesignPIR

open Finset Lib.LoglogServers

theorem lem_elementary_onesided : Statements.lem_elementary_onesided := by
  classical
  constructor
  · intro w hw
    refine ⟨hw, fun y => ?_⟩
    let a : Fin w → F2 := fun p => y ⟨{p}, by simp⟩
    let s : Finset (Fin w) := univ
    let δ : Bits w → QuadraticTable w := fun x u => shift x u.val
    have expand : (fun x : Bits w => (∏ p, (y + δ x) ⟨{p}, by simp⟩) + shift x univ) =
        fun x => ∑ r ∈ s.powerset.erase ∅, (∏ p ∈ r, a p) * cubeMono (s \ r) x := by
      funext x
      simp only [Pi.add_apply, δ, shift, prod_singleton]
      change (∏ p ∈ s, (a p + x p)) + (∏ p ∈ s, x p) = _
      rw [Finset.prod_add]
      rw [← sum_erase_add _ _ (show ∅ ∈ s.powerset by simp)]
      simp only [prod_empty, sdiff_empty, one_mul, add_assoc, ZModModule.add_self, add_zero]
      rfl
    rw [expand]
    apply cubeDeg_sum_mul_le
    intro r hr
    have hr' : r.Nonempty := nonempty_iff_ne_empty.mpr (ne_of_mem_erase hr)
    have hsub := mem_powerset.mp (mem_of_mem_erase hr)
    refine (cubeDeg_cubeMono_le _).trans (WithBot.coe_le_coe.mpr ?_)
    rw [card_sdiff_of_subset hsub, show s.card = w from card_fin w]
    exact Nat.sub_le_sub_left (card_pos.mpr hr') w
  · intro w hw h₂
    refine ⟨hw, fun y => ?_⟩
    let a := y ⟨univ, by simpa using And.intro hw h₂⟩
    let δ : Bits w → QuadraticTable w := fun x u => shift x u.val
    have h : (fun x : Bits w =>
        (y + δ x) ⟨univ, by simpa using And.intro hw h₂⟩ + shift x univ) =
        fun _ => a := by
      funext x
      simp only [Pi.add_apply, δ, a, add_assoc, ZModModule.add_self, add_zero]
    rw [h]
    exact cubeDeg_const_le a

end DesignPIR
