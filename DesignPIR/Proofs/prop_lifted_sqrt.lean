import DesignPIR.Statements.DesignsMore
import DesignPIR.Lib.LiftedSqrt.Balance
import DesignPIR.Lib.LiftedSqrt.Communication
import DesignPIR.Lib.LiftedSqrt.CoveringWidth
import DesignPIR.Lib.LiftedSqrt.Dictionary
import DesignPIR.Proofs.cor_lifted_seed
import DesignPIR.Proofs.lem_seed_design
import DesignPIR.Lib.Legacy.Proofs.thm_design_to_pir

/-! Proof of `prop:lifted-sqrt` (paper, “The seed design and the cycle lift”). -/

namespace DesignPIR

open Finset Lib.LiftedSqrt

private theorem lifted_seed_dictionaries (k ℓ : ℕ) (hk : 1 ≤ k) :
    let G := iteratedLift (fun _ y => y (univ : Finset (Fin k))) ℓ
    G.querySets.card ≤ (2 ^ ℓ * (k + 1)) ^ ℓ ∧
      G.answerSets.card ≤ 4 ^ (2 ^ ℓ) * (k + 1) ^ (2 ^ ℓ - 1) := by
  let F : MLPoly (Fin k) := fun _ y => y univ
  have hseed := lem_seed_design (Fin k) (by simpa using hk)
  have hterms : F.terms = {(∅, {univ})} := hseed.2.2.2.2
  refine card_dictionaries_iteratedLift F ?_ ?_ ℓ
  · simp [MLPoly.querySets, hterms]
  · simp [MLPoly.answerSets, hterms]

theorem prop_lifted_sqrt : Statements.prop_lifted_sqrt := by
  refine ⟨lifted_seed_dictionaries, ?_, ?_, ?_⟩
  · obtain ⟨n₀, h⟩ := eventually_exists_balanced_parameters
    refine ⟨8, n₀, ?_⟩
    intro n hn
    obtain ⟨k, ℓ, hk, hw, hcost⟩ := h n hn
    let G := iteratedLift (fun _ y => y (univ : Finset (Fin k))) ℓ
    obtain ⟨hG, hq, ha, _⟩ := cor_lifted_seed k ℓ hk
    obtain ⟨hqcard, hacard⟩ := lifted_seed_dictionaries k ℓ hk
    obtain ⟨P, hcorrect, hprivate, _, _, hlen⟩ :=
      Legacy.thm_design_to_pir _ G hG G.querySets G.answerSets (Subset.refl _) (Subset.refl _) n hw
    refine ⟨k, ℓ, hk, hw, P, hcorrect, hprivate, hlen, ?_⟩
    exact (Nat.cast_le.mpr
      (comm_le_of_dictionary_bounds (ℓ := ℓ) (G := G) P hq ha hqcard hacard hlen)).trans hcost
  · intro w k T d F hF hq ha hd
    exact width_le_of_caps F hF hq ha hd
  · intro k ℓ _
    let d : ℕ := 2 ^ ℓ
    have hd : 0 < d := by dsimp [d]; positivity
    change (k + 1) * d - 1 = d * k + (d - 1) ∧
      (k + 1) * d - 1 = (k + 1) * (d - 1 + 1) - 1
    rw [show d - 1 + 1 = d by omega]
    refine ⟨?_, rfl⟩
    rw [Nat.add_mul, one_mul, Nat.mul_comm k d]
    omega

end DesignPIR
