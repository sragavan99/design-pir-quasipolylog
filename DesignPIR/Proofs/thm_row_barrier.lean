import DesignPIR.Statements.MainMore
import DesignPIR.Proofs.lem_boolean_cube
import DesignPIR.Proofs.lem_one_per_row
import DesignPIR.Lib.Barrier.Bound

/-! Proof of the row-splitting barrier. -/

namespace DesignPIR

open Finset Lib.Barrier

theorem thm_row_barrier : Statements.thm_row_barrier := by
  intro X _ _ D a u g hD _ R hR τ minOverlap
  obtain ⟨i₀, _, hi₀⟩ := exists_mem_eq_inf'
    (show (univ : Finset (Fin D)).Nonempty from ⟨⟨0, hD⟩, mem_univ _⟩) (fun i => (u i ∩ a).card)
  change minOverlap = (u i₀ ∩ a).card at hi₀
  have hbound (G : MLPoly X) (heq : diff G = diff τ)
      (hrows : ∀ m ∈ G.terms, ∀ v ∈ m.2, ∃ i, v ∈ R i)
      (hone : ∀ m ∈ G.terms, ∀ i, (m.2.filter (· ∈ R i)).card ≤ 1) :
      ∃ m ∈ G.terms, a.card ≤ m.1.card + g + minOverlap := by
    rw [hi₀]
    exact exists_large_answer_term lem_boolean_cube lem_one_per_row a u g i₀ hR G heq hrows hone
  refine ⟨hbound, ?_⟩
  intro hg hdisj h hh G heq hterms
  obtain ⟨j, hj⟩ := hdisj
  have hmin : minOverlap = 0 := by
    have hle : minOverlap ≤ (u j ∩ a).card :=
      inf'_le (s := univ) (fun i => (u i ∩ a).card) (mem_univ j)
    rw [disjoint_iff_inter_eq_empty.mp hj, card_empty] at hle
    exact Nat.eq_zero_of_le_zero hle
  have hrows : ∀ m ∈ G.terms, ∀ v ∈ m.2, ∃ i, v ∈ R i := by
    intro m hm v hv
    obtain ⟨i, rfl | ⟨p, hp, rfl⟩⟩ := (hterms m hm).2 v hv
    · exact ⟨i, mem_loweringRow_self _ _ _⟩
    · refine ⟨i, ?_⟩
      change insert p (u i) ∈ loweringRow (u i) a g
      rw [hg]
      exact insert_mem_loweringRow_one (u i) a hp
  by_contra! hsingle
  have hone (m) (hm : m ∈ G.terms) (i) : (m.2.filter (· ∈ R i)).card ≤ 1 :=
    Nat.le_of_lt_succ (hsingle m hm i)
  obtain ⟨m, hm, hcard⟩ := hbound G heq hrows hone
  have hanswer := (hterms m hm).1.2
  omega

end DesignPIR
