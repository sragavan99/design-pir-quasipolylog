import DesignPIR.Statements.Prelims

namespace DesignPIR

theorem lem_min_servers : Statements.lem_min_servers := by
  classical
  intro n s t P hn _ _ hst hcorrect hprivate
  let i₀ : Fin n := ⟨0, by omega⟩
  let ω₀ : P.Seed := Classical.choice inferInstance
  let K : Finset (Fin s) := Finset.univ
  let q := P.coalitionQuery K i₀ ω₀
  have hK : K.card ≤ t := by simpa [K] using hst
  -- The full query tuple at the reference seed occurs for every target.
  have hquery (i : Fin n) : ∃ ω : P.Seed, (P.query i ω).2 = (P.query i₀ ω₀).2 := by
    have hcard := hprivate K hK i₀ i q
    have hpos : 0 < (Finset.univ.filter fun ω => P.coalitionQuery K i₀ ω = q).card :=
      Finset.card_pos.mpr ⟨ω₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    rw [hcard] at hpos
    obtain ⟨ω, hω⟩ := Finset.card_pos.mp hpos
    exact ⟨ω, funext fun b => congrFun (Finset.mem_filter.mp hω).2 ⟨b, Finset.mem_univ b⟩⟩
  let encode (db : Bits n) (b : Fin s) : Bits (P.alen b) :=
    P.answer b db ((P.query i₀ ω₀).2 b)
  -- With the query tuple fixed, correctness recovers each database coordinate.
  have hinj : Function.Injective encode := by
    intro x y h
    funext i
    obtain ⟨ω, hω⟩ := hquery i
    have hx := hcorrect x i ω
    have hy := hcorrect y i ω
    rw [hω] at hx hy
    change P.reconstruct (P.query i ω).1 (encode x) = x i at hx
    change P.reconstruct (P.query i ω).1 (encode y) = y i at hy
    rw [h, hy] at hx
    exact hx.symm
  have hcard := Fintype.card_le_of_injective encode hinj
  apply (pow_le_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp
  change Fintype.card (Fin n → F2) ≤ Fintype.card ((b : Fin s) → Fin (P.alen b) → F2) at hcard
  rw [Fintype.card_pi_const, Fintype.card_pi] at hcard
  simpa only [Fintype.card_pi_const, ZMod.card, Finset.prod_pow_eq_pow_sum] using hcard

end DesignPIR
