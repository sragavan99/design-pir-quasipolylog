import DesignPIR.Statements.Truncation
import DesignPIR.Lib.Legacy.Statements.Truncation

/-! The second part of `lem:lowering-interp` follows from its first part: `FollowsFormula` fixes
every weight and map that `Valid` reads. -/

namespace DesignPIR.Lib.EveryChoice

open DesignPIR DesignPIR.Statements Finset

/-- The second conjunct of `Legacy.Statements.lem_lowering_interp` follows from the first: `FollowsFormula`
fixes the weights and maps at every index that `Valid` reads. -/
theorem lowering_part2_of_part1 (j ℓ : ℕ) (h2 : 2 ≤ j) (h1 : j + 1 ≤ ℓ)
    (part1 : ∀ nodes : Finset (StageField j), nodes.card = 1 + (2 ^ j + 1) * (ℓ - 1) →
      ∃ data : LoweringInterpolationData j,
        data.nodes = nodes ∧ data.Valid ℓ ∧ data.FollowsFormula ℓ)
    (data : LoweringInterpolationData j) (hcard : data.nodes.card = 1 + (2 ^ j + 1) * (ℓ - 1))
    (hf : data.FollowsFormula ℓ) : data.Valid ℓ := by
  obtain ⟨⟨n0, w0, M0⟩, hn, hv, hf0⟩ := part1 data.nodes hcard
  obtain ⟨nodes, w, M⟩ := data
  simp only at hn
  subst hn
  have hw : ∀ a (ha : a.card = ℓ) b, b ⊂ a → ∀ s ⊆ b, ∀ x, w a s x = w0 a s x := by
    intro a ha b hb s hs x
    have hpos : 0 < a.card := by omega
    exact (hf a ha hpos b hb s hs x).1.trans (hf0 a ha hpos b hb s hs x).1.symm
  have hM : ∀ a (ha : a.card = ℓ) b, b ⊂ a → ∀ s ⊆ b, ∀ x, M a s x = M0 a s x := by
    intro a ha b hb s hs x
    have hpos : 0 < a.card := by omega
    refine LinearMap.ext fun y => funext fun u => ?_
    exact ((hf a ha hpos b hb s hs x).2 y u).trans ((hf0 a ha hpos b hb s hs x).2 y u).symm
  refine ⟨hv.nodes_card, hv.nodes_card_le, hv.bound_le, ?_, ?_⟩
  · intro a ha b hb s hs x u
    have := hv.coordinate_support a ha b hb s hs x u
    simpa only [hM a ha b hb s hs x] using this
  · intro b hb y
    have key := hv.expansion b hb y
    intro steps before after
    refine key.trans (congrArg (HAdd.hAdd _) ?_)
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    refine Finset.sum_congr rfl fun s hs => ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    rw [hw a ha.2 b ha.1 s (Finset.mem_powerset.mp hs) x,
      hM a ha.2 b ha.1 s (Finset.mem_powerset.mp hs) x]

/-- Hence the whole statement is equivalent to its first conjunct. -/
theorem lem_lowering_interp_iff_part1 :
    Legacy.Statements.lem_lowering_interp ↔
    ∀ (j ℓ : ℕ), 2 ≤ j → j + 1 ≤ ℓ → ℓ ≤ 2 * j - 1 →
      ∀ nodes : Finset (StageField j), nodes.card = 1 + (2 ^ j + 1) * (ℓ - 1) →
        ∃ data : LoweringInterpolationData j,
          data.nodes = nodes ∧ data.Valid ℓ ∧ data.FollowsFormula ℓ := by
  constructor
  · intro h j ℓ h2 h1 h3
    exact (h j ℓ h2 h1 h3).1
  · intro h j ℓ h2 h1 h3
    exact ⟨h j ℓ h2 h1 h3, fun data hc hf =>
      lowering_part2_of_part1 j ℓ h2 h1 (h j ℓ h2 h1 h3) data hc hf⟩

end DesignPIR.Lib.EveryChoice
