import DesignPIR.Lib.TruncStages.Prefixes

/-! Counting the valid prefixes of the lowering schedule in one Lagrange stage. -/

namespace DesignPIR.Lib.TruncStages

open Finset

private def loweringStepCode {j ℓ : ℕ} {data : LoweringInterpolationData (j + 1)}
    {a : StageAnswer j} :
    ValidLoweringStep data ℓ a → Option (a.powerset × a.powerset × data.nodes)
  | ⟨(_, none), _⟩ => none
  | ⟨(b, some (s, x)), h⟩ => some
      (⟨b, mem_powerset.mpr h.2.1.le⟩, ⟨s, mem_powerset.mpr (h.2.2.trans h.2.1.le)⟩, x)

private theorem lowering_step_code_injective {j ℓ : ℕ}
    {data : LoweringInterpolationData (j + 1)} {a : StageAnswer j} :
    Function.Injective (loweringStepCode (data := data) (ℓ := ℓ) (a := a)) := by
  rintro ⟨⟨b, c⟩, hb⟩ ⟨⟨b', c'⟩, hb'⟩ h
  rcases c with _ | ⟨s, x⟩ <;> rcases c' with _ | ⟨s', x'⟩
  · exact Subtype.ext (Prod.ext (hb.2.trans hb'.2.symm) rfl)
  · cases h
  · cases h
  · simp only [loweringStepCode, Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq] at h
    exact Subtype.ext (by simpa only [Prod.mk.injEq, Option.some.injEq] using h)

private theorem card_valid_lowering_step_le {j ℓ : ℕ}
    {data : LoweringInterpolationData (j + 1)} (hd : data.Valid ℓ)
    {a : StageAnswer j} (ha : a.card ≤ 2 * j + 1) :
    Fintype.card (ValidLoweringStep data ℓ a) ≤ 2 ^ (6 * (j + 1)) := by
  have hcard := Fintype.card_le_of_injective _ (lowering_step_code_injective (data := data)
    (ℓ := ℓ) (a := a))
  simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_coe, card_powerset] at hcard
  have hp : 2 ^ a.card ≤ 2 ^ (2 * j + 1) := Nat.pow_le_pow_right (by decide) ha
  have hx : data.nodes.card ≤ 2 ^ (2 * (j + 1) + 1) := hd.nodes_card_le.trans hd.bound_le
  calc
    _ ≤ 2 ^ a.card * (2 ^ a.card * data.nodes.card) + 1 := hcard
    _ ≤ 2 ^ (2 * j + 1) * (2 ^ (2 * j + 1) * 2 ^ (2 * (j + 1) + 1)) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul hp (Nat.mul_le_mul hp hx)) 1
    _ = 2 ^ (6 * j + 5) + 1 := by
      rw [← pow_add, ← pow_add]
      congr 2
      omega
    _ ≤ _ := by
      rw [show 6 * (j + 1) = 6 * j + 5 + 1 by omega, pow_succ 2 (6 * j + 5), mul_two]
      exact Nat.add_le_add_left (Nat.one_le_pow (6 * j + 5) 2 (by decide)) _

private theorem card_trace_start_le
    (hdict : ∀ w k : ℕ, (cappedDictionary (X := Fin w) k).card ≤ (w + 1) ^ k) (j : ℕ) :
    Fintype.card (TraceStart j) ≤ 2 ^ ((j + 2) + 2 * ((j + 1) * j)) := by
  have hw : lagrangeWidth j + 1 = 2 ^ (j + 1) :=
    Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
  have hdict' := hdict (lagrangeWidth j) j
  rw [hw, ← pow_mul] at hdict'
  have hp : lagrangeWidth (j + 1) ≤ 2 ^ (j + 2) := Nat.sub_le _ _
  have hadd : 2 * ((j + 1) * j) = (j + 1) * j + (j + 1) * j := two_mul _
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe, pow_two, hadd, pow_add 2 (j + 2), pow_add 2 ((j + 1) * j)]
  exact Nat.mul_le_mul hp (Nat.mul_le_mul hdict' hdict')

private theorem card_valid_prefix_le
    (hdict : ∀ w k : ℕ, (cappedDictionary (X := Fin w) k).card ≤ (w + 1) ^ k)
    {j n : ℕ} {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    (hL : ∀ i : Fin j, (lowerings i).Valid (loweringSize j i.val)) (hn : n ≤ j) :
    Fintype.card (ValidPrefix j lowerings hn) ≤
      2 ^ ((j + 2) + 2 * ((j + 1) * j) + 6 * (j + 1) * n) := by
  induction n with
  | zero =>
    rw [Fintype.card_congr (prefixZeroEquiv lowerings)]
    exact card_trace_start_le hdict j
  | succ n ih =>
    rw [Fintype.card_congr (prefixSuccEquiv lowerings hn), Fintype.card_sigma]
    have hexp : (j + 2) + 2 * ((j + 1) * j) + 6 * (j + 1) * (n + 1) =
        ((j + 2) + 2 * ((j + 1) * j) + 6 * (j + 1) * n) + 6 * (j + 1) := by ring
    rw [hexp, pow_add]
    calc
      _ ≤ ∑ _ : ValidPrefix j lowerings (Nat.le_of_succ_le hn), 2 ^ (6 * (j + 1)) := by
        apply sum_le_sum
        intro t _
        apply card_valid_lowering_step_le (hL ⟨n, Nat.lt_of_succ_le hn⟩)
        exact (t.1.answer_card_le t.2).trans (by unfold loweringSize; omega)
      _ = Fintype.card (ValidPrefix j lowerings (Nat.le_of_succ_le hn)) *
          2 ^ (6 * (j + 1)) := by
        rw [sum_const, card_univ, Nat.nsmul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (ih (Nat.le_of_succ_le hn))

/-- The full trace count combines the pivot, the two capped sets, and a logarithmic
bound of `6 * (j + 1)` per lowering choice. -/
theorem card_valid_full_prefix_le
    (hdict : ∀ w k : ℕ, (cappedDictionary (X := Fin w) k).card ≤ (w + 1) ^ k)
    {j : ℕ} {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    (hL : ∀ i : Fin j, (lowerings i).Valid (loweringSize j i.val)) :
    Fintype.card (ValidPrefix j lowerings (Nat.le_refl j)) ≤ 2 ^ ((j + 2) + 8 * (j + 1) * j) := by
  have hexp : (j + 2) + 2 * ((j + 1) * j) + 6 * (j + 1) * j =
      (j + 2) + 8 * (j + 1) * j := by ring
  simpa only [hexp] using card_valid_prefix_le hdict hL (Nat.le_refl j)

end DesignPIR.Lib.TruncStages
