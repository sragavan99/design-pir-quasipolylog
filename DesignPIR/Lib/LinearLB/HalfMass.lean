import DesignPIR.Lib.LinearLB.QueryLengths

/-!
# Query sets of probability at least one half
-/

namespace DesignPIR.Lib.LinearLB

open scoped ENNReal

private lemma outerMeasure_le_one {α : Type*} (p : PMF α) (S : Set α) :
    p.toOuterMeasure S ≤ 1 := by
  have huniv : p.toOuterMeasure Set.univ = 1 :=
    (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)
  exact (p.toOuterMeasure.mono (Set.subset_univ S)).trans_eq huniv

/-- A discrete form of Markov's inequality at the positive cutoff (2 E+1). -/
private lemma half_le_toReal_outerMeasure {α : Type*} (p : PMF α)
    (cost : α → ℝ≥0∞) (S : Set α)
    (hfinite : (∑' q, p q * cost q) ≠ ∞)
    (hout : ∀ q ∉ S, p q ≠ 0 →
      ENNReal.ofReal (2 * (∑' a, p a * cost a).toReal + 1) ≤ cost q) :
    1 / 2 ≤ (p.toOuterMeasure S).toReal := by
  classical
  let E := (∑' a, p a * cost a).toReal
  let B := 2 * E + 1
  have hB : 0 < B := by dsimp only [B, E]; positivity
  have hmass_ne T := ne_top_of_le_ne_top ENNReal.one_ne_top (outerMeasure_le_one p T)
  have hsum : ENNReal.ofReal B * p.toOuterMeasure Sᶜ ≤ ∑' q, p q * cost q := by
    rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
    apply tsum_le_tsum
    intro q
    change ENNReal.ofReal B * Sᶜ.indicator p q ≤ p q * cost q
    by_cases hq : q ∈ S
    · simp [Set.indicator_of_notMem (show q ∉ Sᶜ by simpa using hq)]
    · rw [Set.indicator_of_mem (show q ∈ Sᶜ from hq), mul_comm]
      by_cases hzero : p q = 0
      · simp [hzero]
      have hcost := hout q hq hzero
      gcongr
  have hreal := ENNReal.toReal_mono hfinite hsum
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB.le] at hreal
  have hbad : (p.toOuterMeasure Sᶜ).toReal ≤ 1 / 2 := by
    calc
      _ ≤ E / B := (le_div_iff₀' hB).mpr hreal
      _ ≤ _ := (div_le_iff₀ hB).mpr (by dsimp only [B]; linarith)
  have hpartition : p.toOuterMeasure S + p.toOuterMeasure Sᶜ = 1 := by
    simp only [PMF.toOuterMeasure_apply, ← tsum_add]
    exact (tsum_congr (fun q => by
      by_cases hq : q ∈ S <;> simp [Set.indicator, hq])).trans p.tsum_coe
  have hadd : (p.toOuterMeasure S).toReal + (p.toOuterMeasure Sᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add (hmass_ne S) (hmass_ne Sᶜ), hpartition, ENNReal.toReal_one]
  linarith only [hadd, hbad]

private lemma exists_probability_finset {α : Type*} (p : PMF α) (c : ℝ) (hc : 0 < c) :
    ∃ H : Finset α, (H : Set α) = {q | ENNReal.ofReal c ≤ p q} ∧ (H.card : ℝ) ≤ 1 / c := by
  classical
  let S := {q | ENNReal.ofReal c ≤ p q}
  have hcard (H : Finset α) (hH : (H : Set α) ⊆ S) : (H.card : ℝ) ≤ 1 / c := by
    have hle : (H.card : ℝ≥0∞) * ENNReal.ofReal c ≤ 1 := calc
      _ = ∑ _q ∈ H, ENNReal.ofReal c := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ H, p q := Finset.sum_le_sum fun q hq => hH hq
      _ = p.toOuterMeasure H := (PMF.toOuterMeasure_apply_finset p H).symm
      _ ≤ 1 := outerMeasure_le_one p H
    have hreal := ENNReal.toReal_mono ENNReal.one_ne_top hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hc.le,
      ENNReal.toReal_one] at hreal
    exact (le_div_iff₀ hc).mpr hreal
  have hS : S.Finite := by
    by_contra h
    obtain ⟨H, hH, heq⟩ := Set.Infinite.exists_subset_card_eq h (⌊1 / c⌋₊ + 1)
    have hle := hcard H hH
    rw [heq, Nat.cast_add, Nat.cast_one] at hle
    exact (not_lt_of_ge hle) (Nat.lt_floor_add_one (1 / c))
  exact ⟨hS.toFinset, hS.coe_toFinset, hcard _ hS.coe_toFinset.le⟩

/-- A finite family of short queries carries probability at least one half. -/
lemma exists_short_finset {F : Type} {n : ℕ} (P : LowerBoundScheme F n)
    (code : (b : Fin 2) → P.Query b ↪ List Bool) (i : Fin n) (b : Fin 2)
    (hE : P.expectedLength code i b ≠ ∞) :
    ∃ H : Finset (P.Query b), 1 / 2 ≤ P.queryMass i b H ∧
      Real.logb 2 H.card ≤ 2 * (P.expectedLength code i b).toReal + 2 := by
  classical
  let p := P.marginal i b
  let E := (P.expectedLength code i b).toReal
  let B := 2 * E + 1
  let S : Set (P.Query b) := {q | (code b q).length ≤ ⌊B⌋₊}
  have hB : 0 ≤ B := by dsimp only [B, E]; positivity
  have hS : S.Finite := finite_queries_of_length_le (code b) _
  refine ⟨hS.toFinset, ?_, ?_⟩
  · rw [LowerBoundScheme.queryMass, Set.Finite.coe_toFinset]
    apply half_le_toReal_outerMeasure p (fun q => (code b q).length) S hE
    intro q hq _
    rw [← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    exact le_of_lt (lt_of_not_ge fun h => hq (Nat.le_floor h))
  · have hlog := logb_card_le_of_length_le (code b) hS.toFinset B hB (fun q hq =>
      (show ((code b q).length : ℝ) ≤ (⌊B⌋₊ : ℝ) by
        exact_mod_cast (show (code b q).length ≤ ⌊B⌋₊ from hS.mem_toFinset.mp hq)).trans
        (Nat.floor_le hB))
    change Real.logb 2 hS.toFinset.card ≤ 2 * E + 2
    linarith only [hlog, show B = 2 * E + 1 from rfl]

/-- A finite family of large-probability queries carries probability at least one half. -/
lemma exists_heavy_finset {F : Type} {n : ℕ} (P : LowerBoundScheme F n)
    (i : Fin n) (b : Fin 2) (hE : P.entropy i b ≠ ∞) :
    ∃ H : Finset (P.Query b), 1 / 2 ≤ P.queryMass i b H ∧
      Real.logb 2 H.card ≤ 2 * (P.entropy i b).toReal + 2 := by
  let p := P.marginal i b
  let E := (P.entropy i b).toReal
  let B := 2 * E + 1
  let c := (2 : ℝ) ^ (-B)
  have hc : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨H, hH, hcard⟩ := exists_probability_finset p c hc
  refine ⟨H, ?_, ?_⟩
  · rw [LowerBoundScheme.queryMass, hH]
    apply half_le_toReal_outerMeasure p (fun q => ENNReal.ofReal (-Real.logb 2 (p q).toReal))
      {q | ENNReal.ofReal c ≤ p q} hE
    intro q hq hqzero
    have hp : 0 < (p q).toReal := ENNReal.toReal_pos hqzero (p.apply_ne_top q)
    have hlt : (p q).toReal < c := by
      by_contra! hge
      exact hq (((ENNReal.ofReal_le_ofReal hge).trans_eq (ENNReal.ofReal_toReal (p.apply_ne_top q))) :
        ENNReal.ofReal c ≤ p q)
    have hl := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hp hlt
    change Real.logb 2 (p q).toReal < Real.logb 2 ((2 : ℝ) ^ (-B)) at hl
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at hl
    exact ENNReal.ofReal_le_ofReal (show B ≤ -Real.logb 2 (p q).toReal by linarith only [hl])
  · change Real.logb 2 H.card ≤ 2 * E + 2
    by_cases hzero : H.card = 0
    · rw [hzero, Nat.cast_zero, Real.logb_zero]
      dsimp only [E]; positivity
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by exact_mod_cast Nat.pos_of_ne_zero hzero : (0 : ℝ) < H.card) hcard
    rw [one_div, Real.logb_inv] at hlog
    change Real.logb 2 H.card ≤ -Real.logb 2 ((2 : ℝ) ^ (-B)) at hlog
    rw [Real.logb_rpow (by norm_num) (by norm_num), neg_neg] at hlog
    linarith only [hlog, show B = 2 * E + 1 from rfl]

end DesignPIR.Lib.LinearLB
