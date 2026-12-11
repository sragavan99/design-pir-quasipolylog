import DesignPIR.Lib.FinerSplit.Counts
import DesignPIR.Lib.FinerSplit.Split

/-! Arithmetic of the prescribed finer split rule. -/

namespace DesignPIR.Lib.FinerSplit

private abbrev scale (U : ℕ) : ℕ := 2 ^ Nat.clog 2 U

/-- The prescribed split level, initially as a signed index. -/
def splitLevel (ν : ℤ) (U : ℕ) : ℤ :=
  ν - 2 * (Nat.clog 2 U : ℤ) + if 23 * scale U < 36 * U then 0 else 1

/-- The prescribed split power at a given count. -/
def splitPower (U : ℕ) : ℕ :=
  if 23 * scale U < 36 * U then scale U / 2 else scale U / 4

private theorem half_pow {a : ℕ} (ha : 1 ≤ a) :
    (2 : ℕ) ^ a = 2 ^ (a - 1) * 2 := by
  rw [← pow_succ, Nat.sub_add_cancel ha]

private theorem quarter_pow {a : ℕ} (ha : 2 ≤ a) :
    (2 : ℕ) ^ a = 2 ^ (a - 2) * 4 := by
  rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, Nat.sub_add_cancel ha]

private theorem cast_half_pow {a : ℕ} (ha : 1 ≤ a) :
    (((2 : ℕ) ^ a / 2 : ℕ) : ℝ) = (↑((2 : ℕ) ^ a) : ℝ) / 2 := by
  have h := half_pow ha
  have hdiv : (2 : ℕ) ^ a / 2 = 2 ^ (a - 1) := by omega
  rw [hdiv, eq_div_iff (by norm_num)]
  exact_mod_cast h.symm

private theorem cast_quarter_pow {a : ℕ} (ha : 2 ≤ a) :
    (((2 : ℕ) ^ a / 4 : ℕ) : ℝ) = (↑((2 : ℕ) ^ a) : ℝ) / 4 := by
  have h := quarter_pow ha
  have hdiv : (2 : ℕ) ^ a / 4 = 2 ^ (a - 2) := by omega
  rw [hdiv, eq_div_iff (by norm_num)]
  exact_mod_cast h.symm

private theorem scale_bounds {U : ℕ} (hU : 2 ≤ U) :
    (scale U : ℝ) / 2 < U ∧ U ≤ scale U := by
  have hpos : 1 ≤ Nat.clog 2 U := Nat.clog_pos (by decide) hU
  have hh := Nat.pow_pred_clog_lt_self (b := 2) (by decide) hU
  rw [Nat.pred_eq_sub_one] at hh
  have hhalf : scale U / 2 < U := by
    change 2 ^ Nat.clog 2 U / 2 < U
    have h := half_pow hpos
    omega
  refine ⟨?_, Nat.le_pow_clog (by decide) _⟩
  change (↑((2 : ℕ) ^ Nat.clog 2 U) : ℝ) / 2 < U
  rw [← cast_half_pow hpos]
  exact_mod_cast hhalf

private theorem eq_clog_of_scale_bounds {U a : ℕ} (hU : 2 ≤ U)
    (hlo : (((2 : ℕ) ^ a : ℕ) : ℝ) / 2 < U) (hhi : U ≤ 2 ^ a) : a = Nat.clog 2 U := by
  have ha : 1 ≤ a := by
    by_contra hn
    have : a = 0 := by omega
    simp [this] at hhi
    omega
  have hlow : (2 : ℕ) ^ (a - 1) < U := by
    have hr : (↑((2 : ℕ) ^ (a - 1)) : ℝ) = (↑((2 : ℕ) ^ a) : ℝ) / 2 := by
      rw [eq_div_iff (by norm_num)]
      exact_mod_cast (half_pow ha).symm
    rw [← hr] at hlo
    exact_mod_cast hlo
  exact le_antisymm
    (by have := (Nat.lt_clog_iff_pow_lt (b := 2) (by decide)).2 hlow; omega)
    ((Nat.clog_le_iff_le_pow (b := 2) (by decide)).2 hhi)

private theorem ceil_splitLevel {ν : ℤ} {U p : ℕ} (hp : (p : ℤ) = splitLevel ν U) :
    ⌈((ν : ℝ) - p) / 2⌉ = (Nat.clog 2 U : ℤ) := by
  rw [Int.ceil_eq_iff]
  have hp' : (p : ℝ) = (ν : ℝ) - 2 * (Nat.clog 2 U : ℝ) +
      (if 23 * scale U < 36 * U then 0 else 1) := by
    by_cases h : 23 * scale U < 36 * U
    · simp only [splitLevel, ite_eq_left h, add_zero] at hp ⊢
      exact_mod_cast hp
    · simp only [splitLevel, ite_eq_right h] at hp ⊢
      exact_mod_cast hp
  push_cast
  split at hp' <;> constructor <;> linarith only [hp']

/-- The frozen relation is equivalent to the canonical level and power of a split. -/
theorem finer_split_rule_iff {ν : ℤ} {U p d : ℕ} :
    finer_split_rule ν U p d ↔ 2 ≤ U ∧ (p : ℤ) = splitLevel ν U ∧ d = splitPower U := by
  constructor
  · rintro ⟨hU, a, ⟨hlo, hhi⟩, hcases, _⟩
    have ha := eq_clog_of_scale_bounds hU hlo hhi
    subst a
    refine ⟨hU, ?_⟩
    by_cases h : 23 * scale U < 36 * U <;> simpa [splitLevel, splitPower, h] using hcases
  · rintro ⟨hU, hp, hd⟩
    refine ⟨hU, Nat.clog 2 U, scale_bounds hU, ?_, ?_⟩
    · by_cases h : 23 * scale U < 36 * U <;> simpa [splitLevel, splitPower, h] using And.intro hp hd
    · rw [ceil_splitLevel hp, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]

private theorem clog_ge_three_of_lower_branch {U : ℕ} (hU : 2 ≤ U)
    (h : ¬ 23 * scale U < 36 * U) : 3 ≤ Nat.clog 2 U := by
  obtain ⟨hlo, hhi⟩ := scale_bounds hU
  have ha : 1 ≤ Nat.clog 2 U := Nat.clog_pos (by decide) hU
  change ¬ 23 * 2 ^ Nat.clog 2 U < 36 * U at h
  change U ≤ 2 ^ Nat.clog 2 U at hhi
  change (↑((2 : ℕ) ^ Nat.clog 2 U) : ℝ) / 2 < U at hlo
  rw [← cast_half_pow ha] at hlo
  have hlo' : (2 : ℕ) ^ Nat.clog 2 U / 2 < U := by exact_mod_cast hlo
  by_contra! hb
  generalize Nat.clog 2 U = a at ha hb hlo' hhi h
  interval_cases a <;> norm_num at hlo' hhi h <;> omega

private theorem even_twice (a : ℕ) : Even (2 * (a : ℤ)) := ⟨(a : ℤ), by ring⟩

private theorem not_even_twice_sub_one (a : ℕ) : ¬ Even (2 * (a : ℤ) - 1) := by
  rw [Int.even_iff]
  omega

/-- The numerical level at any count below the initial admissible count is a natural level. -/
theorem splitLevel_pos {ν : ℤ} {U : ℕ} (hU : 2 ≤ U) (hκ : (U : ℝ) ≤ admissibleCountBound ν) :
    0 < splitLevel ν U := by
  have hlo := (scale_bounds hU).1
  have hν : 2 * (Nat.clog 2 U : ℤ) < ν := by
    by_contra! hν
    have hp : admissibleCountBound ν ≤ (scale U : ℝ) / 2 := by
      unfold admissibleCountBound
      have hm : (0 : ℝ) ≤ scale U := by positivity
      have hpow : (2 : ℝ) ^ (Nat.clog 2 U : ℤ) = (scale U : ℝ) := by
        rw [zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
      split
      · have hle : ν / 2 ≤ (Nat.clog 2 U : ℤ) := by omega
        have hmono := zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hle
        rw [hpow] at hmono
        linarith only [hmono, hm]
      · have hle : (ν + 1) / 2 ≤ (Nat.clog 2 U : ℤ) := by omega
        have hmono := zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hle
        rw [hpow] at hmono
        linarith only [hmono, hm]
    linarith only [hp, hlo, hκ]
  unfold splitLevel
  split <;> omega

/-- The signed level is below the top whenever the initial index is at most one above the top. -/
theorem splitLevel_lt {ν : ℤ} {U m : ℕ} (hU : 2 ≤ U) (hν : ν ≤ (m : ℤ) + 1) :
    splitLevel ν U < m := by
  have hpos : 1 ≤ Nat.clog 2 U := Nat.clog_pos (by decide) hU
  unfold splitLevel
  split
  · omega
  · have := clog_ge_three_of_lower_branch hU ‹¬ _›
    omega

private theorem level_lt_of_clog_lt {ν : ℤ} {U C : ℕ} (h : Nat.clog 2 C < Nat.clog 2 U) :
    splitLevel ν U < splitLevel ν C := by
  unfold splitLevel
  split <;> split <;> omega

private theorem upper_branch_bounds {ν : ℤ} {U p : ℕ} (h : 23 * scale U < 36 * U)
    (hp : (p : ℤ) = splitLevel ν U) :
    admissibleBound (ν - p) = 5 / 36 * (scale U : ℝ) ∧
    admissibleCountBound (ν - p) = 2 / 9 * (scale U : ℝ) := by
  simp only [splitLevel, ite_eq_left h, add_zero] at hp
  have hi : ν - p = 2 * (Nat.clog 2 U : ℤ) := by omega
  have hdiv : (2 * (Nat.clog 2 U : ℤ)) / 2 = Nat.clog 2 U := by omega
  simp only [hi, admissibleBound, admissibleCountBound, ite_eq_left (even_twice _),
    hdiv, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat, and_self]

private theorem lower_branch_bounds {ν : ℤ} {U p : ℕ} (h : ¬ 23 * scale U < 36 * U)
    (hU : 2 ≤ U) (hp : (p : ℤ) = splitLevel ν U) :
    admissibleBound (ν - p) = (scale U : ℝ) / 9 ∧
    admissibleCountBound (ν - p) = (scale U : ℝ) / 6 := by
  simp only [splitLevel, ite_eq_right h] at hp
  have hi : ν - p = 2 * (Nat.clog 2 U : ℤ) - 1 := by omega
  have hdiv₀ : (2 * (Nat.clog 2 U : ℤ) - 1 - 1) / 2 = (Nat.clog 2 U : ℤ) - 1 := by omega
  have hdiv₁ : (2 * (Nat.clog 2 U : ℤ) - 1 + 1) / 2 = Nat.clog 2 U := by omega
  have ha : 1 ≤ Nat.clog 2 U := Nat.clog_pos (by decide) hU
  have hpred : (Nat.clog 2 U : ℤ) - 1 = ((Nat.clog 2 U - 1 : ℕ) : ℤ) := by omega
  have hpow : (2 : ℝ) ^ (Nat.clog 2 U - 1 : ℕ) = (scale U : ℝ) / 2 := by
    rw [eq_div_iff (by norm_num)]
    exact_mod_cast (half_pow ha).symm
  simp only [hi, admissibleBound, admissibleCountBound, ite_eq_right (not_even_twice_sub_one _),
    hdiv₀, hdiv₁, hpred, zpow_natCast, hpow, Nat.cast_pow, Nat.cast_ofNat]
  constructor <;> ring

/-- The admissibility bounds imply the split premises and strict progress for all children.
The child's signed level is already strictly larger before proving it is a natural level. -/
theorem split_estimates {ν : ℤ} {U p d : ℕ}
    (hrule : finer_split_rule ν U p d) {χ κ : ℝ}
    (hχ : χ ≤ admissibleBound (ν - p)) (hκ : κ ≤ admissibleCountBound (ν - p)) :
    (∃ a : ℕ, d = 2 ^ a) ∧ (d : ℝ) + χ < U ∧ κ < U ∧
    ∀ C : ℕ, (C : ℝ) ≤ (max d (U - d) : ℕ) + χ →
      C < U ∧ (p : ℤ) < splitLevel ν C := by
  obtain ⟨hU, hp, hd⟩ := finer_split_rule_iff.mp hrule
  obtain ⟨hlo, hhi⟩ := scale_bounds hU
  have hhiR : (U : ℝ) ≤ scale U := by exact_mod_cast hhi
  have hpos : (0 : ℝ) < scale U := by positivity
  have ha : 1 ≤ Nat.clog 2 U := Nat.clog_pos (by decide) hU
  by_cases h : 23 * scale U < 36 * U
  · have ⟨hχ', hκ'⟩ := upper_branch_bounds h hp
    rw [hχ'] at hχ
    rw [hκ'] at hκ
    simp only [splitPower, ite_eq_left h] at hd
    have hdR : (d : ℝ) = (scale U : ℝ) / 2 := by
      rw [hd]
      exact cast_half_pow ha
    have hdP : d = 2 ^ (Nat.clog 2 U - 1) := by
      change d = 2 ^ Nat.clog 2 U / 2 at hd
      have hM := half_pow ha
      omega
    have hthreshold : 23 * (scale U : ℝ) < 36 * (U : ℝ) := by exact_mod_cast h
    have hdle : d ≤ U := by exact_mod_cast (show (d : ℝ) ≤ U by linarith only [hlo, hdR])
    refine ⟨⟨_, hdP⟩, ?_, ?_, ?_⟩
    · linarith only [hχ, hdR, hthreshold]
    · linarith only [hκ, hthreshold, hpos]
    · intro C hC
      have hcast : ((U - d : ℕ) : ℝ) = (U : ℝ) - d := Nat.cast_sub hdle
      have hmax : ((max d (U - d) : ℕ) : ℝ) ≤ (scale U : ℝ) / 2 := by
        rw [Nat.cast_max, hcast]
        exact max_le (by linarith only [hdR]) (by linarith only [hdR, hhiR])
      have hbound : 36 * (C : ℝ) ≤ 23 * (scale U : ℝ) := by linarith only [hχ, hC, hmax]
      have hlt : C < U := by exact_mod_cast (show (C : ℝ) < U by linarith only [hbound, hthreshold])
      refine ⟨hlt, ?_⟩
      rw [hp]
      have hac := Nat.clog_mono_right 2 hlt.le
      by_cases hsame : Nat.clog 2 C = Nat.clog 2 U
      · have hboundN : 36 * C ≤ 23 * scale U := by exact_mod_cast hbound
        have hnot : ¬ 23 * scale C < 36 * C := by
          change ¬ 23 * 2 ^ Nat.clog 2 C < 36 * C
          rw [hsame]
          exact not_lt.mpr hboundN
        simp only [splitLevel, hsame, ite_eq_left h, ite_eq_right hnot, add_zero]
        omega
      · exact level_lt_of_clog_lt (lt_of_le_of_ne hac hsame)
  · have ⟨hχ', hκ'⟩ := lower_branch_bounds h hU hp
    rw [hχ'] at hχ
    rw [hκ'] at hκ
    simp only [splitPower, ite_eq_right h] at hd
    have ha₃ := clog_ge_three_of_lower_branch hU h
    have ha₂ : 2 ≤ Nat.clog 2 U := by omega
    have hdR : (d : ℝ) = (scale U : ℝ) / 4 := by
      rw [hd]
      exact cast_quarter_pow ha₂
    have hdP : d = 2 ^ (Nat.clog 2 U - 2) := by
      change d = 2 ^ Nat.clog 2 U / 4 at hd
      have hM := quarter_pow ha₂
      omega
    have hthreshold : 36 * (U : ℝ) ≤ 23 * (scale U : ℝ) := by exact_mod_cast not_lt.mp h
    have hdle : d ≤ U := by exact_mod_cast (show (d : ℝ) ≤ U by linarith only [hlo, hdR, hpos])
    refine ⟨⟨_, hdP⟩, ?_, ?_, ?_⟩
    · linarith only [hχ, hdR, hlo, hpos]
    · linarith only [hκ, hlo, hpos]
    · intro C hC
      have hcast : ((U - d : ℕ) : ℝ) = (U : ℝ) - d := Nat.cast_sub hdle
      have hmax : ((max d (U - d) : ℕ) : ℝ) ≤ 14 / 36 * (scale U : ℝ) := by
        rw [Nat.cast_max, hcast]
        exact max_le (by linarith only [hdR, hpos]) (by linarith only [hdR, hthreshold])
      have hbound : (C : ℝ) ≤ (scale U : ℝ) / 2 := by linarith only [hχ, hC, hmax]
      have hlt : C < U := by exact_mod_cast (hbound.trans_lt hlo)
      refine ⟨hlt, ?_⟩
      rw [hp]
      have hc : C ≤ 2 ^ (Nat.clog 2 U - 1) := by
        rw [← Nat.cast_le (α := ℝ)]
        have hM : (scale U : ℝ) = (↑((2 : ℕ) ^ (Nat.clog 2 U - 1)) : ℝ) * 2 := by
          exact_mod_cast half_pow ha
        linarith only [hM, hbound]
      have hac := (Nat.clog_le_iff_le_pow (b := 2) (by decide)).2 hc
      exact level_lt_of_clog_lt (by omega)

/-- The weighted and ordinary counts prove that the prescribed split is allowed. -/
theorem finer_split_allowed_of_bounds
    {V I : Type} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V] [Fintype I]
    (flag : DualFlag V) {ν : ℤ} {δ : Difference V I} {p d : ℕ}
    (hν : ν ≤ (Module.finrank F2 V : ℤ) + 1) (hrule : finer_split_rule ν δ.count p d)
    (hχ : weightedCount flag p δ.forms ≤ admissibleBound (ν - p))
    (hκ : (outsideCount flag p δ.forms : ℝ) ≤ admissibleCountBound (ν - p)) :
    finer_split_allowed flag p d δ := by
  obtain ⟨hU, hp, _⟩ := finer_split_rule_iff.mp hrule
  obtain ⟨hd, hweight, houtside, _⟩ := split_estimates hrule hχ hκ
  have hlevel : (p : ℤ) < Module.finrank F2 V := by
    rw [hp]
    exact splitLevel_lt hU hν
  refine ⟨by exact_mod_cast hlevel, hd, hweight.le, ?_⟩
  classical
  by_contra! h
  have hsub : δ.detectedRows ⊆ Finset.univ.filter (fun i => δ.forms i ∉ flag.subspace p) := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h i hi⟩
  have hle : δ.count ≤ outsideCount flag p δ.forms := by
    rw [← card_detectedRows]
    exact Finset.card_le_card hsub
  exact (not_le_of_gt houtside) (by exact_mod_cast hle)

/-- A nonzero evaluation must lie outside the zero subspace at flag level zero. -/
theorem count_le_outsideCount_zero
    {V I : Type} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V] [Fintype I]
    (flag : DualFlag V) (δ : Difference V I) :
    δ.count ≤ outsideCount flag 0 δ.forms := by
  classical
  rw [← card_detectedRows]
  apply Finset.card_le_card
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  intro hz
  have hflag : flag.subspace 0 = ⊥ :=
    Submodule.finrank_eq_zero.mp (by simpa using flag.finrank_subspace 0)
  have hzero : δ.forms i = 0 := by
    rwa [hflag, Submodule.mem_bot] at hz
  exact zero_ne_one (by simpa only [hzero, LinearMap.zero_apply] using (Finset.mem_filter.mp hi).2)

end DesignPIR.Lib.FinerSplit
