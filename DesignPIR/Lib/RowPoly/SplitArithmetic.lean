import DesignPIR.Defs.RowPoly

/-! The split parameters, levels and profile bounds of “Interpolation identities from flags”. -/

namespace DesignPIR.Lib.RowPoly

/-- The upper bound on the count after one split. -/
noncomputable def splitCount (n : ℕ) : ℕ :=
  1 + ⌊((n - 1 : ℕ) : ℝ) / Real.sqrt 2⌋₊

/-- The maximum permitted number of forms outside the level of a split. -/
def splitAllowance (n : ℕ) : ℕ := (n - 1) / 17

/-- The number of layers used for interpolation in one split. -/
noncomputable def splitWidth (n : ℕ) : ℕ := n - splitCount n

/-- A split level is the least exponent meeting the threshold for the original profile. -/
def is_split_level (L : ℝ) (n p : ℕ) : Prop :=
  17 * L ≤ ((n - 1 : ℕ) : ℝ) * (Real.sqrt 2) ^ p ∧
    ∀ j < p, ((n - 1 : ℕ) : ℝ) * (Real.sqrt 2) ^ j < 17 * L

private theorem one_lt_sqrt_two : 1 < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
  norm_num

private theorem sqrt_two_lt_seventeen_twelfths : Real.sqrt 2 < 17 / 12 := by
  exact (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)

private theorem sqrt_two_pos : 0 < Real.sqrt 2 := zero_lt_one.trans one_lt_sqrt_two

private theorem sqrt_two_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)

/-- The inequalities needed to apply layer interpolation in one split. -/
theorem split_parameters {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ splitCount n ∧ splitCount n < n ∧
      ((splitCount n - 1 : ℕ) : ℝ) * Real.sqrt 2 ≤ ((n - 1 : ℕ) : ℝ) ∧
      splitAllowance n < n ∧
      (splitWidth n + splitAllowance n) + splitWidth n - 1 ≤ splitCount n - splitAllowance n := by
  let N : ℕ := n - 1
  let q : ℝ := (N : ℝ) / Real.sqrt 2
  have hN : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by dsimp only [N]; omega)
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hq_lt : q < N := div_lt_self hN one_lt_sqrt_two
  have hf := Nat.floor_le hq
  have hf_lt : ⌊q⌋₊ < N := by exact_mod_cast hf.trans_lt hq_lt
  have hsplit : splitCount n = 1 + ⌊q⌋₊ := rfl
  have hsplit_pos : 1 ≤ splitCount n := by omega
  have hsplit_lt : splitCount n < n := by dsimp only [N] at hf_lt; omega
  have hsplit_decay : ((splitCount n - 1 : ℕ) : ℝ) * Real.sqrt 2 ≤ (N : ℝ) := by
    rw [hsplit, Nat.add_comm 1, Nat.add_sub_cancel]
    exact (le_div_iff₀ sqrt_two_pos).mp hf
  have ha : splitAllowance n < n := by
    have hle := Nat.div_le_self (n - 1) 17
    unfold splitAllowance
    omega
  have ha' : (splitAllowance n : ℝ) ≤ (N : ℝ) / 17 := by
    change (N / 17 : ℕ) ≤ (N : ℝ) / 17
    rw [← Nat.floor_div_eq_div (K := ℝ) N 17]
    exact Nat.floor_le (by positivity)
  have hsplit_gt : q < (splitCount n : ℝ) := by
    rw [hsplit, Nat.cast_add, Nat.cast_one, add_comm]
    exact Nat.lt_floor_add_one q
  have hcoef : (2 : ℝ) + 2 / 17 < 3 / Real.sqrt 2 := by
    apply (lt_div_iff₀ sqrt_two_pos).2
    linarith only [sqrt_two_lt_seventeen_twelfths]
  have hweighted : 2 * (N : ℝ) + 2 * (splitAllowance n : ℝ) < 3 * (splitCount n : ℝ) := calc
    _ ≤ (2 + 2 / 17) * (N : ℝ) := by linarith only [ha']
    _ < (3 / Real.sqrt 2) * (N : ℝ) := mul_lt_mul_of_pos_right hcoef hN
    _ = 3 * q := by dsimp only [q]; ring
    _ < _ := by linarith only [hsplit_gt]
  have hweighted' : 2 * N + 2 * splitAllowance n < 3 * splitCount n := by
    exact_mod_cast hweighted
  refine ⟨hsplit_pos, hsplit_lt, hsplit_decay, ha, ?_⟩
  unfold splitWidth
  dsimp only [N] at hweighted'
  omega

/-- The profile hypothesis leaves room for the successor of the least split level. -/
theorem exists_split_level {L : ℝ} {n m : ℕ} (hn : 2 ≤ n) (hnL : (n : ℝ) ≤ L)
    (hL : 256 * L ≤ (Real.sqrt 2) ^ m) : ∃ p, 1 ≤ p ∧ p < m ∧ is_split_level L n p := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hL₀ : 0 ≤ L := by linarith
  have hm : 1 ≤ m := by
    by_contra! h
    have hm₀ : m = 0 := by omega
    rw [hm₀, pow_zero] at hL
    linarith
  have hN' : 1 ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - 1 by omega)
  have hscale : (17 * L) * Real.sqrt 2 ≤ 256 * L := calc
    _ = (17 * Real.sqrt 2) * L := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [sqrt_two_lt_seventeen_twelfths]) hL₀
  have hpow : 17 * L ≤ (Real.sqrt 2) ^ (m - 1) := by
    apply (mul_le_mul_iff_left₀ sqrt_two_pos).1
    rw [← pow_succ, Nat.sub_add_cancel hm]
    exact hscale.trans hL
  let P := fun p : ℕ => 17 * L ≤ ((n - 1 : ℕ) : ℝ) * (Real.sqrt 2) ^ p
  have htop : P (m - 1) := hpow.trans (le_mul_of_one_le_left (by positivity) hN')
  classical
  have hex : ∃ p, P p := ⟨m - 1, htop⟩
  let p := Nat.find hex
  have hp_top : p ≤ m - 1 := Nat.find_min' hex htop
  have hp : P p := Nat.find_spec hex
  have hp₀ : 1 ≤ p := by
    by_contra! h
    have hp_eq : p = 0 := by omega
    dsimp only [P] at hp
    rw [hp_eq, pow_zero, mul_one, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at hp
    linarith
  exact ⟨p, hp₀, by omega, hp, fun j hj => lt_of_not_ge (Nat.find_min hex hj)⟩

/-- A decrease by the geometric factor forces the next split level to be larger. -/
theorem split_level_lt_of_count_decay {L : ℝ} {n n' p p' : ℕ}
    (hp : is_split_level L n p) (hp' : is_split_level L n' p') (hp0 : 1 ≤ p)
    (hdec : ((n' - 1 : ℕ) : ℝ) * Real.sqrt 2 ≤ ((n - 1 : ℕ) : ℝ)) : p < p' := by
  by_contra! h
  have hprev : p - 1 < p := by omega
  have hpow := pow_le_pow_right₀ one_lt_sqrt_two.le h
  have hlt : ((n' - 1 : ℕ) : ℝ) * (Real.sqrt 2) ^ p' < 17 * L := calc
    _ ≤ ((n' - 1 : ℕ) : ℝ) * (Real.sqrt 2) ^ p :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (((n' - 1 : ℕ) : ℝ) * Real.sqrt 2) * (Real.sqrt 2) ^ (p - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hp0, pow_succ]
      ring
    _ ≤ ((n - 1 : ℕ) : ℝ) * (Real.sqrt 2) ^ (p - 1) :=
      mul_le_mul_of_nonneg_right hdec (by positivity)
    _ < _ := hp.2 _ hprev
  exact (not_lt_of_ge hp'.1) hlt

/-- At the split level, the original profile leaves at most the required allowance. -/
theorem le_split_allowance_of_profile {L : ℝ} {n p c : ℕ}
    (hp : is_split_level L n p) (hc : (c : ℝ) * (Real.sqrt 2) ^ p ≤ L) :
    c ≤ splitAllowance n := by
  have hscaled := mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ 17 by norm_num)
  rw [← mul_assoc] at hscaled
  have hcount := (mul_le_mul_iff_left₀ (pow_pos sqrt_two_pos p)).1 (hscaled.trans hp.1)
  unfold splitAllowance
  have hcount' : 17 * c ≤ n - 1 := by exact_mod_cast hcount
  omega

/-- A coefficient for the sum of the counts of a geometrically decreasing chain. -/
noncomputable def splitReserve : ℝ := 4 + 2 * Real.sqrt 2

/-- One split uses at most the decrease in the reserve when all its changed forms are counted. -/
theorem split_reserve_decay {n n' : ℕ} (hn : 2 ≤ n)
    (hdec : ((n' - 1 : ℕ) : ℝ) * Real.sqrt 2 ≤ ((n - 1 : ℕ) : ℝ)) :
    (n : ℝ) + splitReserve * ((n' - 1 : ℕ) : ℝ) ≤ splitReserve * ((n - 1 : ℕ) : ℝ) := by
  have hn' : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 2 * (n - 1) by omega)
  have hmul := mul_le_mul_of_nonneg_left hdec (show 0 ≤ 2 + 2 * Real.sqrt 2 by positivity)
  have heq : (2 + 2 * Real.sqrt 2) * Real.sqrt 2 = splitReserve := by
    unfold splitReserve
    nlinarith only [sqrt_two_sq]
  calc
    _ ≤ 2 * ((n - 1 : ℕ) : ℝ) + splitReserve * ((n' - 1 : ℕ) : ℝ) :=
      add_le_add hn' le_rfl
    _ ≤ 2 * ((n - 1 : ℕ) : ℝ) + (2 + 2 * Real.sqrt 2) * ((n - 1 : ℕ) : ℝ) := by
      rw [← heq, mul_assoc, mul_comm (Real.sqrt 2)]
      exact add_le_add le_rfl hmul
    _ = _ := by unfold splitReserve; ring

/-- When a split can first increase a flag count, the profile and reserve fit within the
factor 166 from `lem:leaf-bound`. -/
theorem split_reserve_entry {L : ℝ} {n p j : ℕ} (hp : is_split_level L n p)
    (hp0 : 1 ≤ p) (hj : j ≤ p) :
    L + splitReserve * ((n - 1 : ℕ) : ℝ) * (Real.sqrt 2) ^ j ≤ 166 * L := by
  have hmin := hp.2 (p - 1) (by omega)
  have hL : 0 ≤ L := by
    have h₀ : 0 ≤ ((n - 1 : ℕ) : ℝ) * (Real.sqrt 2) ^ (p - 1) := by positivity
    linarith
  have hpow := pow_le_pow_right₀ one_lt_sqrt_two.le hj
  have hcharge : ((n - 1 : ℕ) : ℝ) * (Real.sqrt 2) ^ j ≤ 17 * L * Real.sqrt 2 := calc
    _ ≤ ((n - 1 : ℕ) : ℝ) * (Real.sqrt 2) ^ p :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (((n - 1 : ℕ) : ℝ) * (Real.sqrt 2) ^ (p - 1)) * Real.sqrt 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel hp0, pow_succ]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hmin.le sqrt_two_pos.le
  have hcoef : 1 + splitReserve * 17 * Real.sqrt 2 ≤ 166 := by
    unfold splitReserve
    nlinarith only [sqrt_two_sq, sqrt_two_lt_seventeen_twelfths]
  calc
    _ = L + splitReserve * (((n - 1 : ℕ) : ℝ) * (Real.sqrt 2) ^ j) := by ring
    _ ≤ L + splitReserve * (17 * L * Real.sqrt 2) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hcharge (by unfold splitReserve; positivity))
    _ = (1 + splitReserve * 17 * Real.sqrt 2) * L := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hL

end DesignPIR.Lib.RowPoly
