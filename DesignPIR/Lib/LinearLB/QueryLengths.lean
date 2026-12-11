import DesignPIR.Statements.LowerBound

/-!
# Finite sets of encoded queries and worst-case communication
-/

namespace DesignPIR.Lib.LinearLB

open scoped ENNReal

lemma finite_queries_of_length_le {α : Type*} (code : α ↪ List Bool) (r : ℕ) :
    {q | (code q).length ≤ r}.Finite :=
  (List.finite_length_le Bool r).preimage_embedding code

private lemma card_le_pow_of_length_le {α : Type*} (code : α ↪ List Bool) (H : Finset α)
    (r : ℕ) (hH : ∀ q ∈ H, (code q).length ≤ r) : H.card ≤ 2 ^ (r + 1) := by
  classical
  have hmap : ∀ x ∈ H.map code, List.length x ∈ Finset.range (r + 1) := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hH q hq))
  have hcard := Finset.card_eq_sum_card_fiberwise hmap
  rw [Finset.card_map] at hcard
  rw [hcard]
  have hgeom (m : ℕ) : (∑ j ∈ Finset.range m, (2 : ℕ) ^ j) + 1 = 2 ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, add_right_comm, ih, pow_succ]; omega
  calc
    _ ≤ ∑ j ∈ Finset.range (r + 1), 2 ^ j :=
      Finset.sum_le_sum (fun _ _ => by simpa using Finset.card_filter_length_eq_le (T := H.map code))
    _ ≤ _ := by have h := hgeom (r + 1); omega

lemma logb_card_le_of_length_le {α : Type*} (code : α ↪ List Bool) (H : Finset α)
    (r : ℝ) (hr : 0 ≤ r) (hH : ∀ q ∈ H, ((code q).length : ℝ) ≤ r) :
    Real.logb 2 H.card ≤ r + 1 := by
  by_cases hcard : H.card = 0
  · rw [hcard, Nat.cast_zero, Real.logb_zero]
    positivity
  have hHpow := card_le_pow_of_length_le code H ⌊r⌋₊ (fun q hq => Nat.le_floor (hH q hq))
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by exact_mod_cast Nat.pos_of_ne_zero hcard : (0 : ℝ) < H.card)
    (by exact_mod_cast hHpow : (H.card : ℝ) ≤ (2 : ℝ) ^ (⌊r⌋₊ + 1 : ℕ))
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
    mul_one, Nat.cast_add, Nat.cast_one] at hlog
  linarith only [hlog, Nat.floor_le hr]

lemma queryLength_le_upload {F : Type} {n : ℕ} (P : LowerBoundScheme F n)
    (code : (b : Fin 2) → P.Query b ↪ List Bool) (i : Fin n) (b : Fin 2) (q : P.Query b)
    (hq : q ∈ (P.marginal i b).support) :
    ((code b q).length : ℝ≥0∞) ≤ P.upload code := by
  let f : ((c : Fin 2) → P.Query c) → P.Query b := fun qs => qs b
  change q ∈ ((P.law i).map f).support at hq
  obtain ⟨qs, hqs, hqb⟩ := (PMF.mem_support_map_iff f (P.law i) q).mp hq
  change qs b = q at hqb
  rw [← hqb]
  have hsum : (code b (qs b)).length ≤ ∑ c, (code c (qs c)).length :=
    Finset.single_le_sum (f := fun c => (code c (qs c)).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
  calc
    _ ≤ ((∑ c, (code c (qs c)).length : ℕ) : ℝ≥0∞) := by exact_mod_cast hsum
    _ ≤ P.upload code := by
      unfold LowerBoundScheme.upload
      apply le_iSup_of_le i
      apply le_iSup_of_le qs
      rw [iSup_pos hqs]

lemma exists_finset_queryMass_eq_one {F : Type} {n : ℕ} (P : LowerBoundScheme F n)
    (code : (b : Fin 2) → P.Query b ↪ List Bool) (i : Fin n) (b : Fin 2)
    (hupload : P.upload code ≠ ∞) :
    ∃ H : Finset (P.Query b), P.queryMass i b H = 1 ∧
      Real.logb 2 H.card ≤ (P.upload code).toReal + 1 := by
  classical
  let r := (P.upload code).toReal
  let S : Set (P.Query b) := {q | (code b q).length ≤ ⌊r⌋₊}
  have hS : S.Finite := finite_queries_of_length_le (code b) _
  have hsupp : (P.marginal i b).support ⊆ S := by
    intro q hq
    exact Nat.le_floor (by
      simpa only [ENNReal.toReal_natCast] using
        ENNReal.toReal_mono hupload (queryLength_le_upload P code i b q hq))
  refine ⟨hS.toFinset, ?_, ?_⟩
  · rw [LowerBoundScheme.queryMass, Set.Finite.coe_toFinset,
      (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 hsupp, ENNReal.toReal_one]
  · refine logb_card_le_of_length_le (code b) _ r ENNReal.toReal_nonneg (fun q hq => ?_)
    have hq' : q ∈ S := hS.mem_toFinset.mp hq
    exact (show ((code b q).length : ℝ) ≤ (⌊r⌋₊ : ℝ) by exact_mod_cast hq').trans
      (Nat.floor_le ENNReal.toReal_nonneg)

/-- A half-mass set whose logarithmic cardinality is at most `X` gives the input
inequalities of `lem:lb-choice-of-k`. -/
lemma choice_hyp_of_queryMass {F : Type} [Field F] {n : ℕ} (P : LowerBoundScheme F n)
    (logForm : Statements.cor_lb_log_form) (hn : 2 ≤ n) (hpriv : P.Private)
    (hrec : P.LinearReconstruction) (i : Fin n) (b : Fin 2) (H : Finset (P.Query b))
    (hmass : 1 / 2 ≤ P.queryMass i b H) (X : ℝ) (hX : Real.logb 2 H.card ≤ X) :
    ∀ k : ℕ, 1 ≤ k → Real.logb 2 n - 1 ≤
      X / k + Real.logb 2 ((P.answerCap + k).choose k) + 7 * Real.logb 2 (P.answerCap + k : ℕ) := by
  intro k hk
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hleft : Real.logb 2 ((1 / 2 : ℝ) * n) = Real.logb 2 n - 1 := by
    rw [Real.logb_mul (by norm_num) hnR.ne', one_div, Real.logb_inv,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    ring
  rw [← hleft]
  calc
    _ ≤ Real.logb 2 H.card / k + Real.logb 2 ((P.answerCap + k).choose k) +
        7 * Real.logb 2 (P.answerCap + k : ℕ) :=
      logForm F n P hn hpriv hrec b i H (1 / 2) (by norm_num) hmass k hk
    _ ≤ _ := by gcongr

lemma upload_le_comm {F : Type} [Finite F] {n : ℕ} (P : LowerBoundScheme F n)
    (code : (b : Fin 2) → P.Query b ↪ List Bool) : P.upload code ≤ P.comm code := by
  unfold LowerBoundScheme.comm
  exact le_self_add

lemma answerCap_le_max_comm {F : Type} [Field F] [Finite F] {n : ℕ} (P : LowerBoundScheme F n)
    (code : (b : Fin 2) → P.Query b ↪ List Bool) (hcomm : P.comm code ≠ ∞) :
    (P.answerCap : ℝ) ≤ max 1 (P.comm code).toReal := by
  let _ : Fintype F := Fintype.ofFinite F
  have hF : 2 ≤ Nat.card F := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  let w := ⌈Real.logb 2 (Nat.card F)⌉₊
  have hw : 1 ≤ w := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hF : (2 : ℝ) ≤ Nat.card F)
    rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h
    have hwR : (1 : ℝ) ≤ w := h.trans (Nat.le_ceil _)
    exact_mod_cast hwR
  have hlen (b : Fin 2) : ((P.alen b : ℕ) : ℝ) ≤ (P.comm code).toReal := by
    have hsum : P.alen b ≤ ∑ c, P.alen c * w := calc
      P.alen b ≤ P.alen b * w := by simpa only [mul_one] using Nat.mul_le_mul_left (P.alen b) hw
      _ ≤ _ := Finset.single_le_sum (f := fun c => P.alen c * w)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
    have hle : (P.alen b : ℝ≥0∞) ≤ P.comm code := by
      change (P.alen b : ℝ≥0∞) ≤ P.upload code + ((∑ c, P.alen c * w : ℕ) : ℝ≥0∞)
      exact le_add_left (by exact_mod_cast hsum)
    simpa only [ENNReal.toReal_natCast] using ENNReal.toReal_mono hcomm hle
  unfold LowerBoundScheme.answerCap
  push_cast
  exact max_le (le_max_left _ _) ((max_le (hlen 0) (hlen 1)).trans (le_max_right _ _))

end DesignPIR.Lib.LinearLB
