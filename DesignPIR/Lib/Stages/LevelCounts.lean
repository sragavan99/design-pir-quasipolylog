import DesignPIR.Defs.TPrivate

/-! The cost estimates for the stage dictionaries and for the levels of the server tree. -/

namespace DesignPIR.Lib.Stages

open Finset

private theorem dictionary_cost_le {w T q : ℕ} (S : Finset (Finset (Fin w)))
    (hS : ∀ s ∈ S, s.card ≤ T) : cost q S ≤ (1 + q * w) ^ T := by
  calc
    cost q S = ∑ l ∈ range (T + 1), ∑ s ∈ S with s.card = l, q ^ l := by
      exact (sum_fiberwise_of_maps_to' (g := Finset.card)
        (fun s hs => mem_range.mpr (Nat.lt_succ_of_le (hS s hs))) (fun l => q ^ l)).symm
    _ ≤ ∑ l ∈ range (T + 1), w.choose l * q ^ l := by
      apply sum_le_sum
      intro l _
      have hsubset : (S.filter fun s => s.card = l) ⊆
          powersetCard l (univ : Finset (Fin w)) := by
        intro s hs
        exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hs).2⟩
      have hcard := card_le_card hsubset
      rw [card_powersetCard, card_univ, Fintype.card_fin] at hcard
      simpa only [sum_const, Nat.nsmul_eq_mul] using Nat.mul_le_mul_right (q ^ l) hcard
    _ ≤ ∑ l ∈ range (T + 1), (q * w) ^ l * T.choose l := by
      apply sum_le_sum
      intro l hl
      have hpos : 1 ≤ T.choose l := Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hl))
      calc
        w.choose l * q ^ l ≤ w ^ l * q ^ l := Nat.mul_le_mul_right _ (Nat.choose_le_pow w l)
        _ = (q * w) ^ l := by rw [mul_pow, mul_comm (w ^ l)]
        _ ≤ (q * w) ^ l * T.choose l := by
          simpa only [mul_one] using Nat.mul_le_mul_left ((q * w) ^ l) hpos
    _ = (1 + q * w) ^ T := by
      rw [add_comm 1 (q * w), add_pow]
      simp only [one_pow, mul_one, Nat.cast_id]

private theorem dictionary_cost_pos {X : Type} {q : ℕ} {S : Finset (Finset X)}
    (hS : ∅ ∈ S) : 0 < cost q S := by
  have h : q ^ (∅ : Finset X).card ≤ cost q S :=
    single_le_sum (f := fun s : Finset X => q ^ s.card) (fun _ _ => Nat.zero_le _) hS
  have h' : 1 ≤ cost q S := by simpa only [card_empty, pow_zero] using h
  exact h'

private theorem logb_stage_cost_le {j q K : ℕ} {S : Finset (Finset (Fin (2 ^ (j + 1) - 1)))}
    (hq : 0 < q) (hS : ∀ s ∈ S, s.card ≤ K) (he : ∅ ∈ S) :
    Real.logb 2 (cost q S) ≤ (K : ℝ) * (Real.logb 2 q + ((j : ℝ) + 1)) := by
  let w := 2 ^ (j + 1) - 1
  have hw : w + 1 = 2 ^ (j + 1) := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
  have hbase : 1 + q * w ≤ 2 ^ (j + 1) * q := calc
    1 + q * w ≤ q + q * w := Nat.add_le_add_right hq _
    _ = (w + 1) * q := by ring
    _ = _ := by rw [hw]
  have hcost : cost q S ≤ (2 ^ (j + 1) * q) ^ K :=
    (dictionary_cost_le S hS).trans (pow_le_pow_left' hbase _)
  have hpos : (0 : ℝ) < cost q S := by exact_mod_cast dictionary_cost_pos (q := q) he
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hcost' : (cost q S : ℝ) ≤ ((2 : ℝ) ^ (j + 1) * q) ^ K := by exact_mod_cast hcost
  calc
    _ ≤ Real.logb 2 (((2 : ℝ) ^ (j + 1) * q) ^ K) :=
      Real.logb_le_logb_of_le one_lt_two hpos hcost'
    _ = _ := by
      rw [Real.logb_pow, Real.logb_mul (by positivity) hq'.ne', Real.logb_pow,
        Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_add, Nat.cast_one, add_comm]

private theorem alphabet_size_succ {r : ℕ} (L : LevelData r) {i : ℕ} (hi : i + 1 ≤ r) :
    L.alphabetSize (i + 1) hi = L.queryCount ⟨i, hi⟩ := by
  unfold LevelData.alphabetSize LevelData.queryCount
  change Fintype.card (TableCoordinate (L.Alphabet i _) (L.queryDictionary ⟨i, hi⟩)) = _
  rw [Fintype.card_sigma, cost]
  simp only [Fintype.card_pi, prod_const, card_univ, Fintype.card_coe]
  exact (L.queryDictionary ⟨i, hi⟩).sum_attach
    (fun s => L.alphabetSize i (Nat.le_of_succ_le hi) ^ s.card)

private theorem component_count_succ {r : ℕ} (L : LevelData r) {i : ℕ} (hi : i + 1 ≤ r) :
    L.componentCount (i + 1) hi =
      L.componentCount i (Nat.le_of_succ_le hi) * L.answerCount ⟨i, hi⟩ := by
  unfold LevelData.componentCount
  rw [Fin.prod_univ_castSucc]
  rfl

/-- The logarithmic count estimate for the stage tree, including the multiplicity of the
answer components inherited from the preceding levels. -/
theorem stage_level_count_le {J r : ℕ}
    (G : (ℓ : Fin r) → MLPoly (Fin (2 ^ (J + 10 * ℓ.val + 1) - 1))) :
    let L := stageLevelData J r G
    let θ := J + 10 * (r - 1) + 1
    ∀ ℓ : Fin r,
      Real.logb 2 (L.componentCount ℓ ℓ.isLt.le * (L.queryCount ℓ + L.answerCount ℓ)) ≤
        ((θ : ℝ) + 1) * (64 * (θ : ℝ) + 1) ^ (ℓ.val + 1) := by
  intro L θ
  have hθ : (1 : ℝ) ≤ θ := by
    exact_mod_cast (Nat.le_add_left 1 (J + 10 * (r - 1)))
  have hqempty (i : Fin r) : ∅ ∈ L.queryDictionary i := by
    change ∅ ∈ (univ : Finset (Finset (Fin (2 ^ (J + 10 * i.val + 1) - 1)))).filter
      (fun s => s.card ≤ 1 + 64 * (J + 10 * i.val))
    simp only [mem_filter, mem_univ, card_empty, Nat.zero_le, and_self]
  have hvempty (i : Fin r) : ∅ ∈ L.answerDictionary i := by
    change ∅ ∈ (univ : Finset (Finset (Fin (2 ^ (J + 10 * i.val + 1) - 1)))).filter
      (fun s => s.card ≤ 64 * (J + 10 * i.val + 1))
    simp only [mem_filter, mem_univ, card_empty, Nat.zero_le, and_self]
  have hqpos (i : Fin r) : 0 < L.queryCount i := by
    apply dictionary_cost_pos
    exact hqempty i
  have hvpos (i : Fin r) : 0 < L.answerCount i := by
    apply dictionary_cost_pos
    exact hvempty i
  have hupos (i : ℕ) (hi : i ≤ r) : 0 < L.alphabetSize i hi := by
    cases i with
    | zero =>
      change 0 < Fintype.card (ZMod 2)
      rw [ZMod.card]
      decide
    | succ i =>
      rw [alphabet_size_succ L hi]
      exact hqpos ⟨i, hi⟩
  have hmpos (i : ℕ) (hi : i ≤ r) : 0 < L.componentCount i hi :=
    prod_pos fun k _ => hvpos ⟨k.val, k.isLt.trans_le hi⟩
  -- Every query set in the stage dictionary also belongs to the answer dictionary.
  have hle (i : Fin r) : L.queryCount i ≤ L.answerCount i := by
    unfold LevelData.queryCount LevelData.answerCount cost
    apply sum_le_sum_of_subset
    intro s hs
    dsimp [L, stageLevelData] at hs ⊢
    have h := (mem_filter.mp hs).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change s.card ≤ 64 * (J + 10 * i.val + 1)
    change s.card ≤ 1 + 64 * (J + 10 * i.val) at h
    omega
  let Z (i : ℕ) (hi : i ≤ r) := Real.logb 2 (L.alphabetSize i hi) + (θ : ℝ)
  let B (i : ℕ) := ((θ : ℝ) + 1) * (64 * (θ : ℝ) + 1) ^ i
  have hB_succ (i : ℕ) : B (i + 1) = B i + 64 * (θ : ℝ) * B i := by
    dsimp [B]
    rw [pow_succ]
    ring
  have hLog_nonneg (i : ℕ) (hi : i ≤ r) : 0 ≤ Real.logb 2 (L.alphabetSize i hi) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast hupos i hi)
  have hV (i : Fin r) : Real.logb 2 (L.answerCount i) ≤ 64 * (θ : ℝ) * Z i i.isLt.le := by
    let j := J + 10 * i.val
    have hj : j + 1 ≤ θ := by
      have hi : i.val ≤ r - 1 := by omega
      unfold j θ
      omega
    have hj' : (j : ℝ) + 1 ≤ θ := by exact_mod_cast hj
    have hc : ∀ s ∈ L.answerDictionary i, s.card ≤ 64 * (j + 1) := by
      intro s hs
      dsimp [L, stageLevelData] at hs
      exact (mem_filter.mp hs).2
    have hlog := logb_stage_cost_le (hupos i i.isLt.le) hc (hvempty i)
    change Real.logb 2 (L.answerCount i) ≤ _ at hlog
    push_cast at hlog
    refine hlog.trans (mul_le_mul ?_ ?_ ?_ ?_)
    · gcongr
    · exact add_le_add le_rfl (show (J : ℝ) + 10 * i.val + 1 ≤ θ by simpa [j] using hj')
    · linarith only [hLog_nonneg i i.isLt.le, Nat.cast_nonneg (α := ℝ) j]
    · positivity
  have hU (i : Fin r) : Real.logb 2 (L.queryCount i) ≤ 64 * (θ : ℝ) * Z i i.isLt.le :=
    (Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast hqpos i)
      (by exact_mod_cast hle i)).trans (hV i)
  -- The shifted logarithm of the alphabet size grows at most geometrically.
  have hZ (i : ℕ) (hi : i ≤ r) : Z i hi ≤ B i := by
    induction i with
    | zero =>
      change Real.logb 2 (Fintype.card (ZMod 2) : ℕ) + (θ : ℝ) ≤ B 0
      rw [ZMod.card, Nat.cast_two, Real.logb_self_eq_one one_lt_two]
      simp only [B, pow_zero, mul_one, add_comm, le_refl]
    | succ i ih =>
      have hi' : i ≤ r := Nat.le_of_succ_le hi
      have hZi := ih hi'
      have hlog := hLog_nonneg i hi'
      have hU' := hU ⟨i, hi⟩
      calc
        Z (i + 1) hi = Real.logb 2 (L.queryCount ⟨i, hi⟩) + (θ : ℝ) := by
          dsimp [Z]
          rw [alphabet_size_succ L hi]
        _ ≤ 64 * (θ : ℝ) * Z i hi' + (θ : ℝ) := add_le_add hU' le_rfl
        _ ≤ 64 * (θ : ℝ) * B i + B i := add_le_add
          (mul_le_mul_of_nonneg_left hZi (by positivity))
          ((le_add_of_nonneg_left hlog : (θ : ℝ) ≤ Z i hi').trans hZi)
        _ = B (i + 1) := by rw [hB_succ, add_comm]
  -- The previous answer counts contribute the sum of the increments of B.
  have hM (i : ℕ) (hi : i ≤ r) : Real.logb 2 (L.componentCount i hi) ≤ B i - ((θ : ℝ) + 1) := by
    induction i with
    | zero =>
      simp only [LevelData.componentCount, Finset.univ_eq_empty, prod_empty, Nat.cast_one,
        Real.logb_one, B, pow_zero, mul_one, sub_self, le_refl]
    | succ i ih =>
      have hi' := Nat.le_of_succ_le hi
      have hV' := (hV ⟨i, hi⟩).trans (mul_le_mul_of_nonneg_left (hZ i hi') (by positivity))
      rw [component_count_succ L hi, Nat.cast_mul, Real.logb_mul
        (by exact_mod_cast (hmpos i hi').ne') (by exact_mod_cast (hvpos ⟨i, hi⟩).ne')]
      rw [hB_succ]
      linarith only [ih hi', hV']
  intro ℓ
  have hs : L.queryCount ℓ + L.answerCount ℓ ≤ 2 * L.answerCount ℓ := by
    rw [two_mul]
    exact add_le_add (hle ℓ) le_rfl
  have hspos : (0 : ℝ) < (L.queryCount ℓ + L.answerCount ℓ : ℕ) := by
    exact_mod_cast Nat.add_pos_right (L.queryCount ℓ) (hvpos ℓ)
  have hmpos' : (0 : ℝ) < L.componentCount ℓ ℓ.isLt.le := by exact_mod_cast hmpos ℓ ℓ.isLt.le
  have hvpos' : (0 : ℝ) < L.answerCount ℓ := by exact_mod_cast hvpos ℓ
  have hsum : Real.logb 2 (L.queryCount ℓ + L.answerCount ℓ : ℕ) ≤
      1 + Real.logb 2 (L.answerCount ℓ) := calc
    _ ≤ Real.logb 2 (2 * (L.answerCount ℓ : ℝ)) :=
      Real.logb_le_logb_of_le one_lt_two hspos (by exact_mod_cast hs)
    _ = _ := by rw [Real.logb_mul two_ne_zero hvpos'.ne', Real.logb_self_eq_one one_lt_two]
  rw [← Nat.cast_add, Real.logb_mul hmpos'.ne' hspos.ne']
  change _ ≤ B (ℓ.val + 1)
  rw [hB_succ]
  have hV' := (hV ℓ).trans (mul_le_mul_of_nonneg_left (hZ ℓ ℓ.isLt.le) (by positivity))
  linarith only [hM ℓ ℓ.isLt.le, hV', hsum, hθ]

end DesignPIR.Lib.Stages
