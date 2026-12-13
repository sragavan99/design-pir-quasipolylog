import DesignPIR.Lib.TreeClient.Colex

namespace DesignPIR.Lib.TreeClient

open Finset

/-- The set of the first `s` entries in an array. -/
def arraySet (s : ℕ) (a : ℕ → ℕ) : Finset ℕ :=
  (Finset.range s).image a

theorem mem_arraySet_iff {s : ℕ} {a : ℕ → ℕ} {x : ℕ} :
    x ∈ arraySet s a ↔ ∃ i < s, a i = x := by
  simp only [arraySet, mem_image, mem_range]

theorem card_arraySet {s : ℕ} {a : ℕ → ℕ} (ha : StrictMonoOn a (Set.Iio s)) :
    (arraySet s a).card = s := by
  rw [arraySet, card_image_of_injOn, card_range]
  simpa [coe_range] using ha.injOn

private theorem sorted_value_ge_index {s : ℕ} {a : ℕ → ℕ} (ha : StrictMonoOn a (Set.Iio s))
    {i : ℕ} (hi : i < s) : i ≤ a i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have him : i < s := by omega
    have hlt := ha him hi (Nat.lt_succ_self i)
    have h := ih him
    omega

private theorem arraySet_colex_lt_of_last {s : ℕ} {a b : ℕ → ℕ}
    (ha : StrictMonoOn a (Set.Iio s)) (hb : StrictMonoOn b (Set.Iio s))
    {p : ℕ} (hp : p < s) (hlt : a p < b p)
    (hTail : ∀ i, p < i → i < s → a i = b i) :
    toColex (arraySet s a) < toColex (arraySet s b) := by
  refine Finset.Colex.lt_iff_exists_forall_lt.mpr ⟨b p, mem_arraySet_iff.mpr ⟨p, hp, rfl⟩, ?_, ?_⟩
  · change b p ∉ arraySet s a
    rw [mem_arraySet_iff]
    rintro ⟨i, hi, h⟩
    by_cases hip : p < i
    · have hbLt := hb hp hi hip
      rw [hTail i hip hi] at h
      omega
    · have hle : a i ≤ a p := ha.monotoneOn hi hp (by omega)
      omega
  · intro x hx hxb
    obtain ⟨i, hi, rfl⟩ := mem_arraySet_iff.mp hx
    have hip : i ≤ p := by
      by_contra! hpi
      exact hxb (mem_arraySet_iff.mpr ⟨i, hi, (hTail i hpi hi).symm⟩)
    exact (ha.monotoneOn hi hp hip).trans_lt hlt

private theorem exists_last_array_ne {s : ℕ} {a b : ℕ → ℕ}
    (h : ∃ i < s, a i ≠ b i) :
    ∃ p < s, a p ≠ b p ∧ ∀ i, p < i → i < s → a i = b i := by
  classical
  let diffs := (Finset.range s).filter fun i => a i ≠ b i
  have hdiff : diffs.Nonempty := by
    obtain ⟨i, hi, hne⟩ := h
    exact ⟨i, by simp [diffs, hi, hne]⟩
  let p := diffs.max' hdiff
  have hpin := diffs.max'_mem hdiff
  have hpart : p < s ∧ a p ≠ b p := by simpa [p, diffs] using hpin
  refine ⟨p, hpart.1, hpart.2, ?_⟩
  intro i hpi hi
  by_contra hne
  have hle : i ≤ p := diffs.le_max' i (by simp [diffs, hi, hne])
  omega

theorem arraySet_congr {s : ℕ} {a b : ℕ → ℕ} (h : ∀ i < s, a i = b i) :
    arraySet s a = arraySet s b := by
  unfold arraySet
  exact Finset.image_congr (fun _ hi => h _ (mem_range.mp hi))

theorem arraySet_colex_lt_iff {s : ℕ} {a b : ℕ → ℕ}
    (ha : StrictMonoOn a (Set.Iio s)) (hb : StrictMonoOn b (Set.Iio s)) :
    toColex (arraySet s a) < toColex (arraySet s b) ↔
      ∃ p < s, a p < b p ∧ ∀ i, p < i → i < s → a i = b i := by
  refine ⟨?_, fun ⟨p, hp, hlt, hTail⟩ => arraySet_colex_lt_of_last ha hb hp hlt hTail⟩
  intro hlt
  have hdiff : ∃ i < s, a i ≠ b i := by
    by_contra! he
    rw [arraySet_congr he] at hlt
    exact (lt_irrefl _) hlt
  obtain ⟨p, hp, hne, hTail⟩ := exists_last_array_ne hdiff
  refine ⟨p, hp, ?_, hTail⟩
  by_contra! hnot
  have hba : b p < a p := by omega
  exact (arraySet_colex_lt_of_last hb ha hp hba
    (fun i hi his => (hTail i hi his).symm)).asymm hlt

theorem arraySet_eq_iff {s : ℕ} {a b : ℕ → ℕ}
    (ha : StrictMonoOn a (Set.Iio s)) (hb : StrictMonoOn b (Set.Iio s)) :
    arraySet s a = arraySet s b ↔ ∀ i < s, a i = b i := by
  refine ⟨?_, arraySet_congr⟩
  intro h i hi
  by_contra hne
  obtain ⟨p, hp, hne, hTail⟩ := exists_last_array_ne ⟨i, hi, hne⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hColex := arraySet_colex_lt_of_last ha hb hp hlt hTail
    rw [h] at hColex
    exact (lt_irrefl _) hColex
  · have hColex := arraySet_colex_lt_of_last hb ha hp hgt
      (fun k hkp hk => (hTail k hkp hk).symm)
    rw [h] at hColex
    exact (lt_irrefl _) hColex

/-- At a gap, increment that entry, leave the suffix, and reset the prefix. -/
def colexAdvanceAt (a : ℕ → ℕ) (p : ℕ) : ℕ → ℕ :=
  fun i => if i < p then i else if i = p then a i + 1 else a i

private theorem monotone_step_strictMonoOn {s : ℕ} {a : ℕ → ℕ}
    (h : ∀ i, i + 1 < s → a i < a (i + 1)) : StrictMonoOn a (Set.Iio s) := by
  intro i _ j (hj : j < s) hij
  induction j with
  | zero => omega
  | succ j ih =>
    have hstep := h j hj
    by_cases hi : i = j
    · exact hi ▸ hstep
    · exact (ih (by omega) (by omega)).trans hstep

theorem colexAdvanceAt_strictMonoOn {s : ℕ} {a : ℕ → ℕ} {p : ℕ}
    (ha : StrictMonoOn a (Set.Iio s)) (hp : p < s)
    (hgap : p + 1 < s → a p + 1 < a (p + 1)) :
    StrictMonoOn (colexAdvanceAt a p) (Set.Iio s) := by
  apply monotone_step_strictMonoOn
  intro i hi
  rcases lt_trichotomy i p with hip | rfl | hpi
  · by_cases hs : i + 1 < p
    · simp [colexAdvanceAt, hip, hs]
    · have he : i + 1 = p := by omega
      have hb := sorted_value_ge_index ha hp
      simp only [colexAdvanceAt, ite_eq_left hip, he, lt_irrefl, ite_false, ite_true]
      omega
  · simp [colexAdvanceAt, hgap hi]
  · have h := ha (show i < s by omega) hi (Nat.lt_succ_self i)
    simpa [colexAdvanceAt, show ¬i < p by omega, show i ≠ p by omega,
      show ¬i + 1 < p by omega, show i + 1 ≠ p by omega] using h

theorem arraySet_lt_colexAdvanceAt {s : ℕ} {a : ℕ → ℕ} {p : ℕ}
    (ha : StrictMonoOn a (Set.Iio s)) (hp : p < s)
    (hgap : p + 1 < s → a p + 1 < a (p + 1)) :
    toColex (arraySet s a) < toColex (arraySet s (colexAdvanceAt a p)) :=
  arraySet_colex_lt_of_last ha (colexAdvanceAt_strictMonoOn ha hp hgap) hp
    (by simp [colexAdvanceAt])
    (fun i hpi _ => by simp [colexAdvanceAt, hpi.not_gt, hpi.ne'] )

/-- The least gap yields the immediate next set at this size. -/
theorem colexAdvanceAt_le_of_lt {s : ℕ} {a c : ℕ → ℕ} {p : ℕ}
    (ha : StrictMonoOn a (Set.Iio s)) (hc : StrictMonoOn c (Set.Iio s)) (hp : p < s)
    (hgap : p + 1 < s → a p + 1 < a (p + 1))
    (hNoGap : ∀ i < p, ¬a i + 1 < a (i + 1))
    (hac : toColex (arraySet s a) < toColex (arraySet s c)) :
    toColex (arraySet s (colexAdvanceAt a p)) ≤ toColex (arraySet s c) := by
  let b := colexAdvanceAt a p
  have hb := colexAdvanceAt_strictMonoOn ha hp hgap
  obtain ⟨q, hq, haq, hTail⟩ := (arraySet_colex_lt_iff ha hc).mp hac
  rcases lt_trichotomy q p with hqp | hqp | hpq
  · have hq1 : q + 1 < s := by omega
    have hStep := hTail (q + 1) (by omega) hq1
    have hcStep := hc hq hq1 (by omega : q < q + 1)
    have hNo := hNoGap q hqp
    omega
  · subst q
    by_contra! hbc
    obtain ⟨q, hq, hcq, _⟩ := (arraySet_colex_lt_iff hc hb).mp hbc
    rcases lt_trichotomy q p with hqp | hqp | hpq
    · have h := sorted_value_ge_index hc hq
      simp [colexAdvanceAt, hqp] at hcq
      omega
    · simp [colexAdvanceAt, hqp] at hcq
      omega
    · simp [colexAdvanceAt, hpq.not_gt, hpq.ne', hTail q hpq hq] at hcq
  · apply le_of_lt
    apply (arraySet_colex_lt_iff hb hc).mpr
    refine ⟨q, hq, ?_, ?_⟩
    · simpa [colexAdvanceAt, hpq.not_gt, hpq.ne'] using haq
    · intro i hqi hi
      have hpi : p < i := hpq.trans hqi
      simp [colexAdvanceAt, hpi.not_gt, hpi.ne', hTail i hqi hi]

/-- With no gap, the current set is last among subsets of the same size. -/
theorem colex_le_of_no_gap {N s : ℕ} {a c : ℕ → ℕ}
    (ha : StrictMonoOn a (Set.Iio s)) (hc : StrictMonoOn c (Set.Iio s))
    (hNoGap : ∀ i < s, ¬a i + 1 < a (i + 1)) (hSentinel : a s = N)
    (hBound : ∀ i < s, c i < N) :
    toColex (arraySet s c) ≤ toColex (arraySet s a) := by
  by_contra! hlt
  obtain ⟨q, hq, hltq, hTail⟩ := (arraySet_colex_lt_iff ha hc).mp hlt
  have hNo := hNoGap q hq
  by_cases hq1 : q + 1 < s
  · have he := hTail (q + 1) (by omega) hq1
    have hlt' := hc hq hq1 (by omega : q < q + 1)
    omega
  · have hEq : q + 1 = s := by omega
    have hB := hBound q hq
    rw [hEq, hSentinel] at hNo
    omega

theorem colex_arraySet_id_le {s : ℕ} {a : ℕ → ℕ} (ha : StrictMonoOn a (Set.Iio s)) :
    toColex (arraySet s id) ≤ toColex (arraySet s a) := by
  by_contra! hlt
  obtain ⟨p, hp, hlt', _⟩ := (arraySet_colex_lt_iff ha (strictMono_id.strictMonoOn _)).mp hlt
  exact (hlt'.not_ge (sorted_value_ge_index ha hp))


/-- Increasing numeric entries of a finite subset, ending with a sentinel equal to `N`. -/
noncomputable def sortedMaskArray {N : ℕ} (s : Finset (Fin N)) (i : ℕ) : ℕ :=
  if h : i < s.card then (s.orderEmbOfFin rfl ⟨i, h⟩).val else N

theorem sortedMaskArray_strictMonoOn {N : ℕ} (s : Finset (Fin N)) :
    StrictMonoOn (sortedMaskArray s) (Set.Iio s.card) := by
  intro i (hi : i < s.card) j (hj : j < s.card) hij
  simp only [sortedMaskArray, hi, hj, dite_true]
  exact (s.orderEmbOfFin rfl).strictMono (show (⟨i, hi⟩ : Fin s.card) < ⟨j, hj⟩ from hij)

theorem sortedMaskArray_lt {N : ℕ} (s : Finset (Fin N)) {i : ℕ} (hi : i < s.card) :
    sortedMaskArray s i < N := by
  simp only [sortedMaskArray, hi, dite_true]
  exact Fin.isLt _

@[simp]
theorem sortedMaskArray_card {N : ℕ} (s : Finset (Fin N)) :
    sortedMaskArray s s.card = N := by simp [sortedMaskArray]

theorem arraySet_sortedMaskArray {N : ℕ} (s : Finset (Fin N)) :
    arraySet s.card (sortedMaskArray s) = s.image Fin.val := by
  ext w
  rw [mem_arraySet_iff, mem_image]
  constructor
  · rintro ⟨i, hi, hw⟩
    refine ⟨s.orderEmbOfFin rfl ⟨i, hi⟩, s.orderEmbOfFin_mem _ _, ?_⟩
    simpa [sortedMaskArray, hi] using hw
  · rintro ⟨x, hx, rfl⟩
    let i := (s.orderIsoOfFin rfl).symm ⟨x, hx⟩
    refine ⟨i.val, i.isLt, ?_⟩
    simp [sortedMaskArray, i.isLt, i, ← coe_orderIsoOfFin_apply]

/-- Build a finite subset from the entries of an array in the ground set. -/
def arraySetFin (N s : ℕ) (a : ℕ → ℕ) (h : ∀ i < s, a i < N) : Finset (Fin N) :=
  univ.image fun i : Fin s => ⟨a i, h i i.isLt⟩

theorem arraySetFin_image_val {N s : ℕ} {a : ℕ → ℕ} (h : ∀ i < s, a i < N) :
    (arraySetFin N s a h).image Fin.val = arraySet s a := by
  ext w
  rw [mem_arraySet_iff, arraySetFin, image_image, mem_image]
  exact ⟨fun ⟨i, _, hi⟩ => ⟨i, i.isLt, hi⟩, fun ⟨i, hi, hw⟩ => ⟨⟨i, hi⟩, mem_univ _, hw⟩⟩

theorem card_arraySetFin {N s : ℕ} {a : ℕ → ℕ} (h : ∀ i < s, a i < N)
    (ha : StrictMonoOn a (Set.Iio s)) :
    (arraySetFin N s a h).card = s := by
  rw [← Finset.card_image_of_injective _ Fin.val_injective, arraySetFin_image_val, card_arraySet ha]

theorem sortedMaskArray_arraySetFin {N s : ℕ} {a : ℕ → ℕ} (hb : ∀ i < s, a i < N)
    (ha : StrictMonoOn a (Set.Iio s)) {i : ℕ} (hi : i < s) :
    sortedMaskArray (arraySetFin N s a hb) i = a i := by
  let S := arraySetFin N s a hb
  have hCard : S.card = s := card_arraySetFin hb ha
  have hEq := arraySet_sortedMaskArray S
  rw [hCard, arraySetFin_image_val hb] at hEq
  have hStrict : StrictMonoOn (sortedMaskArray S) (Set.Iio s) :=
    hCard ▸ sortedMaskArray_strictMonoOn S
  exact (arraySet_eq_iff hStrict ha).mp hEq i hi

theorem maskCoord_lt_of_arraySet {N e cap : ℕ} (S T : MaskCoordinate (Fin N) e cap) :
    maskCoord N e cap S < maskCoord N e cap T ↔
      S.val.card < T.val.card ∨ S.val.card = T.val.card ∧
        toColex (arraySet S.val.card (sortedMaskArray S.val)) <
          toColex (arraySet T.val.card (sortedMaskArray T.val)) := by
  rw [maskCoord_lt_maskCoord_iff, arraySet_sortedMaskArray, arraySet_sortedMaskArray,
    Finset.Colex.toColex_image_lt_toColex_image Fin.val_strictMono]

private theorem maskCoord_eq_succ_of_immediate {N e cap : ℕ} (S T : MaskCoordinate (Fin N) e cap)
    (hST : maskCoord N e cap S < maskCoord N e cap T)
    (hNoMiddle : ∀ U, maskCoord N e cap S < maskCoord N e cap U →
      maskCoord N e cap T ≤ maskCoord N e cap U) :
    (maskCoord N e cap T).val = (maskCoord N e cap S).val + 1 := by
  have hNext : (maskCoord N e cap S).val + 1 < maskLength N (e * cap) :=
    Nat.lt_of_le_of_lt hST (maskCoord N e cap T).isLt
  let U := (maskCoord N e cap).symm ⟨_, hNext⟩
  have hSU : maskCoord N e cap S < maskCoord N e cap U := by
    simp only [U, Equiv.apply_symm_apply]
    exact Nat.lt_succ_self _
  have hTU := hNoMiddle U hSU
  simp only [U, Equiv.apply_symm_apply] at hTU
  exact Nat.le_antisymm hTU hST


/-- The array successor advances the dictionary coordinate by one. The bound on the next
coordinate ensures that the increase in size, if needed, stays within the cap. -/
theorem exists_maskCoord_succ {N e cap : ℕ} (S : MaskCoordinate (Fin N) e cap)
    {p : ℕ} (hp : p ≤ S.val.card)
    (hNoGap : ∀ i < p, ¬ sortedMaskArray S.val i + 1 < sortedMaskArray S.val (i + 1))
    (hGap : p < S.val.card →
      sortedMaskArray S.val p + 1 < sortedMaskArray S.val (p + 1))
    (hNext : (maskCoord N e cap S).val + 1 < maskLength N (e * cap)) :
    ∃ T : MaskCoordinate (Fin N) e cap,
      (maskCoord N e cap T).val = (maskCoord N e cap S).val + 1 ∧
      (if p < S.val.card then
        T.val.card = S.val.card ∧
          ∀ i < T.val.card, sortedMaskArray T.val i = colexAdvanceAt (sortedMaskArray S.val) p i
      else
        T.val.card = S.val.card + 1 ∧ ∀ i < T.val.card, sortedMaskArray T.val i = i) := by
  let s := S.val.card
  let a := sortedMaskArray S.val
  have ha : StrictMonoOn a (Set.Iio s) := sortedMaskArray_strictMonoOn S.val
  change ∃ T, (maskCoord N e cap T).val = (maskCoord N e cap S).val + 1 ∧
    if p < s then T.val.card = s ∧ ∀ i < T.val.card, sortedMaskArray T.val i = colexAdvanceAt a p i
    else T.val.card = s + 1 ∧ ∀ i < T.val.card, sortedMaskArray T.val i = i
  split_ifs with hps
  · let b := colexAdvanceAt a p
    have hb : StrictMonoOn b (Set.Iio s) :=
      colexAdvanceAt_strictMonoOn ha hps (fun _ => hGap hps)
    have hBound : ∀ i < s, b i < N := by
      intro i hi
      rcases lt_trichotomy i p with hip | hip | hpi
      · have hVal : p ≤ a p := sorted_value_ge_index ha hps
        have hN : a p < N := sortedMaskArray_lt S.val hps
        simp [b, colexAdvanceAt, hip]
        omega
      · subst i
        have hPN : a (p + 1) ≤ N := by
          by_cases h : p + 1 < s
          · exact (sortedMaskArray_lt S.val h).le
          · have he : p + 1 = S.val.card := Nat.le_antisymm (Nat.succ_le_of_lt hps) (by omega)
            change sortedMaskArray S.val (p + 1) ≤ N
            rw [he, sortedMaskArray_card]
        have hG := hGap hps
        simp [b, colexAdvanceAt]
        exact hG.trans_le hPN
      · simpa [b, colexAdvanceAt, hpi.not_gt, hpi.ne'] using sortedMaskArray_lt S.val hi
    let T : MaskCoordinate (Fin N) e cap := ⟨arraySetFin N s b hBound,
      (card_arraySetFin hBound hb).trans_le S.property⟩
    have hCard : T.val.card = s := card_arraySetFin hBound hb
    have hSet : arraySet T.val.card (sortedMaskArray T.val) = arraySet s b := by
      rw [arraySet_sortedMaskArray]
      exact arraySetFin_image_val hBound
    refine ⟨T, ?_, hCard, ?_⟩
    · apply maskCoord_eq_succ_of_immediate S T
      · rw [maskCoord_lt_of_arraySet, hSet, hCard]
        exact Or.inr ⟨rfl, arraySet_lt_colexAdvanceAt ha hps (fun _ => hGap hps)⟩
      · intro U hSU
        by_contra! hUT
        rw [maskCoord_lt_of_arraySet, hSet, hCard] at hUT
        rw [maskCoord_lt_of_arraySet] at hSU
        have hC : U.val.card = s := by omega
        have hAU : toColex (arraySet s a) < toColex (arraySet s (sortedMaskArray U.val)) := by
          simpa [hC, s, a] using hSU
        have hUB : toColex (arraySet s (sortedMaskArray U.val)) < toColex (arraySet s b) := by
          simpa [hC] using hUT
        have hU : StrictMonoOn (sortedMaskArray U.val) (Set.Iio s) :=
          hC ▸ sortedMaskArray_strictMonoOn U.val
        exact hUB.not_ge (colexAdvanceAt_le_of_lt ha hU hps (fun _ => hGap hps) hNoGap hAU)
    · intro i hi
      exact sortedMaskArray_arraySetFin hBound hb (hCard ▸ hi)
  · have hP : p = s := Nat.le_antisymm hp (Nat.le_of_not_gt hps)
    have hLarge (U : MaskCoordinate (Fin N) e cap) (hSU : maskCoord N e cap S < maskCoord N e cap U) :
        s < U.val.card := by
      rw [maskCoord_lt_of_arraySet] at hSU
      rcases hSU with h | ⟨hCard, hColex⟩
      · exact h
      · have hU : StrictMonoOn (sortedMaskArray U.val) (Set.Iio s) :=
          by
            change StrictMonoOn (sortedMaskArray U.val) (Set.Iio S.val.card)
            rw [hCard]
            exact sortedMaskArray_strictMonoOn U.val
        have hUN : ∀ i < s, sortedMaskArray U.val i < N :=
          fun i hi => sortedMaskArray_lt U.val (hCard ▸ hi)
        rw [← hCard] at hColex
        exact (hColex.not_ge
          (colex_le_of_no_gap ha hU (fun i hi => hNoGap i (hP.symm ▸ hi))
            (sortedMaskArray_card S.val) hUN)).elim
    let U := (maskCoord N e cap).symm ⟨_, hNext⟩
    have hSU : maskCoord N e cap S < maskCoord N e cap U := by
      simp only [U, Equiv.apply_symm_apply]
      exact Nat.lt_succ_self _
    have hU := hLarge U hSU
    have hN : U.val.card ≤ N := by simpa using Finset.card_le_univ U.val
    have hBound : ∀ i < s + 1, id i < N := by
      intro i hi
      change i < N
      omega
    have hb : StrictMonoOn id (Set.Iio (s + 1)) := strictMono_id.strictMonoOn _
    let T : MaskCoordinate (Fin N) e cap := ⟨arraySetFin N (s + 1) id hBound,
      (card_arraySetFin hBound hb).trans_le (hU.trans_le U.property)⟩
    have hCard : T.val.card = s + 1 := card_arraySetFin hBound hb
    have hSet : arraySet T.val.card (sortedMaskArray T.val) = arraySet (s + 1) id := by
      rw [arraySet_sortedMaskArray]
      exact arraySetFin_image_val hBound
    refine ⟨T, ?_, hCard, ?_⟩
    · apply maskCoord_eq_succ_of_immediate S T
      · rw [maskCoord_lt_maskCoord_iff, hCard]
        exact Or.inl (Nat.lt_succ_self _)
      · intro V hSV
        by_contra! hVT
        have hSize := hLarge V hSV
        rw [maskCoord_lt_of_arraySet, hSet, hCard] at hVT
        rcases hVT with h | ⟨hEq, hLt⟩
        · omega
        · rw [hEq] at hLt
          have hV : StrictMonoOn (sortedMaskArray V.val) (Set.Iio (s + 1)) := by
            rw [← hEq]
            exact sortedMaskArray_strictMonoOn V.val
          exact hLt.not_ge (colex_arraySet_id_le hV)
    · intro i hi
      exact sortedMaskArray_arraySetFin hBound hb (hCard ▸ hi)


/-- An increasing scratch array together with its sentinel. -/
def MaskInArray {N e cap : ℕ} (base size : ℕ) (mem : ℕ → ℕ)
    (S : MaskCoordinate (Fin N) e cap) : Prop :=
  size = S.val.card ∧ ∀ i ≤ size, mem (base + i) = sortedMaskArray S.val i

theorem maskCoord_empty {N e cap : ℕ} :
    (maskCoord N e cap ⟨∅, by simp⟩).val = 0 := by
  let S : MaskCoordinate (Fin N) e cap := ⟨∅, by simp⟩
  by_contra hNe
  have hZero : 0 < maskLength N (e * cap) := (Nat.zero_le _).trans_lt (maskCoord N e cap S).isLt
  let U := (maskCoord N e cap).symm ⟨0, hZero⟩
  have hUS : maskCoord N e cap U < maskCoord N e cap S := by
    simp only [U, Equiv.apply_symm_apply]
    exact Nat.pos_of_ne_zero hNe
  rw [maskCoord_lt_maskCoord_iff] at hUS
  change U.val.card < 0 ∨ U.val.card = 0 ∧ toColex U.val < toColex ∅ at hUS
  rcases hUS with h | ⟨hCard, h⟩
  · omega
  · rw [Finset.card_eq_zero.mp hCard] at h
    exact (lt_irrefl _) h

theorem emptyMaskInArray {N e cap base : ℕ} {mem : ℕ → ℕ} (h : mem base = N) :
    MaskInArray base 0 mem (⟨∅, by simp⟩ : MaskCoordinate (Fin N) e cap) := by
  refine ⟨Finset.card_empty.symm, ?_⟩
  intro i hi
  have he : i = 0 := by omega
  subst i
  simpa [sortedMaskArray] using h

open Cslib.WordRAM

/-- Execute the machine successor on an encoded coordinate strictly before the last
dictionary entry, keeping all words outside the affected array interval. -/
theorem nextColexCode_exec_mask {N e cap w : ℕ} (x : Data 10) (S : MaskCoordinate (Fin N) e cap)
    (hOne : Fits w 1) (ha : Fits w (x.regs 0 + x.regs 1 + 1)) (hn : Fits w N)
    (hDim : x.regs 2 = N) (hArray : MaskInArray (x.regs 0) (x.regs 1) x.mem S)
    (hNext : (maskCoord N e cap S).val + 1 < maskLength N (e * cap)) :
    ∃ (y : Data 10) (T : MaskCoordinate (Fin N) e cap), ExecWithin w nextColexCode x y (16 * x.regs 1 + 15) ∧
      (maskCoord N e cap T).val = (maskCoord N e cap S).val + 1 ∧
      y.regs 0 = x.regs 0 ∧ y.regs 2 = N ∧ MaskInArray (y.regs 0) (y.regs 1) y.mem T ∧
      (∀ addr, ¬(x.regs 0 ≤ addr ∧ addr ≤ x.regs 0 + x.regs 1 + 1) → y.mem addr = x.mem addr) := by
  rcases hArray with ⟨hSize, hEntries⟩
  have hPos : ∀ i < x.regs 1, x.mem (x.regs 0 + i) < x.regs 2 := by
    intro i hi
    rw [hEntries i hi.le, hDim]
    exact sortedMaskArray_lt S.val (hSize ▸ hi)
  obtain ⟨y, p, hy, hy0, hy2, hp, hNo, hGap, hY⟩ :=
    nextColexCode_execWithin x hOne ha (hDim.symm ▸ hn) hPos
  have hTest (i : ℕ) (hi : i < x.regs 1) :
      hasColexGap (x.regs 0) x.mem i ↔
        sortedMaskArray S.val i + 1 < sortedMaskArray S.val (i + 1) := by
    rw [hasColexGap, hEntries i hi.le, hEntries (i + 1) (by omega)]
  have hNo' : ∀ i < p, ¬ sortedMaskArray S.val i + 1 < sortedMaskArray S.val (i + 1) :=
    fun i hi => mt (hTest i (hi.trans_le hp)).mpr (hNo i hi)
  have hGap' : p < S.val.card → sortedMaskArray S.val p + 1 < sortedMaskArray S.val (p + 1) := by
    intro hi
    have hp' : p < x.regs 1 := hSize.symm ▸ hi
    exact (hTest p hp').mp (hGap hp')
  obtain ⟨T, hRank, hT⟩ := exists_maskCoord_succ S (hSize ▸ hp) hNo' hGap' hNext
  refine ⟨y, T, hy, hRank, hy0, hy2.trans hDim, ?_, ?_⟩
  · rw [← hSize] at hT
    by_cases hP : p < x.regs 1
    · rw [ite_eq_left hP] at hT hY
      obtain ⟨hTCard, hTValues⟩ := hT
      obtain ⟨hy1, hyM⟩ := hY
      refine ⟨hy1.trans hTCard.symm, ?_⟩
      intro i hi
      rw [hy1] at hi
      rw [hy0, hyM]
      by_cases hEnd : i = x.regs 1
      · have hEndS : i = S.val.card := hEnd.trans hSize
        have hEndT : i = T.val.card := hEnd.trans hTCard.symm
        rw [Function.update_of_ne (by omega), resetColexPrefix, ite_eq_right (by omega),
          hEntries i hi, hEndS, sortedMaskArray_card, ← hEndS, hEndT, sortedMaskArray_card]
      · have hi' : i < x.regs 1 := by omega
        rw [hTValues i (hTCard.symm ▸ hi')]
        rcases lt_trichotomy i p with hip | rfl | hpi
        · rw [Function.update_of_ne (by omega), resetColexPrefix, ite_eq_left (by omega)]
          simp [colexAdvanceAt, hip]
        · rw [Function.update_self, hEntries i hi]
          simp [colexAdvanceAt]
        · rw [Function.update_of_ne (by omega), resetColexPrefix, ite_eq_right (by omega),
            hEntries i hi]
          simp [colexAdvanceAt, hpi.not_gt, hpi.ne']
    · rw [ite_eq_right hP] at hT hY
      obtain ⟨hTCard, hTValues⟩ := hT
      obtain ⟨hy1, hyM⟩ := hY
      refine ⟨hy1.trans hTCard.symm, ?_⟩
      intro i hi
      rw [hy1] at hi
      rw [hy0, hyM]
      by_cases hEnd : i = x.regs 1 + 1
      · rw [hEnd, Nat.add_assoc, ← Nat.add_assoc (x.regs 0), Function.update_self,
          ← hTCard, sortedMaskArray_card, hDim]
      · rw [Function.update_of_ne (by omega), resetColexPrefix, ite_eq_left (by omega),
          hTValues i (by omega)]
        omega
  · intro addr hAddr
    split_ifs at hY with hP
    · rw [hY.2, Function.update_of_ne (by omega), resetColexPrefix, ite_eq_right (by omega)]
    · rw [hY.2, Function.update_of_ne (by omega), resetColexPrefix, ite_eq_right (by omega)]

end DesignPIR.Lib.TreeClient
