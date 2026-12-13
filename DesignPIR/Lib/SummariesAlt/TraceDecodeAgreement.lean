import DesignPIR.Lib.Summaries.ChildScanAgreement
import DesignPIR.Lib.Summaries.FieldLayout
import DesignPIR.Lib.Summaries.TraceWorkspace

/-! Exact field and position agreement for the validated packed trace decoder. -/

namespace DesignPIR.Lib.Summaries

open Cslib.WordRAM DesignPIR.WordRAM RamKit Finset

private theorem wordBit_eq_bool (m i : ℕ) : wordBit m i = if m.testBit i then 1 else 0 := by
  rw [test_bit_eq_decide_word_bit]
  have h := word_bit_lt m i
  by_cases h1 : wordBit m i = 1
  · simp [h1]
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
    omega

private theorem depositMask_count (m v p : ℕ) :
    (depositMask m v p).2 = ((Finset.range p).filter (fun k => wordBit m k = 1)).card := by
  induction p with
  | zero => simp [depositMask]
  | succ p ih =>
    have hb := word_bit_lt m p
    by_cases hp : wordBit m p = 0
    · simp [depositMask, hp, ih, Finset.range_add_one, Finset.filter_insert]
    · have hp' : wordBit m p = 1 := by omega
      simp [depositMask, hp', ih, Finset.range_add_one, Finset.filter_insert, Finset.card_insert_of_notMem]

private theorem depositMask_testBit (m v width p : ℕ) :
    (depositMask m v width).1.testBit p =
      if p < width ∧ wordBit m p = 1 then v.testBit (depositMask m v p).2 else false := by
  induction width with
  | zero => simp [depositMask]
  | succ width ih =>
    by_cases h : wordBit m width = 0
    · simp only [depositMask, h, ite_true, ih]
      by_cases hEq : p = width
      · subst p
        simp [h]
      · have hlt : p < width + 1 ↔ p < width := by omega
        simp [hlt]
    · have h1 : wordBit m width = 1 := by have := word_bit_lt m width; omega
      simp only [depositMask, h, ite_false, Nat.testBit_or, Nat.testBit_shiftLeft, ih]
      by_cases hEq : p = width
      · subst p
        simp only [h1, lt_self_iff_false, false_and, ↓reduceIte, le_refl, decide_true,
          Nat.sub_self, Nat.testBit_zero, Bool.true_and, Bool.false_or, Nat.lt_succ_self, true_and, wordBit_eq_bool v]
        cases v.testBit (depositMask m v width).2 <;> rfl
      · by_cases hle : width ≤ p
        · have hzero : (wordBit v (depositMask m v width).2).testBit (p - width) = false :=
            Nat.testBit_lt_two_pow ((word_bit_lt ..).trans_le (by
              simpa only [pow_one] using Nat.pow_le_pow_right two_pos (show 1 ≤ p - width by omega)))
          simp [hzero, show ¬ p < width + 1 by omega, show ¬ p < width by omega]
        · have hlt : p < width := Nat.lt_of_not_ge hle
          simp [hle, hlt, show p < width + 1 by omega]

private theorem range_filter_position_eq_map {n m p : ℕ} (s : Finset (Fin n)) (hp : p ≤ n)
    (hm : ∀ i : Fin n, wordBit m i.val = 1 ↔ i ∈ s) :
    ((Finset.range p).filter (fun k => wordBit m k = 1)) =
      (s.filter (fun i => i.val < p)).map Fin.valEmbedding := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨hk, hk'⟩
    exact ⟨⟨k, hk.trans_le hp⟩, ⟨(hm ⟨k, hk.trans_le hp⟩).mp hk', hk⟩, rfl⟩
  · rintro ⟨i, ⟨hi, hip⟩, rfl⟩
    exact ⟨hip, (hm i).mpr hi⟩

/-- A full scan counts exactly the positions in the encoded ambient set. -/
theorem depositMask_count_finset {n m v : ℕ} (s : Finset (Fin n))
    (hm : ∀ i : Fin n, wordBit m i.val = 1 ↔ i ∈ s) :
    (depositMask m v n).2 = s.card := by
  rw [depositMask_count, range_filter_position_eq_map s (le_rfl : n ≤ n) hm, Finset.card_map]
  rw [Finset.filter_true_of_mem]
  exact fun i _ => i.isLt

/-- A scan ending at a set member has consumed its zero-based index in increasing order. -/
theorem depositMask_rank_finset {n m v : ℕ} (s : Finset (Fin n))
    (hm : ∀ i : Fin n, wordBit m i.val = 1 ↔ i ∈ s) (a : s) :
    (depositMask m v a.val.val).2 = ((s.orderIsoOfFin rfl).symm a).val := by
  let e := s.orderIsoOfFin rfl
  let i := e.symm a
  let emb := (s.orderEmbOfFin rfl).toEmbedding
  have he : e i = a := e.apply_symm_apply a
  have hfilter : (s.filter (fun p => p.val < a.val.val)) = (Finset.Iio i).map emb := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio]
    constructor
    · rintro ⟨hp, hlt⟩
      let b : s := ⟨p, hp⟩
      refine ⟨e.symm b, ?_, ?_⟩
      · apply (e.lt_iff_lt).mp
        rw [e.apply_symm_apply, he]
        exact hlt
      · change (e (e.symm b)).val = p
        rw [e.apply_symm_apply]
    · rintro ⟨j, hji, hEq⟩
      change (e j).val = p at hEq
      subst p
      refine ⟨(e j).property, ?_⟩
      have hlt := e.strictMono hji
      rw [he] at hlt
      exact hlt
  rw [depositMask_count, range_filter_position_eq_map s a.val.isLt.le hm, Finset.card_map,
    hfilter, Finset.card_map, Fin.card_Iio]

/-- Depositing a compact binary word places its `i`-th bit at the `i`-th set position. -/
theorem depositMask_wordBit_finset {n m v : ℕ} (s : Finset (Fin n))
    (hm : ∀ i : Fin n, wordBit m i.val = 1 ↔ i ∈ s) (a : s) :
    wordBit (depositMask m v n).1 a.val.val = wordBit v ((s.orderIsoOfFin rfl).symm a).val := by
  have h := depositMask_testBit m v n a.val.val
  rw [ite_eq_left ⟨a.val.isLt, (hm a.val).mpr a.property⟩, depositMask_rank_finset s hm] at h
  rw [wordBit_eq_bool (depositMask m v n).1, h, ← wordBit_eq_bool]


@[simp] theorem finsetPositionMask_bit {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    wordBit (finsetPositionMask s) i.val = 1 ↔ i ∈ s := by
  rw [wordBit_eq_bool, finsetPositionMask, positionMask_testBit]
  have hmem : i.val ∈ (s.sort (· ≤ ·)).map Fin.val ↔ i ∈ s := by
    simp only [List.mem_map, Finset.mem_sort]
    exact ⟨fun ⟨p, hp, he⟩ => (Fin.ext he : p = i) ▸ hp, fun hi => ⟨i, hi, rfl⟩⟩
  simp [hmem]

theorem finsetPositionMask_fits {n : ℕ} (s : Finset (Fin n)) : finsetPositionMask s < 2 ^ n := by
  apply positionMask_lt
  intro p hp
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
  exact i.isLt

theorem finsetPositionMask_injective {n : ℕ} : Function.Injective (@finsetPositionMask n) := by
  intro s t he
  ext i
  rw [← finsetPositionMask_bit, he, finsetPositionMask_bit]

private theorem finsetPositionMask_subset {n : ℕ} {s t : Finset (Fin n)} (h : s ⊆ t) :
    finsetPositionMask s &&& finsetPositionMask t = finsetPositionMask s := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < n
  · let p : Fin n := ⟨i, hi⟩
    change ((finsetPositionMask s).testBit p.val && (finsetPositionMask t).testBit p.val) =
      (finsetPositionMask s).testBit p.val
    simp only [test_bit_eq_decide_word_bit, finsetPositionMask_bit]
    by_cases hp : p ∈ s
    · simp [hp, h hp]
    · simp [hp]
  · have hpow := Nat.pow_le_pow_right two_pos (Nat.le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow ((finsetPositionMask_fits s).trans_le hpow)]
    rfl

/-- Interpret a list of Boolean code bits as its little-endian natural number. -/
def booleanWord (L : List Bool) : ℕ := wordOfBits (bitsOfList L)

private theorem booleanWord_bit (L : List Bool) (i : ℕ) :
    wordBit (booleanWord L) i = (L[i]?.getD false).toNat := by
  rw [booleanWord, word_bit_word_of_bits]
  by_cases h : i < L.length
  · rw [dite_eq_left h, List.getElem?_eq_getElem h, Option.getD_some]
    unfold bitsOfList
    exact ZMod.val_natCast_of_lt (by cases L[i] <;> decide)
  · rw [dite_eq_right h, List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt h)]
    rfl

private theorem binaryDigits_booleanWord (L : List Bool) :
    binaryDigits L.length (booleanWord L) = L := by
  apply List.ext_getElem (length_binaryDigits ..)
  intro i _ hi
  simp only [binaryDigits, List.getElem_ofFn, test_bit_eq_decide_word_bit, booleanWord_bit,
    List.getElem?_eq_getElem hi, Option.getD_some]
  cases L[i] <;> rfl

private theorem readField_of_booleanList {W base : ℕ} (hW : 0 < W) (prev L rest : List Bool)
    {mem : ℕ → ℕ} (hpack : Block.HoldsList base (pack W (bitsOfList (prev ++ L ++ rest))) mem) :
    readField W base prev.length L.length mem = booleanWord L :=
  readField_of_binaryDigits (value := booleanWord L) hW prev rest (word_of_bits_lt _)
    (by rwa [binaryDigits_booleanWord])

private theorem currentSetCode_bit_of_lt {n width : ℕ} {a s : Finset (Fin n)}
    (ha : a.card ≤ width) (i : Fin a.card) :
    wordBit (booleanWord (currentSetCode width a s)) i.val =
      (decide ((a.orderIsoOfFin rfl i).val ∈ s)).toNat := by
  rw [booleanWord_bit]
  have hi : i.val < width := i.isLt.trans_le ha
  rw [List.getElem?_eq_getElem (by simpa using hi), Option.getD_some]
  unfold currentSetCode
  rw [List.getElem_ofFn, List.getElem?_eq_getElem (by simp), Option.any_some]
  rfl

private theorem currentSetCode_bit_of_ge {n width i : ℕ} (a s : Finset (Fin n)) (hi : a.card ≤ i) :
    wordBit (booleanWord (currentSetCode width a s)) i = 0 := by
  rw [booleanWord_bit]
  by_cases h : i < width
  · rw [List.getElem?_eq_getElem (by simpa using h), Option.getD_some]
    unfold currentSetCode
    rw [List.getElem_ofFn, List.getElem?_eq_none_iff.mpr (by simpa using hi)]
    rfl
  · rw [List.getElem?_eq_none_iff.mpr (by simpa using Nat.le_of_not_gt h)]
    rfl

private theorem currentSetCode_value_lt {n width : ℕ} (a s : Finset (Fin n)) :
    booleanWord (currentSetCode width a s) < 2 ^ a.card := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [test_bit_eq_decide_word_bit, currentSetCode_bit_of_ge a s hi]
  rfl

/-- The paper's compact current-set indicator expands to the ambient mask, with its padding
excluded from the count. -/
theorem depositMask_currentSetCode {n width : ℕ} {a s : Finset (Fin n)}
    (ha : a.card ≤ width) (hs : s ⊆ a) :
    depositMask (finsetPositionMask a) (booleanWord (currentSetCode width a s)) n =
      (finsetPositionMask s, a.card) := by
  apply Prod.ext
  · apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < n
    · let p : Fin n := ⟨k, hk⟩
      change _ = (finsetPositionMask s).testBit p.val
      by_cases hp : p ∈ a
      · let u : a := ⟨p, hp⟩
        have hd := depositMask_wordBit_finset (m := finsetPositionMask a)
          (v := booleanWord (currentSetCode width a s)) a (finsetPositionMask_bit a) u
        change wordBit (depositMask (finsetPositionMask a) (booleanWord (currentSetCode width a s)) n).1 k = _ at hd
        rw [currentSetCode_bit_of_lt ha, (a.orderIsoOfFin rfl).apply_symm_apply] at hd
        change wordBit (depositMask (finsetPositionMask a) (booleanWord (currentSetCode width a s)) n).1 k =
          (decide (p ∈ s)).toNat at hd
        simp only [test_bit_eq_decide_word_bit, hd, finsetPositionMask_bit]
        by_cases hps : p ∈ s <;> simp [hps]
      · change (depositMask (finsetPositionMask a) (booleanWord (currentSetCode width a s)) n).1.testBit p.val = _
        rw [depositMask_testBit]
        have hps : p ∉ s := fun hps => hp (hs hps)
        simp [finsetPositionMask_bit, test_bit_eq_decide_word_bit, hp, hps]
    · rw [depositMask_testBit, ite_eq_right (fun h => hk h.1), Nat.testBit_lt_two_pow
        ((finsetPositionMask_fits s).trans_le (Nat.pow_le_pow_right two_pos (Nat.le_of_not_gt hk)))]
  · exact depositMask_count_finset a (finsetPositionMask_bit a)


private theorem packed_code_congr {W base : ℕ} {a b : List Bool} {mem : ℕ → ℕ} (h : a = b)
    (hpack : Block.HoldsList base (pack W (bitsOfList a)) mem) :
    Block.HoldsList base (pack W (bitsOfList b)) mem := h ▸ hpack

private theorem length_flatten_uniform {α : Type} (parts : List (List α)) (width : ℕ)
    (hwidth : ∀ l ∈ parts, l.length = width) : parts.flatten.length = parts.length * width := by
  induction parts with
  | nil => simp
  | cons first rest ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.add_mul, one_mul]
    rw [hwidth _ List.mem_cons_self, ih (fun l hl => hwidth l (List.mem_cons_of_mem _ hl)), Nat.add_comm]

private theorem flatten_split_field {α : Type} (parts : List (List α)) (width : ℕ)
    (hwidth : ∀ l ∈ parts, l.length = width) (k : ℕ) (hk : k < parts.length) :
    ∃ prev rest, parts.flatten = prev ++ parts[k] ++ rest ∧ prev.length = k * width := by
  refine ⟨(parts.take k).flatten, (parts.drop (k + 1)).flatten, ?_, ?_⟩
  · have hsplit : parts.take k ++ parts[k] :: parts.drop (k + 1) = parts := by
      rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
    simpa only [List.flatten_append, List.flatten_cons, List.append_assoc] using congrArg List.flatten hsplit.symm
  · rw [length_flatten_uniform _ _ (fun l hl => hwidth l (List.mem_of_mem_take hl)), List.length_take,
      min_eq_left hk.le]

private theorem readField_of_flatFields {W base width : ℕ} (hW : 0 < W)
    (prev rest : List Bool) (values : List ℕ) (hfit : ∀ v ∈ values, v < 2 ^ width) {mem : ℕ → ℕ}
    (hpack : Block.HoldsList base (pack W (bitsOfList (prev ++ values.flatMap (binaryDigits width) ++ rest))) mem)
    (k : ℕ) (hk : k < values.length) :
    readField W base (prev.length + k * width) width mem = values[k] := by
  let parts := values.map (binaryDigits width)
  have hk' : k < parts.length := by simpa [parts] using hk
  obtain ⟨a, b, hab, hlen⟩ := flatten_split_field parts width (by
    intro l hl
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hl
    exact length_binaryDigits _ _) k hk'
  have hab' : values.flatMap (binaryDigits width) = a ++ binaryDigits width values[k] ++ b := by
    simpa only [parts, List.getElem_map, List.flatMap_def] using hab
  have hg := readField_of_binaryDigits (base := base) hW (prev ++ a) (b ++ rest) (hfit _ (List.getElem_mem hk))
    (mem := mem) (packed_code_congr (by rw [hab']; simp only [List.append_assoc]) hpack)
  rwa [List.length_append, hlen] at hg

private def childPositions {j : ℕ} (s : Finset (Fin (lagrangeWidth j))) : List ℕ :=
  (s.sort (· ≤ ·)).map Fin.val

private theorem childPositions_pairwise {j : ℕ} (s : Finset (Fin (lagrangeWidth j))) :
    (childPositions s).Pairwise (· < ·) := List.pairwise_map.mpr (s.sortedLT_sort.pairwise)

private theorem decodeChildSlots_of_childSetCode {W base j : ℕ} (hW : 0 < W)
    (prev rest : List Bool) (s : Finset (Fin (lagrangeWidth j))) (hs : s.card ≤ j) {mem : ℕ → ℕ}
    (hpack : Block.HoldsList base (pack W (bitsOfList (prev ++ childSetCode j s ++ rest))) mem) :
    decodeChildSlots (lagrangeWidth j)
      (List.ofFn fun i : Fin j => readField W base (prev.length + i.val * (j + 1)) (j + 1) mem) =
      some (childPositions s) := by
  let ps := childPositions s
  let slots := ps.map (· + 1) ++ List.replicate (j - s.card) 0
  have hslots : slots.length = j := by
    simp only [slots, ps, childPositions, List.length_append, List.length_map, Finset.length_sort,
      List.length_replicate]
    omega
  have hcode : childSetCode j s = slots.flatMap (binaryDigits (j + 1)) := by
    simpa only [slots, ps, childPositions, List.map_map, Function.comp_def] using childSetCode_encode j s hs
  have hb (p : ℕ) (hp : p ∈ ps) : p < lagrangeWidth j := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact i.isLt
  have hv (v : ℕ) (h : v ∈ slots) : v < 2 ^ (j + 1) := by
    have hpow := Nat.two_pow_pos (j + 1)
    rcases List.mem_append.mp h with h | h
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      have hlt := hb p hp
      unfold lagrangeWidth at hlt
      omega
    · have hzero := (List.eq_of_mem_replicate h)
      omega
  have hread : (List.ofFn fun i : Fin j => readField W base (prev.length + i.val * (j + 1)) (j + 1) mem) = slots := by
    apply List.ext_getElem (List.length_ofFn.trans hslots.symm)
    intro k _ hk
    rw [List.getElem_ofFn]
    exact readField_of_flatFields hW prev rest slots hv (by rwa [← hcode]) k hk
  rw [hread]
  exact decodeChildSlots_encode _ _ (childPositions_pairwise s) hb _

private theorem liftedMask_children {j : ℕ} (p : Fin (lagrangeWidth (j + 1)))
    (children : Bool → Finset (Fin (lagrangeWidth j))) :
    positionMask (p.val :: (childPositions (children false)).map (cyclePosition (lagrangeWidth j) p.val 0) ++
      (childPositions (children true)).map (cyclePosition (lagrangeWidth j) p.val 1)) =
      finsetPositionMask (lagrangeLiftedAnswerSet j p children) := by
  apply Nat.eq_of_testBit_eq
  intro a
  rw [finsetPositionMask, positionMask_testBit, positionMask_testBit]
  congr 1
  apply propext
  simp only [childPositions, List.cons_append, List.mem_cons, List.mem_append, List.mem_map, Finset.mem_sort,
    lagrangeLiftedAnswerSet, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨q, ⟨r, hr, rfl⟩, rfl⟩ | ⟨q, ⟨r, hr, rfl⟩, rfl⟩)
    · exact ⟨p, Or.inl rfl, rfl⟩
    · exact ⟨lagrangeChildMap j p false r, Or.inr (Or.inl ⟨r, hr, rfl⟩), lagrangeChildMap_val j p false r⟩
    · exact ⟨lagrangeChildMap j p true r, Or.inr (Or.inr ⟨r, hr, rfl⟩), lagrangeChildMap_val j p true r⟩
  · rintro ⟨q, rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨r.val, ⟨r, hr, rfl⟩, (lagrangeChildMap_val j p false r).symm⟩)
    · exact Or.inr (Or.inr ⟨r.val, ⟨r, hr, rfl⟩, (lagrangeChildMap_val j p true r).symm⟩)


private theorem binaryDigits_zero (k : ℕ) : binaryDigits k 0 = List.replicate k false := by
  simp only [binaryDigits, Nat.zero_testBit, List.ofFn_const]

private theorem booleanWord_replicate_false (k : ℕ) : booleanWord (List.replicate k false) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [test_bit_eq_decide_word_bit, booleanWord_bit]
  simp

private theorem readLoweringStepFields {W base j flag node : ℕ} (hW : 0 < W)
    (prev next sub rest : List Bool) (hflag : flag < 2) (hnode : node < 2 ^ (2 * j + 3))
    (hn : next.length = 2 * j + 1) (hs : sub.length = 2 * j + 1) {mem : ℕ → ℕ}
    (hpack : Block.HoldsList base
      (pack W (bitsOfList (prev ++ binaryDigits 1 flag ++ next ++ sub ++ binaryDigits (2 * j + 3) node ++ rest))) mem) :
    readField W base prev.length 1 mem = flag ∧
    readField W base (prev.length + 1) (2 * j + 1) mem = booleanWord next ∧
    readField W base (prev.length + 1 + (2 * j + 1)) (2 * j + 1) mem = booleanWord sub ∧
    readField W base (prev.length + 1 + 2 * (2 * j + 1)) (2 * j + 3) mem = node := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact readField_of_binaryDigits (base := base) (value := flag) hW prev (next ++ sub ++ binaryDigits (2 * j + 3) node ++ rest)
      (by simpa using hflag) (packed_code_congr (by simp only [List.append_assoc]) hpack)
  · have h := readField_of_booleanList (base := base) hW (prev ++ binaryDigits 1 flag) next
      (sub ++ binaryDigits (2 * j + 3) node ++ rest) (mem := mem)
      (packed_code_congr (by simp only [List.append_assoc]) hpack)
    simpa only [List.length_append, length_binaryDigits, hn] using h
  · have h := readField_of_booleanList (base := base) hW (prev ++ binaryDigits 1 flag ++ next) sub
      (binaryDigits (2 * j + 3) node ++ rest) (mem := mem) (packed_code_congr (by simp only [List.append_assoc]) hpack)
    simpa only [List.length_append, length_binaryDigits, hn, hs, Nat.add_assoc] using h
  · have h := readField_of_binaryDigits (base := base) (value := node) hW (prev ++ binaryDigits 1 flag ++ next ++ sub) rest hnode
      (mem := mem) (packed_code_congr (by simp only [List.append_assoc]) hpack)
    simpa only [List.length_append, length_binaryDigits, hn, hs, two_mul, Nat.add_assoc] using h

/-- Decode a packed lowering choice with the current ambient set supplied by the preceding row. -/
theorem decodeLoweringRow_of_stepCode {W base j : ℕ}
    {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    (trace : StageLoweringTrace j lowerings) (ht : trace.Valid)
    (k : Fin j) (hnodes : ∀ x : (lowerings k).nodes,
      nodeIndex (j + 1) x < loweringNodeCount (j + 1) (2 * (j + 1) - 1 - k.val))
    (hW : 0 < W) (prev rest : List Bool) {mem : ℕ → ℕ}
    (hpack : Block.HoldsList base (pack W (bitsOfList (prev ++ loweringStepCode trace k ++ rest))) mem) :
    decodeLoweringRow (fun o w => readField W base o w mem) j k.val prev.length
      (finsetPositionMask (trace.current k.castSucc)) = some (decodedLoweringOfTrace trace k) := by
  let a := trace.current k.castSucc
  let b := trace.current k.succ
  let ℓ := 2 * (j + 1) - 1 - k.val
  let width := 2 * j + 1
  have hℓ : ℓ ≤ width := by dsimp [ℓ, width]; omega
  have hv := ht.2.2 k
  cases he : trace.choice k with
  | none =>
    simp only [he] at hv
    have ha : a.card < ℓ := hv.1
    have hb : b = a := hv.2
    let zero := List.replicate width false
    have hcode : loweringStepCode trace k = binaryDigits 1 1 ++ zero ++ zero ++ binaryDigits (2 * j + 3) 0 := by
      have hflag : binaryDigits 1 1 = [true] := by decide
      simp only [loweringStepCode, he, hflag, binaryDigits_zero, zero, width, List.nil_append, List.cons_append]
      rw [← List.replicate_add, ← List.replicate_add]
      congr 2
      omega
    obtain ⟨hf, hn, hs, hx⟩ := readLoweringStepFields (base := base) (j := j) hW prev zero zero rest
      (flag := 1) (node := 0) (by decide) (Nat.two_pow_pos _) (by simp [zero, width]) (by simp [zero, width])
      (mem := mem) (packed_code_congr (by rw [hcode]; simp only [List.append_assoc]) hpack)
    have hzero : booleanWord zero = 0 := booleanWord_replicate_false width
    rw [hzero] at hn hs
    have hcnt := depositMask_count_finset (v := 0) (trace.current k.castSucc) (finsetPositionMask_bit _)
    have hb' : trace.current k.succ = trace.current k.castSucc := hb
    simp only [decodeLoweringRow, hf, hn, hs, hx, hcnt, decodedLoweringOfTrace, he, hb',
      hv.1, and_self, ite_true]
  | some choice =>
    obtain ⟨s, v⟩ := choice
    simp only [he] at hv
    have ha : a.card = ℓ := hv.1
    have hb : b ⊂ a := hv.2.1
    have hs : s ⊆ b := hv.2.2
    have haFit : a.card ≤ width := ha ▸ hℓ
    let next := currentSetCode width a b
    let sub := currentSetCode width a s
    have hnode := hnodes v
    have hnodeFit := hnode.trans_le (loweringNodeCount_le _ _ (show ℓ ≤ 2 * (j + 1) - 1 from Nat.sub_le ..))
    have hcode : loweringStepCode trace k = binaryDigits 1 0 ++ next ++ sub ++
        binaryDigits (2 * j + 3) (nodeIndex (j + 1) v) := by
      have hflag : binaryDigits 1 0 = [false] := by decide
      simp only [loweringStepCode, he, hflag, next, sub, List.nil_append, List.append_assoc, List.cons_append]
      rfl
    obtain ⟨hf, hbn, hss, hx⟩ := readLoweringStepFields (base := base) (j := j) hW prev next sub rest
      (flag := 0) (by decide) hnodeFit (by simp [next, width]) (by simp [sub, width])
      (mem := mem) (packed_code_congr (by rw [hcode]; simp only [List.append_assoc]) hpack)
    have hdep : depositMask (finsetPositionMask (trace.current k.castSucc)) (booleanWord next)
        (lagrangeWidth (j + 1)) = (finsetPositionMask (trace.current k.succ), (trace.current k.castSucc).card) :=
      depositMask_currentSetCode haFit hb.le
    have hdeS : depositMask (finsetPositionMask (trace.current k.castSucc)) (booleanWord sub)
        (lagrangeWidth (j + 1)) = (finsetPositionMask s, (trace.current k.castSucc).card) :=
      depositMask_currentSetCode haFit (hs.trans hb.le)
    have hnextShift : booleanWord next >>> (trace.current k.castSucc).card = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt (currentSetCode_value_lt a b)
    have hsubShift : booleanWord sub >>> (trace.current k.castSucc).card = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt (currentSetCode_value_lt a s)
    have hneq : finsetPositionMask (trace.current k.succ) ≠ finsetPositionMask (trace.current k.castSucc) :=
      fun heq => hb.ne (finsetPositionMask_injective heq)
    have hstep : finsetPositionMask s &&& finsetPositionMask (trace.current k.succ) = finsetPositionMask s :=
      finsetPositionMask_subset hs
    rw [hv.1] at hnextShift hsubShift
    simp [decodeLoweringRow, hf, hbn, hss, hx, hdep, hdeS, hnextShift, hsubShift,
      hneq, hstep, hv.1, hnode, decodedLoweringOfTrace, he]


private theorem decodedLoweringOfTrace_next {j : ℕ}
    {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    (trace : StageLoweringTrace j lowerings) (k : Fin j) :
    (decodedLoweringOfTrace trace k).next = finsetPositionMask (trace.current k.succ) := by
  unfold decodedLoweringOfTrace
  split <;> rfl

private theorem decodeLoweringRows_agrees {j start : ℕ} {read : TraceFieldReader}
    {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    (trace : StageLoweringTrace j lowerings)
    (hrow : ∀ k : Fin j, decodeLoweringRow read j k.val (start + k.val * (6 * (j + 1)))
      (finsetPositionMask (trace.current k.castSucc)) = some (decodedLoweringOfTrace trace k)) :
    ∀ (left step : ℕ) (hstep : step + left = j),
    decodeLoweringRows read j start step left
      (finsetPositionMask (trace.current ⟨step, by omega⟩)) =
      some ((List.ofFn (decodedLoweringOfTrace trace)).drop step,
        finsetPositionMask (trace.current (Fin.last j))) := by
  intro left
  induction left with
  | zero =>
    intro step hstep
    have he : (⟨step, by omega⟩ : Fin (j + 1)) = Fin.last j := Fin.ext (by simpa using hstep)
    rw [he, decodeLoweringRows, List.drop_eq_nil_of_le (by simp; omega)]
  | succ left ih =>
    intro step hstep
    let k : Fin j := ⟨step, by omega⟩
    change (do
      let row ← decodeLoweringRow read j k.val (start + k.val * (6 * (j + 1)))
        (finsetPositionMask (trace.current k.castSucc))
      let (later, last) ← decodeLoweringRows read j start (k.val + 1) left row.next
      return (row :: later, last)) = _
    rw [hrow k]
    change Option.bind (decodeLoweringRows read j start (k.val + 1) left (decodedLoweringOfTrace trace k).next)
      (fun rest => some (decodedLoweringOfTrace trace k :: rest.1, rest.2)) = _
    have hrec := ih (k.val + 1) (by change step + 1 + left = j; omega)
    change decodeLoweringRows read j start (k.val + 1) left (finsetPositionMask (trace.current k.succ)) = _ at hrec
    rw [decodedLoweringOfTrace_next, hrec]
    rw [List.drop_eq_getElem_cons (show step < (List.ofFn (decodedLoweringOfTrace trace)).length by
      rw [List.length_ofFn]; exact k.isLt), List.getElem_ofFn]
    rfl

private theorem basisIndex_fits (j : ℕ) (i : Fin (stageFieldDegree (j + 1))) :
    i.val < 2 ^ (j + 4) := by
  have hp : 4 * (j + 2) ≤ 2 ^ (j + 4) := by
    clear i
    induction j with
    | zero => decide
    | succ j ih => rw [show j + 1 + 4 = j + 4 + 1 by omega, pow_succ]; omega
  exact i.isLt.trans_le hp

/-- Decode the canonical packed stage code to the exact arithmetic workspace row. -/
theorem decodeNode_of_stageCode {W base j : ℕ} (stage : TruncationStage j)
    (hlowering : stage.expansionTrace.UsesNodes canonicalNodeChoice)
    (hchild : stage.childTrace.nodes = canonicalNodeChoice.child j)
    (ρ : Fin stage.childLabels.count) (hW : 0 < W) (prev rest : List Bool) {mem : ℕ → ℕ}
    (hpack : Block.HoldsList base (pack W (bitsOfList (prev ++ stageCode stage ρ ++ rest))) mem) :
    decodeNode (fun o w => readField W base o w mem) j prev.length = some (decodedNodeOfTrace stage ρ) := by
  generalize hρ : stage.childTrace.label ρ = fields
  rcases fields with ⟨β, i, l, r⟩
  let t := (stage.expansionTrace.label β).val
  let pivot := binaryDigits (j + 2) t.pivot.val
  let left := childSetCode j (t.childAnswerSet false)
  let right := childSetCode j (t.childAnswerSet true)
  let rows := List.ofFn (loweringStepCode t)
  let basis := binaryDigits (j + 4) i.val
  let leftPoint := binaryDigits (2 * j + 4) (nodeIndex j l)
  let rightPoint := binaryDigits (2 * j + 4) (nodeIndex j r)
  let rowPrefix := prev ++ pivot ++ left ++ right
  let nodeTail := basis ++ leftPoint ++ rightPoint ++ rest
  have ht : t.Valid := (stage.expansionTrace.label β).property
  have hcode : stageCode stage ρ = pivot ++ left ++ right ++ rows.flatten ++ basis ++ leftPoint ++ rightPoint := by
    simp only [stageCode, hρ]
    rfl
  have hpack' : Block.HoldsList base (pack W (bitsOfList (rowPrefix ++ rows.flatten ++ nodeTail))) mem :=
    packed_code_congr (by rw [hcode]; simp only [rowPrefix, nodeTail, List.append_assoc]) hpack
  have hpivot := readField_of_binaryDigits (base := base) (value := t.pivot.val) hW prev
    (left ++ right ++ rows.flatten ++ nodeTail) (t.pivot.isLt.trans_le (Nat.sub_le ..)) (mem := mem)
    (packed_code_congr (by simp only [rowPrefix, pivot, List.append_assoc]) hpack')
  have hleft := decodeChildSlots_of_childSetCode (W := W) (base := base) hW (prev ++ pivot)
    (right ++ rows.flatten ++ nodeTail) (t.childAnswerSet false) (ht.1 false) (mem := mem)
    (packed_code_congr (by simp only [rowPrefix, left, List.append_assoc]) hpack')
  have hright := decodeChildSlots_of_childSetCode (W := W) (base := base) hW (prev ++ pivot ++ left)
    (rows.flatten ++ nodeTail) (t.childAnswerSet true) (ht.1 true) (mem := mem)
    (packed_code_congr (by simp only [rowPrefix, right, List.append_assoc]) hpack')
  have hrowsLen : rows.flatten.length = j * (6 * (j + 1)) := length_flatten_ofFn (length_loweringStepCode t)
  have hprefixLen : rowPrefix.length = prev.length + (j + 2) + j * (j + 1) + j * (j + 1) := by
    simp only [rowPrefix, List.length_append, pivot, left, right, length_binaryDigits, length_childSetCode]
  have hlNodes (k : Fin j) (x : (stage.expansionTrace.lowerings k).nodes) :
      nodeIndex (j + 1) x < loweringNodeCount (j + 1) (2 * (j + 1) - 1 - k.val) := by
    apply mem_initialNodes.mp
    exact (congrArg (fun ns => x.val ∈ ns) (hlowering k)).mp x.property
  have hcNodes (x : stage.childTrace.nodes) : nodeIndex j x < childNodeCount j := by
    apply mem_initialNodes.mp
    exact (congrArg (fun ns => x.val ∈ ns) hchild).mp x.property
  have hrow (k : Fin j) : decodeLoweringRow (fun o w => readField W base o w mem) j k.val
      (rowPrefix.length + k.val * (6 * (j + 1))) (finsetPositionMask (t.current k.castSucc)) =
      some (decodedLoweringOfTrace t k) := by
    have hwidth (L : List Bool) (hL : L ∈ rows) : L.length = 6 * (j + 1) := by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hL
      exact length_loweringStepCode t k
    obtain ⟨a, b, hab, hlen⟩ := flatten_split_field rows (6 * (j + 1)) hwidth k.val (by simp [rows])
    have hab' : rows.flatten = a ++ loweringStepCode t k ++ b := by
      simpa only [rows, List.getElem_ofFn] using hab
    have he := decodeLoweringRow_of_stepCode t ht k (hlNodes k) hW (rowPrefix ++ a) (b ++ nodeTail)
      (base := base) (mem := mem) (packed_code_congr (by rw [hab']; simp only [List.append_assoc]) hpack')
    simpa only [List.length_append, hlen] using he
  have hrows := decodeLoweringRows_agrees t hrow j 0 (Nat.zero_add j)
  have hbasis := readField_of_binaryDigits (base := base) (value := i.val) hW (rowPrefix ++ rows.flatten)
    (leftPoint ++ rightPoint ++ rest) (basisIndex_fits _ i) (mem := mem)
    (packed_code_congr (by simp only [nodeTail, basis, List.append_assoc]) hpack')
  have hlpoint := readField_of_binaryDigits (base := base) (value := nodeIndex j l) hW
    (rowPrefix ++ rows.flatten ++ basis) (rightPoint ++ rest) ((hcNodes l).trans_le (childNodeCount_le j)) (mem := mem)
    (packed_code_congr (by simp only [nodeTail, leftPoint, List.append_assoc]) hpack')
  have hrpoint := readField_of_binaryDigits (base := base) (value := nodeIndex j r) hW
    (rowPrefix ++ rows.flatten ++ basis ++ leftPoint) rest ((hcNodes r).trans_le (childNodeCount_le j)) (mem := mem)
    (packed_code_congr (by simp only [nodeTail, rightPoint, List.append_assoc]) hpack')
  simp only [List.length_append, pivot, left, length_binaryDigits, length_childSetCode] at hleft hright
  simp only [List.length_append, hprefixLen, hrowsLen, basis, leftPoint, length_binaryDigits] at hbasis hlpoint hrpoint
  rw [List.drop_zero, hprefixLen] at hrows
  change decodeLoweringRows (fun o w => readField W base o w mem) j
      (prev.length + (j + 2) + j * (j + 1) + j * (j + 1)) 0 j (finsetPositionMask (t.current 0)) = _ at hrows
  have hLift : positionMask (t.pivot.val :: (childPositions (t.childAnswerSet false)).map
        (cyclePosition (lagrangeWidth j) t.pivot.val 0) ++
      (childPositions (t.childAnswerSet true)).map (cyclePosition (lagrangeWidth j) t.pivot.val 1)) =
      finsetPositionMask (t.current 0) :=
    (liftedMask_children t.pivot t.childAnswerSet).trans (congrArg finsetPositionMask ht.2.1.symm)
  simp only [decodeNode, hpivot, Nat.not_le_of_gt t.pivot.isLt, ite_false, hleft, hright,
    Option.bind_eq_bind, Option.bind_some, hLift, hrows, hbasis, hlpoint, hrpoint, i.isLt, hcNodes l, hcNodes r,
    and_self, ite_true, decodedNodeOfTrace, hρ, Option.pure_def]
  rfl


/-- The parsed child masks agree with the frozen child labels named by the row. -/
theorem decodedNodeOfTrace_childAnswer {j : ℕ} (stage : TruncationStage j)
    (hexp : stage.expansionTrace.Valid) (hchild : stage.childTrace.Valid)
    (ρ : Fin stage.childLabels.count) (side : Bool) :
    (if side then (decodedNodeOfTrace stage ρ).rightAnswer else (decodedNodeOfTrace stage ρ).leftAnswer) =
      finsetPositionMask (stage.expansion.childAnswerSet (stage.childLabels.parent ρ) side) := by
  rw [hchild.2 ρ, (hexp.2 (stage.childTrace.label ρ).1).2.1]
  unfold decodedNodeOfTrace
  rcases stage.childTrace.label ρ with ⟨β, i, l, r⟩
  cases side <;> rfl

/-- The packed preorder scan reconstructs the arithmetic tree of a frozen valid trace.
At depth zero the parent supplies the terminal's answer, since the terminal has no bits. -/
theorem decodePath_of_traceCode {W base jStar depth : ℕ} {stages : TruncationStages jStar depth}
    (hvalid : TruncationStages.Valid depth stages)
    (hnodes : TruncationStages.UsesNodes canonicalNodeChoice depth stages)
    (trace : TruncationTrace jStar depth stages) (ht : TruncationTrace.Valid depth trace)
    (expected : Option ℕ)
    (hexpected : expected = some (finsetPositionMask (TruncationTrace.answerSet depth trace)) ∨
      (expected = none ∧ 0 < depth))
    (hW : 0 < W) (prev rest : List Bool) {mem : ℕ → ℕ}
    (hpack : Block.HoldsList base (pack W (bitsOfList (prev ++ traceCode depth trace ++ rest))) mem) :
    decodePath (fun o w => readField W base o w mem) jStar depth prev.length expected =
      some (decodedPathOfTrace depth trace) := by
  induction depth generalizing expected prev rest with
  | zero =>
    rcases hexpected with he | ⟨_, h0⟩
    · subst expected
      rfl
    · omega
  | succ depth ih =>
    rcases stages with ⟨stage, earlier⟩
    rcases trace with ⟨ρ, left, right⟩
    have htrace : traceCode (depth + 1) (stages := (stage, earlier)) (ρ, left, right) =
        stageCode stage ρ ++ traceCode depth left ++ traceCode depth right := rfl
    let block := stageCode stage ρ
    let low := traceCode depth left
    let high := traceCode depth right
    obtain ⟨hL, hR, htL, htR⟩ := ht
    obtain ⟨hlnodes, hcnodes, hinner⟩ := hnodes
    have hnode := decodeNode_of_stageCode stage hlnodes hcnodes ρ hW prev (low ++ high ++ rest)
      (base := base) (mem := mem)
      (packed_code_congr (by rw [htrace]; simp only [low, high, List.append_assoc]) hpack)
    have hleft : (decodedNodeOfTrace stage ρ).leftAnswer =
        finsetPositionMask (TruncationTrace.answerSet depth left) := by
      have h := decodedNodeOfTrace_childAnswer stage hvalid.2.1 hvalid.2.2.1 ρ false
      simpa only [Bool.false_eq_true, ↓reduceIte, hL] using h
    have hright : (decodedNodeOfTrace stage ρ).rightAnswer =
        finsetPositionMask (TruncationTrace.answerSet depth right) := by
      have h := decodedNodeOfTrace_childAnswer stage hvalid.2.1 hvalid.2.2.1 ρ true
      simpa only [↓reduceIte, hR] using h
    have hleftCode := ih hvalid.2.2.2 hinner left htL (some (decodedNodeOfTrace stage ρ).leftAnswer)
      (Or.inl (congrArg some hleft)) (prev ++ block) (high ++ rest)
      (packed_code_congr (by rw [htrace]; simp only [block, high, List.append_assoc]) hpack)
    have hrightCode := ih hvalid.2.2.2 hinner right htR (some (decodedNodeOfTrace stage ρ).rightAnswer)
      (Or.inl (congrArg some hright)) (prev ++ block ++ low) rest
      (packed_code_congr (by rw [htrace]; simp only [block, low, List.append_assoc]) hpack)
    simp only [List.length_append, block, low, length_stageCode, length_traceCode] at hleftCode hrightCode
    have hanswer := decodedPathOfTrace_answer hvalid (ρ, left, right)
    change (decodedNodeOfTrace stage ρ).finalAnswer = _ at hanswer
    have hcheck : expected.all (· == (decodedNodeOfTrace stage ρ).finalAnswer) = true := by
      rcases hexpected with he | ⟨he, _⟩
      · rw [he, ← hanswer]
        simp
      · simp [he]
    simp only [decodePath, hnode, Option.bind_eq_bind, Option.bind_some, hcheck, ite_true,
      hleftCode, hrightCode, Option.pure_def, decodedPathOfTrace]


private def positionFinset (n mask : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => wordBit mask i.val = 1)

private theorem mem_positionFinset {n mask : ℕ} (p : Fin n) :
    p ∈ positionFinset n mask ↔ wordBit mask p.val = 1 := by simp [positionFinset]

private theorem finsetPositionMask_positionFinset {n mask : ℕ} (h : mask < 2 ^ n) :
    finsetPositionMask (positionFinset n mask) = mask := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · let p : Fin n := ⟨i, hi⟩
    change (finsetPositionMask (positionFinset n mask)).testBit p.val = mask.testBit p.val
    simp only [test_bit_eq_decide_word_bit, finsetPositionMask_bit, mem_positionFinset]
  · have hp := Nat.pow_le_pow_right two_pos (Nat.le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow ((finsetPositionMask_fits _).trans_le hp), Nat.testBit_lt_two_pow (h.trans_le hp)]

private theorem positionFinset_finsetPositionMask {n : ℕ} (s : Finset (Fin n)) :
    positionFinset n (finsetPositionMask s) = s := by
  ext p
  exact (mem_positionFinset p).trans (finsetPositionMask_bit s p)

private theorem positionFinset_subset_of_and {n sm tm : ℕ} (h : sm &&& tm = sm) :
    positionFinset n sm ⊆ positionFinset n tm := by
  intro p hp
  have hs : sm.testBit p.val = true := by
    rw [test_bit_eq_decide_word_bit]
    exact decide_eq_true ((mem_positionFinset p).mp hp)
  have he := congrArg (fun m : ℕ => m.testBit p.val) h
  rw [Nat.testBit_and, hs, Bool.true_and, test_bit_eq_decide_word_bit, decide_eq_true_eq] at he
  exact (mem_positionFinset p).mpr he

private theorem depositMask_fit (m v n : ℕ) : (depositMask m v n).1 < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [depositMask_testBit, ite_eq_right (fun h => Nat.not_lt_of_ge hi h.1)]

private theorem depositMask_subset (m v n : ℕ) :
    positionFinset n (depositMask m v n).1 ⊆ positionFinset n m := by
  intro p hp
  have ht : (depositMask m v n).1.testBit p.val = true := by
    rw [test_bit_eq_decide_word_bit]
    exact decide_eq_true ((mem_positionFinset p).mp hp)
  rw [depositMask_testBit] at ht
  split at ht
  · rename_i h
    exact (mem_positionFinset p).mpr h.2
  · contradiction

private theorem nodeOfIndex_in_lowering {j : ℕ} {data : StageExpansionData j}
    (construction : StageExpansionTrace data) (hnodes : construction.UsesNodes canonicalNodeChoice)
    (k : Fin j) {code : ℕ}
    (hcode : code < loweringNodeCount (j + 1) (2 * (j + 1) - 1 - k.val)) :
    ∃ x : (construction.lowerings k).nodes, nodeIndex (j + 1) x = code := by
  have hfit : code < 2 ^ stageFieldDegree (j + 1) := by
    apply hcode.trans_le
    apply (loweringNodeCount_le _ _ (Nat.sub_le _ _)).trans
    apply Nat.pow_le_pow_right two_pos
    unfold stageFieldDegree
    omega
  let x := nodeOfIndex (j + 1) code
  have hx : nodeIndex (j + 1) x = code := nodeIndex_nodeOfIndex hfit
  exact ⟨⟨x, by rw [hnodes k]; exact mem_initialNodes.mpr (hx.symm ▸ hcode)⟩, hx⟩

private theorem decodeLoweringRow_sound {j start : ℕ} {read : TraceFieldReader}
    {data : StageExpansionData j} (construction : StageExpansionTrace data)
    (hnodes : construction.UsesNodes canonicalNodeChoice) (k : Fin j)
    (a : Finset (Fin (lagrangeWidth (j + 1)))) {row : DecodedLowering}
    (he : decodeLoweringRow read j k.val start (finsetPositionMask a) = some row) :
    ∃ (b : Finset (Fin (lagrangeWidth (j + 1))))
      (choice : Option (Finset (Fin (lagrangeWidth (j + 1))) × (construction.lowerings k).nodes)),
      row.next = finsetPositionMask b ∧
      (let ℓ := 2 * (j + 1) - 1 - k.val
       match choice with
       | none => a.card < ℓ ∧ b = a
       | some (s, _) => a.card = ℓ ∧ b ⊂ a ∧ s ⊆ b) ∧
      row = (match choice with
        | none => ⟨true, finsetPositionMask a, finsetPositionMask b, 0, 0⟩
        | some (s, x) => ⟨false, finsetPositionMask a, finsetPositionMask b, finsetPositionMask s,
            nodeIndex (j + 1) x.val⟩) := by
  let w := lagrangeWidth (j + 1)
  let m := finsetPositionMask a
  let ℓ := 2 * (j + 1) - 1 - k.val
  let nextIndicator := read (start + 1) (2 * j + 1)
  let subIndicator := read (start + 1 + (2 * j + 1)) (2 * j + 1)
  let code := read (start + 1 + 2 * (2 * j + 1)) (2 * j + 3)
  let next := depositMask m nextIndicator w
  let sub := depositMask m subIndicator w
  change (if read start 1 = 1 then
      if next.2 < ℓ ∧ nextIndicator = 0 ∧ subIndicator = 0 ∧ code = 0 then
        some ⟨true, m, m, 0, 0⟩ else none
    else if next.2 = ℓ ∧ nextIndicator >>> next.2 = 0 ∧ subIndicator >>> next.2 = 0 ∧
      next.1 ≠ m ∧ sub.1 &&& next.1 = sub.1 ∧ code < loweringNodeCount (j + 1) ℓ then
      some ⟨false, m, next.1, sub.1, code⟩ else none) = some row at he
  have hcnt : next.2 = a.card := depositMask_count_finset a (finsetPositionMask_bit a)
  split at he
  · split at he
    · rename_i h
      have hr := Option.some.inj he
      subst row
      exact ⟨a, none, rfl, ⟨hcnt ▸ h.1, rfl⟩, rfl⟩
    · contradiction
  · split at he
    · rename_i h
      have hr := Option.some.inj he
      subst row
      let b := positionFinset w next.1
      let s := positionFinset w sub.1
      have hb : finsetPositionMask b = next.1 := finsetPositionMask_positionFinset (depositMask_fit ..)
      have hs : finsetPositionMask s = sub.1 := finsetPositionMask_positionFinset (depositMask_fit ..)
      have hsub : b ⊆ a := by
        have h' := depositMask_subset m nextIndicator w
        rwa [positionFinset_finsetPositionMask] at h'
      have hstrict : b ⊂ a := by
        refine (ssubset_iff_subset_ne).mpr ⟨hsub, fun hEq => h.2.2.2.1 ?_⟩
        rw [← hb, hEq]
      have hss : s ⊆ b := positionFinset_subset_of_and h.2.2.2.2.1
      obtain ⟨x, hx⟩ := nodeOfIndex_in_lowering construction hnodes k h.2.2.2.2.2
      refine ⟨b, some (s, x), hb.symm, ⟨hcnt ▸ h.1, hstrict, hss⟩, ?_⟩
      change _ = (⟨false, m, finsetPositionMask b, finsetPositionMask s, nodeIndex (j + 1) x.val⟩ : DecodedLowering)
      rw [hb, hs, hx]
    · contradiction

private def decodedCurrent (rows : List DecodedLowering) (initial : ℕ) : ℕ → ℕ
  | 0 => initial
  | k + 1 => (rows[k]?.map (·.next)).getD initial

private theorem decodedCurrent_cons {rows : List DecodedLowering} {initial : ℕ}
    {row : DecodedLowering} {k : ℕ} (hk : k ≤ rows.length) :
    decodedCurrent (row :: rows) initial (k + 1) = decodedCurrent rows row.next k := by
  cases k with
  | zero => rfl
  | succ k =>
    have hlt : k < rows.length := by omega
    simp only [decodedCurrent, List.getElem?_cons_succ, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]

private theorem decodeLoweringRows_run {j start : ℕ} {read : TraceFieldReader}
    {step left initial final : ℕ} {rows : List DecodedLowering}
    (h : decodeLoweringRows read j start step left initial = some (rows, final)) :
    rows.length = left ∧ decodedCurrent rows initial left = final ∧
    ∀ k < left, decodeLoweringRow read j (step + k) (start + (step + k) * (6 * (j + 1)))
      (decodedCurrent rows initial k) = rows[k]? := by
  induction left generalizing step rows initial with
  | zero =>
    simp only [decodeLoweringRows, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, fun k hk => (Nat.not_lt_zero k hk).elim⟩
  | succ left ih =>
    rw [decodeLoweringRows, Option.bind_eq_bind] at h
    cases hrow : decodeLoweringRow read j step (start + step * (6 * (j + 1))) initial with
    | none => simp [hrow] at h
    | some row =>
      simp only [hrow, Option.bind_some] at h
      cases htail : decodeLoweringRows read j start (step + 1) left row.next with
      | none => simp [htail] at h
      | some more =>
        obtain ⟨tail, last⟩ := more
        simp only [htail, Option.pure_def] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hlen, hlast, hsteps⟩ := ih htail
        change tail.length = left at hlen
        refine ⟨by simp [hlen], ?_, ?_⟩
        · rw [decodedCurrent_cons (show left ≤ (tail, last).1.length from hlen.ge)]
          exact hlast
        · intro k hk
          cases k with
          | zero => simpa only [Nat.add_zero, decodedCurrent, List.getElem?_cons_zero] using hrow
          | succ k =>
            have hkl : k < left := by omega
            rw [decodedCurrent_cons (show k ≤ (tail, last).1.length from hkl.le.trans hlen.ge),
              List.getElem?_cons_succ,
              show step + (k + 1) = step + 1 + k by omega]
            exact hsteps k (by omega)

private theorem decodeLoweringRows_reconstruct {j start : ℕ} {read : TraceFieldReader}
    {data : StageExpansionData j} (construction : StageExpansionTrace data)
    (hnodes : construction.UsesNodes canonicalNodeChoice)
    (pivot : Fin (lagrangeWidth (j + 1))) (children : Bool → Finset (Fin (lagrangeWidth j)))
    (hchildren : ∀ side, (children side).card ≤ j) {rows : List DecodedLowering} {final : ℕ}
    (h : decodeLoweringRows read j start 0 j (finsetPositionMask (lagrangeLiftedAnswerSet j pivot children)) =
      some (rows, final)) :
    ∃ t : StageLoweringTrace j construction.lowerings,
      t.Valid ∧ t.pivot = pivot ∧ t.childAnswerSet = children ∧
      finsetPositionMask (t.current 0) = finsetPositionMask (lagrangeLiftedAnswerSet j pivot children) ∧
      finsetPositionMask (t.current (Fin.last j)) = final ∧
      rows = List.ofFn (decodedLoweringOfTrace t) := by
  classical
  let initial := finsetPositionMask (lagrangeLiftedAnswerSet j pivot children)
  let w := lagrangeWidth (j + 1)
  let current : Fin (j + 1) → Finset (Fin w) := fun k => positionFinset w (decodedCurrent rows initial k.val)
  obtain ⟨hlen, hfinal, hrun⟩ := decodeLoweringRows_run h
  have hnext (k : ℕ) (hk : k < j) : decodedCurrent rows initial (k + 1) =
      (rows[k]'(by omega)).next := by
    rw [decodedCurrent, List.getElem?_eq_getElem (by omega), Option.map_some, Option.getD_some]
  have hfit : ∀ k ≤ j, decodedCurrent rows initial k < 2 ^ w := by
    intro k
    induction k with
    | zero => exact fun _ => finsetPositionMask_fits _
    | succ k ih =>
      intro hk
      have hk' : k < j := Nat.lt_of_succ_le hk
      have hstep := hrun k hk'
      let slot : Fin j := ⟨k, hk'⟩
      rw [Nat.zero_add, List.getElem?_eq_getElem (by omega)] at hstep
      let a := current slot.castSucc
      have ha : finsetPositionMask a = decodedCurrent rows initial k :=
        finsetPositionMask_positionFinset (ih hk'.le)
      rw [← ha] at hstep
      obtain ⟨b, _, hrow, _, _⟩ := decodeLoweringRow_sound construction hnodes slot a hstep
      rw [hnext k hk', hrow]
      exact finsetPositionMask_fits b
  have hmask (k : Fin (j + 1)) : finsetPositionMask (current k) = decodedCurrent rows initial k.val :=
    finsetPositionMask_positionFinset (hfit k.val (Nat.le_of_lt_succ k.isLt))
  have hrows (k : Fin j) : ∃ (b : Finset (Fin w))
      (choice : Option (Finset (Fin w) × (construction.lowerings k).nodes)),
      (rows[k.val]'(by omega : k.val < rows.length)).next = finsetPositionMask b ∧
      (let ℓ := 2 * (j + 1) - 1 - k.val
       match choice with
       | none => (current k.castSucc).card < ℓ ∧ b = current k.castSucc
       | some (s, _) => (current k.castSucc).card = ℓ ∧ b ⊂ current k.castSucc ∧ s ⊆ b) ∧
      rows[k.val]'(by omega : k.val < rows.length) = (match choice with
        | none => ⟨true, finsetPositionMask (current k.castSucc), finsetPositionMask b, 0, 0⟩
        | some (s, x) => ⟨false, finsetPositionMask (current k.castSucc), finsetPositionMask b,
          finsetPositionMask s, nodeIndex (j + 1) x.val⟩) := by
    have hstep := hrun k.val k.isLt
    rw [Nat.zero_add, List.getElem?_eq_getElem (by omega)] at hstep
    have hm := hmask k.castSucc
    change finsetPositionMask (current k.castSucc) = decodedCurrent rows initial k.val at hm
    rw [← hm] at hstep
    obtain ⟨b, c, hn, hc, hform⟩ := decodeLoweringRow_sound construction hnodes k (current k.castSucc) hstep
    refine ⟨b, c, hn, ?_, ?_⟩
    · cases c with
      | none => exact hc
      | some c => obtain ⟨_, _⟩ := c; exact hc
    · cases c with
      | none => exact hform
      | some c => obtain ⟨_, _⟩ := c; exact hform
  choose after choice hafter hchoice hshape using hrows
  have hafter_eq (k : Fin j) : after k = current k.succ := by
    apply finsetPositionMask_injective
    rw [hmask, ← hafter k]
    exact (hnext k.val k.isLt).symm
  let t : StageLoweringTrace j construction.lowerings := ⟨pivot, children, current, choice⟩
  have hstart : current 0 = lagrangeLiftedAnswerSet j pivot children :=
    positionFinset_finsetPositionMask _
  refine ⟨t, ⟨hchildren, hstart, ?_⟩, rfl, rfl, ?_, ?_, ?_⟩
  · intro k
    have h := hchoice k
    rw [hafter_eq k] at h
    cases hc : choice k <;> simpa [t, hc] using h
  · exact congrArg finsetPositionMask hstart
  · exact (hmask (Fin.last j)).trans hfinal
  · apply List.ext_getElem (hlen.trans List.length_ofFn.symm)
    intro k hk hk'
    rw [List.getElem_ofFn]
    let idx : Fin j := ⟨k, by omega⟩
    have h := hshape idx
    rw [hafter_eq idx] at h
    change rows[k] = decodedLoweringOfTrace t idx
    cases hc : choice idx <;> simpa [decodedLoweringOfTrace, t, hc, idx] using h

private theorem decodeChildSlots_reconstruct {j : ℕ} {slots ps : List ℕ}
    (hlen : slots.length = j) (he : decodeChildSlots (lagrangeWidth j) slots = some ps) :
    ∃ s : Finset (Fin (lagrangeWidth j)), s.card ≤ j ∧ ps = childPositions s := by
  obtain ⟨hsorted, hbounded, padding, hslots⟩ := decodeChildSlots_sound he
  let s := positionFinset (lagrangeWidth j) (positionMask ps)
  have hmask : finsetPositionMask s = positionMask ps :=
    finsetPositionMask_positionFinset (positionMask_lt hbounded)
  have hmem (p : ℕ) : p ∈ ps ↔ p ∈ childPositions s := by
    have h := congrArg (fun m : ℕ => m.testBit p) hmask
    change (positionMask (childPositions s)).testBit p = (positionMask ps).testBit p at h
    rw [positionMask_testBit, positionMask_testBit] at h
    by_cases hp : p ∈ ps
    · rw [decide_eq_true hp, decide_eq_true_eq] at h
      exact iff_of_true hp h
    · rw [decide_eq_false hp, decide_eq_false_iff_not] at h
      exact iff_of_false hp h
  have hsorted' := childPositions_pairwise s
  have hperm := (List.perm_ext_iff_of_nodup hsorted.nodup hsorted'.nodup).mpr hmem
  have hps := hperm.eq_of_pairwise' (hsorted.imp Nat.le_of_lt) (hsorted'.imp Nat.le_of_lt)
  have hsize : s.card = ps.length := by
    rw [hps]
    simp [childPositions]
  rw [hslots, List.length_append, List.length_map, List.length_replicate] at hlen
  exact ⟨s, by omega, hps⟩

private theorem nodeOfIndex_in_child {j : ℕ} (stage : TruncationStage j)
    (hnodes : stage.childTrace.nodes = canonicalNodeChoice.child j) {code : ℕ}
    (hcode : code < childNodeCount j) :
    ∃ x : stage.childTrace.nodes, nodeIndex j x = code := by
  have hfit : code < 2 ^ stageFieldDegree j := by
    apply hcode.trans_le
    apply (childNodeCount_le j).trans
    apply Nat.pow_le_pow_right two_pos
    unfold stageFieldDegree
    omega
  let x := nodeOfIndex j code
  have hx : nodeIndex j x = code := nodeIndex_nodeOfIndex hfit
  exact ⟨⟨x, by rw [hnodes]; exact mem_initialNodes.mpr (hx.symm ▸ hcode)⟩, hx⟩

/-- A successful stage decoder returns the row of a frozen child label. -/
theorem decodeNode_sound {j start : ℕ} (stage : TruncationStage j)
    (hlowering : stage.expansionTrace.UsesNodes canonicalNodeChoice)
    (hchild : stage.childTrace.nodes = canonicalNodeChoice.child j)
    {read : TraceFieldReader} {row : DecodedNode} (he : decodeNode read j start = some row) :
    ∃ ρ : Fin stage.childLabels.count, row = decodedNodeOfTrace stage ρ := by
  let p := read start (j + 2)
  let leftStart := start + (j + 2)
  let rightStart := leftStart + j * (j + 1)
  let lowerStart := rightStart + j * (j + 1)
  let basisStart := lowerStart + j * (6 * (j + 1))
  let leftFields := List.ofFn fun i : Fin j => read (leftStart + i.val * (j + 1)) (j + 1)
  let rightFields := List.ofFn fun i : Fin j => read (rightStart + i.val * (j + 1)) (j + 1)
  let idx := read basisStart (j + 4)
  let lp := read (basisStart + (j + 4)) (2 * j + 4)
  let rp := read (basisStart + (j + 4) + (2 * j + 4)) (2 * j + 4)
  let lift (l r : List ℕ) := positionMask (p :: l.map (cyclePosition (lagrangeWidth j) p 0) ++
    r.map (cyclePosition (lagrangeWidth j) p 1))
  change (if p ≥ lagrangeWidth (j + 1) then none else
    (decodeChildSlots (lagrangeWidth j) leftFields).bind fun l =>
    (decodeChildSlots (lagrangeWidth j) rightFields).bind fun r =>
    (decodeLoweringRows read j lowerStart 0 j (lift l r)).bind fun result =>
    if idx < stageFieldDegree (j + 1) ∧ lp < childNodeCount j ∧ rp < childNodeCount j then
      some ⟨j, p, positionMask l, positionMask r, result.2, lift l r, idx, lp, rp, result.1⟩ else none) =
        some row at he
  by_cases hp : p < lagrangeWidth (j + 1)
  · rw [ite_eq_right (Nat.not_le_of_gt hp)] at he
    cases hl : decodeChildSlots (lagrangeWidth j) leftFields with
    | none => simp [hl] at he
    | some l =>
      rw [hl, Option.bind_some] at he
      cases hr : decodeChildSlots (lagrangeWidth j) rightFields with
      | none => simp [hr] at he
      | some r =>
        rw [hr, Option.bind_some] at he
        cases hrows : decodeLoweringRows read j lowerStart 0 j (lift l r) with
        | none => simp [hrows] at he
        | some result =>
          rw [hrows, Option.bind_some] at he
          split at he
          · rename_i himp
            obtain ⟨hidx, hlp, hrp⟩ := himp
            have heq := Option.some.inj he
            subst row
            obtain ⟨ls, hls, hle⟩ := decodeChildSlots_reconstruct (List.length_ofFn : leftFields.length = j) hl
            obtain ⟨rs, hrs, hre⟩ := decodeChildSlots_reconstruct (List.length_ofFn : rightFields.length = j) hr
            let children := fun side : Bool => if side then rs else ls
            let pivot : Fin (lagrangeWidth (j + 1)) := ⟨p, hp⟩
            have hLift : lift l r = finsetPositionMask (lagrangeLiftedAnswerSet j pivot children) := by
              rw [hle, hre]
              exact liftedMask_children pivot children
            rw [hLift] at hrows
            obtain ⟨trace, ht, htPivot, htChild, htInitial, htFinal, htRows⟩ :=
              decodeLoweringRows_reconstruct stage.expansionTrace hlowering pivot children
                (fun side => by cases side <;> assumption) hrows
            obtain ⟨ln, hln⟩ := nodeOfIndex_in_child stage hchild hlp
            obtain ⟨rn, hrn⟩ := nodeOfIndex_in_child stage hchild hrp
            let β := stage.expansionTrace.label.symm ⟨trace, ht⟩
            let ρ := stage.childTrace.label.symm (β, ⟨idx, hidx⟩, ln, rn)
            have hβ : (stage.expansionTrace.label β).val = trace :=
              congrArg Subtype.val (stage.expansionTrace.label.apply_symm_apply ⟨trace, ht⟩)
            have hρ : stage.childTrace.label ρ = (β, ⟨idx, hidx⟩, ln, rn) :=
              stage.childTrace.label.apply_symm_apply _
            refine ⟨ρ, ?_⟩
            rw [hle, hre] at hLift
            simp only [decodedNodeOfTrace, hρ, hβ, hLift, htPivot, htChild,
              htInitial, htFinal, hln, hrn, ← htRows, hle, hre]
            rfl
          · contradiction
  · rw [ite_eq_left (Nat.le_of_not_gt hp)] at he
    contradiction

/-- Successful decoding gives the arithmetic tree of a frozen valid trace. A terminal reads
its answer from the expected mask, which therefore fits the terminal's logical width. -/
theorem decodePath_sound {jStar depth start : ℕ} {stages : TruncationStages jStar depth}
    (hvalid : TruncationStages.Valid depth stages)
    (hnodes : TruncationStages.UsesNodes canonicalNodeChoice depth stages)
    {read : TraceFieldReader} {expected : Option ℕ} {parsed : DecodedPath}
    (hfit : expected.getD 0 < 2 ^ lagrangeWidth (jStar + depth))
    (h : decodePath read jStar depth start expected = some parsed) :
    ∃ trace : TruncationTrace jStar depth stages, TruncationTrace.Valid depth trace ∧
      parsed = decodedPathOfTrace depth trace ∧
      ∀ m, expected = some m → finsetPositionMask (TruncationTrace.answerSet depth trace) = m := by
  induction depth generalizing start expected parsed with
  | zero =>
    let a := positionFinset (lagrangeWidth jStar) (expected.getD 0)
    have ha : finsetPositionMask a = expected.getD 0 := finsetPositionMask_positionFinset hfit
    change some (DecodedPath.terminal (expected.getD 0)) = some parsed at h
    have hp := Option.some.inj h
    refine ⟨a, trivial, ?_, ?_⟩
    · change parsed = DecodedPath.terminal (finsetPositionMask a)
      rw [ha, hp]
    · intro m hm
      change finsetPositionMask a = m
      rw [ha, hm]
      rfl
  | succ depth ih =>
    rcases stages with ⟨stage, earlier⟩
    let lStart := start + stageCodeLength (jStar + depth + 1)
    let rStart := lStart + traceCodeLength jStar depth
    change (decodeNode read (jStar + depth) start).bind (fun row =>
      if expected.all (· == row.finalAnswer) then
        (decodePath read jStar depth lStart (some row.leftAnswer)).bind (fun l =>
        (decodePath read jStar depth rStart (some row.rightAnswer)).bind (fun r =>
          some (.node row l r))) else none) = some parsed at h
    cases hnode : decodeNode read (jStar + depth) start with
    | none => simp [hnode] at h
    | some row =>
      rw [hnode, Option.bind_some] at h
      split at h
      · rename_i hchecked
        obtain ⟨ρ, hr⟩ := decodeNode_sound stage hnodes.1 hnodes.2.1 hnode
        rw [hr] at h hchecked
        let header := decodedNodeOfTrace stage ρ
        have hleft : header.leftAnswer = finsetPositionMask (stage.expansion.childAnswerSet (stage.childLabels.parent ρ) false) :=
          decodedNodeOfTrace_childAnswer stage hvalid.2.1 hvalid.2.2.1 ρ false
        have hright : header.rightAnswer = finsetPositionMask (stage.expansion.childAnswerSet (stage.childLabels.parent ρ) true) :=
          decodedNodeOfTrace_childAnswer stage hvalid.2.1 hvalid.2.2.1 ρ true
        have hlFit : (some header.leftAnswer).getD 0 < 2 ^ lagrangeWidth (jStar + depth) := by
          change header.leftAnswer < _
          rw [hleft]
          exact finsetPositionMask_fits _
        have hrFit : (some header.rightAnswer).getD 0 < 2 ^ lagrangeWidth (jStar + depth) := by
          change header.rightAnswer < _
          rw [hright]
          exact finsetPositionMask_fits _
        cases hlCode : decodePath read jStar depth lStart (some header.leftAnswer) with
        | none =>
          change (decodePath read jStar depth lStart (some header.leftAnswer)).bind _ = some parsed at h
          simp [hlCode] at h
        | some lp =>
          change (decodePath read jStar depth lStart (some header.leftAnswer)).bind _ = some parsed at h
          rw [hlCode, Option.bind_some] at h
          cases hrCode : decodePath read jStar depth rStart (some header.rightAnswer) with
          | none =>
            change (decodePath read jStar depth rStart (some header.rightAnswer)).bind _ = some parsed at h
            simp [hrCode] at h
          | some rp =>
            change (decodePath read jStar depth rStart (some header.rightAnswer)).bind _ = some parsed at h
            rw [hrCode, Option.bind_some] at h
            obtain ⟨left, hlt, hlp, hlAnswer⟩ := ih hvalid.2.2.2 hnodes.2.2 hlFit hlCode
            obtain ⟨right, hrt, hrp, hrAnswer⟩ := ih hvalid.2.2.2 hnodes.2.2 hrFit hrCode
            have hl := finsetPositionMask_injective ((hlAnswer _ rfl).trans hleft)
            have hr' := finsetPositionMask_injective ((hrAnswer _ rfl).trans hright)
            let t : TruncationTrace jStar (depth + 1) (stage, earlier) := (ρ, left, right)
            refine ⟨t, ⟨hl, hr', hlt, hrt⟩, ?_, ?_⟩
            · change parsed = .node header (decodedPathOfTrace depth left) (decodedPathOfTrace depth right)
              rw [← hlp, ← hrp]
              exact (Option.some.inj h).symm
            · intro m hm
              rw [hm] at hchecked
              have he : m = header.finalAnswer := by simpa using hchecked
              change finsetPositionMask (stage.expansion.answerSet (stage.childLabels.parent ρ)) = m
              rw [he]
              exact (decodedNodeOfTrace_answer stage hvalid.2.1 hvalid.2.2.1 ρ).symm
      · contradiction


private def readFieldsCode (read : TraceFieldReader) : ℕ → List ℕ → List Bool
  | _, [] => []
  | start, width :: widths => binaryDigits width (read start width) ++ readFieldsCode read (start + width) widths

private theorem readFieldsCode_append (read : TraceFieldReader) (start : ℕ) (a b : List ℕ) :
    readFieldsCode read start (a ++ b) = readFieldsCode read start a ++ readFieldsCode read (start + a.sum) b := by
  induction a generalizing start with
  | nil => simp [readFieldsCode]
  | cons w a ih => simp [readFieldsCode, ih, List.append_assoc, Nat.add_assoc]

private theorem readFieldsCode_replicate (read : TraceFieldReader) (start count width : ℕ) :
    readFieldsCode read start (List.replicate count width) =
      (List.ofFn fun i : Fin count => read (start + i.val * width) width).flatMap (binaryDigits width) := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
    simp only [List.replicate_succ, readFieldsCode, ih, List.ofFn_succ, Fin.val_zero, zero_mul, Nat.add_zero,
      List.flatMap_cons, Fin.val_succ, Nat.succ_mul, Nat.add_assoc]
    congr 3
    funext i
    rw [Nat.add_comm width (i.val * width)]

private theorem readFieldsCode_repeated (read : TraceFieldReader) (start count : ℕ) (widths : List ℕ) :
    readFieldsCode read start (List.replicate count widths).flatten =
      (List.ofFn fun i : Fin count => readFieldsCode read (start + i.val * widths.sum) widths).flatten := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
    simp only [List.replicate_succ, List.flatten_cons, readFieldsCode_append, ih, List.ofFn_succ,
      Fin.val_zero, zero_mul, Nat.add_zero, Fin.val_succ, Nat.succ_mul, Nat.add_assoc]
    congr 3
    funext i
    rw [Nat.add_comm widths.sum (i.val * widths.sum)]

private theorem readFieldsCode_of_pack {W base : ℕ} (hW : 0 < W)
    (prev L rest : List Bool) (widths : List ℕ) (hlen : L.length = widths.sum) {mem : ℕ → ℕ}
    (hpack : Block.HoldsList base (pack W (bitsOfList (prev ++ L ++ rest))) mem) :
    readFieldsCode (fun o w => readField W base o w mem) prev.length widths = L := by
  induction widths generalizing prev L with
  | nil =>
    rw [List.sum_nil] at hlen
    rw [List.length_eq_zero_iff.mp hlen]
    rfl
  | cons w widths ih =>
    let head := L.take w
    let tail := L.drop w
    have hcombine : head ++ tail = L := List.take_append_drop _ _
    have hw : head.length = w := by
      rw [List.length_take, hlen, List.sum_cons, min_eq_left (Nat.le_add_right _ _)]
    have ht : tail.length = widths.sum := by
      rw [List.length_drop, hlen, List.sum_cons, Nat.add_sub_cancel_left]
    have hhead := readField_of_booleanList (base := base) hW prev head (tail ++ rest)
      (mem := mem) (packed_code_congr (by rw [← hcombine]; simp only [List.append_assoc]) hpack)
    rw [hw] at hhead
    have hhead' : binaryDigits w (booleanWord head) = head := hw ▸ binaryDigits_booleanWord head
    have htail := ih (prev ++ head) tail ht
      (packed_code_congr (by rw [← hcombine]; simp only [List.append_assoc]) hpack)
    rw [List.length_append, hw] at htail
    rw [readFieldsCode, hhead, hhead', htail, hcombine]

private def loweringFieldWidths (j : ℕ) : List ℕ := [1, 2 * j + 1, 2 * j + 1, 2 * j + 3]

private theorem loweringFieldWidths_sum (j : ℕ) : (loweringFieldWidths j).sum = 6 * (j + 1) := by
  simp only [loweringFieldWidths, List.sum_cons, List.sum_nil]
  omega

private def nodeFieldWidths (j : ℕ) : List ℕ :=
  [j + 2] ++ List.replicate j (j + 1) ++ List.replicate j (j + 1) ++
    (List.replicate j (loweringFieldWidths j)).flatten ++ [j + 4, 2 * j + 4, 2 * j + 4]

private theorem nodeFieldWidths_sum (j : ℕ) : (nodeFieldWidths j).sum = stageCodeLength (j + 1) := by
  simp only [nodeFieldWidths, List.sum_append, List.sum_cons, List.sum_nil, List.sum_replicate, nsmul_eq_mul,
    List.sum_flatten, List.map_replicate, loweringFieldWidths_sum, stageCodeLength]
  rw [show 8 * (j + 1) ^ 2 - 2 * (j + 1) = 8 * j ^ 2 + 14 * j + 6 by
    rw [show 8 * (j + 1) ^ 2 = 8 * j ^ 2 + 16 * j + 8 by ring]
    omega]
  simp only [Nat.cast_id]
  ring

private def traceFieldWidths (jStar : ℕ) : ℕ → List ℕ
  | 0 => []
  | depth + 1 => nodeFieldWidths (jStar + depth) ++ traceFieldWidths jStar depth ++ traceFieldWidths jStar depth

private theorem traceFieldWidths_sum (jStar depth : ℕ) :
    (traceFieldWidths jStar depth).sum = traceCodeLength jStar depth := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
    simp only [traceFieldWidths, traceCodeLength, List.sum_append, nodeFieldWidths_sum, ih]
    omega

private theorem compact_currentSet_unique {n width v : ℕ} {a b : Finset (Fin n)}
    (ha : a.card ≤ width) (hv : v < 2 ^ a.card)
    (hdeposit : (depositMask (finsetPositionMask a) v n).1 = finsetPositionMask b) :
    v = booleanWord (currentSetCode width a b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < a.card
  · let k : Fin a.card := ⟨i, hi⟩
    let p := a.orderIsoOfFin rfl k
    have hp := depositMask_wordBit_finset (v := v) a (finsetPositionMask_bit a) p
    have hidx : (a.orderIsoOfFin rfl).symm p = k := (a.orderIsoOfFin rfl).symm_apply_apply k
    rw [hdeposit, hidx] at hp
    change wordBit (finsetPositionMask b) p.val.val = wordBit v k.val at hp
    change v.testBit k.val = (booleanWord (currentSetCode width a b)).testBit k.val
    simp only [test_bit_eq_decide_word_bit, currentSetCode_bit_of_lt ha, ← hp, finsetPositionMask_bit]
    change decide (p.val ∈ b) = decide ((decide (p.val ∈ b)).toNat = 1)
    cases decide (p.val ∈ b) <;> rfl
  · have hpow := Nat.pow_le_pow_right two_pos (Nat.le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow (hv.trans_le hpow),
      Nat.testBit_lt_two_pow ((currentSetCode_value_lt a b).trans_le hpow)]

private theorem readFieldsCode_lowering_agreement {j start : ℕ} {read : TraceFieldReader}
    (hfit : ∀ a w, read a w < 2 ^ w)
    {lowerings : Fin j → LoweringInterpolationData (j + 1)} (trace : StageLoweringTrace j lowerings)
    (ht : trace.Valid) (k : Fin j)
    (he : decodeLoweringRow read j k.val start (finsetPositionMask (trace.current k.castSucc)) =
      some (decodedLoweringOfTrace trace k)) :
    readFieldsCode read start (loweringFieldWidths j) = loweringStepCode trace k := by
  let a := trace.current k.castSucc
  let b := trace.current k.succ
  let w := lagrangeWidth (j + 1)
  let m := finsetPositionMask a
  let small := 2 * j + 1
  let ℓ := 2 * (j + 1) - 1 - k.val
  let flag := read start 1
  let nxt := read (start + 1) small
  let sub := read (start + 1 + small) small
  let nd := read (start + 1 + 2 * small) (2 * j + 3)
  let next := depositMask m nxt w
  let subset := depositMask m sub w
  have hndAddr : start + 1 + small + small = start + 1 + 2 * small := by omega
  have hread : readFieldsCode read start (loweringFieldWidths j) =
      binaryDigits 1 flag ++ binaryDigits small nxt ++ binaryDigits small sub ++ binaryDigits (2 * j + 3) nd := by
    simp only [loweringFieldWidths, readFieldsCode, List.append_nil, flag, nxt, sub, nd, ← hndAddr, small, List.append_assoc]
  change (if flag = 1 then
      if next.2 < ℓ ∧ nxt = 0 ∧ sub = 0 ∧ nd = 0 then
        some ⟨true, m, m, 0, 0⟩ else none
    else if next.2 = ℓ ∧ nxt >>> next.2 = 0 ∧ sub >>> next.2 = 0 ∧ next.1 ≠ m ∧
      subset.1 &&& next.1 = subset.1 ∧ nd < loweringNodeCount (j + 1) ℓ then
        some ⟨false, m, next.1, subset.1, nd⟩ else none) = some (decodedLoweringOfTrace trace k) at he
  rw [hread]
  have hv := ht.2.2 k
  by_cases hflag : flag = 1
  · rw [ite_eq_left hflag] at he
    split at he
    · rename_i h
      have hrow := Option.some.inj he
      cases hc : trace.choice k with
      | none =>
        rw [hflag, h.2.1, h.2.2.1, h.2.2.2, loweringStepCode, hc]
        have hflagCode : binaryDigits 1 1 = [true] := by decide
        simp only [hflagCode, binaryDigits_zero, List.cons_append, List.nil_append]
        rw [← List.replicate_add, ← List.replicate_add]
        congr 2
        dsimp [small]
        omega
      | some c =>
        obtain ⟨s, x⟩ := c
        have hb := congrArg DecodedLowering.keep hrow
        simp [decodedLoweringOfTrace, hc] at hb
    · contradiction
  · rw [ite_eq_right hflag] at he
    split at he
    · rename_i h
      have hrow := Option.some.inj he
      cases hc : trace.choice k with
      | none =>
        have hb := congrArg DecodedLowering.keep hrow
        simp [decodedLoweringOfTrace, hc] at hb
      | some c =>
        obtain ⟨s, x⟩ := c
        have hdep : next.1 = finsetPositionMask b := by
          have h' := congrArg DecodedLowering.next hrow
          simpa [decodedLoweringOfTrace, hc, b] using h'
        have hsub : subset.1 = finsetPositionMask s := by
          have h' := congrArg DecodedLowering.subset hrow
          simpa [decodedLoweringOfTrace, hc] using h'
        have hnode : nd = nodeIndex (j + 1) x := by
          have h' := congrArg DecodedLowering.node hrow
          simpa [decodedLoweringOfTrace, hc] using h'
        simp only [hc] at hv
        have ha : a.card ≤ small := by have := hv.1; dsimp [small, a]; omega
        have hcount : next.2 = a.card := depositMask_count_finset a (finsetPositionMask_bit a)
        have hnlt : nxt < 2 ^ a.card := by
          have hs := h.2.1
          rw [hcount, Nat.shiftRight_eq_div_pow] at hs
          exact Nat.lt_of_div_eq_zero (Nat.two_pow_pos _) hs
        have hslt : sub < 2 ^ a.card := by
          have hs := h.2.2.1
          rw [hcount, Nat.shiftRight_eq_div_pow] at hs
          exact Nat.lt_of_div_eq_zero (Nat.two_pow_pos _) hs
        have hn := compact_currentSet_unique ha hnlt hdep
        have hs := compact_currentSet_unique ha hslt hsub
        have hflagZero : flag = 0 := by
          have hf := hfit start 1
          change flag < 2 at hf
          omega
        have hl (u : Finset (Fin (lagrangeWidth (j + 1)))) :
            binaryDigits small (booleanWord (currentSetCode small a u)) = currentSetCode small a u := by
          let code := currentSetCode small a u
          have hlen : code.length = small := length_currentSetCode small a u
          exact (congrArg (fun width => binaryDigits width (booleanWord code)) hlen.symm).trans
            (binaryDigits_booleanWord code)
        rw [hn, hs, hl, hl, hnode, hflagZero, loweringStepCode, hc]
        have hz : binaryDigits 1 0 = [false] := by decide
        simp only [hz, List.cons_append, List.nil_append, List.append_assoc]
        rfl
    · contradiction

private theorem childFields_agreement {j : ℕ} {slots ps : List ℕ} {s : Finset (Fin (lagrangeWidth j))}
    (hlen : slots.length = j) (hparse : decodeChildSlots (lagrangeWidth j) slots = some ps)
    (hmask : positionMask ps = finsetPositionMask s) :
    slots.flatMap (binaryDigits (j + 1)) = childSetCode j s := by
  obtain ⟨s', hcard, hps⟩ := decodeChildSlots_reconstruct hlen hparse
  have he : s' = s := finsetPositionMask_injective (by rw [hps] at hmask; exact hmask)
  subst s'
  obtain ⟨_, _, padding, h⟩ := decodeChildSlots_sound hparse
  rw [hps] at h
  have hpad : padding = j - s.card := by
    have he := congrArg List.length h
    simp only [hlen, List.length_append, List.length_map, List.length_replicate, childPositions,
      Finset.length_sort] at he
    omega
  rw [h, hpad, childSetCode_encode j s hcard]
  simp only [childPositions, List.map_map, Function.comp_def]

private theorem decodedCurrent_of_trace {j : ℕ} {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    (trace : StageLoweringTrace j lowerings) (k : Fin j) :
    decodedCurrent (List.ofFn (decodedLoweringOfTrace trace)) (finsetPositionMask (trace.current 0)) k.val =
      finsetPositionMask (trace.current k.castSucc) := by
  by_cases hk : k.val = 0
  · have hk' : k.castSucc = 0 := Fin.ext hk
    rw [hk, decodedCurrent, hk']
  · let i : Fin j := ⟨k.val - 1, by have := k.isLt; omega⟩
    have hik : i.val + 1 = k.val := by dsimp [i]; omega
    have hcast : i.succ = k.castSucc := Fin.ext hik
    rw [← hik, decodedCurrent, List.getElem?_eq_getElem (by simp),
      List.getElem_ofFn, Option.map_some, Option.getD_some, decodedLoweringOfTrace_next]
    congr 2

private theorem readFieldsCode_lowerings_agreement {j start : ℕ} {read : TraceFieldReader}
    (hfit : ∀ o w, read o w < 2 ^ w)
    {lowerings : Fin j → LoweringInterpolationData (j + 1)} (trace : StageLoweringTrace j lowerings)
    (ht : trace.Valid) {final : ℕ}
    (hrows : decodeLoweringRows read j start 0 j (finsetPositionMask (trace.current 0)) =
      some (List.ofFn (decodedLoweringOfTrace trace), final)) :
    readFieldsCode read start (List.replicate j (loweringFieldWidths j)).flatten =
      (List.ofFn (loweringStepCode trace)).flatten := by
  rw [readFieldsCode_repeated, loweringFieldWidths_sum]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext k
  obtain ⟨_, _, hrun⟩ := decodeLoweringRows_run hrows
  have hrow := hrun k.val k.isLt
  rw [Nat.zero_add, decodedCurrent_of_trace trace k, List.getElem?_eq_getElem (by simp),
    List.getElem_ofFn] at hrow
  exact readFieldsCode_lowering_agreement hfit trace ht k hrow

private theorem readFieldsCode_node_agreement {j start : ℕ} {read : TraceFieldReader}
    (hfit : ∀ o w, read o w < 2 ^ w) (stage : TruncationStage j) (ρ : Fin stage.childLabels.count)
    (he : decodeNode read j start = some (decodedNodeOfTrace stage ρ)) :
    readFieldsCode read start (nodeFieldWidths j) = stageCode stage ρ := by
  let p := read start (j + 2)
  let leftStart := start + (j + 2)
  let rightStart := leftStart + j * (j + 1)
  let lowerStart := rightStart + j * (j + 1)
  let basisStart := lowerStart + j * (6 * (j + 1))
  let leftFields := List.ofFn fun i : Fin j => read (leftStart + i.val * (j + 1)) (j + 1)
  let rightFields := List.ofFn fun i : Fin j => read (rightStart + i.val * (j + 1)) (j + 1)
  let idx := read basisStart (j + 4)
  let lp := read (basisStart + (j + 4)) (2 * j + 4)
  let rp := read (basisStart + (j + 4) + (2 * j + 4)) (2 * j + 4)
  let lift (l r : List ℕ) := positionMask (p :: l.map (cyclePosition (lagrangeWidth j) p 0) ++
    r.map (cyclePosition (lagrangeWidth j) p 1))
  generalize hρ : stage.childTrace.label ρ = fields
  rcases fields with ⟨β, i, ln, rn⟩
  let t := (stage.expansionTrace.label β).val
  have ht := (stage.expansionTrace.label β).property
  change (if p ≥ lagrangeWidth (j + 1) then none else
    (decodeChildSlots (lagrangeWidth j) leftFields).bind fun l =>
    (decodeChildSlots (lagrangeWidth j) rightFields).bind fun r =>
    (decodeLoweringRows read j lowerStart 0 j (lift l r)).bind fun result =>
    if idx < stageFieldDegree (j + 1) ∧ lp < childNodeCount j ∧ rp < childNodeCount j then
      some ⟨j, p, positionMask l, positionMask r, result.2, lift l r, idx, lp, rp, result.1⟩ else none) =
        some (decodedNodeOfTrace stage ρ) at he
  simp only [decodedNodeOfTrace, hρ] at he
  split at he
  · contradiction
  · cases hl : decodeChildSlots (lagrangeWidth j) leftFields with
    | none => simp [hl] at he
    | some l =>
      rw [hl, Option.bind_some] at he
      cases hr : decodeChildSlots (lagrangeWidth j) rightFields with
      | none => simp [hr] at he
      | some r =>
        rw [hr, Option.bind_some] at he
        cases hrows : decodeLoweringRows read j lowerStart 0 j (lift l r) with
        | none => simp [hrows] at he
        | some result =>
          obtain ⟨rows, final⟩ := result
          rw [hrows, Option.bind_some] at he
          split at he
          · have heq := Option.some.inj he
            have hP : p = t.pivot.val := congrArg DecodedNode.pivot heq
            have hL : positionMask l = finsetPositionMask (t.childAnswerSet false) := congrArg DecodedNode.leftAnswer heq
            have hR : positionMask r = finsetPositionMask (t.childAnswerSet true) := congrArg DecodedNode.rightAnswer heq
            have hM : lift l r = finsetPositionMask (t.current 0) := congrArg DecodedNode.liftedAnswer heq
            have hRows : rows = List.ofFn (decodedLoweringOfTrace t) := congrArg DecodedNode.lowerings heq
            have hI : idx = i.val := congrArg DecodedNode.basisIndex heq
            have hLP : lp = nodeIndex j ln := congrArg DecodedNode.leftPoint heq
            have hRP : rp = nodeIndex j rn := congrArg DecodedNode.rightPoint heq
            rw [hM, hRows] at hrows
            have hLcode := childFields_agreement (j := j) List.length_ofFn hl hL
            have hRcode := childFields_agreement (j := j) List.length_ofFn hr hR
            have hStepCode := readFieldsCode_lowerings_agreement hfit t ht hrows
            have hstage : stageCode stage ρ = binaryDigits (j + 2) t.pivot.val ++
                childSetCode j (t.childAnswerSet false) ++ childSetCode j (t.childAnswerSet true) ++
                (List.ofFn (loweringStepCode t)).flatten ++ binaryDigits (j + 4) i.val ++
                binaryDigits (2 * j + 4) (nodeIndex j ln) ++ binaryDigits (2 * j + 4) (nodeIndex j rn) := by
              simp only [stageCode, hρ]
              rfl
            have hcode : readFieldsCode read start (nodeFieldWidths j) = binaryDigits (j + 2) p ++
                leftFields.flatMap (binaryDigits (j + 1)) ++ rightFields.flatMap (binaryDigits (j + 1)) ++
                readFieldsCode read lowerStart (List.replicate j (loweringFieldWidths j)).flatten ++
                binaryDigits (j + 4) idx ++ binaryDigits (2 * j + 4) lp ++ binaryDigits (2 * j + 4) rp := by
              simp only [nodeFieldWidths, readFieldsCode_append, readFieldsCode_replicate, readFieldsCode,
                List.singleton_append, List.sum_cons, List.sum_replicate,
                nsmul_eq_mul, Nat.cast_id, List.sum_flatten, List.map_replicate, loweringFieldWidths_sum,
                List.append_nil, Nat.add_assoc, List.append_assoc,
                p, leftFields, rightFields, leftStart, rightStart, lowerStart, basisStart, idx, lp, rp]
            rw [hcode, hP, hLcode, hRcode, hStepCode, hI, hLP, hRP, hstage]
          · contradiction

private theorem readFieldsCode_trace_agreement {jStar depth start : ℕ}
    {stages : TruncationStages jStar depth} {read : TraceFieldReader}
    (hfit : ∀ o w, read o w < 2 ^ w) (trace : TruncationTrace jStar depth stages)
    {expected : Option ℕ} (he : decodePath read jStar depth start expected = some (decodedPathOfTrace depth trace)) :
    readFieldsCode read start (traceFieldWidths jStar depth) = traceCode depth trace := by
  induction depth generalizing start expected with
  | zero => rfl
  | succ depth ih =>
    rcases stages with ⟨stage, earlier⟩
    rcases trace with ⟨ρ, left, right⟩
    let lStart := start + stageCodeLength (jStar + depth + 1)
    let rStart := lStart + traceCodeLength jStar depth
    change (decodeNode read (jStar + depth) start).bind (fun row =>
      if expected.all (· == row.finalAnswer) then
        (decodePath read jStar depth lStart (some row.leftAnswer)).bind (fun l =>
        (decodePath read jStar depth rStart (some row.rightAnswer)).bind (fun r =>
          some (DecodedPath.node row l r))) else none) =
      some (DecodedPath.node (decodedNodeOfTrace stage ρ) (decodedPathOfTrace depth left)
        (decodedPathOfTrace depth right)) at he
    cases hnode : decodeNode read (jStar + depth) start with
    | none => simp [hnode] at he
    | some row =>
      rw [hnode, Option.bind_some] at he
      split at he
      · cases hl : decodePath read jStar depth lStart (some row.leftAnswer) with
        | none => simp [hl] at he
        | some l =>
          rw [hl, Option.bind_some] at he
          cases hr : decodePath read jStar depth rStart (some row.rightAnswer) with
          | none => simp [hr] at he
          | some r =>
            rw [hr, Option.bind_some, Option.some.injEq, DecodedPath.node.injEq] at he
            obtain ⟨hR, hL, hH⟩ := he
            rw [hR] at hnode
            rw [hL] at hl
            rw [hH] at hr
            have hlCode := ih left hl
            have hrCode := ih right hr
            change readFieldsCode read (start + stageCodeLength (jStar + depth + 1)) _ = _ at hlCode
            change readFieldsCode read ((start + stageCodeLength (jStar + depth + 1)) + traceCodeLength jStar depth) _ = _ at hrCode
            rw [Nat.add_assoc] at hrCode
            simp only [traceFieldWidths, readFieldsCode_append, List.sum_append, nodeFieldWidths_sum, traceFieldWidths_sum,
              readFieldsCode_node_agreement hfit stage ρ hnode, traceCode]
            rw [hlCode, hrCode]
      · contradiction

/-- Acceptance of a fixed-length packed candidate identifies a frozen valid trace whose
canonical code is exactly the candidate, including the checked zero padding in every field. -/
theorem decodePath_packed_sound {W base jStar depth : ℕ} {stages : TruncationStages jStar depth}
    (hvalid : TruncationStages.Valid depth stages)
    (hnodes : TruncationStages.UsesNodes canonicalNodeChoice depth stages)
    (hW : 0 < W) (prev code rest : List Bool) {mem : ℕ → ℕ}
    (hlen : code.length = traceCodeLength jStar depth)
    (hpack : Block.HoldsList base (pack W (bitsOfList (prev ++ code ++ rest))) mem)
    {expected : Option ℕ} (hfit : expected.getD 0 < 2 ^ lagrangeWidth (jStar + depth))
    {parsed : DecodedPath}
    (he : decodePath (fun o w => readField W base o w mem) jStar depth prev.length expected = some parsed) :
    ∃ trace : TruncationTrace jStar depth stages, TruncationTrace.Valid depth trace ∧
      code = traceCode depth trace ∧ parsed = decodedPathOfTrace depth trace := by
  obtain ⟨trace, ht, hp, _⟩ := decodePath_sound hvalid hnodes hfit he
  refine ⟨trace, ht, ?_, hp⟩
  rw [hp] at he
  have hread := readFieldsCode_trace_agreement (fun o w => readField_lt W base o w mem) trace he
  rw [readFieldsCode_of_pack hW prev code rest (traceFieldWidths jStar depth)
    (hlen.trans (traceFieldWidths_sum ..).symm) hpack] at hread
  exact hread

/-- At a nonterminal root, the decoder accepts exactly the canonical path codes from the
frozen construction. Its successful output is the arithmetic tree of that same label. -/
theorem decodePath_packed_candidate {W base j jStar : ℕ} {labels : TruncationLabels j jStar}
    (construction : TruncationConstruction labels) (hvalid : construction.Valid)
    (hnodes : construction.UsesNodes canonicalNodeChoice) (hj : jStar < j)
    (hW : 0 < W) (prev code rest : List Bool) {mem : ℕ → ℕ}
    (hlen : code.length = pathCodeLength j jStar)
    (hpack : Block.HoldsList base (pack W (bitsOfList (prev ++ code ++ rest))) mem)
    (parsed : DecodedPath) :
    decodePath (fun o w => readField W base o w mem) jStar (j - jStar) prev.length none = some parsed ↔
      ∃ η : Fin labels.count, code = pathCode construction η ∧
        parsed = decodedPathOfTrace (j - jStar) (construction.label η).val := by
  constructor
  · intro he
    obtain ⟨trace, ht, hcode, hp⟩ := decodePath_packed_sound hvalid.1 hnodes hW prev code rest hlen hpack
      (expected := none) (Nat.two_pow_pos _) he
    let η := construction.label.symm ⟨trace, ht⟩
    have hη : (construction.label η).val = trace := congrArg Subtype.val (construction.label.apply_symm_apply _)
    exact ⟨η, by rw [pathCode, hη]; exact hcode, by rw [hη]; exact hp⟩
  · rintro ⟨η, rfl, hp⟩
    rw [hp]
    exact decodePath_of_traceCode hvalid.1 hnodes (construction.label η).val (construction.label η).property none
      (Or.inr ⟨rfl, Nat.sub_pos_of_lt hj⟩) hW prev rest hpack

end DesignPIR.Lib.Summaries
