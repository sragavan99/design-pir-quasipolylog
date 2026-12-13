import DesignPIR.Lib.Tables.TabulateModel
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! # Packed table words and output prefixes -/

namespace DesignPIR.Lib.Tables

open DesignPIR.WordRAM Cslib.WordRAM Finset

/-- Every packed word fits a word. -/
theorem pack_lt {W ℓ : ℕ} (x : Bits ℓ) {v : ℕ} (hv : v ∈ pack W x) : v < 2 ^ W := by
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hv
  calc ∑ j ∈ Finset.range W,
        (if h : k.val * W + j < ℓ then (x ⟨k.val * W + j, h⟩).val * 2 ^ j else 0)
      ≤ ∑ j ∈ Finset.range W, 2 ^ j := by
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs with h
        · have := ZMod.val_lt (x ⟨k.val * W + j, h⟩)
          nlinarith [Nat.one_le_two_pow (n := j)]
        · exact Nat.zero_le _
    _ < 2 ^ W := by
        have := Nat.geomSum_eq (le_refl 2) W
        have h1 := Nat.one_le_two_pow (n := W)
        omega

/-- A packed string has at most as many words as bits, at every `W ≥ 1`. -/
theorem length_pack_le_self {W ℓ : ℕ} (hW : 1 ≤ W) (x : Bits ℓ) : (pack W x).length ≤ ℓ := by
  simp only [pack, List.length_ofFn]
  obtain ⟨a, rfl⟩ : ∃ a, W = a + 1 := ⟨W - 1, by omega⟩
  rcases ℓ with _ | b
  · simp [Nat.div_eq_of_lt (show a < a + 1 by omega)]
  · apply Nat.div_le_of_le_mul
    rw [show b + 1 + (a + 1) - 1 = a + b + 1 by omega]
    nlinarith


/-- Bit `j` of `∑_{j' < W} f j' · 2 ^ j'`, for bits `f j'`, is `f j` below `W` and `0` above. -/
theorem sum_bits_div_mod (W : ℕ) (f : ℕ → ℕ) (hf : ∀ j, f j < 2) (j : ℕ) :
    (∑ j' ∈ Finset.range W, f j' * 2 ^ j') / 2 ^ j % 2 = if j < W then f j else 0 := by
  induction W generalizing f j with
  | zero => simp
  | succ W ih =>
    rw [Finset.sum_range_succ']
    have hs : ∑ j' ∈ Finset.range W, f (j' + 1) * 2 ^ (j' + 1) =
        2 * ∑ j' ∈ Finset.range W, f (j' + 1) * 2 ^ j' := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j' _ => by ring
    rw [hs]
    have h0 := hf 0
    cases j with
    | zero => simp; omega
    | succ j =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      have hdiv : (2 * ∑ j' ∈ Finset.range W, f (j' + 1) * 2 ^ j' + f 0 * 2 ^ 0) / 2 =
          ∑ j' ∈ Finset.range W, f (j' + 1) * 2 ^ j' := by simp; omega
      rw [hdiv, ih (fun j' => f (j' + 1)) (fun j' => hf _) j]
      simp

/-- The word of `pack W x` at index `k` is the sum of bits `kW + j` of `x` times `2 ^ j`. -/
theorem pack_getD {W ℓ : ℕ} (x : Bits ℓ) {k : ℕ} (hk : k < (ℓ + W - 1) / W) :
    (pack W x).getD k 0 = ∑ j ∈ Finset.range W,
      (if h : k * W + j < ℓ then (x ⟨k * W + j, h⟩).val else 0) * 2 ^ j := by
  rw [List.getD_eq_getElem _ _ (by simpa [pack] using hk)]
  simp only [pack, List.getElem_ofFn]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

/-- Bit `i` of `x` lies in a word of `pack W x`: word `i / W` exists, at every `W ≥ 1`. -/
theorem div_lt_length_pack {W ℓ : ℕ} (hW : 1 ≤ W) (x : Bits ℓ) (i : Fin ℓ) :
    i.val / W < (pack W x).length := by
  have hdm : i.val / W * W + i.val % W = i.val := Nat.div_add_mod' _ _
  simp only [pack, List.length_ofFn]
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), Nat.add_mul, one_mul]
  have := i.isLt
  omega

/-- Bit order: bit `i` of `x` is bit `i % W` of word `i / W` of `pack W x`, at every `W ≥ 1`. -/
theorem pack_bit {W ℓ : ℕ} (hW : 1 ≤ W) (x : Bits ℓ) (i : Fin ℓ) :
    (pack W x).getD (i.val / W) 0 / 2 ^ (i.val % W) % 2 = (x i).val := by
  have hdm : i.val / W * W + i.val % W = i.val := Nat.div_add_mod' _ _
  have hk : i.val / W < (ℓ + W - 1) / W := by simpa [pack] using div_lt_length_pack hW x i
  rw [pack_getD x hk,
    sum_bits_div_mod W _ (fun j => by split_ifs <;> first | exact ZMod.val_lt _ | norm_num),
    ite_eq_left_of_eq_true _ _ (eq_true (Nat.mod_lt _ (by omega))),
    dite_eq_left_of_eq_true (eq_true (by omega))]
  have : (⟨i.val / W * W + i.val % W, by omega⟩ : Fin ℓ) = i := Fin.ext hdm
  rw [this]

/-- Number of words needed for a nonempty packed bit string. -/
def tableWords (W len : ℕ) : ℕ := (len - 1) / W + 1

theorem length_pack_eq_table_words {W len : ℕ} (hW : 0 < W) (hlen : 0 < len) (a : Bits len) :
    (pack W a).length = tableWords W len := by
  simp only [pack, List.length_ofFn, tableWords]
  rw [show len + W - 1 = (len - 1) + W by omega, Nat.add_div_right _ hW]

/-- Read the packed list from consecutive memory cells. -/
def PackedTableAt {r len : ℕ} (W : ℕ) (x : Data r) (base : ℕ) (bits : Bits len) : Prop :=
  ∀ j < (pack W bits).length, x.mem (base + j) = (pack W bits).getD j 0

theorem packed_table_at_bit {W r len base : ℕ} {x : Data r} {bits : Bits len}
    (hx : PackedTableAt W x base bits) (hW : 1 ≤ W) (i : Fin len) :
    (x.mem (base + i.val / W) >>> (i.val % W)) % 2 = (bits i).val := by
  rw [Nat.shiftRight_eq_div_pow, hx _ (div_lt_length_pack hW bits i)]
  exact pack_bit hW bits i

/-- The sum of the first `t` bit contributions to word `k`. -/
def packedWordPrefix {len : ℕ} (W : ℕ) (bits : Bits len) (k t : ℕ) : ℕ :=
  ∑ j ∈ range t, (bitAt bits (k * W + j)).val * 2 ^ j

theorem packed_word_prefix_succ {len : ℕ} (W : ℕ) (bits : Bits len) (k t : ℕ) :
    packedWordPrefix W bits k (t + 1) =
      packedWordPrefix W bits k t + (bitAt bits (k * W + t)).val * 2 ^ t := by
  exact sum_range_succ _ _

theorem packed_word_prefix_lt {len : ℕ} (W : ℕ) (bits : Bits len) (k t : ℕ) :
    packedWordPrefix W bits k t < 2 ^ t := by
  calc
    _ ≤ ∑ j ∈ range t, 2 ^ j := by
      refine sum_le_sum fun j _ => ?_
      have hbit := ZMod.val_lt (bitAt bits (k * W + j))
      change (bitAt bits (k * W + j)).val < 2 at hbit
      simpa only [one_mul] using Nat.mul_le_mul_right (2 ^ j) (show (bitAt bits (k * W + j)).val ≤ 1 by omega)
    _ < _ := by
      have := Nat.geomSum_eq (le_refl 2) t
      have := Nat.one_le_two_pow (n := t)
      omega

theorem packed_word_prefix_eq_pack {len W : ℕ} (bits : Bits len) (k : ℕ) (hk : k < (pack W bits).length) :
    packedWordPrefix W bits k W = (pack W bits).getD k 0 := by
  rw [pack_getD bits (by simpa [pack] using hk)]
  refine sum_congr rfl fun j _ => ?_
  simp only [bitAt]
  split_ifs <;> rfl

/-- After writing the logical prefix of length `j`, every reached output word has
the contribution of exactly the processed bits. -/
def PackedPrefixAt {r len : ℕ} (W : ℕ) (x : Data r) (base : ℕ) (bits : Bits len) (j : ℕ) : Prop :=
  ∀ k, k * W < j →
    x.mem (base + k) = packedWordPrefix W bits k (min W (j - k * W))

theorem packed_prefix_at_final {len W r base : ℕ} {x : Data r} {bits : Bits len} (hW : 0 < W)
    (hx : PackedPrefixAt W x base bits len) : PackedTableAt W x base bits := by
  intro k hk
  have hk' : k * W < len := by
    simp only [pack, List.length_ofFn] at hk
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hW, Nat.add_mul, one_mul] at hk
    omega
  rw [hx k hk', ← packed_word_prefix_eq_pack bits k hk]
  apply sum_subset (range_mono (min_le_left _ _))
  intro j hj hj'
  simp only [mem_range, not_lt] at hj hj'
  simp [bitAt, show ¬k * W + j < len by omega]

theorem packed_prefix_at_read {len W r base j : ℕ} {x : Data r} {bits : Bits len}
    (hW : 0 < W) (hx : PackedPrefixAt W x base bits j) :
    (if j % W = 0 then 0 else x.mem (base + j / W)) =
      packedWordPrefix W bits (j / W) (j % W) := by
  have hdm := Nat.div_add_mod' j W
  have hmod := Nat.mod_lt j hW
  split_ifs with h
  · simp [h, packedWordPrefix]
  · rw [hx (j / W) (by omega), show j - j / W * W = j % W by omega, min_eq_right (by omega)]

theorem packed_prefix_at_step {len W r base j : ℕ} {x : Data r} {bits : Bits len}
    (hW : 0 < W) (hx : PackedPrefixAt W x base bits j) :
    PackedPrefixAt W (x.write (base + j / W) (packedWordPrefix W bits (j / W) (j % W + 1)))
      base bits (j + 1) := by
  intro k hk
  have hdm := Nat.div_add_mod' j W
  have hmod := Nat.mod_lt j hW
  by_cases heq : k = j / W
  · subst heq
    rw [Data.write_mem_self, show j + 1 - j / W * W = j % W + 1 by omega,
      min_eq_right (by omega)]
  · have hle : k ≤ j / W :=
      (Nat.le_div_iff_mul_le hW).2 (by omega)
    have hmul := Nat.mul_le_mul_right W (show k + 1 ≤ j / W by omega)
    rw [Nat.add_mul, one_mul] at hmul
    rw [Data.write_mem_of_ne (by omega), hx k (by omega),
      min_eq_left (by omega), min_eq_left (by omega)]

end DesignPIR.Lib.Tables
