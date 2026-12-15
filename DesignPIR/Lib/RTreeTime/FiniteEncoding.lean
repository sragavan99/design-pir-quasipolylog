import DesignPIR.Lib.RamKit.PackedLayout
import DesignPIR.Lib.Tables.Packed

/-! Width-stable encodings and rows for finite-size program branches. -/

namespace DesignPIR.Lib.RTreeTime

open DesignPIR.WordRAM RamKit

/-- At every positive word width a bit string is determined by its packed words. -/
theorem pack_injective {W n : ℕ} (hW : 0 < W) :
    Function.Injective (pack W : Bits n → List ℕ) := by
  intro x y h
  funext i
  apply ZMod.val_injective 2
  rw [← Tables.pack_bit hW x i, ← Tables.pack_bit hW y i, h]

/-- A nonempty string that fits in one word packs to its binary encoding. -/
theorem pack_eq_singleton_word {W n : ℕ} (hn : 0 < n) (hWidth : n ≤ W) (x : Bits n) :
    pack W x = [wordOfBits x] := by
  have hW := hn.trans_le hWidth
  have hdiv : (n - 1) / W = 0 := Nat.div_eq_of_lt (by omega)
  have hlen : (pack W x).length = 1 := by
    rw [Tables.length_pack_eq_table_words hW hn, Tables.tableWords, hdiv]
  apply List.ext_get (by simp [hlen])
  intro i hi _
  have hi₀ : i = 0 := by omega
  subst i
  change (pack W x)[0] = wordOfBits x
  rw [← List.getD_eq_getElem _ 0 hi, Tables.pack_getD]
  · simp only [Nat.zero_mul, Nat.zero_add]
    let f : ℕ → ℕ := fun j => (if h : j < n then (x ⟨j, h⟩).val else 0) * 2 ^ j
    change ∑ j ∈ Finset.range W, f j = wordOfBits x
    calc
      _ = ∑ j ∈ Finset.range n, f j := by
        symm
        exact Finset.sum_subset (Finset.range_mono hWidth) (fun j _ hj => by
          have h : ¬j < n := fun hj' => hj (Finset.mem_range.mpr hj')
          simp [f, h])
      _ = _ := by
        rw [← Fin.sum_univ_eq_sum_range f]
        exact Finset.sum_congr rfl fun j _ => by simp [f, j.isLt]
  · simpa only [pack, List.length_ofFn] using hi

/-- Once both widths fit the string in one word, its packed representation is independent
of the width. The empty string still takes zero words. -/
theorem pack_eq_of_length_le {W V n : ℕ} (hW : 0 < W) (hV : 0 < V)
    (hNW : n ≤ W) (hNV : n ≤ V) (x : Bits n) : pack W x = pack V x := by
  by_cases hn : 0 < n
  · rw [pack_eq_singleton_word hn hNW, pack_eq_singleton_word hn hNV]
  · have hzero : n = 0 := by omega
    subst n
    have he (v : ℕ) (hv : 0 < v) : pack v x = [] :=
      List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (length_pack_le hv x))
    rw [he W hW, he V hV]

/-- Enumerate all words accepted by a finite input type together with their outputs. -/
noncomputable def rowsOfFinite {α : Type*} [Fintype α] (enc out : α → List ℕ) :
    List (List ℕ × List ℕ) := by
  classical
  exact Finset.univ.toList.map (fun a => (enc a, out a))

theorem mem_rowsOfFinite {α : Type*} [Fintype α] {enc out : α → List ℕ}
    {row : List ℕ × List ℕ} :
    row ∈ rowsOfFinite enc out ↔ ∃ a, (enc a, out a) = row := by
  classical
  simp [rowsOfFinite]

/-- If matching encodings always have the same output, the first matching row returns
that output, including when the list contains duplicate rows. -/
theorem find_rowsOfFinite {α : Type*} [Fintype α] {enc out : α → List ℕ}
    (h : ∀ a b, enc a = enc b → out a = out b) (a : α) :
    ((rowsOfFinite enc out).find? (fun row => row.1 == enc a)).map Prod.snd = some (out a) := by
  have hMem : (enc a, out a) ∈ rowsOfFinite enc out := mem_rowsOfFinite.mpr ⟨a, rfl⟩
  cases hFind : (rowsOfFinite enc out).find? (fun row => row.1 == enc a) with
  | none =>
    have hMiss := List.find?_eq_none.mp hFind _ hMem
    simp at hMiss
  | some row =>
    have hEq : row.1 = enc a := by simpa using List.find?_some hFind
    obtain ⟨b, rfl⟩ := mem_rowsOfFinite.mp (List.mem_of_find?_eq_some hFind)
    simpa only [Option.map_some, Option.some.injEq] using h b a hEq

end DesignPIR.Lib.RTreeTime
