import DesignPIR.Defs.CommonPreprocessing

/-! # Checks for a single preprocessed database -/

namespace DesignPIR.Sanity

/-- Two one-bit tables, in database index order. -/
abbrev bitLeafLayout : LeafTableLayout 2 2 where
  length _ := 1
  table b x _ := x b

example : bitLeafLayout.storageLength = 2 := by decide

example : (bitLeafLayout.address 0 0).val = 0 ∧ (bitLeafLayout.address 1 0).val = 1 := by
  decide

/-- Unequal block lengths distinguish prefix offsets from fixed-width strides. -/
private def unequalLeafLayout : LeafTableLayout 2 3 where
  length := ![1, 2, 3]
  table _ _ := 0

example : (unequalLeafLayout.address 1 ⟨1, by decide⟩).val = 2 ∧
    (unequalLeafLayout.address 2 ⟨0, by decide⟩).val = 3 ∧
    (unequalLeafLayout.address 2 ⟨2, by decide⟩).val = 5 := by
  decide

/-- Selecting a global address recovers the bit in that leaf's table. -/
theorem concatenate_at_address {n s : ℕ} (L : LeafTableLayout n s) (x : Bits n)
    (b : Fin s) (i : Fin (L.length b)) : L.concatenate x (L.address b i) = L.table b x i := by
  unfold LeafTableLayout.concatenate LeafTableLayout.address
  rw [Equiv.symm_apply_apply]

/-- Both servers have the concatenation. Each server reads the bit in its own block. -/
def sharedBitScheme : CommonPreprocessedPIRScheme 2 2 where
  slen := 0
  dlen := bitLeafLayout.storageLength
  qlen _ := 0
  alen _ := 1
  prep := bitLeafLayout.concatenate
  query _ _ _ i := i.elim0
  answer b db _ _ := db (bitLeafLayout.address b 0)
  reconstruct i _ answers := answers i 0

example : sharedBitScheme.StoresLeafTables bitLeafLayout := ⟨rfl, fun _ => rfl⟩

example : sharedBitScheme.toPIRScheme.Correct (pirTask 2) := by
  intro x i _
  change bitLeafLayout.concatenate x (bitLeafLayout.address i 0) = x i
  exact concatenate_at_address bitLeafLayout x i 0

example (t : ℕ) : sharedBitScheme.toPIRScheme.TPrivate t := fun _ _ _ _ _ => rfl

example (b : Fin 2) : sharedBitScheme.ReadsLeafOnly bitLeafLayout rfl b :=
  ⟨fun _ _ => 0, fun _ _ => rfl⟩

private theorem sharedBitScheme_reads (b : Fin 2) :
    sharedBitScheme.ReadsLeafWithXor bitLeafLayout rfl b 1 0 := by
  refine ⟨fun _ _ => 0, ⟨fun i => i.elim0, fun i => some (.inl i)⟩, ?_⟩
  intro x q
  funext i
  rfl

example : sharedBitScheme.LeafProbeBounds bitLeafLayout 1 1 := by
  refine ⟨rfl, fun _ => rfl, fun b => ⟨1, 0, ?_, ?_, sharedBitScheme_reads b⟩⟩ <;> norm_num

/-- Translating the addresses within one block gives probes of the common string. -/
example {n s : ℕ} (P : CommonPreprocessedPIRScheme n s) (L : LeafTableLayout n s)
    (h : P.dlen = L.storageLength) (b : Fin s) (p g : ℕ)
    (hreads : P.ReadsLeafWithXor L h b p g) : ReadsWithXor P.prep (P.toPIRScheme.answer b) p g := by
  obtain ⟨address, C, hanswer⟩ := hreads
  exact ⟨fun q i => Fin.cast h.symm (L.address b (address q i)), C, hanswer⟩

/-- With separate preprocessing, each server can store just one of the two bits. -/
def splitBitScheme : PreprocessedPIRScheme 2 2 where
  slen := 0
  dlen _ := 1
  qlen _ := 0
  alen _ := 1
  prep b x _ := x b
  query _ _ _ i := i.elim0
  answer _ db _ := db
  reconstruct i _ answers := answers i 0

example : splitBitScheme.toPIRScheme.Correct (pirTask 2) := fun _ _ _ => rfl

example (t : ℕ) : splitBitScheme.toPIRScheme.TPrivate t := fun _ _ _ _ _ => rfl

example (b : Fin 2) : ReadsOnly (splitBitScheme.prep b) (splitBitScheme.toPIRScheme.answer b) :=
  ⟨fun _ i => i, fun _ _ => rfl⟩

/-- A fixed seed lets a decoder recover the whole database from the common string by
requesting every record. Hence a correct common preprocessing map is injective. -/
theorem prep_injective_of_correct {n s : ℕ} {P : CommonPreprocessedPIRScheme n s}
    (hc : P.toPIRScheme.Correct (pirTask n)) : Function.Injective P.prep := by
  intro x y hxy
  funext i
  have hx := hc x i (0 : Bits P.slen)
  have hy := hc y i (0 : Bits P.slen)
  change P.reconstruct i 0 (fun b => P.answer b (P.prep x) (P.query i 0 b)) = x i at hx
  change P.reconstruct i 0 (fun b => P.answer b (P.prep y) (P.query i 0 b)) = y i at hy
  rw [hxy] at hx
  exact hx.symm.trans hy

/-- The one-bit storage achievable with separate tables fails with one common string:
correctness would inject four databases into two strings. -/
theorem no_correct_one_bit_shared_scheme (P : CommonPreprocessedPIRScheme 2 2)
    (hlen : P.dlen = 1) : ¬ P.toPIRScheme.Correct (pirTask 2) := by
  intro hc
  have hcard := Fintype.card_le_of_injective _ (prep_injective_of_correct hc)
  rw [hlen] at hcard
  norm_num [Fintype.card_fun] at hcard

end DesignPIR.Sanity
