import DesignPIR.Lib.Summaries.ReadLowering

/-! Prefix laws for the scheduled lowering rows. -/

namespace DesignPIR.Lib.Summaries

/-- Appending one row to a successful prefix reads from the last answer mask. -/
theorem decodeLoweringRows_snoc (read : TraceFieldReader) (j start step count current : ℕ) :
    decodeLoweringRows read j start step (count + 1) current = do
      let (rows, mask) ← decodeLoweringRows read j start step count current
      let row ← decodeLoweringRow read j (step + count)
        (start + (step + count) * (6 * (j + 1))) mask
      return (rows ++ [row], row.next) := by
  induction count generalizing step current with
  | zero => simp [decodeLoweringRows]
  | succ count ih =>
    simp only [decodeLoweringRows]
    cases hrow : decodeLoweringRow read j step (start + step * (6 * (j + 1))) current with
    | none => rfl
    | some row =>
      change (decodeLoweringRows read j start (step + 1) (count + 1) row.next).bind
        (fun r => some (row :: r.1, r.2)) = _
      rw [ih]
      have hstep : step + 1 + count = step + (count + 1) := by omega
      rw [hstep]
      cases hr : decodeLoweringRows read j start (step + 1) count row.next with
      | none => simp [hr]
      | some r =>
        obtain ⟨rows, mask⟩ := r
        simp [hr, Option.bind_assoc]

/-- A successful lowering prefix contains one decoded row per scheduled step. -/
theorem length_decodeLoweringRows {read : TraceFieldReader} {j start step count current : ℕ}
    {rows : List DecodedLowering} {answer : ℕ}
    (h : decodeLoweringRows read j start step count current = some (rows, answer)) :
    rows.length = count := by
  induction count generalizing step current rows answer with
  | zero => simpa [decodeLoweringRows] using congrArg (Option.map fun r => r.1.length) h.symm
  | succ count ih =>
    simp only [decodeLoweringRows] at h
    cases hr : decodeLoweringRow read j step (start + step * (6 * (j + 1))) current with
    | none => simp [hr] at h
    | some row =>
      rw [hr] at h
      change (decodeLoweringRows read j start (step + 1) count row.next).bind
        (fun r => some (row :: r.1, r.2)) = some (rows, answer) at h
      cases hs : decodeLoweringRows read j start (step + 1) count row.next with
      | none => simp [hs] at h
      | some rest =>
        obtain ⟨later, last⟩ := rest
        simp only [hs, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1, List.length_cons, ih hs]

/-- The projected mask and index in a successfully decoded row are the words stored
by the lowering routine. -/
theorem decodeLoweringRow_fields {read : TraceFieldReader} {j step start current : ℕ}
    {row : DecodedLowering} (hbit : read start 1 < 2)
    (h : decodeLoweringRow read j step start current = some row) :
    row.current = current ∧ row.keep.toNat = read start 1 ∧
      row.node = read (start + 1 + 2 * (2 * j + 1)) (2 * j + 3) := by
  simp only [decodeLoweringRow] at h
  split at h
  · rename_i hk
    split at h
    · rename_i he
      obtain ⟨_, _, _, hnode⟩ := he
      cases h
      simp [hk, hnode]
    · contradiction
  · rename_i hk
    have hz : read start 1 = 0 := by omega
    split at h
    · cases h
      simp [hz]
    · contradiction

/-- The successive masks in any accepted row stay within the logical stage width. -/
theorem decodeLoweringRow_next_lt {read : TraceFieldReader} {j step start current : ℕ}
    {row : DecodedLowering} (hcurrent : current < 2 ^ lagrangeWidth (j + 1))
    (h : decodeLoweringRow read j step start current = some row) :
    row.next < 2 ^ lagrangeWidth (j + 1) := by
  simp only [decodeLoweringRow] at h
  split at h
  · split at h
    · cases h
      exact hcurrent
    · contradiction
  · split at h
    · cases h
      exact depositMask_mask_lt _ _ _
    · contradiction

/-- Only the words intersecting the selected packed field affect its value. -/
theorem readField_congr_mem {W base start width : ℕ} {a b : ℕ → ℕ}
    (h : ∀ i < width, a (base + (start + i) / W) = b (base + (start + i) / W)) :
    readField W base start width a = readField W base start width b := by
  unfold readField
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [RamKit.readBit, RamKit.readBit, h i (Finset.mem_range.mp hi)]

/-- Writing outside the packed row leaves its decoded fields unchanged. -/
theorem decodeLoweringRow_congr_mem {W base start j step current : ℕ} {a b : ℕ → ℕ}
    (h : ∀ i < 6 * (j + 1), a (base + (start + i) / W) = b (base + (start + i) / W)) :
    decodeLoweringRow (fun p c => readField W base p c a) j step start current =
      decodeLoweringRow (fun p c => readField W base p c b) j step start current := by
  have field (offset width : ℕ) (hf : offset + width ≤ 6 * (j + 1)) :
      readField W base (start + offset) width a = readField W base (start + offset) width b := by
    apply readField_congr_mem
    intro i hi
    rw [Nat.add_assoc]
    exact h (offset + i) (by omega)
  have keep := field 0 1 (by omega)
  have next := field 1 (2 * j + 1) (by omega)
  have subset := field (1 + (2 * j + 1)) (2 * j + 1) (by omega)
  have node := field (1 + 2 * (2 * j + 1)) (2 * j + 3) (by omega)
  simp only [Nat.add_zero] at keep
  simp only [decodeLoweringRow_eq_loweringFieldsResult, Nat.add_assoc] at next subset node ⊢
  rw [keep, next, subset, node]

end DesignPIR.Lib.Summaries
