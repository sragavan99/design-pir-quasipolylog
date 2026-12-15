import DesignPIR.Lib.SummariesAlt.EntryGeneratorReady

/-! Numeric and semantic readiness of the wide traversal on canonical path descriptors. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM Summaries SummariesAlt

open private entry_width_mono decoded_lowering_current_fits
  from DesignPIR.Lib.SummariesAlt.EntryGeneratorReady

/-- The logical traversal stays inside the two-word root bound through rotations
and through every selected lowering position. -/
def directEntryReady (W top : ℕ) : List (Fin 6 → ℕ) → ℕ → Prop
  | [], mask => mask < 2 ^ lagrangeWidth top
  | row :: tail, mask =>
    mask < 2 ^ lagrangeWidth top ∧
      if row 0 = 0 then directEntryReady W top tail mask
      else if row 0 = 1 then
        Fits W (row 1) ∧ row 1 ≤ 2 * W ∧ row 1 ≤ lagrangeWidth top ∧
          mask < 2 ^ row 1 ∧ row 2 ≤ row 1 ∧
          Fits W (row 3 + 4) ∧ directEntryReady W top tail (rotateMask (row 1) mask (row 2))
      else
        row 1 < 2 ^ lagrangeWidth top ∧ directEntryReady W top tail mask ∧
          ∀ i, (row 1).testBit i = true → directEntryReady W top tail (mask ||| (1 <<< i))

private theorem twice_lt_two_pow {W : ℕ} (hW : 3 ≤ W) : 2 * W < 2 ^ W := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hW
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.add_succ, pow_succ]
    omega

private theorem direct_entry_lowering_ready {W top j : ℕ} (hStage : j + 1 ≤ top)
    (rows : List DecodedLowering)
    (hRows : ∀ row ∈ rows, row.current < 2 ^ lagrangeWidth (j + 1))
    (suffix : List (Fin 6 → ℕ))
    (hTail : ∀ mask < 2 ^ lagrangeWidth (j + 1), directEntryReady W top suffix mask) :
    ∀ mask < 2 ^ lagrangeWidth (j + 1),
      directEntryReady W top ((rows.map fun row => (entryLoweringLevel j row).record) ++ suffix) mask := by
  induction rows with
  | nil => exact hTail
  | cons row rows ih =>
    intro mask hmask
    have hRow := hRows row (List.mem_cons_self ..)
    have hRest := ih (fun a ha => hRows a (List.mem_cons_of_mem _ ha))
    have hTop : 2 ^ lagrangeWidth (j + 1) ≤ 2 ^ lagrangeWidth top :=
      Nat.pow_le_pow_right two_pos (entry_width_mono hStage)
    cases hKeep : row.keep
    · simp only [List.map_cons, List.cons_append, entryLoweringLevel, hKeep, Bool.false_eq_true, ite_false,
        directEntryReady, EntryLevel.record, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.reduceEqDiff]
      refine ⟨hmask.trans_le hTop, hRow.trans_le hTop, hRest mask hmask, ?_⟩
      intro i hi
      have hI : i < lagrangeWidth (j + 1) := by
        by_contra! hI
        rw [Nat.testBit_eq_false_of_lt (hRow.trans_le (Nat.pow_le_pow_right two_pos hI))] at hi
        contradiction
      apply hRest
      apply Nat.or_lt_two_pow hmask
      rw [Nat.shiftLeft_eq, one_mul]
      exact Nat.pow_lt_pow_right (by decide) hI
    · simpa only [List.map_cons, List.cons_append, entryLoweringLevel, hKeep, ite_true,
        directEntryReady, EntryLevel.record, Matrix.cons_val_zero]
        using And.intro (hmask.trans_le hTop) (hRest mask hmask)

private theorem direct_entry_levels_ready_append {W top bottom depth : ℕ}
    {stages : TruncationStages bottom depth}
    (t : TruncationTrace bottom depth stages) (ν : Fin (2 ^ depth))
    (hStage : bottom + depth ≤ top) (hWidth : lagrangeWidth top ≤ 2 * W)
    (hWord : Fits W (lagrangeWidth top)) (hDegree : Fits W (stageFieldDegree top))
    (suffix : List (Fin 6 → ℕ))
    (hSuffix : ∀ mask < 2 ^ lagrangeWidth (bottom + depth), directEntryReady W top suffix mask)
    (mask : ℕ) (hMask : mask < 2 ^ lagrangeWidth bottom) :
    directEntryReady W top
      (((entryBranchLevels bottom depth (decodedPathOfTrace depth t) ν).map EntryLevel.record) ++ suffix)
      mask := by
  induction depth generalizing suffix mask with
  | zero => exact hSuffix mask hMask
  | succ d ih =>
    obtain ⟨stage, prev⟩ := stages
    obtain ⟨ρ, left, right⟩ := t
    let j := bottom + d
    let row := decodedNodeOfTrace stage ρ
    let branch := splitTerminalIndex d ν
    let levels := ((row.lowerings.map (entryLoweringLevel j)).map EntryLevel.record) ++ suffix
    have hNext : j + 1 ≤ top := hStage
    have hShift : cyclePosition (lagrangeWidth j) row.pivot branch.1.toNat 0 ≤ lagrangeWidth (j + 1) := by
      rw [lagrangeWidth_successor]
      exact (Nat.mod_lt _ (by omega)).le
    have hDegree' : Fits W (stageFieldDegree j + 4) := by
      apply hDegree.of_le
      unfold stageFieldDegree
      omega
    have hLevels : ∀ word < 2 ^ lagrangeWidth (j + 1), directEntryReady W top levels word := by
      unfold levels
      rw [List.map_map]
      exact direct_entry_lowering_ready hNext row.lowerings (decoded_lowering_current_fits stage ρ)
        suffix hSuffix
    let next := (entryChildLevel j row branch.1).record :: levels
    have hNextReady (word : ℕ) (hword : word < 2 ^ lagrangeWidth j) :
        directEntryReady W top next word := by
      have hWidth' := entry_width_mono hNext
      have hword' := hword.trans_le (Nat.pow_le_pow_right two_pos (entry_width_mono (Nat.le_succ j)))
      have hwordTop := hword'.trans_le (Nat.pow_le_pow_right two_pos hWidth')
      have hRot := hLevels _ (rotateMask_lt hword' hShift)
      exact ⟨hwordTop, hWord.of_le hWidth', hWidth'.trans hWidth, hWidth', hword', hShift, hDegree', hRot⟩
    have hRecurse := fun (child : TruncationTrace bottom d prev) =>
      ih child branch.2 (by omega) next hNextReady mask hMask
    simp only [decodedPathOfTrace, entryBranchLevels, List.map_append, List.append_assoc, List.map_cons]
    change directEntryReady W top
      ((entryBranchLevels bottom d (if branch.1 then decodedPathOfTrace d right else decodedPathOfTrace d left) branch.2
        |>.map EntryLevel.record) ++ next) mask
    split <;> apply hRecurse

/-- Every query-mask evolution along the selected canonical branch fits the root’s
two-word representation, and rotations and field-degree scalars fit their inputs. -/
theorem directEntryReady_of_trace {W bottom depth : ℕ} {stages : TruncationStages bottom depth}
    (t : TruncationTrace bottom depth stages) (ν : Fin (2 ^ depth))
    (u : Finset (Fin (lagrangeWidth bottom)))
    (hWidth : lagrangeWidth (bottom + depth) ≤ 2 * W)
    (hDegree : Fits W (stageFieldDegree (bottom + depth))) :
    directEntryReady W (bottom + depth)
      ((entryBranchLevels bottom depth (decodedPathOfTrace depth t) ν).map EntryLevel.record)
      (finsetPositionMask u) := by
  have hW : 3 ≤ W := by
    by_contra! h
    have hPow : 2 ^ W ≤ 2 ^ 2 := Nat.pow_le_pow_right two_pos (by omega)
    have hDegree' := hDegree.trans_le hPow
    norm_num [stageFieldDegree] at hDegree'
  have hWord : Fits W (lagrangeWidth (bottom + depth)) := hWidth.trans_lt (twice_lt_two_pow hW)
  have h := direct_entry_levels_ready_append t ν le_rfl hWidth hWord hDegree [] (fun mask hm =>
    (show directEntryReady W (bottom + depth) [] mask from hm)) _ (finsetPositionMask_fits u)
  simpa only [List.append_nil] using h

end DesignPIR.Lib.RTwoTime
