import DesignPIR.Lib.SummariesAlt.EntryLevels
import DesignPIR.Lib.SummariesAlt.TraceDecodeAgreement
import DesignPIR.Lib.Summaries.RotateMask
import DesignPIR.Lib.Summaries.ReadNodePrefix

/-! # Word bounds for generating the entry instruction stream -/

namespace DesignPIR.Lib.SummariesAlt

open Cslib.WordRAM DesignPIR.Lib.Summaries

/-- Array view of a six-word branch descriptor. -/
def EntryLevel.record (row : EntryLevel) : Fin 6 → ℕ :=
  ![row.tag, row.argA, row.argB, row.degree, row.modulus, row.point]

/-- The generator can follow each child and lowering choice without overflowing a word. -/
def entryGeneratorReadyFor (bits : ℕ → List ℕ) (W top : ℕ) : List (Fin 6 → ℕ) → ℕ → Prop
  | [], mask => Fits W mask
  | row :: tail, mask =>
    if row 0 = 0 then entryGeneratorReadyFor bits W top tail mask
    else if row 0 = 1 then
      row 1 < W ∧ mask < 2 ^ row 1 ∧ row 2 ≤ row 1 ∧
        entryGeneratorReadyFor bits W top tail (rotateMask (row 1) mask (row 2)) ∧ Fits W (row 3 + 4)
    else
      row 1 < 2 ^ (lagrangeWidth top) ∧ Fits W mask ∧ entryGeneratorReadyFor bits W top tail mask ∧
        ∀ i ∈ bits (row 1), entryGeneratorReadyFor bits W top tail (mask ||| (1 <<< i))

private theorem entry_width_mono {a b : ℕ} (h : a ≤ b) : lagrangeWidth a ≤ lagrangeWidth b := by
  unfold lagrangeWidth
  exact Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (by omega)) 1

private theorem entry_lowering_ready {bits : ℕ → List ℕ}
    (hbits : ∀ word i, i ∈ bits word → word.testBit i = true)
    {W top j : ℕ} (hStage : j + 1 ≤ top) (hWidth : lagrangeWidth top < W)
    (rows : List DecodedLowering) (hRows : ∀ row ∈ rows, row.current < 2 ^ lagrangeWidth (j + 1))
    (suffix : List (Fin 6 → ℕ))
    (hTail : ∀ mask < 2 ^ lagrangeWidth (j + 1), entryGeneratorReadyFor bits W top suffix mask) :
    ∀ mask < 2 ^ lagrangeWidth (j + 1),
      entryGeneratorReadyFor bits W top ((rows.map fun row => (entryLoweringLevel j row).record) ++ suffix) mask := by
  induction rows with
  | nil => exact hTail
  | cons row rows ih =>
    intro mask hmask
    have hRow := hRows row (List.mem_cons_self ..)
    have hRest := ih (fun a ha => hRows a (List.mem_cons_of_mem _ ha))
    cases hKeep : row.keep
    · have hReady := hRest mask hmask
      simp only [List.map_cons, List.cons_append, entryLoweringLevel, hKeep, Bool.false_eq_true, ite_false,
        entryGeneratorReadyFor, EntryLevel.record, Matrix.cons_val_zero, Matrix.cons_val_one,
        Nat.reduceEqDiff]
      refine ⟨hRow.trans_le (Nat.pow_le_pow_right two_pos (entry_width_mono hStage)),
        hmask.trans_le (Nat.pow_le_pow_right two_pos ((entry_width_mono hStage).trans hWidth.le)), hReady, ?_⟩
      intro i hi
      have hI : i < lagrangeWidth (j + 1) := by
        by_contra! hI
        have he := hbits row.current i hi
        rw [Nat.testBit_eq_false_of_lt (hRow.trans_le (Nat.pow_le_pow_right two_pos hI))] at he
        contradiction
      apply hRest
      apply Nat.or_lt_two_pow hmask
      rw [Nat.shiftLeft_eq, one_mul]
      exact Nat.pow_lt_pow_right (by decide) hI
    · simpa only [List.map_cons, List.cons_append, entryLoweringLevel, hKeep, ite_true,
        entryGeneratorReadyFor, EntryLevel.record, Matrix.cons_val_zero] using hRest mask hmask

private theorem decoded_lowering_current_fits {j : ℕ} (stage : TruncationStage j)
    (ρ : Fin stage.childLabels.count) (r : DecodedLowering) (hr : r ∈ (decodedNodeOfTrace stage ρ).lowerings) :
    r.current < 2 ^ lagrangeWidth (j + 1) := by
  unfold decodedNodeOfTrace at hr
  rcases stage.childTrace.label ρ with ⟨β, i, left, right⟩
  dsimp only at hr
  rcases List.mem_ofFn.mp hr with ⟨k, rfl⟩
  unfold decodedLoweringOfTrace
  split <;> exact finsetPositionMask_fits _

private theorem entryBranchLevels_ready_append {bits : ℕ → List ℕ}
    (hbits : ∀ word i, i ∈ bits word → word.testBit i = true)
    {W top bottom depth : ℕ} {stages : TruncationStages bottom depth}
    (t : TruncationTrace bottom depth stages) (ν : Fin (2 ^ depth))
    (hStage : bottom + depth ≤ top) (hWidth : lagrangeWidth top < W)
    (hDegree : Fits W (stageFieldDegree top))
    (suffix : List (Fin 6 → ℕ))
    (hSuffix : ∀ mask < 2 ^ lagrangeWidth (bottom + depth), entryGeneratorReadyFor bits W top suffix mask)
    (mask : ℕ) (hMask : mask < 2 ^ lagrangeWidth bottom) :
    entryGeneratorReadyFor bits W top (((entryBranchLevels bottom depth (decodedPathOfTrace depth t) ν).map EntryLevel.record) ++ suffix) mask := by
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
    have hLevels : ∀ word < 2 ^ lagrangeWidth (j + 1), entryGeneratorReadyFor bits W top levels word := by
      unfold levels
      rw [List.map_map]
      exact entry_lowering_ready hbits hNext hWidth row.lowerings (decoded_lowering_current_fits stage ρ) suffix hSuffix
    let next := (entryChildLevel j row branch.1).record :: levels
    have hNextReady (word : ℕ) (hword : word < 2 ^ lagrangeWidth j) :
        entryGeneratorReadyFor bits W top next word := by
      have hword' := hword.trans_le (Nat.pow_le_pow_right two_pos (entry_width_mono (Nat.le_succ j)))
      have hWidth' := (entry_width_mono hNext).trans_lt hWidth
      have hRot := hLevels _ (rotateMask_lt hword' hShift)
      exact ⟨hWidth', hword', hShift, hRot, hDegree'⟩
    have hRecurse := fun (child : TruncationTrace bottom d prev) =>
      ih child branch.2 (by omega) next hNextReady mask hMask
    simp only [decodedPathOfTrace, entryBranchLevels, List.map_append, List.append_assoc, List.map_cons]
    change entryGeneratorReadyFor bits W top
      ((entryBranchLevels bottom d (if branch.1 then decodedPathOfTrace d right else decodedPathOfTrace d left) branch.2
        |>.map EntryLevel.record) ++ next) mask
    split <;> apply hRecurse

/-- A descriptor stream from a frozen trace meets the generator's word bounds, including
each rotated mask and each choice of an additional ambient position. -/
theorem entryGeneratorReadyFor_of_trace {bits : ℕ → List ℕ}
    (hbits : ∀ word i, i ∈ bits word → word.testBit i = true)
    {W bottom depth : ℕ} {stages : TruncationStages bottom depth}
    (t : TruncationTrace bottom depth stages) (ν : Fin (2 ^ depth))
    (u : Finset (Fin (lagrangeWidth bottom)))
    (hWidth : lagrangeWidth (bottom + depth) < W) (hDegree : Fits W (stageFieldDegree (bottom + depth))) :
    entryGeneratorReadyFor bits W (bottom + depth)
      ((entryBranchLevels bottom depth (decodedPathOfTrace depth t) ν).map EntryLevel.record)
      (finsetPositionMask u) := by
  have h := entryBranchLevels_ready_append hbits t ν le_rfl hWidth hDegree [] (fun mask hm =>
    hm.trans_le (Nat.pow_le_pow_right two_pos hWidth.le)) _ (finsetPositionMask_fits u)
  simpa only [List.append_nil] using h

end DesignPIR.Lib.SummariesAlt
