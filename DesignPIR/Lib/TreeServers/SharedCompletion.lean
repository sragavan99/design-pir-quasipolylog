import DesignPIR.Lib.TreeServers.TerminalCompletion
import DesignPIR.Lib.TreeServers.CanonicalDecodingWeights

/-! Complete the decoded shared letters to the packed record for an answer row. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM RamKit Tables

/-- Extend the shared letters with the letter whose encoding is zero. -/
def sharedCompletionRecord {Alphabet : Type} {width m : ℕ} (letter : Alphabet ≃ Fin (2 ^ m))
    (s : Finset (Fin width)) (γ : s → Alphabet) (i : Fin width) : Alphabet :=
  if hi : i ∈ s then γ ⟨i, hi⟩ else letter.symm ⟨0, Nat.two_pow_pos m⟩

theorem shared_completion_record_shared {Alphabet : Type} {width m : ℕ}
    (letter : Alphabet ≃ Fin (2 ^ m)) (s : Finset (Fin width)) (γ : s → Alphabet) :
    (fun i : s => sharedCompletionRecord letter s γ i) = γ := by
  funext i
  simp [sharedCompletionRecord, i.property]

private theorem mem_shared_assignments {mask shared m width : ℕ} {q : ℕ × ℕ} :
    q ∈ sharedAssignments mask shared m width ↔
      ∃ i < width, mask.testBit i = true ∧
        (i, recordDigit shared m (sharedRank mask i)) = q := by
  simp only [sharedAssignments, List.mem_map, List.mem_filter, List.mem_range, and_assoc]

private theorem region_assignments_zero_count (positions : ℕ → ℕ) (terminal mask shared m width : ℕ) :
    regionAssignments positions terminal mask shared m 0 width = sharedAssignments mask shared m width := by
  simp [regionAssignments, terminalAssignments]

/-- The OR of the shifted shared pairs encodes the full record, including the zero
codes at positions outside the shared set. -/
theorem shared_completion_record_code {Alphabet : Type} {width m : ℕ}
    (letter : Alphabet ≃ Fin (2 ^ m)) (s : Finset (Fin width)) (γ : s → Alphabet) :
    (recordCode letter (sharedCompletionRecord letter s γ)).val =
      packedAssignmentWord m (sharedAssignments (recordPositionMask s) (packedSharedCode letter s γ).val m width) := by
  let mask := recordPositionMask s
  let shared := (packedSharedCode letter s γ).val
  let pairs := sharedAssignments mask shared m width
  let packed := packedAssignmentWord m pairs
  have hFits : Fits (m * width) packed := by
    change Fits (m * width) (packedAssignmentWord m (sharedAssignments mask shared m width))
    rw [← region_assignments_zero_count (fun _ => 0) 0]
    exact terminal_completion_word_fits _ (fun _ hi => (Nat.not_lt_zero _ hi).elim) le_rfl
  let z := (recordCode (w := width) letter).symm ⟨packed, hFits⟩
  have hzCode : (recordCode letter z).val = packed :=
    congrArg Fin.val ((recordCode (w := width) letter).apply_symm_apply _)
  have hDigitBounds (q : ℕ × ℕ) (hq : q ∈ pairs) : q.2 < 2 ^ m := by
    obtain ⟨i, _, _, rfl⟩ := mem_shared_assignments.mp hq
    exact record_digit_lt ..
  have hz : z = sharedCompletionRecord letter s γ := by
    funext i
    apply letter.injective
    apply Fin.ext
    rw [← record_digit_code letter z i, hzCode]
    by_cases hi : i ∈ s
    · let selected : s := ⟨i, hi⟩
      have hLetter : recordDigit shared m (sharedRank mask i.val) = (letter (γ selected)).val := by
        change recordDigit (packedSharedCode letter s γ).val m
          (sharedRank (recordPositionMask s) selected.val.val) = _
        rw [shared_rank_position_mask, packedSharedCode, record_digit_code]
        simp
      have hMem : (i.val, (letter (γ selected)).val) ∈ pairs :=
        mem_shared_assignments.mpr ⟨i.val, i.isLt, (record_position_mask_testBit s i).2 hi,
          congrArg (Prod.mk i.val) hLetter⟩
      rw [sharedCompletionRecord, dite_eq_left hi]
      apply packed_assignment_digit pairs hDigitBounds hMem
      intro q hq hqpos
      obtain ⟨k, _, _, rfl⟩ := mem_shared_assignments.mp hq
      change k = i.val at hqpos
      rw [hqpos]
      exact hLetter
    · have hAbsent (q : ℕ × ℕ) (hq : q ∈ pairs) : q.1 ≠ i.val := by
        obtain ⟨k, _, hBit, rfl⟩ := mem_shared_assignments.mp hq
        intro he
        change k = i.val at he
        rw [he] at hBit
        exact hi ((record_position_mask_testBit s i).1 hBit)
      have hZero : recordDigit (packedAssignmentWord m ((i.val, 0) :: pairs)) m i.val = 0 := by
        refine packed_assignment_digit _ ?_ List.mem_cons_self ?_
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact Nat.two_pow_pos _
          · exact hDigitBounds q hq
        · intro q hq hqpos
          rcases List.mem_cons.mp hq with rfl | hq
          · rfl
          · exact (hAbsent q hq hqpos).elim
      rw [sharedCompletionRecord, dite_eq_right hi, Equiv.apply_symm_apply]
      simpa [packedAssignmentWord, packed] using hZero
  rw [← hz]
  exact hzCode

/-- The completed record supplies the letters of the answer coordinate when it is
viewed as a coordinate in the larger query dictionary. -/
theorem shared_completion_answer_compatible {Alphabet : Type} {j jStar m : ℕ}
    (letter : Alphabet ≃ Fin (2 ^ m)) {labels : TruncationLabels j jStar}
    (h : labels.Valid) (p : TabulationPair Alphabet labels) :
    let c := answerTableInQuery (tabulationCoordinate h p)
    (fun i : c.1.val => sharedCompletionRecord letter (labels.path p.1).sharedPositions p.2 i) = c.2 := by
  dsimp only
  funext i
  change sharedCompletionRecord letter (labels.path p.1).sharedPositions p.2 i.val =
    p.2 ⟨i.val, (h.path_valid p.1).answer_subset i.property⟩
  exact congrFun (shared_completion_record_shared letter (labels.path p.1).sharedPositions p.2)
    ⟨i.val, (h.path_valid p.1).answer_subset i.property⟩

/-- With zero terminal count, the existing assignment and packing code produces the
full shared completion in register 21 and preserves the input registers. -/
theorem shared_completion_execBounded {Alphabet : Type} {W L base geom width m : ℕ}
    (letter : Alphabet ≃ Fin (2 ^ m)) (s : Finset (Fin width)) (γ : s → Alphabet) {x : Data 27}
    (hW : 0 < W) (hGeom : geom ≤ L) (hPairs : base + 2 * width ≤ L)
    (call : RegionAssignmentsCall W base geom 0 width m 0 (recordPositionMask s)
      (packedSharedCode letter s γ).val (fun _ => 0) (x.comap (Fin.castAdd 9))) :
    ∃ y, ExecBounded W L terminalCompletionCode x y (regionAssignmentsTime 0 width + 10 * width + 8) ∧
      y.regs 21 = (recordCode letter (sharedCompletionRecord letter s γ)).val ∧
      (∀ i : Fin 8, y.regs (i.castAdd 19) = x.regs (i.castAdd 19)) ∧
      FrameWords x y base (2 * width) := by
  obtain ⟨y, hy, hyCode, hyPairs, hyRegs⟩ :=
    terminal_completion_code_execBounded hW call (by simpa using hGeom) (by simpa using hPairs)
      (fun _ hi => (Nat.not_lt_zero _ hi).elim)
  rw [region_assignments_zero_count] at hyCode hyPairs
  refine ⟨y, by simpa only [Nat.zero_add] using hy, hyCode.trans (shared_completion_record_code letter s γ).symm,
    hyRegs, ?_⟩
  intro a ha
  apply hyPairs.frame
  exact ha.imp id (fun h => (Nat.add_le_add_left (Nat.mul_le_mul_left 2
    (by rw [shared_assignments_length]; exact shared_rank_le _ _)) base).trans h)

end DesignPIR.Lib.TreeServers
