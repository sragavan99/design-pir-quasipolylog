import DesignPIR.Lib.TreeServers.FixedLookup
import DesignPIR.Lib.TwoBuild.Summary
import DesignPIR.Lib.TwoBuild.Ranking
import DesignPIR.Lib.TreeServers.SharedEncoding

/-! Decode one terminal-summary bit using the frozen capped-table order. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM Finset

private noncomputable def terminalSummarySlotEquiv {Alphabet : Type} [Fintype Alphabet] (j : ℕ)
    (letter : Alphabet ≃ Fin (Fintype.card Alphabet)) :
    TableCoordinate Alphabet (lagrangeQueryDictionary j) × Fin (stageFieldDegree j) ≃
      Fin (Fintype.card (TableCoordinate Alphabet (lagrangeQueryDictionary j)) * stageFieldDegree j) :=
  (Equiv.prodCongr (TwoBuild.tableCoord (lagrangeQueryDictionary j) letter) (Equiv.refl _)).trans
    finProdFinEquiv

/-- Interpret a summary ordinal as a field coordinate, or as a padding bit. -/
noncomputable def terminalSummarySlot {Alphabet : Type} [Fintype Alphabet] (j : ℕ)
    (letter : Alphabet ≃ Fin (Fintype.card Alphabet)) (ordinal : ℕ) :
    Option (TableCoordinate Alphabet (lagrangeQueryDictionary j) × Fin (stageFieldDegree j)) :=
  if h : ordinal < Fintype.card (TableCoordinate Alphabet (lagrangeQueryDictionary j)) *
      stageFieldDegree j then
    some ((terminalSummarySlotEquiv j letter).symm ⟨ordinal, h⟩)
  else none

/-- The decoder is the exact inverse on the occupied part of the frozen summary layout. -/
theorem terminal_summary_slot_some_iff {Alphabet : Type} [Fintype Alphabet] {j : ℕ}
    (letter : Alphabet ≃ Fin (Fintype.card Alphabet)) (hCard : 1 ≤ Fintype.card Alphabet)
    (b : Fin (summaryLength j (Fintype.card Alphabet)))
    (c : TableCoordinate Alphabet (lagrangeQueryDictionary j) × Fin (stageFieldDegree j)) :
    terminalSummarySlot j letter b.val = some c ↔ TwoBuild.summaryLayout j letter hCard c = b := by
  have hLayout (p : TableCoordinate Alphabet (lagrangeQueryDictionary j) × Fin (stageFieldDegree j)) :
      (TwoBuild.summaryLayout j letter hCard p).val = (terminalSummarySlotEquiv j letter p).val := rfl
  constructor
  · intro h
    unfold terminalSummarySlot at h
    split at h
    · have hp := Option.some.inj h
      apply Fin.ext
      rw [← hp, hLayout, Equiv.apply_symm_apply]
    · cases h
  · intro h
    rw [← h, hLayout]
    unfold terminalSummarySlot
    rw [dite_eq_left (terminalSummarySlotEquiv j letter c).isLt]
    simp

/-- The decoder reports padding exactly outside the range of the frozen layout. -/
theorem terminal_summary_slot_none_iff {Alphabet : Type} [Fintype Alphabet] {j : ℕ}
    (letter : Alphabet ≃ Fin (Fintype.card Alphabet)) (hCard : 1 ≤ Fintype.card Alphabet)
    (b : Fin (summaryLength j (Fintype.card Alphabet))) :
    terminalSummarySlot j letter b.val = none ↔ b ∉ Set.range (TwoBuild.summaryLayout j letter hCard) := by
  constructor
  · rintro hNone ⟨p, hp⟩
    rw [(terminal_summary_slot_some_iff letter hCard b p).2 hp] at hNone
    cases hNone
  · intro hOut
    cases hSlot : terminalSummarySlot j letter b.val with
    | none => rfl
    | some p => exact False.elim (hOut ⟨p, (terminal_summary_slot_some_iff letter hCard b p).1 hSlot⟩)

/-- Place selected letters at their original terminal positions and zero-fill all other fields. -/
def terminalSummaryDenseLetters {Alphabet : Type} [Fintype Alphabet] {j : ℕ}
    (letter : Alphabet ≃ Fin (Fintype.card Alphabet))
    (c : TableCoordinate Alphabet (lagrangeQueryDictionary j)) : ℕ :=
  ∑ i : Fin (lagrangeWidth j), if hi : i ∈ c.1.val then
    (letter (c.2 ⟨i, hi⟩)).val * Fintype.card Alphabet ^ i.val
  else 0

/-- The dense form uses the same numeric record packing as terminal completion. -/
theorem terminal_summary_dense_letters_eq_record_code {Alphabet : Type} [Fintype Alphabet]
    {j m : ℕ} (letter : Alphabet ≃ Fin (2 ^ m))
    (c : TableCoordinate Alphabet (lagrangeQueryDictionary j)) :
    let hCard : Fintype.card Alphabet = 2 ^ m := (Fintype.card_congr letter).trans (Fintype.card_fin _)
    terminalSummaryDenseLetters (letter.trans (finCongr hCard.symm)) c =
      (recordCode letter (fun i => if hi : i ∈ c.1.val then c.2 ⟨i, hi⟩
        else letter.symm ⟨0, Nat.two_pow_pos _⟩)).val := by
  dsimp only
  rw [terminalSummaryDenseLetters, record_code_val]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ c.1.val
  · simp [hi, pow_mul, (Fintype.card_congr letter).trans (Fintype.card_fin _)]
  · simp [hi]

structure TerminalSummarySlotWords where
  occupied : ℕ
  mask : ℕ
  letters : ℕ
  fieldBit : ℕ
  denseLetters : ℕ

/-- Occupied slots encode a terminal mask, ordered selected letters and field-bit
ordinal, together with the zero-filled terminal word. Padding yields zero words. -/
noncomputable def terminalSummarySlotWords {Alphabet : Type} [Fintype Alphabet] (j : ℕ)
    (letter : Alphabet ≃ Fin (Fintype.card Alphabet)) (ordinal : ℕ) : TerminalSummarySlotWords :=
  match terminalSummarySlot j letter ordinal with
  | none => ⟨0, 0, 0, 0, 0⟩
  | some (c, i) =>
      ⟨1, recordPositionMask c.1.val, (TwoBuild.wordCode letter c.1.val c.2).val,
        i.val, terminalSummaryDenseLetters letter c⟩

/-- The five words at an occupied layout bit. -/
theorem terminal_summary_slot_words_at_layout {Alphabet : Type} [Fintype Alphabet] {j : ℕ}
    (letter : Alphabet ≃ Fin (Fintype.card Alphabet)) (hCard : 1 ≤ Fintype.card Alphabet)
    (c : TableCoordinate Alphabet (lagrangeQueryDictionary j)) (i : Fin (stageFieldDegree j)) :
    terminalSummarySlotWords j letter (TwoBuild.summaryLayout j letter hCard (c, i)).val =
      ⟨1, recordPositionMask c.1.val, (TwoBuild.wordCode letter c.1.val c.2).val,
        i.val, terminalSummaryDenseLetters letter c⟩ := by
  unfold terminalSummarySlotWords
  rw [(terminal_summary_slot_some_iff letter hCard _ (c, i)).2 rfl]

/-- All five output words vanish at an unused layout bit. -/
theorem terminal_summary_slot_words_at_padding {Alphabet : Type} [Fintype Alphabet] {j : ℕ}
    (letter : Alphabet ≃ Fin (Fintype.card Alphabet)) (hCard : 1 ≤ Fintype.card Alphabet)
    (b : Fin (summaryLength j (Fintype.card Alphabet)))
    (hOut : b ∉ Set.range (TwoBuild.summaryLayout j letter hCard)) :
    terminalSummarySlotWords j letter b.val = ⟨0, 0, 0, 0, 0⟩ := by
  unfold terminalSummarySlotWords
  rw [(terminal_summary_slot_none_iff letter hCard b).2 hOut]

/-- Register 0 holds the bit ordinal. Registers 2–6 return the occupied flag,
terminal mask, packed letters, field-basis ordinal and dense terminal word. Register 1 is scratch. -/
noncomputable def terminalSummarySlotCode {Alphabet : Type} [Fintype Alphabet] (j : ℕ)
    (letter : Alphabet ≃ Fin (Fintype.card Alphabet)) (depth : ℕ) : Code Basis.standard 7 :=
  let words := terminalSummarySlotWords j letter
  .seq (fixedLookupCode 0 1 2 (fun i => (words i).occupied) depth) <|
  .seq (fixedLookupCode 0 1 3 (fun i => (words i).mask) depth) <|
  .seq (fixedLookupCode 0 1 4 (fun i => (words i).letters) depth) <|
  .seq (fixedLookupCode 0 1 5 (fun i => (words i).fieldBit) depth)
    (fixedLookupCode 0 1 6 (fun i => (words i).denseLetters) depth)

/-- The leaf program is fixed by the cutoff, alphabet width and lookup depth. -/
noncomputable def canonicalTerminalSummarySlotCode (j m depth : ℕ) : Code Basis.standard 7 :=
  terminalSummarySlotCode j (finCongr (Fintype.card_fin (2 ^ m)).symm) depth

/-- The fixed numeric alphabet orders occupied slots the same way as any typed
leaf alphabet with the given letter codes. -/
theorem terminal_summary_slot_numeric_at_layout {Alphabet : Type} [Fintype Alphabet] {j m : ℕ}
    (letter : Alphabet ≃ Fin (2 ^ m))
    (c : TableCoordinate Alphabet (lagrangeQueryDictionary j)) (i : Fin (stageFieldDegree j)) :
    let hCard : Fintype.card Alphabet = 2 ^ m := (Fintype.card_congr letter).trans (Fintype.card_fin _)
    let hPos : 1 ≤ Fintype.card Alphabet := hCard.symm ▸ Nat.one_le_two_pow
    let typed := letter.trans (finCongr hCard.symm)
    let numeric := finCongr (Fintype.card_fin (2 ^ m)).symm
    terminalSummarySlot j numeric (TwoBuild.summaryLayout j typed hPos (c, i)).val =
      some (⟨c.1, fun p => letter (c.2 p)⟩, i) := by
  dsimp only
  let hCard : Fintype.card Alphabet = 2 ^ m := (Fintype.card_congr letter).trans (Fintype.card_fin _)
  let hPos : 1 ≤ Fintype.card Alphabet := hCard.symm ▸ Nat.one_le_two_pow
  let hNum : 1 ≤ Fintype.card (Fin (2 ^ m)) := (Fintype.card_fin _).symm ▸ Nat.one_le_two_pow
  let typed := letter.trans (finCongr hCard.symm)
  let numeric := finCongr (Fintype.card_fin (2 ^ m)).symm
  let cc : TableCoordinate (Fin (2 ^ m)) (lagrangeQueryDictionary j) :=
    ⟨c.1, fun p => letter (c.2 p)⟩
  let b := TwoBuild.summaryLayout j numeric hNum (cc, i)
  have hVal : (TwoBuild.summaryLayout j typed hPos (c, i)).val = b.val := by
    simp only [b, TwoBuild.summaryLayout_val, TwoBuild.tableCoord_val_eq_sum, TwoBuild.wordCode_val,
      typed, numeric, cc, Equiv.trans_apply, finCongr_apply, Fin.val_cast, hCard, Fintype.card_fin]
  change terminalSummarySlot j numeric (TwoBuild.summaryLayout j typed hPos (c, i)).val = some (cc, i)
  rw [hVal]
  exact (terminal_summary_slot_some_iff numeric hNum b (cc, i)).2 rfl

/-- The bounded decision lookups return the typed slot words and preserve memory. -/
theorem terminal_summary_slot_execBounded {Alphabet : Type} [Fintype Alphabet] {j W L depth : ℕ}
    (letter : Alphabet ≃ Fin (Fintype.card Alphabet))
    (ordinal : Fin (summaryLength j (Fintype.card Alphabet))) {x : Data 7}
    (hOrdinal : x.regs 0 = ordinal.val) (hRange : ordinal.val < 2 ^ depth)
    (hDepth : Fits W (2 ^ depth))
    (hMask : Fits W (terminalSummarySlotWords j letter ordinal.val).mask)
    (hLetters : Fits W (terminalSummarySlotWords j letter ordinal.val).letters)
    (hFieldBit : Fits W (terminalSummarySlotWords j letter ordinal.val).fieldBit)
    (hDense : Fits W (terminalSummarySlotWords j letter ordinal.val).denseLetters) :
    ∃ y, ExecBounded W L (terminalSummarySlotCode j letter depth) x y (15 * depth + 5) ∧
      y.regs 0 = ordinal.val ∧
      y.regs 2 = (terminalSummarySlotWords j letter ordinal.val).occupied ∧
      y.regs 3 = (terminalSummarySlotWords j letter ordinal.val).mask ∧
      y.regs 4 = (terminalSummarySlotWords j letter ordinal.val).letters ∧
      y.regs 5 = (terminalSummarySlotWords j letter ordinal.val).fieldBit ∧
      y.regs 6 = (terminalSummarySlotWords j letter ordinal.val).denseLetters ∧ y.mem = x.mem := by
  let words := terminalSummarySlotWords j letter
  let occupied := fun i => (words i).occupied
  let mask := fun i => (words i).mask
  let letters := fun i => (words i).letters
  let fieldBit := fun i => (words i).fieldBit
  let dense := fun i => (words i).denseLetters
  have hFlag : Fits W (occupied ordinal.val) := by
    apply hDepth.of_le
    unfold occupied words terminalSummarySlotWords
    split <;> simp [Nat.one_le_two_pow]
  obtain ⟨a, ha, ha2, haMem⟩ := fixed_lookup_code_execBounded (L := L)
    (key := 0) (scratch := 1) (result := 2) (by decide) occupied depth hOrdinal hRange hDepth hFlag
  have ha0 := (ha.regs_eq (fixedLookupCode_preserves (by decide) (by decide) occupied depth)).trans hOrdinal
  obtain ⟨b, hb, hb3, hbMem⟩ := fixed_lookup_code_execBounded (L := L)
    (key := 0) (scratch := 1) (result := 3) (by decide) mask depth ha0 hRange hDepth hMask
  have hb0 := (hb.regs_eq (fixedLookupCode_preserves (by decide) (by decide) mask depth)).trans ha0
  obtain ⟨c, hc, hc4, hcMem⟩ := fixed_lookup_code_execBounded (L := L)
    (key := 0) (scratch := 1) (result := 4) (by decide) letters depth hb0 hRange hDepth hLetters
  have hc0 := (hc.regs_eq (fixedLookupCode_preserves (by decide) (by decide) letters depth)).trans hb0
  obtain ⟨d, hd, hd5, hdMem⟩ := fixed_lookup_code_execBounded (L := L)
    (key := 0) (scratch := 1) (result := 5) (by decide) fieldBit depth hc0 hRange hDepth hFieldBit
  have hd0 := (hd.regs_eq (fixedLookupCode_preserves (by decide) (by decide) fieldBit depth)).trans hc0
  obtain ⟨y, hy, hy6, hyMem⟩ := fixed_lookup_code_execBounded (L := L)
    (key := 0) (scratch := 1) (result := 6) (by decide) dense depth hd0 hRange hDepth hDense
  have hbKeep (i : Fin 7) (hs : 1 ≠ i) (hr : 3 ≠ i) : b.regs i = a.regs i :=
    hb.regs_eq (fixedLookupCode_preserves hs hr mask depth)
  have hcKeep (i : Fin 7) (hs : 1 ≠ i) (hr : 4 ≠ i) : c.regs i = b.regs i :=
    hc.regs_eq (fixedLookupCode_preserves hs hr letters depth)
  have hdKeep (i : Fin 7) (hs : 1 ≠ i) (hr : 5 ≠ i) : d.regs i = c.regs i :=
    hd.regs_eq (fixedLookupCode_preserves hs hr fieldBit depth)
  have hyKeep (i : Fin 7) (hs : 1 ≠ i) (hr : 6 ≠ i) : y.regs i = d.regs i :=
    hy.regs_eq (fixedLookupCode_preserves hs hr dense depth)
  have hyToC (i : Fin 7) (hs : 1 ≠ i) (hd : 5 ≠ i) (hy : 6 ≠ i) : y.regs i = c.regs i :=
    (hyKeep i hs hy).trans (hdKeep i hs hd)
  exact ⟨y, (ha.seq (hb.seq (hc.seq (hd.seq hy)))).mono (by omega),
    (hyKeep 0 (by decide) (by decide)).trans hd0,
    (hyToC 2 (by decide) (by decide) (by decide)).trans
      ((hcKeep 2 (by decide) (by decide)).trans ((hbKeep 2 (by decide) (by decide)).trans ha2)),
    (hyToC 3 (by decide) (by decide) (by decide)).trans ((hcKeep 3 (by decide) (by decide)).trans hb3),
    (hyToC 4 (by decide) (by decide) (by decide)).trans hc4,
    (hyKeep 5 (by decide) (by decide)).trans hd5, hy6,
    hyMem.trans (hdMem.trans (hcMem.trans (hbMem.trans haMem)))⟩

end DesignPIR.Lib.TreeServers
