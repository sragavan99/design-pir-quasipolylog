import DesignPIR.Lib.Summaries.TraceCode

/-! Validation of the two padded lists of child answer positions. -/

namespace DesignPIR.Lib.Summaries

open Finset

/-- Parse one-based positions into an increasing list of zero-based positions. Zero signals
padding. A subsequent nonzero slot, an out-of-range position, or an unsorted list is rejected. -/
def decodeChildSlots (width : ℕ) : List ℕ → Option (List ℕ)
  | [] => some []
  | 0 :: slots => if slots.all (· == 0) then some [] else none
  | (n + 1) :: slots => if n < width then do
      let rest ← decodeChildSlots width slots
      if rest.head?.all (fun p => decide (n < p)) then some (n :: rest) else none
    else none

private theorem all_beq_zero_eq_replicate {L : List ℕ} (h : L.all (· == 0) = true) :
    L = List.replicate L.length 0 := by
  induction L with
  | nil => rfl
  | cons n rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    exact congrArg₂ List.cons h.1 (ih h.2)

/-- An increasing in-range list followed by zero padding decodes back to the same list. -/
theorem decodeChildSlots_encode (width : ℕ) (ps : List ℕ) (hs : ps.Pairwise (· < ·))
    (hb : ∀ p ∈ ps, p < width) (padding : ℕ) :
    decodeChildSlots width (ps.map (· + 1) ++ List.replicate padding 0) = some ps := by
  induction ps with
  | nil =>
    cases padding with
    | zero => rfl
    | succ n => simp [decodeChildSlots, List.replicate_succ]
  | cons p rest ih =>
    have hs' := List.pairwise_cons.mp hs
    have hp := hb p List.mem_cons_self
    rw [List.map_cons, List.cons_append, decodeChildSlots, ite_eq_left hp,
      ih hs'.2 (fun q hq => hb q (List.mem_cons_of_mem _ hq))]
    cases rest with
    | nil => rfl
    | cons q qs =>
      have hpq := hs'.1 q List.mem_cons_self
      simp [hpq]

/-- Successful decoding characterizes precisely the increasing lists and zero padding. -/
theorem decodeChildSlots_sound {width : ℕ} {slots ps : List ℕ}
    (h : decodeChildSlots width slots = some ps) :
    ps.Pairwise (· < ·) ∧ (∀ p ∈ ps, p < width) ∧
      ∃ padding, slots = ps.map (· + 1) ++ List.replicate padding 0 := by
  induction slots generalizing ps with
  | nil =>
    simp only [decodeChildSlots, Option.some.injEq] at h
    subst ps
    exact ⟨List.Pairwise.nil, fun _ h => (List.not_mem_nil h).elim, 0, rfl⟩
  | cons slot slots ih =>
    cases slot with
    | zero =>
      by_cases hz : slots.all (· == 0) = true
      · simp only [decodeChildSlots, hz, ite_true, Option.some.injEq] at h
        subst ps
        exact ⟨List.Pairwise.nil, fun _ h => (List.not_mem_nil h).elim,
          slots.length + 1, congrArg (0 :: ·) (all_beq_zero_eq_replicate hz)⟩
      · simp [decodeChildSlots, hz] at h
    | succ p =>
      by_cases hp : p < width
      · cases hrest : decodeChildSlots width slots with
        | none => simp [decodeChildSlots, hp, hrest] at h
        | some rest =>
          obtain ⟨hs, hb, padding, he⟩ := ih hrest
          by_cases hfirst : rest.head?.all (fun q => decide (p < q)) = true
          · simp only [decodeChildSlots, hp, hrest, ite_true] at h
            change (if rest.head?.all (fun q => decide (p < q)) then some (p :: rest) else none) = some ps at h
            rw [ite_eq_left hfirst, Option.some.injEq] at h
            subst ps
            refine ⟨List.pairwise_cons.mpr ⟨?_, hs⟩, ?_, padding, ?_⟩
            · intro q hq
              cases rest with
              | nil => exact (List.not_mem_nil hq).elim
              | cons r rs =>
                have hpr : p < r := by simpa using hfirst
                rcases List.mem_cons.mp hq with rfl | hq
                · exact hpr
                · exact hpr.trans ((List.pairwise_cons.mp hs).1 q hq)
            · intro q hq
              rcases List.mem_cons.mp hq with rfl | hq
              · exact hp
              · exact hb q hq
            · rw [he, List.map_cons, List.cons_append]
          · simp [decodeChildSlots, hp, hrest, hfirst] at h
      · simp [decodeChildSlots, hp] at h

/-- The parser's fixed fields are the zero-padded positions of the trace's canonical list. -/
theorem childSetCode_encode (j : ℕ) (s : Finset (Fin (lagrangeWidth j))) (hs : s.card ≤ j) :
    childSetCode j s =
      (((s.sort (· ≤ ·)).map fun p : Fin (lagrangeWidth j) => p.val + 1) ++ List.replicate (j - s.card) 0).flatMap
        (binaryDigits (j + 1)) := by
  unfold childSetCode
  have hl : (((s.sort (· ≤ ·)).map fun p : Fin (lagrangeWidth j) => p.val + 1) ++ List.replicate (j - s.card) 0).length = j := by
    simp only [List.length_append, List.length_map, Finset.length_sort, List.length_replicate]
    omega
  rw [List.flatMap_def]
  apply congrArg List.flatten
  apply List.ext_getElem (by rw [List.length_ofFn, List.length_map, hl])
  intro i h₁ h₂
  simp only [List.getElem_ofFn, List.getElem_map]
  by_cases hi : i < s.card
  · have hsort : i < (s.sort (· ≤ ·)).length := by simpa using hi
    rw [List.getElem?_eq_getElem hsort, Option.map_some, Option.getD_some,
      List.getElem_append_left (by simpa using hi), List.getElem_map]
  · have hn : (s.sort (· ≤ ·)).length ≤ i := by simp; omega
    have hn' : ((s.sort (· ≤ ·)).map fun p : Fin (lagrangeWidth j) => p.val + 1).length ≤ i := by simpa using hn
    rw [List.getElem?_eq_none_iff.mpr hn, Option.map_none, Option.getD_none,
      List.getElem_append_right hn', List.getElem_replicate]

end DesignPIR.Lib.Summaries
