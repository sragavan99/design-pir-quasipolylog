import DesignPIR.Lib.Summaries.DecodePathModel
import DesignPIR.Lib.Summaries.ReadChildSlots

/-! Agreement of the left-to-right RAM scan with the canonical child-position parser. -/

namespace DesignPIR.Lib.Summaries

open Cslib.WordRAM

private theorem fold_positionMask (positions : List ℕ) (base : ℕ) :
    positions.foldl (fun mask p => mask ||| (1 <<< p)) base = base ||| positionMask positions := by
  induction positions generalizing base with
  | nil => simp [positionMask]
  | cons p more ih =>
    unfold positionMask
    rw [List.foldl_cons, List.foldl_cons, ih, ih]
    rw [Nat.zero_or, Nat.or_assoc]

theorem positionMask_cons (p : ℕ) (positions : List ℕ) :
    positionMask (p :: positions) = (1 <<< p) ||| positionMask positions := by
  simpa only [positionMask, List.foldl_cons, Nat.zero_or] using
    fold_positionMask positions (1 <<< p)

theorem positionMask_append (positions more : List ℕ) :
    positionMask (positions ++ more) = positionMask positions ||| positionMask more := by
  exact (List.foldl_append ..).trans (fold_positionMask more (positionMask positions))

theorem positionMask_testBit (positions : List ℕ) (i : ℕ) :
    (positionMask positions).testBit i = decide (i ∈ positions) := by
  induction positions with
  | nil => simp [positionMask]
  | cons p more ih =>
    rw [positionMask_cons, Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, ih]
    simp [eq_comm]

theorem positionMask_lt {positions : List ℕ} {width : ℕ} (h : ∀ p ∈ positions, p < width) :
    positionMask positions < 2 ^ width := by
  induction positions with
  | nil => simp [positionMask]
  | cons p more ih =>
    rw [positionMask_cons, Nat.shiftLeft_eq, one_mul]
    exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) (h p List.mem_cons_self))
      (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

private theorem checkChildSlot_invalid (bound slot : ℕ) (s : ChildSlotState) (h : s.valid = false) :
    (checkChildSlot bound slot s).valid = false := by
  unfold checkChildSlot
  split
  · exact h
  split
  · rfl
  split
  · split
    · rfl
    · exact h
  · rfl

private theorem fold_child_invalid (bound : ℕ) (slots : List ℕ) (s : ChildSlotState) (h : s.valid = false) :
    (slots.foldl (fun state slot => checkChildSlot bound slot state) s).valid = false := by
  induction slots generalizing s with
  | nil => exact h
  | cons slot rest ih => exact ih _ (checkChildSlot_invalid bound slot s h)

private theorem fold_child_sound (bound : ℕ) (slots : List ℕ) (s : ChildSlotState)
    (hv : (slots.foldl (fun state slot => checkChildSlot bound slot state) s).valid = true) :
    ∃ ps padding, slots = ps.map (· + 1) ++ List.replicate padding 0 ∧
      ps.Pairwise (· < ·) ∧ (∀ p ∈ ps, s.previous ≤ p ∧ p < bound) ∧
      (s.ended = true → ps = []) ∧
      (slots.foldl (fun state slot => checkChildSlot bound slot state) s).mask =
        s.mask ||| positionMask ps := by
  induction slots generalizing s with
  | nil => exact ⟨[], 0, rfl, List.Pairwise.nil, by simp, by simp, by simp [positionMask]⟩
  | cons slot rest ih =>
    let step := checkChildSlot bound slot s
    change (rest.foldl (fun state slot => checkChildSlot bound slot state) step).valid = true at hv
    have hs' : step.valid = true := by
      cases he : step.valid
      · rw [fold_child_invalid bound rest step he] at hv
        contradiction
      · rfl
    obtain ⟨ps, padding, he, hp, hb, hz, hm⟩ := ih step hv
    change (rest.foldl (fun state slot => checkChildSlot bound slot state) step).mask = _ at hm
    cases slot with
    | zero =>
      have hstep : step = {s with ended := true} := by simp [step, checkChildSlot]
      have hnil : ps = [] := hz (by rw [hstep])
      subst ps
      refine ⟨[], padding + 1, ?_, List.Pairwise.nil, by simp, by simp, ?_⟩
      · simp [he, List.replicate_succ]
      · simpa [positionMask, step, checkChildSlot] using hm
    | succ p =>
      have hsEnd : s.ended = false := by
        cases h : s.ended
        · rfl
        · simp [step, checkChildSlot, h] at hs'
      have hsPrev : s.previous < p + 1 := by
        by_contra! hc
        simp [step, checkChildSlot, hsEnd, not_lt.mpr hc] at hs'
      have hpBound : p + 1 ≤ bound := by
        by_contra! hc
        simp [step, checkChildSlot, hsEnd, hsPrev, hc] at hs'
      have hstep : step = {s with previous := p + 1, mask := s.mask ||| (1 <<< p)} := by
        simp [step, checkChildSlot, hsEnd, hsPrev, not_lt.mpr hpBound]
      rw [hstep] at hb
      refine ⟨p :: ps, padding, ?_, List.pairwise_cons.mpr ⟨?_, hp⟩, ?_, by simp [hsEnd], ?_⟩
      · simp only [List.map_cons, List.cons_append]
        rw [← he]
      · intro q hq
        exact (hb q hq).1
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨by omega, by omega⟩
        · exact ⟨hsPrev.le.trans (hb q hq).1, (hb q hq).2⟩
      · change (rest.foldl (fun state slot => checkChildSlot bound slot state) step).mask = _
        rw [hm, hstep, positionMask_cons, Nat.or_assoc]

private theorem fold_child_padding (bound padding : ℕ) (s : ChildSlotState) :
    let r := (List.replicate padding 0).foldl (fun state slot => checkChildSlot bound slot state) s
    r.valid = s.valid ∧ r.mask = s.mask := by
  induction padding generalizing s with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih => simpa [List.replicate_succ, checkChildSlot] using ih {s with ended := true}

private theorem fold_child_complete (bound : ℕ) (ps : List ℕ) (s : ChildSlotState)
    (hp : ps.Pairwise (· < ·)) (hb : ∀ p ∈ ps, s.previous ≤ p ∧ p < bound)
    (hz : s.ended = false) (padding : ℕ) :
    let result := (ps.map (· + 1) ++ List.replicate padding 0).foldl
      (fun state slot => checkChildSlot bound slot state) s
    result.valid = s.valid ∧ result.mask = s.mask ||| positionMask ps := by
  induction ps generalizing s with
  | nil => simpa [positionMask] using fold_child_padding bound padding s
  | cons p more ih =>
    have hpair := List.pairwise_cons.mp hp
    have hpb := hb p List.mem_cons_self
    have hstep : checkChildSlot bound (p + 1) s =
        {s with previous := p + 1, mask := s.mask ||| (1 <<< p)} := by
      simp [checkChildSlot, hz, show s.previous < p + 1 by omega, show ¬ bound < p + 1 by omega]
    rw [List.map_cons, List.cons_append, List.foldl_cons, hstep]
    have he := ih {s with previous := p + 1, mask := s.mask ||| (1 <<< p)} hpair.2
      (fun q hq => ⟨hpair.1 q hq, (hb q (List.mem_cons_of_mem _ hq)).2⟩) hz
    simpa [positionMask_cons, Nat.or_assoc] using he

/-- The packed scan is the left fold of the same checked field update. -/
theorem readChildState_eq_fold (W base start width bound : ℕ) (mem : ℕ → ℕ) (count : ℕ) :
    readChildState W base start width bound mem count =
      (List.ofFn fun i : Fin count => readField W base (start + i.val * width) width mem).foldl
        (fun state slot => checkChildSlot bound slot state) ⟨true, false, 0, 0⟩ := by
  induction count with
  | zero => rfl
  | succ n ih =>
    rw [readChildState, List.ofFn_succ_last, List.foldl_append]
    simp only [Fin.val_castSucc, Fin.val_last, List.foldl_cons, List.foldl_nil, ih]

/-- Acceptance and the mask returned by the packed scan agree with the child-position parser
for an arbitrary candidate field sequence. -/
theorem readChildState_agrees (W base start width bound count : ℕ) (mem : ℕ → ℕ) :
    let fields := List.ofFn fun i : Fin count => readField W base (start + i.val * width) width mem
    let parsed := decodeChildSlots bound fields
    let result := readChildState W base start width bound mem count
    result.valid = parsed.isSome ∧
      ∀ ps, parsed = some ps → result.mask = positionMask ps := by
  let fields := List.ofFn fun i : Fin count => readField W base (start + i.val * width) width mem
  let s : ChildSlotState := ⟨true, false, 0, 0⟩
  rw [readChildState_eq_fold]
  change (fields.foldl (fun state slot => checkChildSlot bound slot state) s).valid =
      (decodeChildSlots bound fields).isSome ∧
    ∀ ps, decodeChildSlots bound fields = some ps →
      (fields.foldl (fun state slot => checkChildSlot bound slot state) s).mask = positionMask ps
  cases h : decodeChildSlots bound fields with
  | none =>
    refine ⟨?_, by simp⟩
    cases he : (fields.foldl (fun state slot => checkChildSlot bound slot state) s).valid
    · rfl
    · obtain ⟨ps, p, hfields, hs, hb, _, _⟩ := fold_child_sound bound fields s he
      rw [hfields, decodeChildSlots_encode bound ps hs (fun q hq => (hb q hq).2) p] at h
      contradiction
  | some ps =>
    obtain ⟨hp, hb, pad, he⟩ := decodeChildSlots_sound h
    have hf := fold_child_complete bound ps s hp (fun p hm => ⟨Nat.zero_le _, hb p hm⟩) rfl pad
    rw [he]
    simpa [s] using hf

end DesignPIR.Lib.Summaries
