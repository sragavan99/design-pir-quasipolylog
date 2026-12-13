import DesignPIR.Lib.TwoClient.TraversalSteps

/-! A visitor processes one selected bit from each table of a capped dictionary. -/

namespace DesignPIR.Lib.TwoClient

open Cslib.WordRAM

/-- The logical shape of an invocation of the table traversal. -/
structure TraversalContext where
  width : ℕ
  cap : ℕ
  base : ℕ
  target : ℕ

namespace TraversalContext

/-- The bit boundary at which the traversal stops. -/
def length (c : TraversalContext) : ℕ := tableLength c.width c.cap

/-- The number of times that the visitor is called. -/
def setCount (c : TraversalContext) : ℕ := TreeClient.maskLength c.width (1 * c.cap)

noncomputable def rank (c : TraversalContext) (u : CappedPositions c.width c.cap) : ℕ :=
  (setRank c.width c.cap u).val

noncomputable def offset (c : TraversalContext) (u : CappedPositions c.width c.cap) : ℕ :=
  tableBoundary c.width c.cap (c.rank u)

theorem rank_lt (c : TraversalContext) (u : CappedPositions c.width c.cap) :
    c.rank u < c.setCount := (setRank c.width c.cap u).isLt

theorem offset_lt_length (c : TraversalContext) (u : CappedPositions c.width c.cap) :
    c.offset u < c.length := table_boundary_lt_total u

theorem offset_add_eq_boundary_succ (c : TraversalContext) (u : CappedPositions c.width c.cap) :
    c.offset u + 2 ^ u.val.card = tableBoundary c.width c.cap (c.rank u + 1) :=
  (table_boundary_rank_succ u).symm

theorem offset_add_le_length (c : TraversalContext) (u : CappedPositions c.width c.cap) :
    c.offset u + 2 ^ u.val.card ≤ c.length := by
  rw [c.offset_add_eq_boundary_succ, length, ← table_boundary_total]
  exact table_boundary_mono c.width c.cap (c.rank_lt u)

theorem rank_succ_lt_iff_offset_add_lt_length (c : TraversalContext)
    (u : CappedPositions c.width c.cap) :
    c.rank u + 1 < c.setCount ↔ c.offset u + 2 ^ u.val.card < c.length := by
  obtain hr := c.rank_lt u
  rw [c.offset_add_eq_boundary_succ]
  constructor
  · intro h
    let v := (setRank c.width c.cap).symm ⟨c.rank u + 1, h⟩
    have hv : c.rank v = c.rank u + 1 := by simp only [v, rank, Equiv.apply_symm_apply]
    simpa only [offset, hv] using c.offset_lt_length v
  · intro h
    by_contra! hn
    have heq : c.rank u + 1 = c.setCount := by omega
    rw [heq, setCount, table_boundary_total] at h
    exact (Nat.lt_irrefl _) h

/-- The visitor sees the record, the scratch array address and the traversal constants in
these registers throughout the loop. -/
structure Registers (c : TraversalContext) (x : Data 48) : Prop where
  target : x.regs 16 = c.target
  base : x.regs 17 = c.base
  width : x.regs 19 = c.width
  length : x.regs 21 = c.length
  one : x.regs 30 = 1

/-- The active state visits precisely the positions of this set, starting at its offset. -/
structure ArrayState (c : TraversalContext) (x : Data 48)
    (u : CappedPositions c.width c.cap) : Prop where
  offset : x.regs 20 = c.offset u
  array : TreeClient.MaskInArray c.base (x.regs 18) x.mem u

/-- The target's selected entry in the current set, as a logical bit offset. -/
noncomputable def selected (c : TraversalContext) (x : Data 48)
    (u : CappedPositions c.width c.cap) : ℕ :=
  c.offset u + recordProjection c.target c.base x.mem u.val.card

theorem selected_lt_length (c : TraversalContext) (x : Data 48)
    (u : CappedPositions c.width c.cap) : c.selected x u < c.length :=
  (Nat.add_lt_add_left (record_projection_lt _ _ _ _) _).trans_le (c.offset_add_le_length u)

end TraversalContext

/-- The part of a traversing client's state outside its array and loop scratch. -/
structure TablePayload where
  acc : ℕ
  first : ℕ
  second : ℕ
  qWords : ℕ
  aWords : ℕ
  mem : ℕ → ℕ

/-- Observe the payload registers and memory below the scratch array. -/
def tablePayload (base : ℕ) (x : Data 48) : TablePayload :=
  ⟨x.regs 24, x.regs 25, x.regs 26, x.regs 27, x.regs 28,
   fun a => if a < base then x.mem a else 0⟩

theorem table_payload_congr {base : ℕ} {x y : Data 48}
    (hm : ∀ a < base, y.mem a = x.mem a)
    (h24 : y.regs 24 = x.regs 24) (h25 : y.regs 25 = x.regs 25)
    (h26 : y.regs 26 = x.regs 26) (h27 : y.regs 27 = x.regs 27)
    (h28 : y.regs 28 = x.regs 28) :
    tablePayload base y = tablePayload base x := by
  have hm' : (fun a : ℕ => if a < base then y.mem a else 0) =
      (fun a : ℕ => if a < base then x.mem a else 0) := by
    funext a
    split_ifs with h
    · exact hm a h
    · rfl
  simp only [tablePayload, h24, h25, h26, h27, h28, hm']

/-- One callback runs on the selected bit of the current set, keeps the traversal registers
and position array, and advances its own invariant by one rank. -/
def TableVisitSpec (c : TraversalContext) (W T : ℕ) (visit : Code Basis.standard 48)
    (P : ℕ → TablePayload → Prop) : Prop :=
  ∀ x (u : CappedPositions c.width c.cap),
    c.Registers x → c.ArrayState x u → x.regs 22 = c.selected x u →
    P (c.rank u) (tablePayload c.base x) →
    ∃ y, ExecWithin W visit x y T ∧ c.Registers y ∧ c.ArrayState y u ∧
      P (c.rank u + 1) (tablePayload c.base y)

private def TraversalInvariant (c : TraversalContext) (P : ℕ → TablePayload → Prop)
    (x : Data 48) : Prop :=
  c.Registers x ∧
    ((∃ u : CappedPositions c.width c.cap, c.ArrayState x u ∧
      P (c.rank u) (tablePayload c.base x)) ∨
      x.regs 20 = c.length ∧ P c.setCount (tablePayload c.base x))

private theorem traversal_body_exec {W T : ℕ} {c : TraversalContext} {visit : Code Basis.standard 48}
    {P : ℕ → TablePayload → Prop}
    (hVisitor : TableVisitSpec c W T visit P)
    (hfAddr : Fits W (c.base + c.width + 1)) (hfTarget : Fits W c.target)
    (hfLength : Fits W c.length) (hfOne : Fits W 1)
    (x : Data 48) (hx : TraversalInvariant c P x) (hLoop : x.regs 20 < x.regs 21) :
    ∃ y, ExecWithin W (traversalBody visit) x y (T + 25 * c.cap + 24) ∧
      TraversalInvariant c P y ∧ c.length - y.regs 20 < c.length - x.regs 20 := by
  have hfWidth : Fits W c.width := hfAddr.of_le (by omega)
  obtain ⟨hx, hs | ⟨hdone, _⟩⟩ := hx
  · obtain ⟨u, hs, hp⟩ := hs
    have hsize := hs.array.1
    have hsizeCap : x.regs 18 ≤ c.cap := by
      rw [hsize]
      simpa only [one_mul] using u.property
    have hsizeWidth : x.regs 18 ≤ c.width := by
      rw [hsize]
      simpa using Finset.card_le_univ u.val
    have hfSize : Fits W (2 ^ u.val.card) :=
      hfLength.of_le ((Nat.le_add_left _ _).trans (c.offset_add_le_length u))
    have hSizeW : x.regs 18 < W := by
      rw [hsize]
      by_contra! hge
      exact (Nat.not_le_of_lt hfSize) (Nat.pow_le_pow_right two_pos hge)
    have hfSelect : Fits W (x.regs 20 + recordProjection (x.regs 16) (x.regs 17) x.mem (x.regs 18)) := by
      rw [hs.offset, hx.target, hx.base, hsize]
      exact (c.selected_lt_length x u).trans hfLength
    have hfArrayAddr : Fits W (x.regs 17 + x.regs 18) := by
      rw [hx.base]
      exact hfAddr.of_le (by omega)
    obtain ⟨s, heS, hmS, hsel⟩ :=
      select_table_bit_code_exec x hfArrayAddr (hx.target ▸ hfTarget) hSizeW hfSelect
    have regsS : c.Registers s := ⟨(heS.regs_eq (by decide)).trans hx.target,
      (heS.regs_eq (by decide)).trans hx.base, (heS.regs_eq (by decide)).trans hx.width,
      (heS.regs_eq (by decide)).trans hx.length, (heS.regs_eq (by decide)).trans hx.one⟩
    have arrayS : c.ArrayState s u := by
      refine ⟨(heS.regs_eq (by decide)).trans hs.offset, ?_⟩
      rw [heS.regs_eq (i := 18) (by decide), hmS]
      exact hs.array
    have selectS : s.regs 22 = c.selected s u := by
      simpa only [hs.offset, hmS, hx.target, hx.base, hsize, TraversalContext.selected] using hsel
    have obsS : tablePayload c.base s = tablePayload c.base x :=
      table_payload_congr (fun a _ => congrFun hmS a)
        (heS.regs_eq (by decide)) (heS.regs_eq (by decide)) (heS.regs_eq (by decide))
        (heS.regs_eq (by decide)) (heS.regs_eq (by decide))
    obtain ⟨v, heV, regsV, arrayV, hpV⟩ := hVisitor s u regsS arrayS selectS (obsS ▸ hp)
    have hfAdvance : Fits W (v.regs 20 + 2 ^ v.regs 18) := by
      rw [arrayV.offset, arrayV.array.1]
      exact hfLength.of_le (c.offset_add_le_length u)
    obtain ⟨w, heW, hmW, offW⟩ := advance_table_offset_code_exec v regsV.one hfAdvance
    rw [arrayV.offset, arrayV.array.1] at offW
    have regsW : c.Registers w := ⟨(heW.regs_eq (by decide)).trans regsV.target,
      (heW.regs_eq (by decide)).trans regsV.base, (heW.regs_eq (by decide)).trans regsV.width,
      (heW.regs_eq (by decide)).trans regsV.length, (heW.regs_eq (by decide)).trans regsV.one⟩
    have sizeW : w.regs 18 = u.val.card :=
      (heW.regs_eq (by decide)).trans arrayV.array.1
    have memW : TreeClient.MaskInArray (w.regs 17) (w.regs 18) w.mem u := by
      rw [regsW.base, heW.regs_eq (i := 18) (by decide), hmW]
      exact arrayV.array
    have obsW : tablePayload c.base w = tablePayload c.base v :=
      table_payload_congr (fun a _ => congrFun hmW a)
        (heW.regs_eq (by decide)) (heW.regs_eq (by decide)) (heW.regs_eq (by decide))
        (heW.regs_eq (by decide)) (heW.regs_eq (by decide))
    have hprefix := c.offset_add_le_length u
    have hoffIncrease : x.regs 20 < w.regs 20 := by
      rw [hs.offset, offW]
      exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)
    by_cases hMore : w.regs 20 < w.regs 21
    · have hNext := (c.rank_succ_lt_iff_offset_add_lt_length u).mpr
        (by simpa only [offW, regsW.length] using hMore)
      have hfNext : Fits W (w.regs 17 + w.regs 18 + 1) := by
        rw [regsW.base, sizeW]
        exact hfAddr.of_le (by omega)
      obtain ⟨y, u', heY, hRank, hB, hD, hout, hArrayY, hmY⟩ :=
        continue_tables_step_exec w u hfOne regsW.width hfWidth hfNext hMore memW hNext
      have regsY : c.Registers y := ⟨(heY.regs_eq (by decide)).trans regsW.target,
        hB.trans regsW.base, hD, (heY.regs_eq (by decide)).trans regsW.length,
        (heY.regs_eq (by decide)).trans regsW.one⟩
      have hNew : c.ArrayState y u' := by
        refine ⟨?_, regsY.base ▸ hArrayY⟩
        rw [hout, offW, c.offset_add_eq_boundary_succ]
        change _ = tableBoundary c.width c.cap (c.rank u')
        rw [show c.rank u' = c.rank u + 1 from hRank]
      have obsY : tablePayload c.base y = tablePayload c.base w :=
        table_payload_congr (fun a ha => hmY a (regsW.base ▸ ha))
          (heY.regs_eq (by decide)) (heY.regs_eq (by decide)) (heY.regs_eq (by decide))
          (heY.regs_eq (by decide)) (heY.regs_eq (by decide))
      refine ⟨y, ?_, ⟨regsY, Or.inl ⟨u', hNew, ?_⟩⟩, ?_⟩
      · exact (heS.seq (heV.seq (heW.within.seq heY))).mono (by omega)
      · simpa only [obsY, obsW, show c.rank u' = c.rank u + 1 from hRank] using hpV
      · rw [hout]
        exact Nat.sub_lt_sub_left (by simpa only [hs.offset] using c.offset_lt_length u) hoffIncrease
    · have heEnd := continue_tables_exit_exec (W := W) w hMore
      have hLen : w.regs 20 = c.length := by
        rw [offW]
        rw [regsW.length, offW, not_lt] at hMore
        exact hprefix.antisymm hMore
      have hRank : c.rank u + 1 = c.setCount := by
        have hNot := mt (c.rank_succ_lt_iff_offset_add_lt_length u).mp (by
          simpa only [offW, regsW.length] using hMore)
        have := c.rank_lt u
        omega
      refine ⟨w, ?_, ⟨regsW, Or.inr ⟨hLen, ?_⟩⟩, ?_⟩
      · exact (heS.seq (heV.seq (heW.within.seq heEnd.within))).mono (by omega)
      · simpa only [obsW, hRank] using hpV
      · exact Nat.sub_lt_sub_left (by simpa only [hs.offset] using c.offset_lt_length u) hoffIncrease
  · rw [hdone, hx.length] at hLoop
    exact (Nat.lt_irrefl _ hLoop).elim

/-- Traverse the tables and establish the callback invariant at the last rank. The number of
tables is charged against their total bit length because every table has at least one entry. -/
theorem traverse_tables_code_exec {W T : ℕ} (c : TraversalContext) (x : Data 48)
    {visit : Code Basis.standard 48} {P : ℕ → TablePayload → Prop}
    (hVisitor : TableVisitSpec c W T visit P)
    (htarget : x.regs 16 = c.target) (hbase : x.regs 17 = c.base)
    (hwidth : x.regs 2 = c.width) (hLength : x.regs 21 = c.length)
    (hfAddr : Fits W (c.base + c.width + 1)) (hfTarget : Fits W c.target)
    (hfLength : Fits W c.length) (hfOne : Fits W 1)
    (hStart : P 0 (tablePayload c.base x)) :
    ∃ y, ExecWithin W (traverseTablesCode visit) x y (c.length * (T + 25 * c.cap + 26) + 7) ∧
      P c.setCount (tablePayload c.base y) ∧ y.regs 30 = 1 := by
  obtain ⟨s, heS, hSize, hOffset, hWidth, hOne, hm⟩ := prepare_traversal_code_exec x hfOne
  have regS : c.Registers s := ⟨(heS.regs_eq (by decide)).trans htarget,
    (heS.regs_eq (by decide)).trans hbase, hWidth.trans hwidth,
    (heS.regs_eq (by decide)).trans hLength, hOne⟩
  have obsS : tablePayload c.base s = tablePayload c.base x := by
    apply table_payload_congr (fun a ha => ?_) (heS.regs_eq (by decide))
      (heS.regs_eq (by decide)) (heS.regs_eq (by decide)) (heS.regs_eq (by decide))
      (heS.regs_eq (by decide))
    rw [hm, hbase, Function.update_of_ne (by omega)]
  let u : CappedPositions c.width c.cap := ⟨∅, by simp⟩
  have hRank : c.rank u = 0 := TreeClient.maskCoord_empty
  have hArray : c.ArrayState s u := by
    refine ⟨?_, ?_⟩
    · rw [hOffset, TraversalContext.offset, hRank, table_boundary_zero]
    · rw [hSize]
      apply TreeClient.emptyMaskInArray
      rw [hm, hbase, Function.update_self, hwidth]
  have hs : TraversalInvariant c P s := ⟨regS, Or.inl ⟨u, hArray, by
    simpa only [hRank, obsS] using hStart⟩⟩
  obtain ⟨y, heY, ⟨hy, hcase⟩, hEnd⟩ :=
    ExecWithin.loop_invariant (TraversalInvariant c P) (fun z => c.length - z.regs 20)
      (cond := .lt 20 21) (body := traversalBody visit)
      (fun z hz hc => traversal_body_exec hVisitor hfAddr hfTarget hfLength hfOne z hz hc) hs
  have hResult : P c.setCount (tablePayload c.base y) := by
    rcases hcase with ⟨q, hq, _⟩ | ⟨_, hd⟩
    · exact (hEnd (by simpa only [Cond.holds_lt, hq.offset, hy.length] using
        c.offset_lt_length q)).elim
    · exact hd
  refine ⟨y, (heS.within.seq heY).mono ?_, hResult, hy.one⟩
  rw [hOffset, Nat.sub_zero, show T + 25 * c.cap + 24 + 2 = T + 25 * c.cap + 26 by omega]
  omega

end DesignPIR.Lib.TwoClient
