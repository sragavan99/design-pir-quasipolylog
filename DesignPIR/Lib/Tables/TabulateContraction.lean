import DesignPIR.Lib.Tables.TabulateLoops

/-! # The letter, entry and stage loops for partial summation -/

namespace DesignPIR.Lib.Tables

set_option autoImplicit false

open Cslib.WordRAM TabulateReg Finset

/-- Machine parameters common to all entries of one contraction stage. -/
structure ContractionStage (W d q μ : ℕ) where
  tables : Bits (q ^ d) × (Fin d → Bits (2 ^ μ * q))
  index : Fin d
  inputAddr : ℕ
  outputAddr : ℕ
  factorAddr : ℕ

namespace ContractionStage

variable {W d q μ : ℕ}

abbrev radix (_ : ContractionStage W d q μ) : ℕ := 2 ^ μ
abbrev stride (c : ContractionStage W d q μ) : ℕ := c.radix ^ c.index.val
abbrev nextStride (c : ContractionStage W d q μ) : ℕ := c.radix ^ (c.index.val + 1)
abbrev prevCount (c : ContractionStage W d q μ) : ℕ := tabulateStageCount q c.radix d c.index.val
abbrev nextCount (c : ContractionStage W d q μ) : ℕ := tabulateStageCount q c.radix d (c.index.val + 1)
abbrev factors (c : ContractionStage W d q μ) : Bits (2 ^ μ * q) := c.tables.2 c.index
abbrev factorLen (c : ContractionStage W d q μ) : ℕ := (WordRAM.pack W c.factors).length

/-- Read-only memory for one contraction stage. -/
def Reads (c : ContractionStage W d q μ) (x : Data 32) : Prop :=
  (∀ j < c.prevCount, x.mem (c.inputAddr + j) = (tabulateStage c.tables c.index j).val) ∧
    PackedTableAt W x c.factorAddr c.factors

/-- A letter's term in the sum for one new entry. -/
def summand (c : ContractionStage W d q μ) (e letter : ℕ) : F2 :=
  tabulateStage c.tables c.index (tabulateOldIndex q c.stride c.nextStride e letter) *
    bitAt c.factors (e / c.stride % c.radix * q + letter)

/-- The prefix of the sum held in the accumulator. -/
def partialSum (c : ContractionStage W d q μ) (e l : ℕ) : F2 :=
  ∑ j ∈ range l, c.summand e j

theorem partial_sum_complete (c : ContractionStage W d q μ) (hq : 0 < q) (e : ℕ) :
    c.partialSum e q = tabulateStage c.tables (c.index + 1) e := by
  rw [tabulate_stage_succ c.tables hq c.index.isLt e]
  exact (Fin.sum_univ_eq_sum_range (c.summand e) q).symm

/-- Registers preserved while summing over the letters for one output entry. -/
def LetterRegs (c : ContractionStage W d q μ) (e l : ℕ) (x : Data 32) : Prop :=
  x.regs wordSize = W ∧ x.regs alphabet = q ∧ x.regs source = c.inputAddr ∧ x.regs factor = c.factorAddr ∧
  x.regs TabulateReg.stride = c.stride ∧ x.regs low = e % c.stride ∧
  x.regs high = e / c.nextStride * q ∧ x.regs row = e / c.stride % c.radix * q ∧
  x.regs one = 1 ∧ x.regs two = 2 ∧ x.regs letter = l ∧ x.regs acc = (c.partialSum e l).val

theorem tabulate_letter_step_exec (c : ContractionStage W d q μ) {e l : ℕ} {x : Data 32}
    (hW : 2 ≤ W) (hsrc : Fits W (c.inputAddr + c.prevCount))
    (hphi : Fits W (c.factorAddr + c.factorLen)) (hrow : Fits W (c.radix * q)) (hqf : Fits W q)
    (he : e < c.nextCount) (hl : l < q) (hx : c.Reads x) (hr : c.LetterRegs e l x) :
    ∃ y, ExecWithin W tabulateLetterStep x y 16 ∧ c.LetterRegs e (l + 1) y ∧ y.mem = x.mem := by
  rcases hr with ⟨hw, hq, hs, hpf, hstr, hlo, hhi, hro, h1, h2, hlr, hacc⟩
  let old := tabulateOldIndex q c.stride c.nextStride e l
  let pos := e / c.stride % c.radix * q + l
  have hspos : 0 < c.stride := by exact pow_pos (by simp) _
  have hold : old < c.prevCount := tabulate_old_index_lt (by simp) c.index.isLt he hl
  have hpos : pos < c.radix * q := by
    have hm := Nat.mod_lt (e / c.stride) (show 0 < c.radix by simp)
    calc
      _ < e / c.stride % c.radix * q + q := Nat.add_lt_add_left hl _
      _ = (e / c.stride % c.radix + 1) * q := (Nat.succ_mul ..).symm
      _ ≤ _ := Nat.mul_le_mul_right _ hm
  have hfword := div_lt_length_pack (by omega : 1 ≤ W) c.factors ⟨pos, hpos⟩
  change pos / W < c.factorLen at hfword
  have hraw := hx.1 old hold
  have hbit' := packed_table_at_bit hx.2 (by omega : 1 ≤ W) ⟨pos, hpos⟩
  have hbit : (x.mem (c.factorAddr + pos / W) >>> (pos % W)) % 2 =
      (bitAt c.factors pos).val := by simpa only [bitAt, dite_eq_left hpos] using hbit'
  have hfold : Fits W old := hsrc.of_le (by omega)
  have hfa : Fits W (c.inputAddr + old) := hsrc.of_le (by omega)
  have hprod : Fits W ((e / c.nextStride * q + l) * c.stride) := by
    exact hfold.of_le (Nat.le_add_right _ _)
  have haddr : Fits W (e / c.nextStride * q + l) :=
    hprod.of_le (Nat.le_mul_of_pos_right _ hspos)
  have hfpos : Fits W pos := hrow.of_le (by omega)
  have hfdiv := hfpos.of_le (Nat.div_le_self pos W)
  have hfmod := hfpos.of_le (Nat.mod_le pos W)
  have hfpadr : Fits W (c.factorAddr + pos / W) := hphi.of_le (by omega)
  have hpacked : Fits W (x.mem (c.factorAddr + pos / W)) := by
    rw [hx.2 _ hfword, List.getD_eq_getElem _ _ hfword]
    exact pack_lt _ (List.getElem_mem _)
  have hshift := hpacked.of_le (Nat.shiftRight_le _ (pos % W))
  have hinc : Fits W (l + 1) := hqf.of_le (by omega)
  have htwo : Fits W 2 :=
    (by decide : 2 < 2 ^ 2).trans_le (Nat.pow_le_pow_right (by decide) hW)
  have hb₁ := ZMod.val_lt (tabulateStage c.tables c.index old)
  have hb₂ := ZMod.val_lt (bitAt c.factors pos)
  have hb₃ := ZMod.val_lt (c.partialSum e l)
  change (tabulateStage c.tables c.index old).val < 2 at hb₁
  change (bitAt c.factors pos).val < 2 at hb₂
  change (c.partialSum e l).val < 2 at hb₃
  have hprod1 : (tabulateStage c.tables c.index old).val * (bitAt c.factors pos).val ≤ 1 := by
    simpa only [one_mul] using Nat.mul_le_mul (Nat.le_of_lt_succ hb₁) (Nat.le_of_lt_succ hb₂)
  have hprodF := htwo.of_le (Nat.le_trans hprod1 (by decide : 1 ≤ 2))
  have hsum2 : (c.partialSum e l).val +
      (tabulateStage c.tables c.index old).val * (bitAt c.factors pos).val ≤ 2 := by omega
  have hadd := htwo.of_le hsum2
  have hsum :
      ((c.partialSum e l).val + (tabulateStage c.tables c.index old).val *
        (bitAt c.factors pos).val) % 2 = (c.partialSum e (l + 1)).val := by
    unfold partialSum
    rw [sum_range_succ, ZMod.val_add]
    congr 1
    unfold summand
    exact congrArg ((c.partialSum e l).val + ·)
      (ZMod.val_mul_of_lt (Nat.lt_of_le_of_lt hprod1 (by decide : 1 < 2))).symm
  change Fits W ((e / c.nextStride * q + l) * c.stride + e % c.stride) at hfold
  change Fits W (c.inputAddr + ((e / c.nextStride * q + l) * c.stride + e % c.stride)) at hfa
  dsimp [old, pos, tabulateOldIndex] at hraw hbit hfpos hfdiv hfmod hfpadr hshift hprodF hadd hsum
  unfold tabulateLetterStep
  wram_exec [hw, hq, hs, hpf, hstr, hlo, hhi, hro, h1, h2, hlr, hacc,
    haddr, hprod, hfold, hfa, hraw, hbit, hfpos, hfdiv, hfmod, hfpadr, hshift, hprodF, hadd, hsum, hinc]
  wram_simp [LetterRegs, hw, hq, hs, hpf, hstr, hlo, hhi, hro, h1, h2, hlr, hacc, hraw, hbit, hsum]

/-- The inner loop sums the full fibre of letters without writing memory. -/
theorem tabulate_letters_exec (c : ContractionStage W d q μ) {e : ℕ} {x : Data 32}
    (hW : 2 ≤ W) (hq : 0 < q) (hsrc : Fits W (c.inputAddr + c.prevCount))
    (hphi : Fits W (c.factorAddr + c.factorLen)) (hrow : Fits W (c.radix * q)) (hqf : Fits W q)
    (he : e < c.nextCount) (hx : c.Reads x) (hr : c.LetterRegs e 0 x) :
    ∃ y, ExecWithin W (.loop (.lt letter alphabet) tabulateLetterStep) x y (18 * q + 2) ∧
      y.regs acc = (tabulateStage c.tables (c.index + 1) e).val ∧ y.mem = x.mem := by
  let P (i : ℕ) (y : Data 32) := c.LetterRegs e i y ∧ y.mem = x.mem
  have hzero := hr.2.2.2.2.2.2.2.2.2.2.1
  have hstart : P (x.regs letter) x := by rw [hzero]; exact ⟨hr, rfl⟩
  have hb (y : Data 32) (hy : P (y.regs letter) y) (hi : y.regs letter < q) :
      ∃ z, ExecWithin W tabulateLetterStep y z 16 ∧ P (y.regs letter + 1) z ∧
        z.regs letter = y.regs letter + 1 := by
    have hread : c.Reads y := by
      unfold Reads PackedTableAt at hx ⊢
      rw [hy.2]
      exact hx
    obtain ⟨z, hze, hzr, hzm⟩ := c.tabulate_letter_step_exec hW hsrc hphi hrow hqf he hi hread hy.1
    exact ⟨z, hze, ⟨hzr, hzm.trans hy.2⟩, hzr.2.2.2.2.2.2.2.2.2.2.1⟩
  obtain ⟨y, hy, hyr, -⟩ := ExecWithin.loop_count (T := 16) (N := q) (body := tabulateLetterStep) P
      (fun y hy => hy.1.2.1) hb (by rw [hzero]; omega) hstart
  refine ⟨y, hy.mono (by rw [hzero]; omega), ?_, hyr.2⟩
  exact hyr.1.2.2.2.2.2.2.2.2.2.2.2.trans (congrArg ZMod.val (c.partial_sum_complete hq e))

/-- Registers held constant while evaluating all output entries of one stage. -/
def EntryRegs (c : ContractionStage W d q μ) (e : ℕ) (x : Data 32) : Prop :=
  x.regs wordSize = W ∧ x.regs alphabet = q ∧ x.regs source = c.inputAddr ∧
  x.regs dest = c.outputAddr ∧ x.regs factor = c.factorAddr ∧ x.regs summaryCount = c.radix ∧
  x.regs TabulateReg.stride = c.stride ∧ x.regs TabulateReg.nextStride = c.nextStride ∧
  x.regs count = c.nextCount ∧ x.regs one = 1 ∧ x.regs two = 2 ∧ x.regs entry = e

private theorem tabulate_entry_step_exec (c : ContractionStage W d q μ) {e : ℕ} {x : Data 32}
    (hW : 2 ≤ W) (hq : 0 < q) (hsrc : Fits W (c.inputAddr + c.prevCount))
    (hdest : Fits W (c.outputAddr + c.nextCount))
    (hphi : Fits W (c.factorAddr + c.factorLen)) (hrow : Fits W (c.radix * q)) (hqf : Fits W q)
    (he : e < c.nextCount) (hx : c.Reads x) (hr : c.EntryRegs e x) :
    ∃ y, ExecWithin W tabulateEntryStep x y (18 * q + 13) ∧ c.EntryRegs (e + 1) y ∧
      y.mem = (x.write (c.outputAddr + e) (tabulateStage c.tables (c.index + 1) e).val).mem := by
  rcases hr with ⟨hw, halph, hs, hd, hp, hrad, hst, hnst, hn, h1, h2, hentry⟩
  have hsf : 0 < c.stride := pow_pos (by simp) _
  have hhl := tabulate_old_index_lt (by simp : 0 < c.radix) c.index.isLt he hq
  have hOldFit : Fits W (tabulateOldIndex q c.stride c.nextStride e 0) :=
    hsrc.of_le (hhl.le.trans (Nat.le_add_left _ _))
  have hmul : Fits W (e / c.nextStride * q) := by
    apply hOldFit.of_le
    calc
      _ ≤ (e / c.nextStride * q) * c.stride := Nat.le_mul_of_pos_right _ hsf
      _ ≤ _ := by simp only [tabulateOldIndex, Nat.add_zero]; exact Nat.le_add_right _ _
  have her := hdest.of_le (show e + 1 ≤ c.outputAddr + c.nextCount by omega)
  have hlow := her.of_le ((Nat.mod_le e c.stride).trans (by omega))
  have hhigh := her.of_le ((Nat.div_le_self e c.nextStride).trans (by omega))
  have hdiv := her.of_le ((Nat.div_le_self e c.stride).trans (by omega))
  have hmod := hdiv.of_le (Nat.mod_le (e / c.stride) c.radix)
  have hrow' : Fits W (e / c.stride % c.radix * q) := hrow.of_le (Nat.mul_le_mul_right q (Nat.mod_lt _ (by simp : 0 < c.radix)).le)
  have haddr := hdest.of_le (show c.outputAddr + e ≤ c.outputAddr + c.nextCount by omega)
  unfold tabulateEntryStep
  wram_exec [hw, halph, hs, hd, hp, hrad, hst, hnst, hn, h1, h2, hentry,
    hlow, hhigh, hmul, hdiv, hmod, hrow']
  apply WP.name
  intro y hy
  have hyRead : c.Reads y := by rw [hy]; exact hx
  have hyRegs : c.LetterRegs e 0 y := by
    rw [hy]
    wram_simp [LetterRegs, hw, halph, hs, hp, hst, h1, h2, partialSum, sum_range_zero, ZMod.val_zero]
  obtain ⟨z, hz, hzAcc, hzMem⟩ :=
    c.tabulate_letters_exec hW hq hsrc hphi hrow hqf he hyRead hyRegs
  have hzWidth : z.regs wordSize = W := (hz.regs_eq (i := wordSize) (by decide)).trans (by rw [hy]; exact hw)
  have hzAlphabet : z.regs alphabet = q := (hz.regs_eq (i := alphabet) (by decide)).trans (by rw [hy]; exact halph)
  have hzSource : z.regs source = c.inputAddr := (hz.regs_eq (i := source) (by decide)).trans (by rw [hy]; exact hs)
  have hzDest : z.regs dest = c.outputAddr := (hz.regs_eq (i := dest) (by decide)).trans (by rw [hy]; exact hd)
  have hzFactor : z.regs factor = c.factorAddr := (hz.regs_eq (i := factor) (by decide)).trans (by rw [hy]; exact hp)
  have hzSummary : z.regs summaryCount = c.radix := (hz.regs_eq (i := summaryCount) (by decide)).trans (by rw [hy]; exact hrad)
  have hzStride : z.regs TabulateReg.stride = c.stride := (hz.regs_eq (i := TabulateReg.stride) (by decide)).trans (by rw [hy]; exact hst)
  have hzNext : z.regs TabulateReg.nextStride = c.nextStride := (hz.regs_eq (i := TabulateReg.nextStride) (by decide)).trans (by rw [hy]; exact hnst)
  have hzCount : z.regs count = c.nextCount := (hz.regs_eq (i := count) (by decide)).trans (by rw [hy]; exact hn)
  have hzOne : z.regs one = 1 := (hz.regs_eq (i := one) (by decide)).trans (by rw [hy]; exact h1)
  have hzTwo : z.regs two = 2 := (hz.regs_eq (i := two) (by decide)).trans (by rw [hy]; exact h2)
  have hzEntry : z.regs entry = e := (hz.regs_eq (i := entry) (by decide)).trans (by rw [hy]; exact hentry)
  have hm : z.mem = x.mem := by rw [hzMem, hy]; rfl
  apply WP.of_execWithin hz
  wram_exec [hzDest, hzEntry, hzAcc, hzOne, haddr, her]
  wram_simp [EntryRegs, hzWidth, hzAlphabet, hzSource, hzDest, hzFactor, hzSummary, hzStride, hzNext,
    hzCount, hzOne, hzTwo, hzEntry, Cslib.WordRAM.Data.write_mem, hm]

/-- All entries of a stage are written once to the destination scratch array. -/
theorem tabulate_entries_exec (c : ContractionStage W d q μ) {x : Data 32}
    (hW : 2 ≤ W) (hq : 0 < q) (hsrc : Fits W (c.inputAddr + c.prevCount))
    (hdest : Fits W (c.outputAddr + c.nextCount))
    (hphi : Fits W (c.factorAddr + c.factorLen)) (hrow : Fits W (c.radix * q)) (hqf : Fits W q)
    (hSep : DisjointWords c.outputAddr c.nextCount c.inputAddr c.prevCount)
    (hSepPhi : DisjointWords c.outputAddr c.nextCount c.factorAddr c.factorLen)
    (hx : c.Reads x) (hr : c.EntryRegs 0 x) :
    ∃ y, ExecWithin W (.loop (.lt entry count) tabulateEntryStep) x y
        (c.nextCount * (18 * q + 15) + 2) ∧
      (∀ e < c.nextCount, y.mem (c.outputAddr + e) = (tabulateStage c.tables (c.index + 1) e).val) ∧
      FrameWords x y c.outputAddr c.nextCount := by
  let P (i : ℕ) (y : Data 32) := c.EntryRegs i y ∧
    (∀ e < i, y.mem (c.outputAddr + e) = (tabulateStage c.tables (c.index + 1) e).val) ∧
    FrameWords x y c.outputAddr c.nextCount
  have hzero := hr.2.2.2.2.2.2.2.2.2.2.2
  have hstart : P (x.regs entry) x := by
    rw [hzero]
    exact ⟨hr, fun _ e => False.elim (Nat.not_lt_zero _ e), fun _ _ => rfl⟩
  have hbody (y : Data 32) (hy : P (y.regs entry) y) (h : y.regs entry < c.nextCount) :
      ∃ z, ExecWithin W tabulateEntryStep y z (18 * q + 13) ∧
        P (y.regs entry + 1) z ∧ z.regs entry = y.regs entry + 1 := by
    have hyRead : c.Reads y :=
      ⟨fun j hj => (hy.2.2 _ (outside_words_of_disjoint hSep hj)).trans (hx.1 _ hj),
        packed_table_at_frame hy.2.2 hSepPhi hx.2⟩
    obtain ⟨z, hz, hzr, hzm⟩ := c.tabulate_entry_step_exec hW hq hsrc hdest hphi hrow hqf h hyRead hy.1
    refine ⟨z, hz, ⟨hzr, ?_, ?_⟩, hzr.2.2.2.2.2.2.2.2.2.2.2⟩
    · intro j hj
      rw [hzm]
      by_cases he : j = y.regs entry
      · rw [he, Data.write_mem_self]
      · rw [Data.write_mem_of_ne (by omega)]
        exact hy.2.1 _ (by omega)
    · refine frame_words_trans hy.2.2 fun a ha => ?_
      rw [hzm]
      exact frame_words_of_write h a ha
  obtain ⟨y, hy, hyr, -⟩ :=
    ExecWithin.loop_count (body := tabulateEntryStep) P
      (fun y hp => hp.1.2.2.2.2.2.2.2.2.1) hbody (by rw [hzero]; omega) hstart
  refine ⟨y, hy.mono ?_, hyr.2.1, hyr.2.2⟩
  rw [hzero, Nat.sub_zero]

end ContractionStage

end DesignPIR.Lib.Tables
