import DesignPIR.Lib.Tables.TabulateExec
import DesignPIR.Lib.TreeServers.RegionCopy

/-! Tabulate one region into scratch output and install it in the packed destination. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM
open Tables RamKit

/-- The final packed string and the bounds needed to overwrite one contained region. -/
structure RegionTabulateDestination {length : ℕ}
    (W temporary scratch count dstBase dstOffset : ℕ) (dst : Bits length) (mem : ℕ → ℕ) : Prop where
  holds : Block.HoldsList dstBase (pack W dst) mem
  contained : dstOffset + count ≤ length
  indexFits : Fits W (dstOffset + count)
  endFits : Fits W (dstBase + (pack W dst).length)
  temporaryDisjoint : DisjointWords temporary (tableWords W count) dstBase (pack W dst).length
  scratchDisjoint : DisjointWords scratch (2 * count) dstBase (pack W dst).length

private def regionTabulateSetupCode {r : ℕ} (tabBank : Fin 32 → Fin r) (copyBank : Fin 13 → Fin r) :
    Code Basis.standard r :=
  .seq (.op (.bin .mul (copyBank 4) (tabBank TabulateReg.summaryWidth) (tabBank TabulateReg.degree))) <|
  .seq (.op (.copy (copyBank 0) (tabBank TabulateReg.outputBase))) <|
  .seq (.op (.const (copyBank 3) 1)) <|
  .op (.bin .shiftLeft (copyBank 3) (copyBank 3) (copyBank 4))

/-- Tabulate into a word-aligned temporary and copy the result into the chosen bit region.
The caller supplies the final base and logical offset in copy-bank slots 1 and 2. -/
def regionTabulateCode {r : ℕ} (tabBank : Fin 32 → Fin r) (copyBank : Fin 13 → Fin r) :
    Code Basis.standard r :=
  .seq (tabulateCode.rename tabBank)
    (.seq (regionTabulateSetupCode tabBank copyBank) (copyPackedRegionCode copyBank))

private theorem holdsList_of_packedTableAt {W r n base : ℕ} {x : Data r} {bits : Bits n}
    (h : PackedTableAt W x base bits) : Block.HoldsList base (pack W bits) x.mem := by
  intro i
  exact (h i.val i.isLt).trans (List.getD_eq_getElem _ _ i.isLt)

private theorem regionTabulateSetup_exec {W d μ r temporary : ℕ} {x : Data r}
    (tabBank : Fin 32 → Fin r) (copyBank : Fin 13 → Fin r)
    (hcopyBank : Function.Injective copyBank) (hW : 0 < W)
    (hsetupScratch : copyBank 4 ≠ tabBank TabulateReg.outputBase)
    (hdegree : x.regs (tabBank TabulateReg.degree) = d)
    (hwidth : x.regs (tabBank TabulateReg.summaryWidth) = μ)
    (hout : x.regs (tabBank TabulateReg.outputBase) = temporary)
    (hcount : Fits W (2 ^ (μ * d))) :
    ∃ y, Exec W (regionTabulateSetupCode tabBank copyBank) x y 4 ∧
      y.regs (copyBank 0) = temporary ∧
      y.regs (copyBank 1) = x.regs (copyBank 1) ∧
      y.regs (copyBank 2) = x.regs (copyBank 2) ∧
      y.regs (copyBank 3) = 2 ^ (μ * d) ∧ y.mem = x.mem ∧
      ∀ i, (∀ j, copyBank j ≠ i) → y.regs i = x.regs i := by
  have hmul : Fits W (μ * d) := hcount.of_le (Nat.le_of_lt Nat.lt_two_pow_self)
  have hshift : Fits W (1 <<< (μ * d)) := by
    simpa only [Nat.shiftLeft_eq, one_mul] using hcount
  have hOne := fits_one hW.ne'
  have hreadOutput := hsetupScratch.symm
  unfold regionTabulateSetupCode
  wram_exec [hcopyBank, hdegree, hwidth, hout, hreadOutput, hmul, hshift, hOne]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp [hcopyBank, hout, hreadOutput]
  · wram_simp [hcopyBank]
  · wram_simp [hcopyBank]
  · wram_simp [hcopyBank, hdegree, hwidth, Nat.shiftLeft_eq, one_mul]
  · rfl
  · intro i hi
    wram_simp [(hi 3).symm, (hi 0).symm, (hi 4).symm]

/-- Run the unchanged tabulation routine, then copy exactly its logical result bits
into the packed destination. The remaining packed bits and non-written words are framed. -/
theorem regionTabulateCode_execWithin {W d q μ a phi temporary scratch r length : ℕ}
    {x : Data r} {tables : Bits (q ^ d) × (Fin d → Bits (2 ^ μ * q))} {dst : Bits length}
    (tabBank : Fin 32 → Fin r) (copyBank : Fin 13 → Fin r)
    (htabBank : Function.Injective tabBank) (hcopyBank : Function.Injective copyBank)
    (hreserved : ∀ i, tabBank i ≠ copyBank 1 ∧ tabBank i ≠ copyBank 2)
    (hsetupScratch : copyBank 4 ≠ tabBank TabulateReg.outputBase)
    (htab : TabulateCall W d q μ a phi temporary scratch tables (x.comap tabBank))
    (hdst : RegionTabulateDestination W temporary scratch (2 ^ (μ * d))
      (x.regs (copyBank 1)) (x.regs (copyBank 2)) dst x.mem) :
    ∃ y, ExecWithin W (regionTabulateCode tabBank copyBank) x y
        (110 * (d * q * 2 ^ (μ * d)) + 24 * 2 ^ (μ * d) + 8) ∧
      Block.HoldsList (x.regs (copyBank 1))
        (pack W (overwritePackedRegion dst (x.regs (copyBank 2)) (tabulateResult tables))) y.mem ∧
      (∀ j, OutsideWords temporary (pack W (tabulateResult tables)).length j →
        OutsideWords scratch (2 * 2 ^ (μ * d)) j →
        (∀ i < 2 ^ (μ * d), j ≠ x.regs (copyBank 1) + (x.regs (copyBank 2) + i) / W) →
        y.mem j = x.mem j) ∧
      y.regs (copyBank 1) = x.regs (copyBank 1) ∧ y.regs (copyBank 2) = x.regs (copyBank 2) ∧
      ∀ i, (∀ j, tabBank j ≠ i) → (∀ j, copyBank j ≠ i) → y.regs i = x.regs i := by
  let count := 2 ^ (μ * d)
  let dstBase := x.regs (copyBank 1)
  let dstOffset := x.regs (copyBank 2)
  have hW : 0 < W := Nat.zero_lt_of_lt htab.width_ge
  have hcount : Fits W count := htab.output_end_fits.of_le (Nat.le_add_left _ _)
  have htabExec :
      ∃ y, ExecWithin W tabulateCode (x.comap tabBank) y (110 * (d * q * count)) ∧
        PackedTableAt W y temporary (tabulateResult tables) ∧
        (∀ j, OutsideWords temporary (pack W (tabulateResult tables)).length j →
          OutsideWords scratch (2 * count) j → y.mem j = x.mem j) ∧
        y.regs TabulateReg.degree = d ∧ y.regs TabulateReg.summaryWidth = μ ∧
        y.regs TabulateReg.outputBase = temporary := by
    obtain ⟨y, steps, he, ht, hresult, hframe⟩ := tabulate_code_exec htab
    exact ⟨y, he.within.mono ht, hresult, hframe,
      (he.regs_eq (by decide)).trans htab.degree_reg,
      (he.regs_eq (by decide)).trans htab.summary_reg,
      (he.regs_eq (by decide)).trans htab.output_reg⟩
  obtain ⟨t, ht, ⟨htresult, htmem, htdegree, htwidth, htout⟩, htframe⟩ :=
    ExecWithin.rename_post htabBank htabExec
  have htbase : t.regs (copyBank 1) = dstBase := htframe _ (fun j => (hreserved j).1)
  have htoffset : t.regs (copyBank 2) = dstOffset := htframe _ (fun j => (hreserved j).2)
  obtain ⟨c, hc, hcsrc, hcbase, hcoffset, hccount, hcmem, hcframe⟩ :=
    regionTabulateSetup_exec (x := t) tabBank copyBank hcopyBank hW hsetupScratch
      htdegree htwidth htout hcount
  have htmpLen : (pack W (tabulateResult tables)).length = tableWords W count :=
    length_pack_eq_table_words hW (Nat.two_pow_pos _) _
  have htmpSep : DisjointWords temporary (pack W (tabulateResult tables)).length
      dstBase (pack W dst).length := htmpLen.symm ▸ hdst.temporaryDisjoint
  have htemp : Block.HoldsList temporary (pack W (tabulateResult tables)) t.mem :=
    holdsList_of_packedTableAt htresult
  have hstart : Block.HoldsList dstBase (pack W dst) t.mem := by
    intro k
    change t.mem (dstBase + k.val) = (pack W dst)[k.val]
    have hf : t.mem (dstBase + k.val) = x.mem (dstBase + k.val) :=
      htmem _ (outside_words_of_disjoint htmpSep k.isLt)
        (outside_words_of_disjoint hdst.scratchDisjoint k.isLt)
    rw [hf]
    exact hdst.holds.get _ k.isLt
  have hsrcIndex (i : ℕ) (hi : i < count) : i / W < (pack W (tabulateResult tables)).length :=
    div_lt_pack_length hW (tabulateResult tables) ⟨i, hi⟩
  have hdstIndex (i : ℕ) (hi : i < count) : (dstOffset + i) / W < (pack W dst).length :=
    div_lt_pack_length hW dst ⟨dstOffset + i, by
      exact (Nat.add_lt_add_left hi dstOffset).trans_le hdst.contained⟩
  have hcbounds : PackedRegionBounds W (c.regs (copyBank 0)) (c.regs (copyBank 1))
      (c.regs (copyBank 2)) (c.regs (copyBank 3)) c.mem := by
    rw [hcsrc, hcbase, htbase, hcoffset, htoffset, hccount, hcmem]
    refine ⟨hcount, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      exact hdst.indexFits.of_le (Nat.add_le_add_left hi.le dstOffset)
    · intro i hi
      exact htab.output_end_fits.of_le (Nat.add_le_add_left ((Nat.div_le_self i W).trans hi.le) _)
    · intro i hi
      exact hdst.endFits.of_le (Nat.add_le_add_left (hdstIndex i hi).le _)
    · intro i hi
      rw [htemp.get _ (hsrcIndex i hi)]
      exact RamKit.pack_fits _ (List.getElem_mem _)
    · intro i hi
      rw [hstart.get _ (hdstIndex i hi)]
      exact RamKit.pack_fits _ (List.getElem_mem _)
    · intro i hi j hj heq
      have ho := outside_words_of_disjoint htmpSep (hdstIndex j hj)
      rw [← heq] at ho
      change temporary + i / W < temporary ∨
        temporary + (pack W (tabulateResult tables)).length ≤ temporary + i / W at ho
      rcases ho with ho | ho
      · exact (Nat.not_lt_of_ge (Nat.le_add_right _ _)) ho
      · exact (Nat.not_le_of_gt (Nat.add_lt_add_left (hsrcIndex i hi) _)) ho
  obtain ⟨y, hy, hcopy, hyregs, hyframe⟩ :=
    copyPackedRegionCode_execWithin copyBank hcopyBank hW hcbounds
  rw [hcsrc, hcbase, htbase, hcoffset, htoffset, hccount, hcmem] at hcopy
  refine ⟨y, ?_, hcopy.holds_pack hW htemp hstart hdst.contained, ?_, ?_, ?_, ?_⟩
  · apply (ht.seq (hc.within.seq hy)).mono
    rw [hccount]
    change 110 * (d * q * count) + (4 + (24 * count + 4)) ≤
      110 * (d * q * count) + 24 * count + 8
    omega
  · intro j ht' hs' hd'
    exact (hcopy.wordsOutside j hd').trans (htmem j ht' hs')
  · exact (hyregs 1).trans (hcbase.trans htbase)
  · exact (hyregs 2).trans (hcoffset.trans htoffset)
  · intro i hTab hCopy
    exact (hyframe i hCopy).trans ((hcframe i hCopy).trans (htframe i hTab))

end DesignPIR.Lib.TreeServers
