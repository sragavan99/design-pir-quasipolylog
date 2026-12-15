import DesignPIR.Lib.RTables.Program
import DesignPIR.Lib.RTreeTime.PackedAppend
import DesignPIR.Lib.TreeServers.RegionTabulate

open private regionTabulateSetupCode holdsList_of_packedTableAt regionTabulateSetup_exec
  from DesignPIR.Lib.TreeServers.RegionTabulate

/-! Address certificate for tabulating a tree region and installing it in the packed leaf. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM
open Tables RamKit TreeServers

/-- Bounds for the array, factor tables, temporary, scratch and destination certify
all accesses of the tabulator and packed copy with the original output, frame and time. -/
theorem regionTabulateCode_execBounded {W L d q μ a phi temporary scratch r length : ℕ}
    {x : Data r} {tables : Bits (q ^ d) × (Fin d → Bits (2 ^ μ * q))} {dst : Bits length}
    (tabBank : Fin 32 → Fin r) (copyBank : Fin 13 → Fin r)
    (htabBank : Function.Injective tabBank) (hcopyBank : Function.Injective copyBank)
    (hreserved : ∀ i, tabBank i ≠ copyBank 1 ∧ tabBank i ≠ copyBank 2)
    (hsetupScratch : copyBank 4 ≠ tabBank TabulateReg.outputBase)
    (htab : TabulateCall W d q μ a phi temporary scratch tables (x.comap tabBank))
    (hdst : RegionTabulateDestination W temporary scratch (2 ^ (μ * d))
      (x.regs (copyBank 1)) (x.regs (copyBank 2)) dst x.mem)
    (ha : a + q ^ d ≤ L) (hphi : phi + d * tableWords W (2 ^ μ * q) ≤ L)
    (htemporary : temporary + 2 ^ (μ * d) ≤ L)
    (hscratch : scratch + 2 * 2 ^ (μ * d) ≤ L)
    (hdestination : x.regs (copyBank 1) + (pack W dst).length ≤ L) :
    ∃ y, ExecBounded W L (regionTabulateCode tabBank copyBank) x y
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
      ∃ y, ExecBounded W L tabulateCode (x.comap tabBank) y (110 * (d * q * count)) ∧
        PackedTableAt W y temporary (tabulateResult tables) ∧
        (∀ j, OutsideWords temporary (pack W (tabulateResult tables)).length j →
          OutsideWords scratch (2 * count) j → y.mem j = x.mem j) ∧
        y.regs TabulateReg.degree = d ∧ y.regs TabulateReg.summaryWidth = μ ∧
        y.regs TabulateReg.outputBase = temporary := by
    obtain ⟨y, steps, he, ht, hresult, hframe⟩ :=
      RTables.tabulate_code_exec_bounded htab ha hphi htemporary hscratch
    exact ⟨y, he.within.mono ht, hresult, hframe,
      (he.toExec.regs_eq (by decide)).trans htab.degree_reg,
      (he.toExec.regs_eq (by decide)).trans htab.summary_reg,
      (he.toExec.regs_eq (by decide)).trans htab.output_reg⟩
  obtain ⟨t, ht, ⟨htresult, htmem, htdegree, htwidth, htout⟩, htframe⟩ :=
    TreeMain.execBounded_rename_post htabBank htabExec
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
  have hsrcAddress (i : ℕ) (hi : i < c.regs (copyBank 3)) :
      c.regs (copyBank 0) + i / W < L := by
    rw [hccount] at hi
    rw [hcsrc]
    exact (Nat.add_lt_add_left ((Nat.div_le_self i W).trans_lt hi) _).trans_le htemporary
  have hdstAddress (i : ℕ) (hi : i < c.regs (copyBank 3)) :
      c.regs (copyBank 1) + (c.regs (copyBank 2) + i) / W < L := by
    rw [hccount] at hi
    rw [hcbase, htbase, hcoffset, htoffset]
    exact (Nat.add_lt_add_left (hdstIndex i hi) _).trans_le hdestination
  obtain ⟨y, hy, hcopy, hyregs, hyframe⟩ :=
    copyPackedRegionCode_execBounded copyBank hcopyBank hW hcbounds hsrcAddress hdstAddress
  rw [hcsrc, hcbase, htbase, hcoffset, htoffset, hccount, hcmem] at hcopy
  refine ⟨y, ?_, hcopy.holds_pack hW htemp hstart hdst.contained, ?_, ?_, ?_, ?_⟩
  · have hcBound : ExecBounded W L (regionTabulateSetupCode tabBank copyBank) t c 4 :=
      (ExecBoundedExact.of_exec_regOnly (by trivial) hc).within
    apply (ht.seq (hcBound.seq hy)).mono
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

end DesignPIR.Lib.RTreeTime
