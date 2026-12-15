import DesignPIR.Lib.TwoServers.PreparedRegion
import DesignPIR.Lib.TwoServers.RegionWorkspace
import DesignPIR.Lib.RTreeTime.RegionTabulate

/-! Install a prepared two-server region without crossing the address frontier. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM DesignPIR.WordRAM TwoServers TreeServers Tables RamKit

private theorem overwrite_congr_length {len a b : ℕ} {dst : Bits len} {off : ℕ}
    {left : Bits a} {right : Bits b} (h : b = a) (hr : ∀ i : Fin b, left (Fin.cast h i) = right i) :
    overwritePackedRegion dst off left = overwritePackedRegion dst off right := by
  subst b
  have he : left = right := funext hr
  rw [he]

private theorem canonicalStoragePrefix_skip {n jStar : ℕ} (hjStar : 1 ≤ jStar)
    (hJ : jStar < firstTreeStage n) (T : TwoBuild.Truncation (firstTreeStage n) jStar) (db : Bits n)
    (k : Fin (scannedPairs (firstTreeStage n) jStar))
    (hk : pairAt (canonicalPairIndex hjStar hJ T) k = none) :
    canonicalStoragePrefix hjStar hJ T db k.val = canonicalStoragePrefix hjStar hJ T db (k.val + 1) := by
  rw [← canonicalStoragePrefix_step hjStar hJ T db k, hk]
  funext i
  unfold overwritePackedRegion
  split
  · rename_i hi
    simp [canonicalStoragePrefix, Nat.not_lt_of_ge hi.1]
  · rfl

set_option maxHeartbeats 600000 in
/-- Correctly preparing the tables suffices to advance the packed preprocessing output.
The partial summation and unaligned packed copy are both supplied by checked routines. -/
theorem emitPreparedRegionCode_bounded {W L n jStar : ℕ} (hjStar : 1 ≤ jStar)
    (hJ : jStar < firstTreeStage n) (T : TwoBuild.Truncation (firstTreeStage n) jStar)
    (db : Bits n) (input : List ℕ)
    (k : Fin (scannedPairs (firstTreeStage n) jStar)) (x : Data 64)
    (hx : ContributionRegs k.val (scannedPairs (firstTreeStage n) jStar) (prepOutputBase W n) x)
    (hxI : PrepInputInvariant W n jStar input x)
    (hxp : Block.HoldsList (prepOutputBase W n) (pack W (canonicalStoragePrefix hjStar hJ T db k.val)) x.mem)
    (hw : RegionWorkspace W n jStar) (hL : prepRegionWorkspaceEnd W n jStar ≤ L)
    (hready : match pairAt (canonicalPairIndex hjStar hJ T) k with
      | none => x.regs 4 = 0
      | some p => x.regs 4 = 1 ∧ PreparedTables W hjStar hJ T db k p x ∧
          RegionTabulateRegisters W n jStar (x.comap prepTabulateBank)) :
    ∃ y, ExecBounded W L emitPreparedRegionCode x y (preparedRegionSteps n jStar 0) ∧
      ContributionRegs k.val (scannedPairs (firstTreeStage n) jStar) (prepOutputBase W n) y ∧
      PrepInputInvariant W n jStar input y ∧
      Block.HoldsList (prepOutputBase W n)
        (pack W (canonicalStoragePrefix hjStar hJ T db (k.val + 1))) y.mem := by
  let i := k.val
  let B := regionBits (firstTreeStage n) jStar
  let N := scannedPairs (firstTreeStage n) jStar
  let base := prepOutputBase W n
  let d := truncationBlocks (firstTreeStage n) jStar
  let μ := summaryLength jStar 2
  let q := 2 ^ lagrangeWidth jStar
  have hlen : B = 2 ^ (μ * d) := by dsimp [B, μ, d, regionBits]; rw [Nat.mul_comm]
  cases hpair : pairAt (canonicalPairIndex hjStar hJ T) k with
  | none =>
    rw [hpair] at hready
    have hbad : ¬ (Cond.eq (4 : Fin 64) 5).Holds x := by
      simp [Cond.holds_eq, hready, hx.increment_eq]
    have hskip : Exec W (.op (.copy 4 4) : Code Basis.standard 64) x x 1 := by
      have he : x.set 4 (x.regs 4) = x := by
        ext i <;> simp [Data.set]
      simpa only [he] using (Exec.copy (w := W) (B := Basis.standard) (d := 4) (s := 4) (x := x))
    refine ⟨x, ?_, hx, hxI, ?_⟩
    · have hSkipBound := ExecBoundedExact.of_exec_regOnly (L := L) (by decide) hskip
      exact (ExecBounded.branch_neg hbad hSkipBound.within).mono (by dsimp only [preparedRegionSteps]; omega)
    · exact canonicalStoragePrefix_skip hjStar hJ T db k hpair ▸ hxp
  | some p =>
    rw [hpair] at hready
    obtain ⟨hflag, ⟨a, phi, temp, scratch, tabs, hindex, ht_after, hs_after, htab, hdst, hval⟩, hLayout⟩ := hready
    have hg : (Cond.eq (4 : Fin 64) 5).Holds x := by
      rw [Cond.holds_eq, hflag, hx.increment_eq]
    have hpBank : prepCopyBank 1 = 2 := rfl
    have hpOff : prepCopyBank 2 = 24 := rfl
    let H := prepScratchBase W n jStar
    have hEnd : H + 6 * B ≤ L := hL
    have hArray : a + q ^ d ≤ L := by
      rw [htab.array_reg.symm.trans hLayout.array_eq]
      have hLen := prepRegion_arrayBits_le n jStar
      change q ^ d ≤ B at hLen
      change H + B + q ^ d ≤ L
      omega
    have hFactor : phi + d * tableWords W (2 ^ μ * q) ≤ L := by
      rw [htab.factor_reg.symm.trans hLayout.factor_eq]
      have hLen := prepRegion_factorWords_le (W := W) hw.blocks_ge
      change d * tableWords W (2 ^ μ * q) ≤ B at hLen
      change H + 2 * B + d * tableWords W (2 ^ μ * q) ≤ L
      omega
    have hTemp : temp + 2 ^ (μ * d) ≤ L := by
      rw [htab.output_reg.symm.trans hLayout.output_eq, ← hlen]
      change H + 3 * B + B ≤ L
      omega
    have hScratch : scratch + 2 * 2 ^ (μ * d) ≤ L := by
      rw [htab.scratch_reg.symm.trans hLayout.scratch_eq, ← hlen]
      change H + 4 * B + 2 * B ≤ L
      omega
    have hDst : x.regs (prepCopyBank 1) + (pack W (canonicalStoragePrefix hjStar hJ T db i)).length ≤ L := by
      rw [hpBank, hx.base_eq, RamKit.length_pack (by have := hw.width_ge; omega),
        ← prepPayloadLength_eq_padded]
      change H ≤ L
      omega
    obtain ⟨y, hy, hyout, hymem, hybase, _, hyreg⟩ :=
      RTreeTime.regionTabulateCode_execBounded prepTabulateBank prepCopyBank
        (by decide) (by decide) (by decide) (by decide) htab hdst
        hArray hFactor hTemp hScratch hDst
    have hm (r : Fin 64) (hr : r.val ≤ 22) (h2 : r ≠ 2) (h3 : r ≠ 3)
        (h4 : r ≠ 4) (h6 : r ≠ 6) : y.regs r = x.regs r := by
      apply hyreg
      · intro z hz
        have hv := congrArg Fin.val hz
        change 32 + z.val = r.val at hv
        omega
      · intro z hz
        have hslots : ∀ i : Fin 13, 22 < (prepCopyBank i).val ∨
            prepCopyBank i = 2 ∨ prepCopyBank i = 3 ∨ prepCopyBank i = 4 ∨ prepCopyBank i = 6 := by
          decide
        rcases hslots z with hz' | hz' | hz' | hz' | hz'
        · rw [hz] at hz'
          omega
        · exact h2 (hz.symm.trans hz')
        · exact h3 (hz.symm.trans hz')
        · exact h4 (hz.symm.trans hz')
        · exact h6 (hz.symm.trans hz')
    have hybase' : y.regs 2 = base := hybase.trans hx.base_eq
    have houtEq : overwritePackedRegion (canonicalStoragePrefix hjStar hJ T db i) (i * B)
        (tabulateResult tabs) = canonicalStoragePrefix hjStar hJ T db (i + 1) := by
      have he := overwrite_congr_length hlen hval (dst := canonicalStoragePrefix hjStar hJ T db i) (off := i * B)
      rw [he, ← canonicalStoragePrefix_step hjStar hJ T db k, hpair]
      rfl
    have hyP : Block.HoldsList base (pack W (canonicalStoragePrefix hjStar hJ T db (i + 1))) y.mem := by
      rw [hpBank, hpOff, hx.base_eq, hindex, houtEq] at hyout
      exact hyout
    refine ⟨y, ?_, ⟨(hm 0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx.index_eq,
      (hm 1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx.limit_eq,
      hybase', (hm 5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx.increment_eq⟩,
      ⟨hxI.saved.of_frame ?_, ?_⟩, hyP⟩
    · apply (ExecBounded.branch_pos hg hy).mono
      change 110 * (d * q * 2 ^ (μ * d)) + 24 * 2 ^ (μ * d) + 8 + 1 ≤
        0 + 110 * (d * q * B) + 24 * B + 9
      rw [← hlen]
      omega
    · intro r hlow hhigh
      have hn (a : Fin 64) (ha : a.val < 10) : r ≠ a := by rintro rfl; omega
      exact hm r hhigh (hn _ (by decide)) (hn _ (by decide)) (hn _ (by decide)) (hn _ (by decide))
    · intro a ha
      rw [← hxI.readOnly a ha]
      have hbefore : prepOutputHeader W n ≤ prepScratchBase W n jStar :=
        (Nat.le_succ _).trans (Nat.le_add_right (prepOutputBase W n) _)
      apply hymem
      · exact Or.inl (ha.trans_le (hbefore.trans ht_after))
      · exact Or.inl (ha.trans_le (hbefore.trans hs_after))
      · intro z _
        rw [hpBank, hx.base_eq]
        change a < prepOutputHeader W n at ha
        have h := Nat.le_add_right base ((x.regs (prepCopyBank 2) + z) / W)
        exact (ha.trans_le ((Nat.le_succ (prepOutputHeader W n)).trans h)).ne

end DesignPIR.Lib.RTwoTime
