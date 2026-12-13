import DesignPIR.Lib.TwoServers.PreprocessFold
import DesignPIR.Lib.TreeServers.RegionTabulate

/-! # Tabulate and copy one prepared two-server region -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM Tables RamKit TreeServers

/-- Register bank for the verified partial summation routine. -/
def prepTabulateBank : Fin 32 → Fin 64 := fun i => ⟨32 + i.val, by have := i.isLt; omega⟩

/-- Register bank for the packed region copy. Its destination is the output at slot 2
and its logical offset is prepared in slot 24. -/
def prepCopyBank : Fin 13 → Fin 64 := ![23, 2, 24, 25, 26, 27, 28, 29, 30, 31, 3, 4, 6]

private theorem prepTabulateBank_inj : Function.Injective prepTabulateBank := by decide
private theorem prepCopyBank_inj : Function.Injective prepCopyBank := by decide

/-- Emit the prepared region when its candidate is valid. -/
def emitPreparedRegionCode : Code Basis.standard 64 :=
  .branch (.eq 4 5) (regionTabulateCode prepTabulateBank prepCopyBank) (.op (.copy 4 4))

/-- Add tabulation and packed output copy to one per-region callback. The callback keeps
flag 1 only for valid pair codes. Unused regions already contain zero bits. -/
def preparedRegionCode (prepare : Code Basis.standard 64) : Code Basis.standard 64 :=
  .seq prepare emitPreparedRegionCode

def preparedRegionSteps (n jStar T : ℕ) : ℕ :=
  let d := truncationBlocks (firstTreeStage n) jStar
  let q := 2 ^ lagrangeWidth jStar
  let B := regionBits (firstTreeStage n) jStar
  T + 110 * (d * q * B) + 24 * B + 9

/-- Data required by the tabulator after the array and factor tables have been filled.
The factor tables may use any entries on incompatible words as long as their complete
tabulation gives the prescribed region. -/
def PreparedTables {n jStar : ℕ} (W : ℕ) (hjStar : 1 ≤ jStar)
    (hJ : jStar < firstTreeStage n) (T : TwoBuild.Truncation (firstTreeStage n) jStar)
    (db : Bits n) (k : Fin (scannedPairs (firstTreeStage n) jStar)) (p : TabulationPair F2 T.labels)
    (x : Data 64) : Prop :=
  let B := regionBits (firstTreeStage n) jStar
  let d := truncationBlocks (firstTreeStage n) jStar
  let q := 2 ^ lagrangeWidth jStar
  let μ := summaryLength jStar 2
  ∃ (a phi temporary scratch : ℕ) (tables : Bits (q ^ d) × (Fin d → Bits (2 ^ μ * q))),
    x.regs 24 = k.val * B ∧
    prepScratchBase W n jStar ≤ temporary ∧ prepScratchBase W n jStar ≤ scratch ∧
    TabulateCall W d q μ a phi temporary scratch tables (x.comap prepTabulateBank) ∧
    RegionTabulateDestination W temporary scratch (2 ^ (μ * d)) (x.regs 2) (x.regs 24)
      (canonicalStoragePrefix hjStar hJ T db k.val) x.mem ∧
    ∀ j : Fin B, tabulateResult tables (Fin.cast (congrArg (2 ^ ·) (Nat.mul_comm d μ)) j) =
      canonicalRegion T db p j

/-- A preparation callback preserves the output prefix, recognizes whether the candidate
maps to a pair, and fills the two temporary tables in the valid branch. -/
def RegionPrepareSpec {n jStar : ℕ} (W time : ℕ) (hjStar : 1 ≤ jStar)
    (hJ : jStar < firstTreeStage n) (T : TwoBuild.Truncation (firstTreeStage n) jStar)
    (db : Bits n) (input : List ℕ) (prepare : Code Basis.standard 64) : Prop :=
  let N := scannedPairs (firstTreeStage n) jStar
  let base := prepOutputBase W n
  ∀ (k : Fin N) (s : Data 64), ContributionRegs k.val N base s →
    PrepInputInvariant W n jStar input s →
    Block.HoldsList base (pack W (canonicalStoragePrefix hjStar hJ T db k.val)) s.mem →
    ∃ x, ExecWithin W prepare s x time ∧ ContributionRegs k.val N base x ∧
      PrepInputInvariant W n jStar input x ∧
      Block.HoldsList base (pack W (canonicalStoragePrefix hjStar hJ T db k.val)) x.mem ∧
      match pairAt (canonicalPairIndex hjStar hJ T) k with
      | none => x.regs 4 = 0
      | some p => x.regs 4 = 1 ∧ PreparedTables W hjStar hJ T db k p x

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
theorem emitPreparedRegionCode_exec {W n jStar : ℕ} (hjStar : 1 ≤ jStar)
    (hJ : jStar < firstTreeStage n) (T : TwoBuild.Truncation (firstTreeStage n) jStar)
    (db : Bits n) (input : List ℕ)
    (k : Fin (scannedPairs (firstTreeStage n) jStar)) (x : Data 64)
    (hx : ContributionRegs k.val (scannedPairs (firstTreeStage n) jStar) (prepOutputBase W n) x)
    (hxI : PrepInputInvariant W n jStar input x)
    (hxp : Block.HoldsList (prepOutputBase W n) (pack W (canonicalStoragePrefix hjStar hJ T db k.val)) x.mem)
    (hready : match pairAt (canonicalPairIndex hjStar hJ T) k with
      | none => x.regs 4 = 0
      | some p => x.regs 4 = 1 ∧ PreparedTables W hjStar hJ T db k p x) :
    ∃ y, ExecWithin W emitPreparedRegionCode x y (preparedRegionSteps n jStar 0) ∧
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
    · exact (ExecWithin.branch_neg hbad hskip.within).mono (by dsimp only [preparedRegionSteps]; omega)
    · exact canonicalStoragePrefix_skip hjStar hJ T db k hpair ▸ hxp
  | some p =>
    rw [hpair] at hready
    obtain ⟨hflag, a, phi, temp, scratch, tabs, hindex, ht_after, hs_after, htab, hdst, hval⟩ := hready
    have hg : (Cond.eq (4 : Fin 64) 5).Holds x := by
      rw [Cond.holds_eq, hflag, hx.increment_eq]
    have hpBank : prepCopyBank 1 = 2 := rfl
    have hpOff : prepCopyBank 2 = 24 := rfl
    obtain ⟨y, hy, hyout, hymem, hybase, _, hyreg⟩ :=
      regionTabulateCode_execWithin prepTabulateBank prepCopyBank prepTabulateBank_inj
        prepCopyBank_inj (by decide) (by decide) htab hdst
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
    · apply (ExecWithin.branch_pos hg hy).mono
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

/-- Correctly preparing the tables suffices to advance the packed preprocessing output. -/
theorem preparedRegionCode_spec {W n jStar time : ℕ} (hjStar : 1 ≤ jStar)
    (hJ : jStar < firstTreeStage n) (T : TwoBuild.Truncation (firstTreeStage n) jStar)
    (db : Bits n) (input : List ℕ) (prepare : Code Basis.standard 64)
    (hprep : RegionPrepareSpec W time hjStar hJ T db input prepare) :
    PrepRegionSpec W n jStar (preparedRegionSteps n jStar time) _ input
      (canonicalStoragePrefix hjStar hJ T db) (preparedRegionCode prepare) := by
  intro i s hi hs hI hp
  let k : Fin (scannedPairs (firstTreeStage n) jStar) := ⟨i, hi⟩
  obtain ⟨x, hrun, hx, hxI, hxp, hready⟩ := hprep k s hs hI hp
  obtain ⟨y, hy, hRegs, hInv, hP⟩ := emitPreparedRegionCode_exec hjStar hJ T db input k x hx hxI hxp hready
  refine ⟨y, (hrun.seq hy).mono ?_, hRegs, hInv, hP⟩
  dsimp [preparedRegionSteps]
  omega

end DesignPIR.Lib.TwoServers
