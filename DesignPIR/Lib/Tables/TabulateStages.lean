import DesignPIR.Lib.Tables.TabulateContraction

/-! # Contracting the full sequence of coordinates -/

namespace DesignPIR.Lib.Tables

set_option autoImplicit false

open Cslib.WordRAM TabulateReg

namespace ContractionStage

variable {W d q μ : ℕ}

/-- Registers at the start of a contraction stage. -/
def ControlRegs (c : ContractionStage W d q μ) (x : Data 32) : Prop :=
  x.regs wordSize = W ∧ x.regs alphabet = q ∧ x.regs source = c.inputAddr ∧
  x.regs dest = c.outputAddr ∧ x.regs factor = c.factorAddr ∧ x.regs summaryCount = c.radix ∧
  x.regs TabulateReg.stride = c.stride ∧ x.regs count = c.prevCount ∧
  x.regs one = 1 ∧ x.regs two = 2 ∧ x.regs stage = c.index.val ∧ x.regs factorWords = c.factorLen

/-- The registers carry the next stage index, next stride and swapped scratch addresses. -/
def FinishedRegs (c : ContractionStage W d q μ) (x : Data 32) : Prop :=
  x.regs wordSize = W ∧ x.regs alphabet = q ∧ x.regs source = c.outputAddr ∧
  x.regs dest = c.inputAddr ∧ x.regs factor = c.factorAddr + c.factorLen ∧
  x.regs summaryCount = c.radix ∧ x.regs TabulateReg.stride = c.nextStride ∧
  x.regs count = c.nextCount ∧ x.regs one = 1 ∧ x.regs two = 2 ∧
  x.regs stage = c.index.val + 1 ∧ x.regs factorWords = c.factorLen

/-- Contract one coordinate, at cost linear in the number of letter/entry pairs. -/
theorem tabulate_stage_exec (c : ContractionStage W d q μ) {x : Data 32}
    (hW : 2 ≤ W) (hq : 0 < q) (hdf : Fits W d) (hqf : Fits W q)
    (hsrc : Fits W (c.inputAddr + c.prevCount)) (hdest : Fits W (c.outputAddr + c.nextCount))
    (hphi : Fits W (c.factorAddr + c.factorLen)) (hrow : Fits W (c.radix * q))
    (hsep : DisjointWords c.outputAddr c.nextCount c.inputAddr c.prevCount)
    (hsepPhi : DisjointWords c.outputAddr c.nextCount c.factorAddr c.factorLen)
    (hx : c.Reads x) (hr : c.ControlRegs x) :
    ∃ y, ExecWithin W tabulateStageStep x y (c.nextCount * (18 * q + 15) + 12) ∧
      c.FinishedRegs y ∧
      (∀ e < c.nextCount, y.mem (c.outputAddr + e) = (tabulateStage c.tables (c.index + 1) e).val) ∧
      FrameWords x y c.outputAddr c.nextCount := by
  rcases hr with ⟨hw, ha, hsrcReg, hdestReg, hfactor, hr, hs, hc, h1, h2, hi, hfw⟩
  have hstride : c.stride * c.radix = c.nextStride := by
    rw [show c.nextStride = c.radix ^ (c.index.val + 1) from rfl, pow_succ]
  have hcount : c.prevCount / q * c.radix = c.nextCount :=
    (tabulate_stage_count_succ hq c.index.isLt).symm
  have hstrideF : Fits W c.nextStride := by
    apply hdest.of_le
    have hh : c.nextStride ≤ c.nextCount := by
      change c.nextStride ≤ c.nextStride * q ^ (d - (c.index.val + 1))
      exact Nat.le_mul_of_pos_right _ (pow_pos hq _)
    omega
  have hcountF : Fits W c.nextCount := hdest.of_le (by omega)
  have hdivF : Fits W (c.prevCount / q) :=
    hsrc.of_le ((Nat.div_le_self _ _).trans (by omega))
  have hinc : Fits W (c.index.val + 1) := hdf.of_le c.index.isLt
  have hstrideF' : Fits W (c.stride * c.radix) := hstride ▸ hstrideF
  have hcountF' : Fits W (c.prevCount / q * c.radix) := hcount ▸ hcountF
  unfold tabulateStageStep
  wram_exec [hw, ha, hsrcReg, hdestReg, hfactor, hr, hs, hc, h1, h2, hi, hfw, hstrideF', hcountF', hdivF]
  apply WP.name
  intro y hy
  have hyReads : c.Reads y := by rw [hy]; exact hx
  have hyRegs : c.EntryRegs 0 y := by
    rw [hy]
    wram_simp [EntryRegs, hw, ha, hsrcReg, hdestReg, hfactor, hr, hs, hc, h1, h2, hstride, hcount]
  obtain ⟨z, hz, hzOut, hzFrame⟩ :=
    c.tabulate_entries_exec hW hq hsrc hdest hphi hrow hqf hsep hsepPhi hyReads hyRegs
  have hzWidth : z.regs wordSize = W := (hz.regs_eq (i := wordSize) (by decide)).trans (by rw [hy]; exact hw)
  have hzAlphabet : z.regs alphabet = q := (hz.regs_eq (i := alphabet) (by decide)).trans (by rw [hy]; exact ha)
  have hzSource : z.regs source = c.inputAddr := (hz.regs_eq (i := source) (by decide)).trans (by rw [hy]; exact hsrcReg)
  have hzDest : z.regs dest = c.outputAddr := (hz.regs_eq (i := dest) (by decide)).trans (by rw [hy]; exact hdestReg)
  have hzFactor : z.regs factor = c.factorAddr := (hz.regs_eq (i := factor) (by decide)).trans (by rw [hy]; exact hfactor)
  have hzSummary : z.regs summaryCount = c.radix := (hz.regs_eq (i := summaryCount) (by decide)).trans (by rw [hy]; exact hr)
  have hzNext : z.regs TabulateReg.nextStride = c.nextStride :=
    (hz.regs_eq (i := TabulateReg.nextStride) (by decide)).trans hyRegs.2.2.2.2.2.2.2.1
  have hzCount : z.regs count = c.nextCount :=
    (hz.regs_eq (i := count) (by decide)).trans hyRegs.2.2.2.2.2.2.2.2.1
  have hzOne : z.regs one = 1 := (hz.regs_eq (i := one) (by decide)).trans (by rw [hy]; exact h1)
  have hzTwo : z.regs two = 2 := (hz.regs_eq (i := two) (by decide)).trans (by rw [hy]; exact h2)
  have hzStage : z.regs stage = c.index.val := (hz.regs_eq (i := stage) (by decide)).trans (by rw [hy]; exact hi)
  have hzFactorWords : z.regs factorWords = c.factorLen := (hz.regs_eq (i := factorWords) (by decide)).trans (by rw [hy]; exact hfw)
  have hzf : FrameWords x z c.outputAddr c.nextCount := by rw [hy] at hzFrame; exact hzFrame
  apply WP.of_execWithin hz
  wram_exec [hzWidth, hzAlphabet, hzSource, hzDest, hzFactor, hzSummary,
    hzNext, hzCount, hzOne, hzTwo, hzStage, hzFactorWords, hphi, hinc]
  wram_simp [FinishedRegs, hzWidth, hzAlphabet, hzSource, hzDest, hzFactor, hzSummary,
    hzNext, hzCount, hzOne, hzTwo, hzStage, hzFactorWords]
  exact ⟨hzOut, hzf⟩

end ContractionStage


/-- The two scratch buffers exchange roles after each contraction. -/
def ScratchPair (scratch size src dst : ℕ) : Prop :=
  (src = scratch ∧ dst = scratch + size) ∨ (src = scratch + size ∧ dst = scratch)

/-- Registers and buffer positions at the start of stage `i`. -/
structure TabulateStageRegs (W d q μ scratch phi i : ℕ) (x : Data 32) : Prop where
  width_eq : x.regs wordSize = W
  degree_eq : x.regs degree = d
  alphabet_eq : x.regs alphabet = q
  summary_eq : x.regs summaryCount = 2 ^ μ
  stride_eq : x.regs stride = (2 ^ μ) ^ i
  count_eq : x.regs count = tabulateStageCount q (2 ^ μ) d i
  factor_eq : x.regs factor = phi + i * tableWords W (2 ^ μ * q)
  factor_words_eq : x.regs factorWords = tableWords W (2 ^ μ * q)
  stage_eq : x.regs stage = i
  one_eq : x.regs one = 1
  two_eq : x.regs two = 2
  buffers : ScratchPair scratch (2 ^ (μ * d)) (x.regs source) (x.regs dest)

private theorem scratch_pair_swap {scratch size src dst : ℕ} (h : ScratchPair scratch size src dst) :
    ScratchPair scratch size dst src := by
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Or.inr ⟨h₂,h₁⟩
  · exact Or.inl ⟨h₂,h₁⟩

theorem scratch_pair_bounds {scratch size src dst : ℕ} (h : ScratchPair scratch size src dst) :
    scratch ≤ src ∧ src + size ≤ scratch + 2 * size ∧
      scratch ≤ dst ∧ dst + size ≤ scratch + 2 * size := by
  unfold ScratchPair at h
  rcases h with h | h <;> omega

private theorem scratch_pair_disjoint {scratch size src dst n m : ℕ}
    (h : ScratchPair scratch size src dst) (hn : n ≤ size) (hm : m ≤ size) :
    DisjointWords dst m src n := by
  unfold ScratchPair at h
  unfold DisjointWords
  rcases h with h | h <;> omega

/-- The stage loop produces the contracted values in one of its two scratch buffers. -/
theorem tabulate_stages_exec {W d q μ scratch phi : ℕ} {x : Data 32}
    (tables : Bits (q ^ d) × (Fin d → Bits (2 ^ μ * q))) (hW : 2 ≤ W) (hq : 0 < q)
    (hqs : q ≤ 2 ^ μ) (hdf : Fits W d) (hqf : Fits W q) (hsq : Fits W (2 ^ μ * q))
    (hs : Fits W (scratch + 2 * 2 ^ (μ * d)))
    (hp : Fits W (phi + d * tableWords W (2 ^ μ * q)))
    (hsep : DisjointWords scratch (2 * 2 ^ (μ * d)) phi (d * tableWords W (2 ^ μ * q)))
    (hφ : ∀ i : Fin d, PackedTableAt W x (phi + i.val * tableWords W (2 ^ μ * q)) (tables.2 i))
    (hx : ∀ e < tabulateStageCount q (2 ^ μ) d 0,
      x.mem (x.regs source + e) = (tabulateStage tables 0 e).val)
    (hr : TabulateStageRegs W d q μ scratch phi 0 x) :
    ∃ y, ExecWithin W (.loop (.lt stage degree) tabulateStageStep) x y
        (d * (45 * q * 2 ^ (μ * d) + 2) + 2) ∧
      TabulateStageRegs W d q μ scratch phi d y ∧
      (∀ e : Fin (2 ^ (μ * d)), y.mem (y.regs source + e) = (tabulateResult tables e).val) ∧
      FrameWords x y scratch (2 * 2 ^ (μ * d)) := by
  let B := 2 ^ (μ * d)
  let L := tableWords W (2 ^ μ * q)
  have hB : 1 ≤ B := Nat.one_le_two_pow
  have hrad : 0 < 2 ^ μ := by simp
  have hL (i : Fin d) : (WordRAM.pack W (tables.2 i)).length = L :=
    length_pack_eq_table_words (by omega) (Nat.mul_pos hrad hq) _
  let P (i : ℕ) (y : Data 32) := TabulateStageRegs W d q μ scratch phi i y ∧
    (∀ e < tabulateStageCount q (2 ^ μ) d i,
      y.mem (y.regs source + e) = (tabulateStage tables i e).val) ∧
    FrameWords x y scratch (2 * B)
  have hstart : P (x.regs stage) x := by rw [hr.stage_eq]; exact ⟨hr, hx, fun _ _ => rfl⟩
  have hbody (y : Data 32) (hy : P (y.regs stage) y) (hi : y.regs stage < d) :
      ∃ z, ExecWithin W tabulateStageStep y z (45 * q * B) ∧
        P (y.regs stage + 1) z ∧ z.regs stage = y.regs stage + 1 := by
    let i : Fin d := ⟨y.regs stage, hi⟩
    let c : ContractionStage W d q μ :=
      ⟨tables, i, y.regs source, y.regs dest, phi + i.val * L⟩
    have hcl : c.factorLen = L := hL i
    have hprev : c.prevCount ≤ B := by
      simpa only [B, ← pow_mul] using tabulate_stage_count_le hqs (Nat.le_of_lt hi)
    have hnext : c.nextCount ≤ B := by
      simpa only [B, ← pow_mul] using tabulate_stage_count_le hqs hi
    have hspan : i.val * L + L ≤ d * L := by
      rw [← Nat.add_one_mul]
      exact Nat.mul_le_mul_right L hi
    obtain ⟨hrs, hrse, hrd, hrde⟩ := scratch_pair_bounds hy.1.buffers
    change scratch ≤ c.inputAddr at hrs
    change c.inputAddr + B ≤ scratch + 2 * B at hrse
    change scratch ≤ c.outputAddr at hrd
    change c.outputAddr + B ≤ scratch + 2 * B at hrde
    have hcs : Fits W (c.inputAddr + c.prevCount) := hs.of_le (by change _ ≤ scratch + 2 * B; omega)
    have hcd : Fits W (c.outputAddr + c.nextCount) := hs.of_le (by change _ ≤ scratch + 2 * B; omega)
    have hcf : Fits W (c.factorAddr + c.factorLen) := by
      apply hp.of_le
      change phi + i.val * L + c.factorLen ≤ phi + d * L
      rw [hcl]
      omega
    have hsep' : DisjointWords c.outputAddr c.nextCount c.inputAddr c.prevCount :=
      scratch_pair_disjoint hy.1.buffers hprev hnext
    have hdphi : DisjointWords c.outputAddr c.nextCount c.factorAddr c.factorLen := by
      unfold DisjointWords
      change c.outputAddr + c.nextCount ≤ phi + i.val * L ∨ phi + i.val * L + c.factorLen ≤ c.outputAddr
      rw [hcl]
      change scratch + 2 * B ≤ phi ∨ phi + d * L ≤ scratch at hsep
      omega
    have hsphi : DisjointWords scratch (2 * B) c.factorAddr c.factorLen := by
      unfold DisjointWords
      change scratch + 2 * B ≤ phi + i.val * L ∨ phi + i.val * L + c.factorLen ≤ scratch
      rw [hcl]
      change scratch + 2 * B ≤ phi ∨ phi + d * L ≤ scratch at hsep
      omega
    have hcReads : c.Reads y := ⟨hy.2.1, packed_table_at_frame hy.2.2 hsphi (hφ i)⟩
    have hcRegs : c.ControlRegs y := by
      refine ⟨hy.1.width_eq, hy.1.alphabet_eq, rfl, rfl, hy.1.factor_eq,
        hy.1.summary_eq, hy.1.stride_eq, hy.1.count_eq, hy.1.one_eq, hy.1.two_eq, rfl, ?_⟩
      rw [hcl]
      exact hy.1.factor_words_eq
    obtain ⟨z, hz, hzRegs, hzOut, hzFrame⟩ :=
      c.tabulate_stage_exec hW hq hdf hqf hcs hcd hcf hsq hsep' hdphi hcReads hcRegs
    rcases hzRegs with ⟨hw, ha, hs', hd', hf, hsm, hst, hco, hone, htwo, hidx, hfw⟩
    have hcost : c.nextCount * (18 * q + 15) + 12 ≤ 45 * q * B := calc
      _ ≤ B * (33 * q) + 12 := Nat.add_le_add_right (Nat.mul_le_mul hnext (by omega)) _
      _ ≤ B * (33 * q) + B * (12 * q) :=
        Nat.add_le_add_left (by have := Nat.mul_le_mul hB hq; nlinarith) _
      _ = _ := by ring
    refine ⟨z, hz.mono hcost, ⟨?_, ?_, ?_⟩, hidx⟩
    · refine ⟨hw, (hz.regs_eq (i := degree) (by decide)).trans hy.1.degree_eq, ha, hsm, hst,
        hco, ?_, hfw.trans hcl, hidx, hone, htwo, ?_⟩
      · rw [hf, hcl]
        change phi + i.val * L + L = phi + (i.val + 1) * L
        rw [Nat.add_one_mul, Nat.add_assoc]
      · rw [hs', hd']
        exact scratch_pair_swap hy.1.buffers
    · rw [hs']
      exact hzOut
    · exact frame_words_trans hy.2.2 (frame_words_of_subrange hzFrame hrd (by omega))
  obtain ⟨y, hey, hy, -⟩ := ExecWithin.loop_count (body := tabulateStageStep) P
    (fun y hp => hp.1.degree_eq) hbody (by rw [hr.stage_eq]; omega) hstart
  refine ⟨y, hey.mono (by rw [hr.stage_eq, Nat.sub_zero]), hy.1, ?_, hy.2.2⟩
  intro e
  have he : e.val < tabulateStageCount q (2 ^ μ) d d := by
    simp [tabulateStageCount, ← pow_mul]
  rw [hy.2.1 _ he, tabulate_stage_final tables e]

end DesignPIR.Lib.Tables
