import DesignPIR.Lib.TreeServers.SelectorRowLookups
import DesignPIR.Lib.TreeBuild.Leaf

/-! Evaluate the final-stage coefficient rows and emit one packed summary per terminal. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM TreeBuild TreeClient RamKit Finset

/-- The final-stage query evaluated on each coefficient row, in terminal order. -/
def terminalQuerySummary {N d μ : ℕ} (packed : Bits N) (coefficients : Fin d → Fin μ → Bits N)
    (ν : Fin d) (bit : Fin μ) : F2 :=
  ∑ i : Fin N, packed i * coefficients ν bit i

private def querySummaryPrefix {μ : ℕ} (bits : Bits μ) (count : ℕ) : ℕ :=
  ∑ i ∈ range count, if hi : i < μ then (bits ⟨i, hi⟩).val * 2 ^ i else 0

private theorem query_summary_prefix_succ {μ k : ℕ} (bits : Bits μ) (hk : k < μ) :
    querySummaryPrefix bits (k + 1) = querySummaryPrefix bits k + (bits ⟨k, hk⟩).val * 2 ^ k := by
  simp [querySummaryPrefix, sum_range_succ, hk]

private theorem query_summary_prefix_lt {μ : ℕ} (bits : Bits μ) (k : ℕ) :
    querySummaryPrefix bits k < 2 ^ k := by
  induction k with
  | zero => simp [querySummaryPrefix]
  | succ k ih =>
      rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by rw [pow_succ]; omega]
      by_cases hk : k < μ
      · rw [query_summary_prefix_succ bits hk]
        exact Nat.add_lt_add_of_lt_of_le ih (by
          simpa using Nat.mul_le_mul_right (2 ^ k) (Nat.le_of_lt_succ (ZMod.val_lt (bits ⟨k, hk⟩))))
      · rw [show querySummaryPrefix bits (k + 1) = querySummaryPrefix bits k by
          simp [querySummaryPrefix, sum_range_succ, hk]]
        omega

private theorem query_summary_prefix_full {μ : ℕ} (bits : Bits μ) :
    querySummaryPrefix bits μ = (leafSummaryCode bits).val := by
  rw [leafSummaryCode_val, querySummaryPrefix, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => by simp [i.isLt]

private abbrev terminalQueryDotBank : Fin 12 → Fin 24 := Fin.natAdd 12

private def terminalQueryAccumulateCode : Code Basis.standard 24 :=
  .seq (.op (.bin .shiftLeft 10 10 7)) <|
  .seq (.op (.bin .add 9 9 10)) <|
  .seq (.op (.bin .add 7 7 11)) (.op (.bin .add 8 8 11))

private def terminalQueryBitCode : Code Basis.standard 24 :=
  .seq (.op (.load 10 8)) <|
  .seq (selectorPackedRowLookupCode terminalQueryDotBank 10 1 2 10) terminalQueryAccumulateCode

private def terminalQueryBlockSetup : Code Basis.standard 24 :=
  .seq (.op (.const 7 0)) (.op (.const 9 0))

private def terminalQueryBlockCode : Code Basis.standard 24 :=
  .seq terminalQueryBlockSetup (.loop (.lt 7 5) terminalQueryBitCode)

private def terminalQueryOutputAddress : Code Basis.standard 24 := .op (.bin .add 10 3 6)

private def terminalQueryCommitCode : Code Basis.standard 24 :=
  .seq terminalQueryOutputAddress <|
  .seq (.op (.store 10 9)) (.op (.bin .add 6 6 11))

private def terminalQuerySetup : Code Basis.standard 24 :=
  .seq (.op (.const 6 0)) <| .seq (.op (.copy 8 0)) (.op (.const 11 1))

/-- Registers 0–5 hold the row-pointer table base, packed query base, query dimension,
output base, terminal count, and block width. The pointer table is in terminal-major order.
The result occupies one word per terminal at the output base. -/
def terminalQuerySummariesCode : Code Basis.standard 24 :=
  .seq terminalQuerySetup (.loop (.lt 6 4) (.seq terminalQueryBlockCode terminalQueryCommitCode))

/-- Instruction budget for reading the coefficient rows and writing the terminal words. -/
def terminalQuerySummariesCost (N d μ : ℕ) : ℕ := 5 + d * (μ * (15 * N + 16) + 9)

/-- All six input registers are preserved. -/
theorem terminal_query_summaries_preserves_input :
    ∀ i : Fin 24, i.val < 6 → terminalQuerySummariesCode.Preserves i := by decide

private theorem terminal_query_block_preserves :
    ∀ i : Fin 24, i.val < 7 ∨ i = 11 → terminalQueryBlockCode.Preserves i := by decide

private theorem terminal_query_bit_preserves :
    ∀ i : Fin 24, i.val < 7 ∨ i = 11 → terminalQueryBitCode.Preserves i := by decide

private theorem terminal_query_bit_exec {W L N μ k base query : ℕ} {x : Data 24}
    (packed : Bits N) (rowBase : Fin μ → ℕ) (coefficients : Fin μ → Bits N)
    (summary : Bits μ) (hSummary : ∀ i, summary i = ∑ j : Fin N, packed j * coefficients i j)
    (hk : k < μ) (hμ : μ ≤ W) (hW : 0 < W)
    (hx1 : x.regs 1 = query) (hx2 : x.regs 2 = N)
    (hx7 : x.regs 7 = k) (hx8 : x.regs 8 = base + k)
    (hx9 : x.regs 9 = querySummaryPrefix summary k) (hx11 : x.regs 11 = 1)
    (hTableFit : Fits W (base + μ)) (hTableBound : base + μ ≤ L)
    (hQueryFit : Fits W (query + (pack W packed).length))
    (hQueryBound : query + (pack W packed).length ≤ L)
    (hPacked : Block.HoldsList query (pack W packed) x.mem)
    (hTable : x.mem (base + k) = rowBase ⟨k, hk⟩)
    (hRowFit : Fits W (rowBase ⟨k, hk⟩ + N)) (hRowBound : rowBase ⟨k, hk⟩ + N ≤ L)
    (hRow : BitsAt (rowBase ⟨k, hk⟩) x.mem (coefficients ⟨k, hk⟩)) :
    ∃ y, ExecBounded W L terminalQueryBitCode x y (15 * N + 14) ∧
      y.regs 7 = k + 1 ∧ y.regs 8 = base + (k + 1) ∧
      y.regs 9 = querySummaryPrefix summary (k + 1) ∧ y.mem = x.mem := by
  let a := x.set 10 (x.mem (x.regs 8))
  have ha : ExecBounded (B := Basis.standard) W L (.op (.load 10 8)) x a 1 :=
    ExecBounded.load (by rw [hx8]; omega)
  have ha10 : a.regs 10 = rowBase ⟨k, hk⟩ := by
    rw [show a.regs 10 = x.mem (x.regs 8) from Data.set_regs_self .., hx8, hTable]
  have ha1 : a.regs 1 = query := (Data.set_regs_of_ne (by decide) _).trans hx1
  have ha2 : a.regs 2 = N := (Data.set_regs_of_ne (by decide) _).trans hx2
  have hOutside (i : Fin 24) (hi : i.val < 12) : ∀ j, terminalQueryDotBank j ≠ i := by
    intro j h
    have hval := congrArg Fin.val h
    change 12 + j.val = i.val at hval
    omega
  obtain ⟨b, hb, hb10, hbFrame⟩ := selector_packed_row_lookup_execBounded
    (x := a) terminalQueryDotBank (Fin.natAdd_injective 12 12) 10 1 2 10
    (hOutside 1 (by decide)) (hOutside 2 (by decide)) (coefficients ⟨k, hk⟩) packed hW ha2
    (ha10.symm ▸ hRowFit) (ha10.symm ▸ hRowBound) (ha1.symm ▸ hQueryFit)
    (ha1.symm ▸ hQueryBound) (ha10.symm ▸ hRow) (ha1.symm ▸ hPacked)
  have hbRegs (i : Fin 24) (hi : i.val < 12) (hNe : i ≠ 10) : b.regs i = x.regs i :=
    (hbFrame.2 i hNe (hOutside i hi)).trans (Data.set_regs_of_ne hNe _)
  have hb7 := (hbRegs 7 (by decide) (by decide)).trans hx7
  have hb8 := (hbRegs 8 (by decide) (by decide)).trans hx8
  have hb9 := (hbRegs 9 (by decide) (by decide)).trans hx9
  have hb11 := (hbRegs 11 (by decide) (by decide)).trans hx11
  rw [← hSummary] at hb10
  have hSum : querySummaryPrefix summary k + ((summary ⟨k, hk⟩).val <<< k) =
      querySummaryPrefix summary (k + 1) := by
    rw [Nat.shiftLeft_eq, query_summary_prefix_succ summary hk]
  have hSumFit : Fits W (querySummaryPrefix summary (k + 1)) :=
    (query_summary_prefix_lt summary (k + 1)).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hShiftFit : Fits W ((summary ⟨k, hk⟩).val <<< k) :=
    hSumFit.of_le (by rw [← hSum]; omega)
  have hAddFit : Fits W (querySummaryPrefix summary k + ((summary ⟨k, hk⟩).val <<< k)) :=
    hSum ▸ hSumFit
  have hNext := hTableFit.of_le (show base + k + 1 ≤ base + μ by omega)
  have hkNext := hTableFit.of_le (show k + 1 ≤ base + μ by omega)
  obtain ⟨y, hy, hy7, hy8, hy9, hyMem⟩ : ∃ y, Exec W terminalQueryAccumulateCode b y 4 ∧
      y.regs 7 = k + 1 ∧ y.regs 8 = base + (k + 1) ∧
      y.regs 9 = querySummaryPrefix summary (k + 1) ∧ y.mem = x.mem := by
    unfold terminalQueryAccumulateCode
    wram_exec [hb7, hb8, hb9, hb10, hb11, hShiftFit, hAddFit, hNext, hkNext]
    refine ⟨?_, ?_, ?_, hbFrame.1⟩ <;>
      wram_simp [hb7, hb8, hb9, hb10, hb11, hSum, Nat.add_assoc]
  exact ⟨y, (ha.seq (hb.seq (ExecBounded.of_execWithin_regOnly (by decide) hy.within))).mono
    (by omega), hy7, hy8, hy9, hyMem⟩

private theorem terminal_query_block_exec {W L N μ base query : ℕ} {x : Data 24}
    (packed : Bits N) (rowBase : Fin μ → ℕ) (coefficients : Fin μ → Bits N)
    (summary : Bits μ) (hSummary : ∀ i, summary i = ∑ j : Fin N, packed j * coefficients i j)
    (hμ : μ ≤ W) (hW : 0 < W)
    (hx1 : x.regs 1 = query) (hx2 : x.regs 2 = N) (hx5 : x.regs 5 = μ)
    (hx8 : x.regs 8 = base) (hx11 : x.regs 11 = 1)
    (hTableFit : Fits W (base + μ)) (hTableBound : base + μ ≤ L)
    (hQueryFit : Fits W (query + (pack W packed).length))
    (hQueryBound : query + (pack W packed).length ≤ L)
    (hPacked : Block.HoldsList query (pack W packed) x.mem)
    (hTable : ∀ i : Fin μ, x.mem (base + i.val) = rowBase i)
    (hRowFit : ∀ i, Fits W (rowBase i + N)) (hRowBound : ∀ i, rowBase i + N ≤ L)
    (hRow : ∀ i, BitsAt (rowBase i) x.mem (coefficients i)) :
    ∃ y, ExecBounded W L terminalQueryBlockCode x y (μ * (15 * N + 16) + 4) ∧
      y.regs 8 = base + μ ∧ y.regs 9 = (leafSummaryCode summary).val ∧ y.mem = x.mem := by
  have hZero := fits_zero W
  obtain ⟨a, ha, ha7, ha8, ha9, haMem⟩ : ∃ a, Exec W terminalQueryBlockSetup x a 2 ∧
      a.regs 7 = 0 ∧ a.regs 8 = base ∧
      a.regs 9 = querySummaryPrefix summary 0 ∧ a.mem = x.mem := by
    unfold terminalQueryBlockSetup
    wram_exec [hZero]
    exact ⟨rfl, hx8, by simp [querySummaryPrefix], rfl⟩
  let I (remaining : ℕ) (_ : Unit) (s : Data 24) : Prop :=
    remaining ≤ μ ∧
      (∀ i : Fin 24, i.val < 7 ∨ i = 11 → s.regs i = x.regs i) ∧
      s.regs 7 = μ - remaining ∧ s.regs 8 = base + (μ - remaining) ∧
      s.regs 9 = querySummaryPrefix summary (μ - remaining) ∧ s.mem = x.mem
  have haRegs (i : Fin 24) (hi : i.val < 7 ∨ i = 11) : a.regs i = x.regs i :=
    ha.regs_eq ((by decide : ∀ i : Fin 24, i.val < 7 ∨ i = 11 → terminalQueryBlockSetup.Preserves i) i hi)
  have hI : I μ () a := by
    exact ⟨le_rfl, haRegs, by simpa using ha7, by simpa using ha8, by simpa using ha9, haMem⟩
  obtain ⟨y, hy, hyI⟩ := ExecBounded.loop_invariant_state_additive
    (cond := .lt 7 5) (code := terminalQueryBitCode) (C := 0) (D := 15 * N + 14)
    I id (fun _ => 0)
    (by
      intro s z hz
      rcases hz with ⟨_, hr, hc, _, _, _⟩
      simp [Cond.holds_lt, hc, hr 5 (by decide), hx5])
    (by
      intro rem s z hz
      rcases hz with ⟨hrem, hr, hc, ht, hv, hm⟩
      let k := μ - (rem + 1)
      have hk : k < μ := by dsimp [k]; omega
      refine ⟨Cond.holds_lt.mpr (by rw [hc, hr 5 (by decide), hx5]; exact hk), ?_⟩
      obtain ⟨u, hu, hu7, hu8, hu9, huMem⟩ := terminal_query_bit_exec packed rowBase coefficients summary
        hSummary hk hμ hW ((hr 1 (by decide)).trans hx1) ((hr 2 (by decide)).trans hx2)
        hc ht hv ((hr 11 (by decide)).trans hx11) hTableFit hTableBound hQueryFit hQueryBound
        (hm.symm ▸ hPacked) (hm.symm ▸ hTable ⟨k, hk⟩) (hRowFit ⟨k, hk⟩)
        (hRowBound ⟨k, hk⟩) (hm.symm ▸ hRow ⟨k, hk⟩)
      have hNext : k + 1 = μ - rem := by dsimp [k]; omega
      refine ⟨u, by simpa using hu, by
        exact ⟨by omega, fun i hi => (hu.regs_eq (terminal_query_bit_preserves i hi)).trans (hr i hi),
          hu7.trans hNext, hu8.trans (congrArg (base + ·) hNext),
          hu9.trans (congrArg (querySummaryPrefix summary) hNext), huMem.trans hm⟩⟩)
    (s := ()) hI
  rcases hyI with ⟨_, _, _, hy8, hy9, hyMem⟩
  have he := (ExecBounded.of_execWithin_regOnly (by decide) ha.within).seq hy
  refine ⟨y, he.mono (by simp [Nat.add_assoc, Nat.mul_comm]; omega), by simpa using hy8, ?_, hyMem⟩
  rw [hy9, Nat.sub_zero, query_summary_prefix_full]

private theorem terminal_query_commit_exec {W L out d j : ℕ} {x : Data 24}
    (hx3 : x.regs 3 = out) (hx6 : x.regs 6 = j) (hx11 : x.regs 11 = 1)
    (hj : j < d) (hFit : Fits W (out + d)) (hBound : out + d ≤ L) :
    ∃ y, ExecBounded W L terminalQueryCommitCode x y 3 ∧
      y.regs 6 = j + 1 ∧ y.mem = Function.update x.mem (out + j) (x.regs 9) := by
  let a := x.set 10 (out + j)
  let b := a.write (out + j) (x.regs 9)
  have ha : ExecBounded W L terminalQueryOutputAddress x a 1 := by
    have h : Fits W (BinOp.add.eval (x.regs 3) (x.regs 6)) := by
      simpa [BinOp.eval, hx3, hx6] using hFit.of_le (show out + j ≤ out + d by omega)
    unfold terminalQueryOutputAddress
    simpa [a, BinOp.eval, hx3, hx6] using
      (ExecBounded.bin (L := L) (d := 10) (f := .add) (i := 3) (j := 6) h)
  have ha10 : a.regs 10 = out + j := Data.set_regs_self ..
  have ha9 : a.regs 9 = x.regs 9 := Data.set_regs_of_ne (by decide) _
  have hb : ExecBounded (B := Basis.standard) W L (.op (.store 10 9)) a b 1 := by
    simpa only [b, ha10, ha9] using
      (ExecBounded.store (B := Basis.standard) (w := W) (L := L) (x := a) (a := 10) (s := 9)
        (by rw [ha10]; omega))
  have hb6 : b.regs 6 = j :=
    (Data.set_regs_of_ne (by decide : (6 : Fin 24) ≠ 10) (out + j)).trans hx6
  have hb11 : b.regs 11 = 1 :=
    (Data.set_regs_of_ne (by decide : (11 : Fin 24) ≠ 10) (out + j)).trans hx11
  have hc : ExecBounded (B := Basis.standard) W L (.op (.bin .add 6 6 11)) b
      (b.set 6 (j + 1)) 1 := by
    have h : Fits W (BinOp.add.eval (b.regs 6) (b.regs 11)) := by
      simpa [BinOp.eval, hb6, hb11] using hFit.of_le (show j + 1 ≤ out + d by omega)
    simpa [BinOp.eval, hb6, hb11] using (ExecBounded.bin (L := L) (d := 6) (f := .add) (i := 6) (j := 11) h)
  exact ⟨_, ha.seq (hb.seq hc), Data.set_regs_self .., rfl⟩

/-- Evaluate the packed query on the coefficient rows and emit the exact terminal summary words.
The output interval is disjoint from the pointer table, packed query, and coefficient rows. -/
theorem terminal_query_summaries_execBounded {W L N d μ tableBase queryBase summaryBase : ℕ}
    {x : Data 24} (packed : Bits N) (rowBase : Fin d → Fin μ → ℕ)
    (coefficients : Fin d → Fin μ → Bits N)
    (hW : 0 < W) (hWidth : μ ≤ W)
    (hx0 : x.regs 0 = tableBase) (hx1 : x.regs 1 = queryBase) (hx2 : x.regs 2 = N)
    (hx3 : x.regs 3 = summaryBase) (hx4 : x.regs 4 = d) (hx5 : x.regs 5 = μ)
    (hTableFit : Fits W (tableBase + d * μ)) (hTableBound : tableBase + d * μ ≤ L)
    (hQueryFit : Fits W (queryBase + (pack W packed).length))
    (hQueryBound : queryBase + (pack W packed).length ≤ L)
    (hOutputFit : Fits W (summaryBase + d)) (hOutputBound : summaryBase + d ≤ L)
    (hRowFit : ∀ ν i, Fits W (rowBase ν i + N)) (hRowBound : ∀ ν i, rowBase ν i + N ≤ L)
    (hTableSep : tableBase + d * μ ≤ summaryBase ∨ summaryBase + d ≤ tableBase)
    (hQuerySep : queryBase + (pack W packed).length ≤ summaryBase ∨ summaryBase + d ≤ queryBase)
    (hRowSep : ∀ ν i, rowBase ν i + N ≤ summaryBase ∨ summaryBase + d ≤ rowBase ν i)
    (hTable : ∀ (ν : Fin d) (i : Fin μ),
      x.mem (tableBase + ν.val * μ + i.val) = rowBase ν i)
    (hPacked : Block.HoldsList queryBase (pack W packed) x.mem)
    (hRow : ∀ ν i, BitsAt (rowBase ν i) x.mem (coefficients ν i)) :
    ∃ y, ExecBounded W L terminalQuerySummariesCode x y (terminalQuerySummariesCost N d μ) ∧
      (∀ ν : Fin d, y.mem (summaryBase + ν.val) =
        (leafSummaryCode (terminalQuerySummary packed coefficients ν)).val) ∧
      (∀ a, a < summaryBase ∨ summaryBase + d ≤ a → y.mem a = x.mem a) ∧
      ∀ i : Fin 24, i.val < 6 → y.regs i = x.regs i := by
  let word (ν : Fin d) := (leafSummaryCode (terminalQuerySummary packed coefficients ν)).val
  let I (remaining : ℕ) (_ : Unit) (s : Data 24) : Prop :=
    remaining ≤ d ∧ (∀ i : Fin 24, i.val < 6 → s.regs i = x.regs i) ∧
      s.regs 6 = d - remaining ∧ s.regs 8 = tableBase + (d - remaining) * μ ∧ s.regs 11 = 1 ∧
      (∀ ν : Fin d, ν.val < d - remaining → s.mem (summaryBase + ν.val) = word ν) ∧
      ∀ a, a < summaryBase ∨ summaryBase + d ≤ a → s.mem a = x.mem a
  have hZero := fits_zero W
  have hOne := fits_one hW.ne'
  obtain ⟨s, hs, hs6, hs8, hs11, hsMem⟩ : ∃ s, Exec W terminalQuerySetup x s 3 ∧
      s.regs 6 = 0 ∧ s.regs 8 = tableBase ∧ s.regs 11 = 1 ∧ s.mem = x.mem := by
    unfold terminalQuerySetup
    wram_exec [hZero, hOne]
    exact ⟨rfl, hx0, rfl, rfl⟩
  have hI : I d () s := by
    refine ⟨le_rfl, fun i hi => hs.regs_eq
      ((by decide : ∀ i : Fin 24, i.val < 6 → terminalQuerySetup.Preserves i) i hi),
      by simpa using hs6, by simpa using hs8, hs11, ?_, fun a _ => congrFun hsMem a⟩
    simp
  obtain ⟨y, hy, hyI⟩ := ExecBounded.loop_invariant_state_additive
    (cond := .lt 6 4) (code := .seq terminalQueryBlockCode terminalQueryCommitCode)
    (C := 0) (D := μ * (15 * N + 16) + 7) I id (fun _ => 0)
    (by
      intro a z hz
      rcases hz with ⟨_, hr, hc, _, _, _, _⟩
      simp [Cond.holds_lt, hc, hr 4 (by decide), hx4])
    (by
      intro rem _ t hz
      rcases hz with ⟨hrem, hr, hc, ht, ho, hw, hm⟩
      let j := d - (rem + 1)
      have hj : j < d := by dsimp [j]; omega
      let ν : Fin d := ⟨j, hj⟩
      have hNext : j + 1 = d - rem := by dsimp [j]; omega
      refine ⟨Cond.holds_lt.mpr (by rw [hc, hr 4 (by decide), hx4]; exact hj), ?_⟩
      have hTableEnd : tableBase + j * μ + μ ≤ tableBase + d * μ := by
        rw [Nat.add_assoc, ← Nat.succ_mul]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right μ (by omega)) _
      have htRead (i : Fin μ) : t.mem (tableBase + j * μ + i.val) = rowBase ν i := by
        rw [hm _ (by have := i.isLt; rcases hTableSep with h | h <;> omega)]
        exact hTable ν i
      have hqRead : Block.HoldsList queryBase (pack W packed) t.mem := by
        intro k
        change t.mem (queryBase + k.val) = (pack W packed)[k.val]
        have hk : k.val < (pack W packed).length := k.isLt
        rw [hm _ (by rcases hQuerySep with h | h <;> omega)]
        exact hPacked k
      have hrRead (i : Fin μ) : BitsAt (rowBase ν i) t.mem (coefficients ν i) := by
        intro k
        rw [hm _ (by have := k.isLt; rcases hRowSep ν i with h | h <;> omega)]
        exact hRow ν i k
      obtain ⟨u, hu, hu8, hu9, huMem⟩ := terminal_query_block_exec packed (rowBase ν) (coefficients ν)
        (terminalQuerySummary packed coefficients ν) (fun _ => rfl) hWidth hW
        ((hr 1 (by decide)).trans hx1) ((hr 2 (by decide)).trans hx2)
        ((hr 5 (by decide)).trans hx5) ht ho (hTableFit.of_le hTableEnd)
        (hTableEnd.trans hTableBound) hQueryFit hQueryBound hqRead htRead
        (hRowFit ν) (hRowBound ν) hrRead
      have huReg (i : Fin 24) (hi : i.val < 7 ∨ i = 11) : u.regs i = t.regs i :=
        hu.regs_eq (terminal_query_block_preserves i hi)
      obtain ⟨v, hv, hv6, hvMem⟩ := terminal_query_commit_exec
        ((huReg 3 (by decide)).trans ((hr 3 (by decide)).trans hx3))
        ((huReg 6 (by decide)).trans hc) ((huReg 11 (by decide)).trans ho) hj hOutputFit hOutputBound
      change v.mem = Function.update u.mem (summaryBase + j) (u.regs 9) at hvMem
      have hvReg (i : Fin 24) (hi : i.val < 6 ∨ i = 8 ∨ i = 11) : v.regs i = u.regs i :=
        hv.regs_eq
          ((by decide : ∀ i : Fin 24, i.val < 6 ∨ i = 8 ∨ i = 11 → terminalQueryCommitCode.Preserves i) i hi)
      have hv8 : v.regs 8 = tableBase + (d - rem) * μ := by
        rw [hvReg 8 (by decide), hu8, ← hNext, Nat.add_assoc, Nat.succ_mul]
      refine ⟨v, (hu.seq hv).mono (by simp), ?_⟩
      refine ⟨by omega, fun i hi => (hvReg i (Or.inl hi)).trans
        ((huReg i (Or.inl (by omega))).trans (hr i hi)), hv6.trans hNext, hv8,
        (hvReg 11 (by decide)).trans ((huReg 11 (by decide)).trans ho), ?_, ?_⟩
      · intro i hi
        rw [hvMem, huMem, Function.update_apply]
        by_cases hEq : i.val = j
        · have hFin : i = ν := Fin.ext hEq
          simp [hFin, hu9, word, ν]
        · have hNe : summaryBase + i.val ≠ summaryBase + j := by omega
          rw [ite_eq_right hNe]
          apply hw
          omega
      · intro addr ha
        rw [hvMem, huMem, Function.update_apply, ite_eq_right (by omega)]
        exact hm addr ha)
    (s := ()) hI
  rcases hyI with ⟨_, hr, _, _, _, hw, hm⟩
  have he := (ExecBounded.of_execWithin_regOnly (by decide) hs.within).seq hy
  refine ⟨y, he.mono (by simp [terminalQuerySummariesCost, Nat.add_assoc, Nat.mul_comm]; omega), ?_, hm, hr⟩
  intro ν
  exact hw ν (by simp)

end DesignPIR.Lib.TreeServers
