import DesignPIR.Lib.Summaries.LoweringCheck
import CslibFrontier.Computability.WordRAM.Call

/-! Expanding and validating the arithmetic fields of a lowering row. -/

namespace DesignPIR.Lib.Summaries

open Cslib.WordRAM
open scoped Classical

private def loweringCheckBank : Fin 16 → Fin 23 := Fin.castLE (by decide)
private def nextIndicatorBank : Fin 11 → Fin 23 := ![1, 16, 3, 7, 17, 10, 18, 19, 20, 21, 22]
private def subsetIndicatorBank : Fin 11 → Fin 23 := ![2, 16, 3, 8, 17, 10, 18, 19, 20, 21, 22]

private theorem loweringCheckBank_inj : loweringCheckBank.Injective := by decide
private theorem nextIndicatorBank_inj : nextIndicatorBank.Injective := by decide
private theorem subsetIndicatorBank_inj : subsetIndicatorBank.Injective := by decide

/-- The two compact indicators are deposited into the current mask before validation.
The ambient width is in register `16`. Register `0` receives validity and
registers `1` and `2` receive the next and subset masks. The current mask, keep bit,
scheduled size, node bound, compact indicators and node are in registers `3`–`9`. -/
def loweringExpandCode : Code Basis.standard 23 :=
  .seq (depositMaskCode.rename nextIndicatorBank) <|
  .seq (depositMaskCode.rename subsetIndicatorBank) <|
  loweringCheckCode.rename loweringCheckBank

/-- Logical result of checking one row whose packed fields have already been extracted. -/
noncomputable def loweringFieldsResult (current width keep size nodeBound nextIndicator subsetIndicator node : ℕ) :
    Option DecodedLowering :=
  let (next, count) := depositMask current nextIndicator width
  let subset := (depositMask current subsetIndicator width).1
  if loweringCheck current next subset keep size nodeBound nextIndicator subsetIndicator node count then
    if keep = 1 then some ⟨true, current, current, 0, 0⟩
    else some ⟨false, current, next, subset, node⟩
  else none

/-- The parser and the arithmetic validator check the same fields. -/
theorem decodeLoweringRow_eq_loweringFieldsResult (read : TraceFieldReader) (j step start current : ℕ) :
    decodeLoweringRow read j step start current =
      loweringFieldsResult current (lagrangeWidth (j + 1)) (read start 1)
        (2 * (j + 1) - 1 - step) (loweringNodeCount (j + 1) (2 * (j + 1) - 1 - step))
        (read (start + 1) (2 * j + 1)) (read (start + 1 + (2 * j + 1)) (2 * j + 1))
        (read (start + 1 + 2 * (2 * j + 1)) (2 * j + 3)) := by
  unfold decodeLoweringRow loweringFieldsResult
  split <;> simp [loweringCheck, *]

/-- The checked expansion runs in `24 * width + 34` instructions and retains all row
inputs. The validity flag agrees with `loweringFieldsResult`, and the masks agree
with the result whenever the row is accepted. -/
theorem loweringExpandCode_exec {W : ℕ} (hW : 0 < W) (x : Data 23)
    (hwidth : x.regs 16 ≤ W) (hwidthFit : Fits W (x.regs 16))
    (hcurrent : Fits W (x.regs 3)) (hn : Fits W (x.regs 7)) (hs : Fits W (x.regs 8)) :
    let result := loweringFieldsResult (x.regs 3) (x.regs 16) (x.regs 4) (x.regs 5)
      (x.regs 6) (x.regs 7) (x.regs 8) (x.regs 9)
    ∃ y, ExecWithin W loweringExpandCode x y (24 * x.regs 16 + 34) ∧
      y.regs 0 = result.isSome.toNat ∧
      (∀ row, result = some row → y.regs 1 = row.next ∧ y.regs 2 = row.subset) ∧
      y.regs 3 = x.regs 3 ∧ y.regs 4 = x.regs 4 ∧ y.regs 5 = x.regs 5 ∧
      y.regs 6 = x.regs 6 ∧ y.regs 7 = x.regs 7 ∧ y.regs 8 = x.regs 8 ∧
      y.regs 9 = x.regs 9 ∧ y.regs 16 = x.regs 16 ∧ y.mem = x.mem ∧
      (x.regs 3 < 2 ^ x.regs 16 → y.regs 1 < 2 ^ x.regs 16) := by
  let Dn := depositMask (x.regs 3) (x.regs 7) (x.regs 16)
  let Ds := depositMask (x.regs 3) (x.regs 8) (x.regs 16)
  obtain ⟨a, ha, hnapost, hnaframe⟩ := ExecWithin.rename_post nextIndicatorBank_inj
    (depositMaskCode_exec hW (x.comap nextIndicatorBank) hwidth hwidthFit hcurrent hn)
  obtain ⟨ha1, _, ha16, ha3, ha7, ham⟩ := hnapost
  change a.regs 1 = Dn.1 at ha1
  change a.regs 3 = x.regs 3 at ha3
  change a.regs 7 = x.regs 7 at ha7
  change a.regs 16 = x.regs 16 at ha16
  have ha4 := hnaframe 4 (by decide)
  have ha5 := hnaframe 5 (by decide)
  have ha6 := hnaframe 6 (by decide)
  have ha8 := hnaframe 8 (by decide)
  have ha9 := hnaframe 9 (by decide)
  obtain ⟨b, hb, hbpost, hbframe⟩ := ExecWithin.rename_post subsetIndicatorBank_inj
    (depositMaskCode_exec hW (a.comap subsetIndicatorBank) (by change a.regs 16 ≤ W; rwa [ha16])
      (by change Fits W (a.regs 16); rwa [ha16])
      (by change Fits W (a.regs 3); rwa [ha3]) (by change Fits W (a.regs 8); rwa [ha8]))
  obtain ⟨hb2, hb10, hb16, hb3, hb8, hbm⟩ := hbpost
  change b.regs 2 = (depositMask (a.regs 3) (a.regs 8) (a.regs 16)).1 at hb2
  change b.regs 10 = (depositMask (a.regs 3) (a.regs 8) (a.regs 16)).2 at hb10
  change b.regs 16 = a.regs 16 at hb16
  change b.regs 3 = a.regs 3 at hb3
  change b.regs 8 = a.regs 8 at hb8
  rw [ha3, ha8, ha16] at hb2 hb10
  change b.regs 2 = Ds.1 at hb2
  change b.regs 10 = Ds.2 at hb10
  have hb1 := (hbframe 1 (by decide)).trans ha1
  have hb4 := (hbframe 4 (by decide)).trans ha4
  have hb5 := (hbframe 5 (by decide)).trans ha5
  have hb6 := (hbframe 6 (by decide)).trans ha6
  have hb7 := (hbframe 7 (by decide)).trans ha7
  have hb9 := (hbframe 9 (by decide)).trans ha9
  have hmask : Fits W (b.regs 2) := by
    rw [hb2]
    exact (depositMask_mask_lt _ _ _).trans_le (Nat.pow_le_pow_right two_pos hwidth)
  obtain ⟨c, hc, hcpost, hcframe⟩ := ExecWithin.rename_post loweringCheckBank_inj
    (loweringCheckCode_exec hW (b.comap loweringCheckBank) hmask
      (by change Fits W (b.regs 7); rwa [hb7]) (by change Fits W (b.regs 8); rwa [hb8, ha8]))
  obtain ⟨hc0, hc1, hc2, hcf, hcm⟩ := hcpost
  have hcount (mask other n : ℕ) : (depositMask mask other n).2 = (depositMask mask 0 n).2 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [depositMask]
      split <;> simp [ih]
  have hcounts : Ds.2 = Dn.2 := (hcount _ _ _).trans (hcount _ _ _).symm
  change c.regs 0 = (if loweringCheck (b.regs 3) (b.regs 1) (b.regs 2) (b.regs 4)
    (b.regs 5) (b.regs 6) (b.regs 7) (b.regs 8) (b.regs 9) (b.regs 10) then 1 else 0) at hc0
  rw [hb3, ha3, hb1, hb2, hb4, hb5, hb6, hb7, hb8, ha8, hb9, hb10, hcounts] at hc0
  change c.regs 1 = (if b.regs 4 = 1 then b.regs 3 else b.regs 1) at hc1
  change c.regs 2 = (if b.regs 4 = 1 then 0 else b.regs 2) at hc2
  rw [hb4, hb3, ha3, hb1] at hc1
  rw [hb4, hb2] at hc2
  have htotal : ExecWithin W loweringExpandCode x c (24 * x.regs 16 + 34) := by
    unfold loweringExpandCode
    refine (ha.seq (hb.seq hc)).mono ?_
    change x.regs 16 * 12 + 7 + (a.regs 16 * 12 + 7 + 20) ≤ _
    rw [ha16]
    omega
  refine ⟨c, htotal, ?_, ?_, (hcf 3 (by decide) (by decide)).trans (hb3.trans ha3),
    (hcf 4 (by decide) (by decide)).trans hb4, (hcf 5 (by decide) (by decide)).trans hb5,
    (hcf 6 (by decide) (by decide)).trans hb6, (hcf 7 (by decide) (by decide)).trans hb7,
    (hcf 8 (by decide) (by decide)).trans (hb8.trans ha8),
    (hcf 9 (by decide) (by decide)).trans hb9,
    (hcframe 16 (by decide)).trans (hb16.trans ha16), hcm.trans (hbm.trans ham), ?_⟩
  · simp only [loweringFieldsResult]
    rw [hc0]
    split <;> rename_i hv
    · split <;> rfl
    · rfl
  · intro row hr
    simp only [loweringFieldsResult] at hr
    split at hr
    · split at hr <;> rename_i hk <;> cases hr <;> simp [hc1, hc2, hk, Dn, Ds]
    · contradiction
  · intro hcur
    rw [hc1]
    split
    · exact hcur
    · exact depositMask_mask_lt _ _ _

end DesignPIR.Lib.Summaries
