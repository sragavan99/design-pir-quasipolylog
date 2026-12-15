import DesignPIR.Lib.RAddr.WideDeposit
import DesignPIR.Lib.RAddr.WideLoweringCheck
import DesignPIR.Lib.Summaries.LoweringExpand

/-! Expand and validate packed lowering fields using two-word position masks. -/

namespace DesignPIR.Lib.RAddr

open Cslib.WordRAM Summaries
open scoped Classical

private def wideNextBank : Fin 16 → Fin 32 :=
  ![1, 20, 3, 22, 16, 7, 11, 12, 10, 13, 14, 15, 23, 24, 25, 26]

private def wideSubsetBank : Fin 16 → Fin 32 :=
  ![2, 21, 3, 22, 16, 8, 11, 12, 10, 13, 14, 15, 23, 24, 25, 26]

private def wideCheckBank : Fin 21 → Fin 32 :=
  ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 20, 21, 22, 27, 28]

/-- Interpret the extracted fields with the current mask in r3 and r22. Put the next
mask in r1 and r20 and the subset in r2 and r21, with the low word first. -/
def wideLoweringExpandCode : Code Basis.standard 32 :=
  .seq (depositTwoWordMaskCode.rename wideNextBank) <|
  .seq (depositTwoWordMaskCode.rename wideSubsetBank) (wideLoweringCheckCode.rename wideCheckBank)

theorem wideLoweringExpandCode_isRegOnly : IsRegOnlyCode wideLoweringExpandCode := by decide

private theorem depositMask_count_eq (mask a b n : ℕ) :
    (depositMask mask a n).2 = (depositMask mask b n).2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [depositMask]
    split <;> simp [ih]

/-- The two-word expansion implements the same logical parser as the one-word routine. -/
theorem wideLoweringExpandCode_exec {W : ℕ} (x : Data 32) (hW : 0 < W)
    (hwidthFit : Fits W (x.regs 16)) (hwidth : x.regs 16 ≤ 2 * W)
    (hcurLo : Fits W (x.regs 3)) (hcurHi : Fits W (x.regs 22))
    (hnext : Fits W (x.regs 7)) (hsubset : Fits W (x.regs 8)) :
    let current := twoWordValue W (x.regs 3) (x.regs 22)
    let result := loweringFieldsResult current (x.regs 16) (x.regs 4) (x.regs 5)
      (x.regs 6) (x.regs 7) (x.regs 8) (x.regs 9)
    ∃ y, ExecWithin W wideLoweringExpandCode x y (38 * x.regs 16 + 46) ∧
      y.regs 0 = result.isSome.toNat ∧
      (∀ row, result = some row → twoWordValue W (y.regs 1) (y.regs 20) = row.next ∧
        twoWordValue W (y.regs 2) (y.regs 21) = row.subset) ∧
      Fits W (y.regs 1) ∧ Fits W (y.regs 20) ∧ Fits W (y.regs 2) ∧ Fits W (y.regs 21) ∧ y.mem = x.mem := by
  dsimp only
  let current := twoWordValue W (x.regs 3) (x.regs 22)
  let next := depositMask current (x.regs 7) (x.regs 16)
  let subset := depositMask current (x.regs 8) (x.regs 16)
  obtain ⟨a, ha, ⟨haLo, haHi, haNext, _, _, ham⟩, _⟩ :=
    ExecWithin.rename_post (by decide : wideNextBank.Injective)
      (deposit_two_word_mask_code_exec (x.comap wideNextBank) hW hwidthFit hwidth hcurLo hcurHi hnext)
  change Fits W (a.regs 1) at haLo
  change Fits W (a.regs 20) at haHi
  change twoWordValue W (a.regs 1) (a.regs 20) = next.1 at haNext
  have hpresNext : ∀ i ∈ ([3, 4, 5, 6, 7, 8, 9, 16, 22] : List (Fin 32)),
      (depositTwoWordMaskCode.rename wideNextBank).Preserves i := by decide
  have haf (i : Fin 32) (hi : i ∈ ([3, 4, 5, 6, 7, 8, 9, 16, 22] : List (Fin 32))) :=
    ha.regs_eq (hpresNext i hi)
  have haWidth := haf 16 (by decide)
  have ha3 := haf 3 (by decide)
  have ha22 := haf 22 (by decide)
  have ha8 := haf 8 (by decide)
  obtain ⟨b, hb, ⟨hbLo, hbHi, hbSubset, hbCount, _, hbm⟩, _⟩ :=
    ExecWithin.rename_post (by decide : wideSubsetBank.Injective)
      (deposit_two_word_mask_code_exec (a.comap wideSubsetBank) hW
        (show Fits W (a.regs 16) by rwa [haWidth]) (show a.regs 16 ≤ 2 * W by rwa [haWidth])
        (show Fits W (a.regs 3) by rwa [ha3]) (show Fits W (a.regs 22) by rwa [ha22])
        (show Fits W (a.regs 8) by rwa [ha8]))
  change Fits W (b.regs 2) at hbLo
  change Fits W (b.regs 21) at hbHi
  change twoWordValue W (b.regs 2) (b.regs 21) =
    (depositMask (twoWordValue W (a.regs 3) (a.regs 22)) (a.regs 8) (a.regs 16)).1 at hbSubset
  change b.regs 10 =
    (depositMask (twoWordValue W (a.regs 3) (a.regs 22)) (a.regs 8) (a.regs 16)).2 at hbCount
  rw [ha3, ha22, ha8, haWidth] at hbSubset hbCount
  change twoWordValue W (b.regs 2) (b.regs 21) = subset.1 at hbSubset
  change b.regs 10 = subset.2 at hbCount
  have hpresSubset : ∀ i ∈ ([3, 4, 5, 6, 7, 8, 9, 16, 22, 1, 20] : List (Fin 32)),
      (depositTwoWordMaskCode.rename wideSubsetBank).Preserves i := by decide
  have hbf (i : Fin 32) (hi : i ∈ ([3, 4, 5, 6, 7, 8, 9, 16, 22] : List (Fin 32))) :
      b.regs i = x.regs i :=
    (hb.regs_eq (hpresSubset i (List.mem_append_left _ hi))).trans (haf i hi)
  have hb1 := hb.regs_eq (hpresSubset 1 (by decide))
  have hb20 := hb.regs_eq (hpresSubset 20 (by decide))
  have hb3 := hbf 3 (by decide)
  have hb22 := hbf 22 (by decide)
  have hb4 := hbf 4 (by decide)
  have hb5 := hbf 5 (by decide)
  have hb6 := hbf 6 (by decide)
  have hb7 := hbf 7 (by decide)
  have hb8 := hbf 8 (by decide)
  have hb9 := hbf 9 (by decide)
  obtain ⟨y, hy, ⟨hy0, hy1, hy20, hy2, hy21, _, hym⟩, _⟩ :=
    ExecWithin.rename_post (by decide : wideCheckBank.Injective)
      (wide_lowering_check_code_exec (b.comap wideCheckBank) hW
        (show Fits W (b.regs 3) by rwa [hb3]) (show Fits W (b.regs 1) by rwa [hb1])
        hbLo hbHi (show Fits W (b.regs 7) by rwa [hb7]) (show Fits W (b.regs 8) by rwa [hb8]))
  change y.regs 0 = (if loweringCheck (twoWordValue W (b.regs 3) (b.regs 22))
    (twoWordValue W (b.regs 1) (b.regs 20)) (twoWordValue W (b.regs 2) (b.regs 21))
    (b.regs 4) (b.regs 5) (b.regs 6) (b.regs 7) (b.regs 8) (b.regs 9) (b.regs 10)
    then 1 else 0) at hy0
  rw [hb3, hb22, hb1, hb20, haNext, hbSubset, hb4, hb5, hb6, hb7, hb8, hb9, hbCount,
    show subset.2 = next.2 from depositMask_count_eq _ _ _ _] at hy0
  change y.regs 1 = (if b.regs 4 = 1 then b.regs 3 else b.regs 1) at hy1
  change y.regs 20 = (if b.regs 4 = 1 then b.regs 22 else b.regs 20) at hy20
  change y.regs 2 = (if b.regs 4 = 1 then 0 else b.regs 2) at hy2
  change y.regs 21 = (if b.regs 4 = 1 then 0 else b.regs 21) at hy21
  rw [hb4, hb3, hb1] at hy1
  rw [hb4, hb22, hb20] at hy20
  rw [hb4] at hy2 hy21
  refine ⟨y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hym.trans (hbm.trans ham)⟩
  · unfold wideLoweringExpandCode
    refine (ha.seq (hb.seq hy)).mono ?_
    change 19 * x.regs 16 + 9 + (19 * a.regs 16 + 9 + 28) ≤ _
    rw [haWidth]
    omega
  · simp only [loweringFieldsResult]
    rw [hy0]
    split <;> rename_i hv
    · split <;> rfl
    · rfl
  · intro row hrow
    simp only [loweringFieldsResult] at hrow
    split at hrow
    · split at hrow <;> rename_i hk <;> cases hrow
      · simp [hy1, hy20, hy2, hy21, hk, twoWordValue]
      · simpa only [hy1, hy20, hy2, hy21, hk, ite_false] using And.intro haNext hbSubset
    · contradiction
  · rw [hy1]; split <;> assumption
  · rw [hy20]; split <;> assumption
  · rw [hy2]; split <;> first | assumption | exact fits_zero W
  · rw [hy21]; split <;> first | assumption | exact fits_zero W

end DesignPIR.Lib.RAddr
