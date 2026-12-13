import DesignPIR.Lib.TreeServers.LengthStep
import CslibFrontier.Computability.WordRAM.Call

namespace DesignPIR.Lib.TreeClient

open Cslib.WordRAM TreeBuild TreeServers

/-- Number of weights used per parent output. -/
def answerWeightCount (J jStar level : ℕ) : ℕ :=
  maskLength (targetLength J jStar level) (answerCap J jStar level)

private def queryCountBank : Fin 8 → Fin 16 := ![1, 10, 4, 7, 9, 11, 12, 13]
private def answerCountBank : Fin 8 → Fin 16 := ![1, 8, 5, 7, 9, 11, 12, 13]

private theorem queryCountBank_injective : queryCountBank.Injective := by decide
private theorem answerCountBank_injective : answerCountBank.Injective := by decide

/-- Compute the next target size, number of weights and next output size without stored
database lengths. Inputs 0, 1, 2 are the initial stage and current dimensions. Outputs
4, 5, 6 are the next target size, weight count and next output size, with caps in 8 and 10. -/
def messageDimensionsCode (jStar level : ℕ) : Code Basis.standard 16 :=
  .seq (capsCode jStar level) <|
    .seq (chooseSumCode.rename queryCountBank) <|
    .seq (chooseSumCode.rename answerCountBank) <|
    .op (.bin .mul 6 2 5)

/-- Step budget for one pair of exact capped binomial sums. -/
def messageDimensionsTime (J jStar level : ℕ) : ℕ :=
  7 * min (targetLength J jStar level) (queryCap J jStar level) +
    7 * min (targetLength J jStar level) (answerCap J jStar level) + 32

/-- Word-fit premises for the client dimension arithmetic only. -/
structure MessageDimensionsFit (W J jStar level : ℕ) : Prop where
  caps : Fits W ((selectorDegree jStar level + 2) * (J + 1) ^ 2)
  query : Fits W (targetLength J jStar (level + 1) * (targetLength J jStar level + 1))
  weights : Fits W (answerWeightCount J jStar level * (targetLength J jStar level + 1))
  answer : Fits W (outputCount J jStar (level + 1))

theorem messageDimensionsCode_execWithin {W J jStar level : ℕ} {x : Data 16}
    (hStage : level * jStar ≤ J) (hJ : x.regs 0 = J)
    (hN : x.regs 1 = targetLength J jStar level) (hR : x.regs 2 = outputCount J jStar level)
    (hFits : MessageDimensionsFit W J jStar level) :
    ∃ y, ExecWithin W (messageDimensionsCode jStar level) x y (messageDimensionsTime J jStar level) ∧
      y.regs 0 = J ∧ y.regs 1 = targetLength J jStar level ∧ y.regs 2 = outputCount J jStar level ∧
      y.regs 4 = targetLength J jStar (level + 1) ∧ y.regs 5 = answerWeightCount J jStar level ∧
      y.regs 6 = outputCount J jStar (level + 1) ∧ y.regs 8 = answerCap J jStar level ∧
      y.regs 10 = queryCap J jStar level ∧ y.mem = x.mem := by
  obtain ⟨u, hu, hu8, hu10, hu0, hu1, hu2, _, _, huMem⟩ := caps_code_exec hJ hStage hFits.caps
  obtain ⟨v, hv, hvP, hvFrame⟩ := ExecWithin.rename_post queryCountBank_injective (x := u)
    (Q := fun v => v.regs 2 = targetLength J jStar (level + 1) ∧
      v.regs 0 = targetLength J jStar level ∧ v.regs 1 = queryCap J jStar level ∧ v.mem = u.mem)
    (choose_sum_code_exec (x := u.comap queryCountBank) (hu1.trans hN) hu10 hFits.query)
  obtain ⟨hv4, hv1, hv10, hvMem⟩ := hvP
  change v.regs 4 = targetLength J jStar (level + 1) at hv4
  change v.regs 1 = targetLength J jStar level at hv1
  change v.regs 10 = queryCap J jStar level at hv10
  change v.mem = u.mem at hvMem
  have hv0 := (hvFrame 0 (by decide)).trans hu0
  have hv2 := (hvFrame 2 (by decide)).trans (hu2.trans hR)
  have hv8 := (hvFrame 8 (by decide)).trans hu8
  obtain ⟨s, hs, hsP, hsFrame⟩ := ExecWithin.rename_post answerCountBank_injective (x := v)
    (Q := fun s => s.regs 2 = answerWeightCount J jStar level ∧
      s.regs 0 = targetLength J jStar level ∧ s.regs 1 = answerCap J jStar level ∧ s.mem = v.mem)
    (choose_sum_code_exec (x := v.comap answerCountBank) hv1 hv8 hFits.weights)
  obtain ⟨hs5, hs1, hs8, hsMem⟩ := hsP
  change s.regs 5 = answerWeightCount J jStar level at hs5
  change s.regs 1 = targetLength J jStar level at hs1
  change s.regs 8 = answerCap J jStar level at hs8
  change s.mem = v.mem at hsMem
  have hs0 := (hsFrame 0 (by decide)).trans hv0
  have hs2 := (hsFrame 2 (by decide)).trans hv2
  have hs4 := (hsFrame 4 (by decide)).trans hv4
  have hs10 := (hsFrame 10 (by decide)).trans hv10
  have hMul : s.regs 2 * s.regs 5 = outputCount J jStar (level + 1) := by
    rw [hs2, hs5]
    rfl
  have hy : ExecWithin W (.op (.bin .mul 6 2 5)) s
      (s.set 6 (outputCount J jStar (level + 1))) 1 := by
    simpa only [BinOp.eval, hMul] using
      (ExecWithin.bin (f := .mul) (d := 6) (i := 2) (j := 5) (x := s)
        (show Fits W (BinOp.mul.eval (s.regs 2) (s.regs 5)) by
          simpa only [BinOp.eval, hMul] using hFits.answer))
  change ExecWithin W (chooseSumCode.rename queryCountBank) u v
    (7 * min (targetLength J jStar level) (queryCap J jStar level) + 9) at hv
  change ExecWithin W (chooseSumCode.rename answerCountBank) v s
    (7 * min (targetLength J jStar level) (answerCap J jStar level) + 9) at hs
  refine ⟨_, (hu.within.seq (hv.seq (hs.seq hy))).mono ?_, ?_⟩
  · simp only [messageDimensionsTime]
    omega
  · wram_simp [hs0, hs1, hs2, hs4, hs5, hs8, hs10, hsMem, hvMem, huMem]

end DesignPIR.Lib.TreeClient
