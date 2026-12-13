import DesignPIR.Lib.Summaries.SelectorLinearTerm
import DesignPIR.Lib.TreeServers.SelectorProductBounds

/-! Fixed workspace and time allowances for the product of the cap-one terminal factors. -/

namespace DesignPIR.Lib.Summaries

open Cslib.WordRAM DesignPIR.Lib.SummariesAlt DesignPIR.Lib.TreeClient
  DesignPIR.Lib.TreeServers RamKit

/-- The fixed-stride rows each carry cap one, so their total cap is their count. -/
@[simp] theorem selectorLinearFactors_cap_sum {Y : Type} [DecidableEq Y] {F N jStar : ℕ}
    (base : ℕ) (coord : Y ≃ Fin N) (forms : Fin F → (Y → F2) →ₗ[F2] StageField jStar) :
    ((selectorLinearFactors base coord forms).map SelectorFactor.cap).sum = F := by
  simp [selectorLinearFactors, List.map_ofFn, Function.comp_def, List.ofFn_const]

/-- The common workspace and time allowances apply to every matching term with this factor count. -/
theorem selectorLinearFactors_product_bounds {Y : Type} [DecidableEq Y] {F N jStar W : ℕ}
    (rowBase target : ℕ) (workspace : SelectorLinearTermWorkspace) (coord : Y ≃ Fin N)
    (forms : Fin F → (Y → F2) →ₗ[F2] StageField jStar) (hF : F ≤ target)
    (hScratch : selectorProductScratchBound N target ≤ workspace.scratchWords)
    (hFit : Fits W workspace.scratchWords) :
    let factors := selectorLinearFactors rowBase coord forms
    let hc := selectorLinearFactors_caps rowBase target coord forms hF
    let p := selectorPrepPlan target 0 workspace.one workspace.rankBase factors hc
    SelectorPrepWorkspace W workspace.scratchWords target 0 factors ∧
      p.endAddr ≤ workspace.rankBase + selectorProductRankBound N target F ∧
      p.endAddr - workspace.rankBase ≤ selectorProductRankBound N target F ∧
      selectorPrepTime target 0 factors + p.plan.time + 8 ≤
        selectorProductTimeBound N target F (stageFieldDegree jStar) := by
  let factors := selectorLinearFactors rowBase coord forms
  let hc := selectorLinearFactors_caps rowBase target coord forms hF
  have hLen : factors.length = F := by simp [factors, selectorLinearFactors]
  have hTotal : 0 + (factors.map SelectorFactor.cap).sum ≤ target := by simpa [factors] using hF
  refine ⟨selector_prep_workspace_of_bound factors le_rfl hTotal hScratch hFit, ?_, ?_, ?_⟩
  · simpa only [hLen] using selector_prep_plan_end_le (aBase := workspace.one)
      (rankBase := workspace.rankBase) factors hc le_rfl hTotal
  · simpa only [hLen] using selector_prep_plan_span_le (aBase := workspace.one)
      (rankBase := workspace.rankBase) factors hc le_rfl hTotal
  · simpa only [hLen] using selector_prep_product_time_le (aBase := workspace.one)
      (rankBase := workspace.rankBase) factors hc le_rfl hTotal

private theorem selectorPrepPlan_last_row {N j target aCap aBase rankBase : ℕ}
    (factors : List (SelectorFactor N j)) (h : SelectorPrepCaps target aCap factors) (hne : factors ≠ []) :
    let p := selectorPrepPlan target aCap aBase rankBase factors h
    rankBase ≤ p.base ∧ p.base + maskLength N p.cap = p.endAddr := by
  induction factors generalizing aCap aBase rankBase with
  | nil => exact (hne rfl).elim
  | cons f tail ih =>
    let cCap := selectorPrepNextCap target aCap f.cap tail
    let d := selectorPrepDescriptor aCap aBase rankBase cCap f
    have hRank : rankBase ≤ d.outBase := Nat.le_add_right _ _
    cases tail with
    | nil => exact ⟨hRank, rfl⟩
    | cons g tail =>
      let p := selectorPrepPlan target cCap d.outBase (d.outBase + d.C) (g :: tail) h.2
      have hh : d.outBase + d.C ≤ p.base ∧ p.base + maskLength N p.cap = p.endAddr :=
        ih (aCap := cCap) (aBase := d.outBase) (rankBase := d.outBase + d.C) h.2 (by simp)
      exact ⟨(hRank.trans (Nat.le_add_right _ _)).trans hh.1, hh.2⟩

/-- The output occupies the last row of the persistent allocation. Its base
and end determine the exact read interval of the outer accumulator. -/
theorem selectorLinearFactors_product_row_bounds {Y : Type} [DecidableEq Y] {F N jStar : ℕ}
    (rowBase target : ℕ) (workspace : SelectorLinearTermWorkspace) (coord : Y ≃ Fin N)
    (forms : Fin F → (Y → F2) →ₗ[F2] StageField jStar) (hF : F ≤ target) (hPos : 0 < F) :
    let factors := selectorLinearFactors rowBase coord forms
    let hc := selectorLinearFactors_caps rowBase target coord forms hF
    let p := selectorPrepPlan target 0 workspace.one workspace.rankBase factors hc
    workspace.rankBase ≤ p.base ∧ p.base + maskLength N target = p.endAddr := by
  let factors := selectorLinearFactors rowBase coord forms
  let hc := selectorLinearFactors_caps rowBase target coord forms hF
  have hne : factors ≠ [] := by
    intro he
    have hlen : factors.length = F := by simp [factors, selectorLinearFactors]
    rw [he] at hlen
    exact hPos.ne' hlen.symm
  have hCap := selectorPrepPlan_cap (aBase := workspace.one) (rankBase := workspace.rankBase) factors hc hne
  have hRow := selectorPrepPlan_last_row (aBase := workspace.one) (rankBase := workspace.rankBase) factors hc hne
  dsimp only at hRow
  simpa only [hCap] using hRow

end DesignPIR.Lib.Summaries
