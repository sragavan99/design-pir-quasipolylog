import DesignPIR.Lib.Summaries.SelectorLinearFactors
import DesignPIR.Lib.Summaries.TraceWorkspace
import DesignPIR.Lib.TreeServers.SelectorProduct

/-! Execute the product for one matching tower term from its ambient subset masks. -/

namespace DesignPIR.Lib.Summaries

open Cslib.WordRAM DesignPIR.Lib.SummariesAlt DesignPIR.Lib.TreeClient
  DesignPIR.Lib.TreeServers DesignPIR.Lib.Tables RamKit

/-- The factor writer and its unit-target oracle occupy the first registers. -/
abbrev selectorTermFactorBank (r : ℕ) : Fin (r + 16) → Fin (r + 72) :=
  Fin.castLE (by omega)

/-- The capped product has a separate bank with the existing preparation and multiplication ABI. -/
def selectorTermProductBank (r : ℕ) (i : Fin 56) : Fin (r + 72) :=
  ⟨i.val + (r + 16), by have := i.isLt; omega⟩

/-- Position of the unit-target oracle within the complete term routine. -/
abbrev selectorTermUnitBank (r : ℕ) : Fin r → Fin (r + 72) :=
  selectorTermFactorBank r ∘ selectorFactorUnitBank r

private theorem selectorTermProductBank_injective (r : ℕ) :
    (selectorTermProductBank r).Injective := by
  intro i k h
  exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))

private theorem selectorTermBanks_disjoint (r : ℕ) (i : Fin (r + 16)) (k : Fin 56) :
    selectorTermFactorBank r i ≠ selectorTermProductBank r k := by
  intro h
  have hv : i.val = k.val + (r + 16) := congrArg Fin.val h
  have hi := i.isLt
  omega

/-- Run the unit-target factor writer, then prepare and multiply the factor rows.
The caller initializes both banks and supplies the one-word constant left operand.
The product bank returns the final base, cap, length and frontier in its registers 34–37. -/
def selectorLinearTermCode {r : ℕ} (unitCall : Code Basis.standard r)
    (slots : SummaryUnitSlots r) (mask : Fin r) : Code Basis.standard (r + 72) :=
  .seq ((selectorLinearFactorsCode unitCall slots mask).rename (selectorTermFactorBank r))
    (selectorProductCode.rename (selectorTermProductBank r))

/-- The three intervals reserved for product preparation and execution. -/
structure SelectorLinearTermWorkspace where
  scratch : ℕ
  scratchWords : ℕ
  descriptors : ℕ
  one : ℕ
  rankBase : ℕ

/-- Memory changes made while preparing and executing the product. -/
def SelectorLinearTermProductFrame {r : ℕ} (x y : Data r)
    (workspace : SelectorLinearTermWorkspace) (F endAddr : ℕ) : Prop :=
  ∀ a, OutsideWords workspace.scratch workspace.scratchWords a →
    OutsideWords workspace.descriptors (7 * F) a →
    OutsideWords workspace.rankBase (endAddr - workspace.rankBase) a → y.mem a = x.mem a

private theorem selectorLinearFactors_length {Y : Type} [DecidableEq Y] {F N jStar : ℕ}
    (base : ℕ) (coord : Y ≃ Fin N) (forms : Fin F → (Y → F2) →ₗ[F2] StageField jStar) :
    (selectorLinearFactors base coord forms).length = F := by
  simp [selectorLinearFactors]

private theorem selectorPrep_same_footprint {N j target aCap aBase rankBase : ℕ}
    {factors other : List (SelectorFactor N j)}
    (hShape : factors.map (fun f => (f.base, f.cap)) = other.map (fun f => (f.base, f.cap)))
    (hc : SelectorPrepCaps target aCap factors) (hd : SelectorPrepCaps target aCap other) :
    let p := selectorPrepPlan target aCap aBase rankBase factors hc
    let q := selectorPrepPlan target aCap aBase rankBase other hd
    p.base = q.base ∧ p.endAddr = q.endAddr ∧ p.plan.time = q.plan.time ∧
      selectorPrepTime target aCap factors = selectorPrepTime target aCap other ∧
      ∀ W cells, SelectorPrepWorkspace W cells target aCap factors ↔
        SelectorPrepWorkspace W cells target aCap other := by
  induction factors generalizing other aCap aBase rankBase with
  | nil =>
    cases other with
    | nil => exact ⟨rfl, rfl, rfl, rfl, fun _ _ => Iff.rfl⟩
    | cons g rest => simp at hShape
  | cons f tail ih =>
    cases other with
    | nil => simp at hShape
    | cons g rest =>
      obtain ⟨⟨heBase, heCap⟩, hTail⟩ := by
        simpa only [List.map_cons, List.cons.injEq, Prod.mk.injEq] using hShape
      cases f with
      | mk fBase fCap fCoeff =>
        cases g with
        | mk gBase gCap gCoeff =>
          change fBase = gBase at heBase
          change fCap = gCap at heCap
          subst gBase
          subst gCap
          cases tail with
          | nil =>
            cases rest with
            | nil =>
              exact ⟨rfl, rfl, rfl, rfl, fun _ _ => Iff.rfl⟩
            | cons g rest => simp at hTail
          | cons f tail =>
            cases rest with
            | nil => simp at hTail
            | cons g rest =>
              let d := selectorPrepDescriptor aCap aBase rankBase (aCap + fCap)
                (⟨fBase, fCap, fCoeff⟩ : SelectorFactor N j)
              obtain ⟨hBase, hEnd, hTime, hPrep, hWork⟩ :=
                ih (aCap := aCap + fCap) (aBase := d.outBase) (rankBase := d.outBase + d.C)
                  hTail hc.2 hd.2
              refine ⟨hBase, hEnd, ?_, ?_, ?_⟩
              · exact congrArg (d.time j + ·) hTime
              · change _ + selectorPrepTime target (aCap + fCap) (f :: tail) =
                  _ + selectorPrepTime target (aCap + fCap) (g :: rest)
                rw [hPrep]
                rfl
              · intro W cells
                change (_ ∧ _ ∧ _ ∧ _ ∧ SelectorPrepWorkspace W cells target (aCap + fCap) (f :: tail)) ↔
                  (_ ∧ _ ∧ _ ∧ _ ∧ SelectorPrepWorkspace W cells target (aCap + fCap) (g :: rest))
                rw [hWork W cells]
                rfl

/-- The product of cap-one rows reserves the same output base, frontier, time
and workspace for any linear forms with the same count and target coordinates. -/
theorem selectorLinearFactors_product_footprint {Y : Type} [DecidableEq Y] {F N jStar : ℕ}
    (base oneBase rankBase target : ℕ) (coord : Y ≃ Fin N)
    (forms other : Fin F → (Y → F2) →ₗ[F2] StageField jStar) (hF : F ≤ target) :
    let factors := selectorLinearFactors base coord forms
    let more := selectorLinearFactors base coord other
    let p := selectorPrepPlan target 0 oneBase rankBase factors
      (selectorLinearFactors_caps base target coord forms hF)
    let q := selectorPrepPlan target 0 oneBase rankBase more
      (selectorLinearFactors_caps base target coord other hF)
    p.base = q.base ∧ p.endAddr = q.endAddr ∧ p.plan.time = q.plan.time ∧
      selectorPrepTime target 0 factors = selectorPrepTime target 0 more ∧
      ∀ W cells, SelectorPrepWorkspace W cells target 0 factors ↔
        SelectorPrepWorkspace W cells target 0 more := by
  dsimp only
  apply selectorPrep_same_footprint
  simp [selectorLinearFactors, List.map_ofFn, Function.comp_def]

private theorem selectorTerm_dictionary_cast {Y : Type} [DecidableEq Y] {N cap target : ℕ}
    (coord : Y ≃ Fin N) (h : cap = target) (t : Fin (maskLength N target)) :
    selectorDictionary coord cap (Fin.cast (congrArg (maskLength N) h.symm) t) =
      selectorDictionary coord target t := by
  subst cap
  rfl

/-- Produce one exact colex row for a matching cutoff term. The selected mask array
uses the same order as `terms`. The unit-target oracle supplies the linear entry
forms, and the remaining arithmetic uses the caller's fixed cutoff field. -/
theorem selector_linear_term_execBounded {Y : Type} [Fintype Y] [DecidableEq Y]
    {r W L N jStar cost : ℕ} {answer : Finset (Fin (lagrangeWidth jStar))}
    {regions : SelectorFactorRegions} {workspace : SelectorLinearTermWorkspace}
    {x : Data (r + 72)} {unitCall : Code Basis.standard r}
    {slots : SummaryUnitSlots r} {mask : Fin r} {ready : Data r → Prop}
    (coord : Y ≃ Fin N)
    (entry : Finset (Fin (lagrangeWidth jStar)) → (Y → F2) →ₗ[F2] StageField jStar)
    (term : SelectorMatchingTerm jStar answer) (terms : Fin (2 ^ jStar) ≃ term.val.2)
    (units : SelectorLinearFactorUnits W L cost regions unitCall slots mask
      (fun i => finsetPositionMask (terms i).val)
      (fun i t => entry (terms i).val (Pi.single (coord.symm t) 1)) ready)
    (bounds : SelectorLinearFactorsInput W L (2 ^ jStar) N regions
      (x.comap (selectorTermFactorBank r)))
    (hMasks : Block.HoldsList regions.source
      (List.ofFn fun i => finsetPositionMask (terms i).val) x.mem)
    (hReady : ready (x.comap (selectorTermUnitBank r)))
    (hW : stageFieldDegree jStar < W)
    (hScratch : workspace.scratch + workspace.scratchWords ≤ workspace.descriptors)
    (hDesc : workspace.descriptors + 7 * 2 ^ jStar ≤ workspace.rankBase)
    (hMeta : regions.descriptors + 2 * 2 ^ jStar ≤ workspace.scratch)
    (hRows : regions.rows + 2 ^ jStar * (N + 1) ≤ workspace.scratch)
    (hLeft : workspace.one + 1 ≤ workspace.scratch)
    (hOneRows : OutsideWords regions.rows (2 ^ jStar * (N + 1)) workspace.one)
    (hOneMeta : OutsideWords regions.descriptors (2 * 2 ^ jStar) workspace.one)
    (hOneScratch : OutsideWords regions.scratch regions.scratchWords workspace.one)
    (hOne : x.mem workspace.one = stageWord jStar 1)
    (hRegs : SelectorPrepRegisters N workspace.scratch workspace.descriptors regions.descriptors
      (regions.descriptors + 2 * 2 ^ jStar) workspace.one 0 workspace.rankBase (2 ^ jStar)
      ((x.comap (selectorTermProductBank r)).comap selectorProductPrepBank))
    (hMod : x.regs (selectorTermProductBank r 54) = stageModulus jStar)
    (hDegree : x.regs (selectorTermProductBank r 55) = stageFieldDegree jStar) :
    let F := 2 ^ jStar
    let factors := selectorLinearFactors regions.rows coord (fun i => entry (terms i).val)
    let hc := selectorLinearFactors_caps regions.rows F coord (fun i => entry (terms i).val) le_rfl
    let p := selectorPrepPlan F 0 workspace.one workspace.rankBase factors hc
    SelectorPrepWorkspace W workspace.scratchWords F 0 factors →
    Fits W p.endAddr → p.endAddr ≤ L →
    (∀ a b : Data r, ready a → a.regs = b.regs →
      SelectorLinearTermProductFrame a b workspace F p.endAddr → ready b) →
    ∃ y, ExecBounded W L (selectorLinearTermCode unitCall slots mask) x y
        (selectorLinearFactorsTime F N cost + (selectorPrepTime F 0 factors + p.plan.time + 8)) ∧
      y.regs (selectorTermProductBank r 34) = p.base ∧
      y.regs (selectorTermProductBank r 35) = F ∧
      y.regs (selectorTermProductBank r 36) = maskLength N F ∧
      y.regs (selectorTermProductBank r 37) = p.endAddr ∧
      (∀ t : Fin (maskLength N F), y.mem (p.base + t.val) =
        stageWord jStar (selectorTermRow coord (fun u => entry u) term t)) ∧
      ready (y.comap (selectorTermUnitBank r)) ∧
      (∀ a, OutsideWords regions.rows (F * (N + 1)) a →
        OutsideWords regions.descriptors (2 * F) a →
        OutsideWords regions.scratch regions.scratchWords a →
        OutsideWords workspace.scratch workspace.scratchWords a →
        OutsideWords workspace.descriptors (7 * F) a →
        OutsideWords workspace.rankBase (p.endAddr - workspace.rankBase) a →
        y.mem a = x.mem a) := by
  dsimp only
  let F := 2 ^ jStar
  let forms : Fin F → (Y → F2) →ₗ[F2] StageField jStar := fun i => entry (terms i).val
  let factors := selectorLinearFactors regions.rows coord forms
  let hc := selectorLinearFactors_caps regions.rows F coord forms le_rfl
  let p := selectorPrepPlan F 0 workspace.one workspace.rankBase factors hc
  intro hWorkspace hFit hBound hReadyProduct
  have hLen : factors.length = F := selectorLinearFactors_length _ _ _
  have hF : 0 < F := pow_pos (by decide) _
  have hne : factors ≠ [] := by
    intro he
    have hzero : factors.length = 0 := by simp [he]
    omega
  have hCap : p.cap = F := selectorPrepPlan_cap factors hc hne
  obtain ⟨u, hu, ⟨huRows, huMeta, huReady, huFrame⟩, huKeep⟩ :=
    TreeMain.execBounded_rename_post (x := x) (f := selectorTermFactorBank r)
      (Fin.castLE_injective (by omega))
      (selector_linear_factors_execBounded coord forms units bounds hW.le hMasks hReady)
  have huProduct : (u.comap (selectorTermProductBank r)).regs =
      (x.comap (selectorTermProductBank r)).regs := by
    funext k
    exact huKeep _ (fun i => selectorTermBanks_disjoint r i k)
  have huRegs : SelectorPrepRegisters N workspace.scratch workspace.descriptors regions.descriptors
      (regions.descriptors + 2 * factors.length) workspace.one 0 workspace.rankBase F
      ((u.comap (selectorTermProductBank r)).comap selectorProductPrepBank) := by
    obtain ⟨h29, h30, h31, h32, h33, h34, h35, h36, h37, h38⟩ := hRegs
    constructor <;> change (u.comap (selectorTermProductBank r)).regs _ = _ <;>
      simp only [huProduct, hLen] <;> assumption
  have hLeftSize : maskLength N 0 = 1 := by simp [maskLength]
  have huLeft : ∀ t : Fin (maskLength N 0), u.mem (workspace.one + t.val) = stageWord jStar 1 := by
    intro t
    have ht : t.val < 1 := t.isLt.trans_le hLeftSize.le
    have hword : u.mem workspace.one = stageWord jStar 1 :=
      (huFrame workspace.one hOneRows hOneMeta hOneScratch).trans hOne
    simpa only [show t.val = 0 by omega, Nat.add_zero] using hword
  obtain ⟨y, hy, ⟨hyBase, hyCap, hyLen, hyEnd, hyRow, hyFrame⟩, hyKeep⟩ :=
    TreeMain.execBounded_rename_post (x := u) (f := selectorTermProductBank r)
      (selectorTermProductBank_injective r)
      (selectorProductCode_execBounded factors hc (fun _ => 1) hW hWorkspace
        hScratch (by rw [hLen]; exact hDesc) (by rw [hLen]; exact hMeta)
        (by rw [hLeftSize]; exact hLeft)
        (fun f hf => (selectorLinearFactors_row_end _ _ _ f hf).trans hRows)
        hFit hBound huRegs
        ((congrFun huProduct 54).trans hMod) ((congrFun huProduct 55).trans hDegree)
        huMeta huRows huLeft)
  have hyReady : ready (y.comap (selectorTermUnitBank r)) := by
    apply hReadyProduct (u.comap (selectorTermUnitBank r)) _ huReady
    · funext k
      symm
      exact hyKeep _ (fun i => (selectorTermBanks_disjoint r (selectorFactorUnitBank r k) i).symm)
    · intro a hs hd hr
      exact hyFrame a hs (hLen.symm ▸ hd) hr
  refine ⟨y, hu.seq hy, hyBase, hyCap.trans hCap, hyLen.trans (congrArg _ hCap), hyEnd,
    ?_, hyReady, ?_⟩
  · intro t
    let i := Fin.cast (congrArg (maskLength N) hCap.symm) t
    have hCoeff := selectorLinearTerm_plan_coefficients
      regions.rows workspace.one workspace.rankBase F coord entry term terms hc i
    change p.plan.coefficients (fun _ => 1) i =
      cubeCoeff (selectorTermFunction (fun u => entry u) term) (selectorDictionary coord p.cap i) at hCoeff
    change y.mem (p.base + i.val) = _
    calc
      _ = stageWord jStar (p.plan.coefficients (fun _ => 1) i) := hyRow i
      _ = _ := by
        rw [hCoeff, selectorTermRow, selectorTerm_dictionary_cast coord hCap t]
  · intro a hf hm hu hs hd hr
    exact (hyFrame a hs (hLen.symm ▸ hd) hr).trans (huFrame a hf hm hu)

end DesignPIR.Lib.Summaries
