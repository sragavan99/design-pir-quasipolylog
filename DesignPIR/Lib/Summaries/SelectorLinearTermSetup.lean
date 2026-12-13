import DesignPIR.Lib.Summaries.SelectorLinearTerm
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! Reset the two term banks from persistent inputs before each matching-term call. -/

namespace DesignPIR.Lib.Summaries

open Cslib.WordRAM DesignPIR.Lib.SummariesAlt DesignPIR.Lib.Tables
  DesignPIR.Lib.TreeClient DesignPIR.Lib.TreeServers RamKit

/-- The term body uses its native bank below the persistent inputs. -/
abbrev selectorTermSetupCoreBank (r : ℕ) : Fin (r + 72) → Fin (r + 82) :=
  Fin.castLE (by omega)

/-- The ten persistent inputs follow immediately after the term bank. -/
def selectorTermSetupInputBank (r : ℕ) (i : Fin 10) : Fin (r + 82) :=
  ⟨i.val + (r + 72), by have := i.isLt; omega⟩

/-- The body may run in the core bank while retaining its persistent inputs. -/
theorem selectorTermSetupCore_outside_input (r : ℕ) (i : Fin (r + 72)) (k : Fin 10) :
    selectorTermSetupCoreBank r i ≠ selectorTermSetupInputBank r k := by
  intro h
  have he : i.val = k.val + (r + 72) := congrArg Fin.val h
  have := i.isLt
  omega

private abbrev setupFactorReg (r : ℕ) (i : Fin (r + 16)) :=
  selectorTermSetupCoreBank r (selectorTermFactorBank r i)

private abbrev setupProductReg (r : ℕ) (i : Fin 56) :=
  selectorTermSetupCoreBank r (selectorTermProductBank r i)

private def termSetupBank (r : ℕ) (i : Fin 26) : Fin (r + 82) :=
  if h : i.val < 4 then setupFactorReg r ⟨i.val + 1, by omega⟩
  else if h : i.val < 14 then setupProductReg r ⟨i.val + 25, by omega⟩
  else if h : i.val < 16 then setupProductReg r ⟨i.val + 40, by omega⟩
  else selectorTermSetupInputBank r ⟨i.val - 16, by have := i.isLt; omega⟩

private theorem termSetupBank_inj (r : ℕ) : (termSetupBank r).Injective := by
  intro i k h
  apply Fin.ext
  have he := congrArg Fin.val h
  unfold termSetupBank at he
  repeat' split at he
  all_goals
    simp only [selectorTermProductBank, selectorTermSetupInputBank, Fin.val_castLE] at he
    omega

private theorem termSetupBank_outside_source (r : ℕ) (i : Fin 26) :
    termSetupBank r i ≠ setupFactorReg r 0 := by
  intro h
  have he : (termSetupBank r i).val = 0 := congrArg Fin.val h
  unfold termSetupBank at he
  repeat' split at he
  all_goals
    simp only [selectorTermProductBank, selectorTermSetupInputBank, Fin.val_castLE] at he
    omega

private theorem termSetupBank_outside_units (r : ℕ) (i : Fin 26) (k : Fin r) :
    termSetupBank r i ≠ selectorTermSetupCoreBank r (selectorTermUnitBank r k) := by
  intro h
  have he : (termSetupBank r i).val = k.val + 5 + 11 := congrArg Fin.val h
  have := k.isLt
  unfold termSetupBank at he
  repeat' split at he
  all_goals
    simp only [selectorTermProductBank, selectorTermSetupInputBank, Fin.val_castLE] at he
    omega

private def termSetupLocalCode : Code Basis.standard 26 :=
  .seq (.op (.copy 0 16)) <|
  .seq (.op (.copy 1 17)) <|
  .seq (.op (.copy 2 18)) <|
  .seq (.op (.copy 3 19)) <|
  .seq (.op (.copy 4 19)) <|
  .seq (.op (.copy 5 20)) <|
  .seq (.op (.copy 6 21)) <|
  .seq (.op (.copy 7 18)) <|
  .seq (.op (.bin .add 8 16 16)) <|
  .seq (.op (.bin .add 8 7 8)) <|
  .seq (.op (.copy 9 22)) <|
  .seq (.op (.const 10 0)) <|
  .seq (.op (.const 11 1)) <|
  .seq (.op (.copy 12 23)) <|
  .seq (.op (.copy 13 16)) <|
  .seq (.op (.copy 14 24)) (.op (.copy 15 25))

/-- Restore the factor count, row bases and target count, and the complete product ABI.
The caller sets native factor register 0 to the current term's mask array. Persistent
inputs are the factor count, factor rows, factor metadata, target count, preparation
scratch, product descriptors, constant one address, rank base, field modulus and degree. -/
def selectorLinearTermSetupCode (r : ℕ) : Code Basis.standard (r + 82) :=
  termSetupLocalCode.rename (termSetupBank r)

private def termSetupLocalValues (x : Data 26) : Fin 16 → ℕ :=
  ![x.regs 16, x.regs 17, x.regs 18, x.regs 19, x.regs 19, x.regs 20, x.regs 21,
    x.regs 18, x.regs 18 + (x.regs 16 + x.regs 16), x.regs 22, 0, 1,
    x.regs 23, x.regs 16, x.regs 24, x.regs 25]

private theorem termSetupLocal_execBounded {W L : ℕ} {x : Data 26}
    (hOne : Fits W 1) (hEnd : Fits W (x.regs 18 + (x.regs 16 + x.regs 16))) :
    ∃ y, ExecBounded W L termSetupLocalCode x y 17 ∧
      (∀ i : Fin 16, y.regs (i.castLE (by decide)) = termSetupLocalValues x i) ∧
      (∀ i : Fin 26, 16 ≤ i.val → y.regs i = x.regs i) ∧ y.mem = x.mem := by
  have hTwice : Fits W (x.regs 16 + x.regs 16) := hEnd.of_le (by omega)
  have hZero : Fits W 0 := fits_zero W
  obtain ⟨y, hy, hRegs, hMem⟩ : ∃ y, ExecWithin W termSetupLocalCode x y 17 ∧
      (∀ i : Fin 16, y.regs (i.castLE (by decide)) = termSetupLocalValues x i) ∧ y.mem = x.mem := by
    apply WP.exists_execWithin
    unfold termSetupLocalCode
    wram_exec [hOne, hEnd, hTwice, hZero]
    refine ⟨?_, rfl⟩
    intro i
    fin_cases i <;> wram_simp [termSetupLocalValues, Fin.castLE]
    all_goals rfl
  have hPreserve (i : Fin 26) (hi : 16 ≤ i.val) : termSetupLocalCode.Preserves i := by
    fin_cases i <;> first
      | exact False.elim (Nat.not_le_of_lt (by decide) hi)
      | decide
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by decide) hy, hRegs,
    fun i hi => hy.regs_eq (hPreserve i hi), hMem⟩

/-- Stable register inputs for the term bank reset. -/
structure SelectorLinearTermSetupInputs {r : ℕ} (F N jStar : ℕ)
    (regions : SelectorFactorRegions) (workspace : SelectorLinearTermWorkspace)
    (x : Data (r + 82)) : Prop where
  maskSource : x.regs (selectorTermSetupCoreBank r (selectorTermFactorBank r 0)) = regions.source
  count : x.regs (selectorTermSetupInputBank r 0) = F
  rows : x.regs (selectorTermSetupInputBank r 1) = regions.rows
  metadata : x.regs (selectorTermSetupInputBank r 2) = regions.descriptors
  targets : x.regs (selectorTermSetupInputBank r 3) = N
  scratch_eq : x.regs (selectorTermSetupInputBank r 4) = workspace.scratch
  descriptors : x.regs (selectorTermSetupInputBank r 5) = workspace.descriptors
  one_eq : x.regs (selectorTermSetupInputBank r 6) = workspace.one
  rank : x.regs (selectorTermSetupInputBank r 7) = workspace.rankBase
  modulus : x.regs (selectorTermSetupInputBank r 8) = stageModulus jStar
  degree : x.regs (selectorTermSetupInputBank r 9) = stageFieldDegree jStar

/-- Address bounds for the factor writer, independent of the current register contents. -/
structure SelectorLinearTermFactorBounds (W L F N : ℕ) (regions : SelectorFactorRegions) : Prop where
  stride_fit : Fits W (N + 1)
  source_fit : Fits W (regions.source + F)
  rows_fit : Fits W (regions.rows + F * (N + 1))
  meta_fit : Fits W (regions.descriptors + 2 * F)
  source_bound : regions.source + F ≤ L
  rows_bound : regions.rows + F * (N + 1) ≤ L
  meta_bound : regions.descriptors + 2 * F ≤ L
  source_rows : DisjointWords regions.source F regions.rows (F * (N + 1))
  source_meta : DisjointWords regions.source F regions.descriptors (2 * F)
  source_scratch : DisjointWords regions.source F regions.scratch regions.scratchWords
  rows_meta : DisjointWords regions.rows (F * (N + 1)) regions.descriptors (2 * F)
  rows_scratch : DisjointWords regions.rows (F * (N + 1)) regions.scratch regions.scratchWords
  meta_scratch : DisjointWords regions.descriptors (2 * F) regions.scratch regions.scratchWords

/-- The setup reestablishes both runtime register interfaces in seventeen steps.
It preserves the nested unit state, persistent inputs and all memory. -/
theorem selector_linear_term_setup_execBounded {r W L F N jStar : ℕ}
    {regions : SelectorFactorRegions} {workspace : SelectorLinearTermWorkspace}
    {x : Data (r + 82)} (inputs : SelectorLinearTermSetupInputs F N jStar regions workspace x)
    (bounds : SelectorLinearTermFactorBounds W L F N regions) :
    ∃ y, ExecBounded W L (selectorLinearTermSetupCode r) x y 17 ∧
      SelectorLinearFactorsInput W L F N regions
        ((y.comap (selectorTermSetupCoreBank r)).comap (selectorTermFactorBank r)) ∧
      SelectorPrepRegisters N workspace.scratch workspace.descriptors regions.descriptors
        (regions.descriptors + 2 * F) workspace.one 0 workspace.rankBase F
        (((y.comap (selectorTermSetupCoreBank r)).comap (selectorTermProductBank r)).comap
          selectorProductPrepBank) ∧
      y.regs (selectorTermSetupCoreBank r (selectorTermProductBank r 54)) = stageModulus jStar ∧
      y.regs (selectorTermSetupCoreBank r (selectorTermProductBank r 55)) = stageFieldDegree jStar ∧
      ((y.comap (selectorTermSetupCoreBank r)).comap (selectorTermUnitBank r)) =
        ((x.comap (selectorTermSetupCoreBank r)).comap (selectorTermUnitBank r)) ∧
      SelectorLinearTermSetupInputs F N jStar regions workspace y ∧ y.mem = x.mem := by
  let a := x.comap (termSetupBank r)
  have hFitOne : Fits W 1 := bounds.stride_fit.of_le (by omega)
  have hFitMeta : Fits W (a.regs 18 + (a.regs 16 + a.regs 16)) := by
    change Fits W (x.regs (selectorTermSetupInputBank r 2) +
      (x.regs (selectorTermSetupInputBank r 0) + x.regs (selectorTermSetupInputBank r 0)))
    rw [inputs.count, inputs.metadata, ← two_mul]
    exact bounds.meta_fit
  obtain ⟨y, hy, ⟨hyVals, hyTail, hyMem⟩, hyKeep⟩ :=
    TreeMain.execBounded_rename_post (x := x) (f := termSetupBank r) (termSetupBank_inj r)
      (termSetupLocal_execBounded hFitOne hFitMeta)
  have hSource := (hyKeep _ (termSetupBank_outside_source r)).trans inputs.maskSource
  have hFormal (i : Fin 10) :
      y.regs (selectorTermSetupInputBank r i) = x.regs (selectorTermSetupInputBank r i) := by
    let k : Fin 26 := ⟨i.val + 16, by have := i.isLt; omega⟩
    have he : termSetupBank r k = selectorTermSetupInputBank r i := by
      have hk : 16 ≤ k.val := by dsimp [k]; omega
      simp only [termSetupBank, not_lt.mpr (show 4 ≤ k.val by omega), not_lt.mpr (show 14 ≤ k.val by omega),
        not_lt.mpr hk, dite_false]
      congr 1
    exact he ▸ hyTail k (by dsimp [k]; omega)
  have hMetaEnd : y.regs (setupProductReg r 33) = regions.descriptors + 2 * F := by
    have he := hyVals 8
    change y.regs (setupProductReg r 33) = x.regs (selectorTermSetupInputBank r 2) +
      (x.regs (selectorTermSetupInputBank r 0) + x.regs (selectorTermSetupInputBank r 0)) at he
    simpa only [inputs.metadata, inputs.count, two_mul] using he
  have hUnit : ((y.comap (selectorTermSetupCoreBank r)).comap (selectorTermUnitBank r)) =
      ((x.comap (selectorTermSetupCoreBank r)).comap (selectorTermUnitBank r)) := by
    apply Data.ext
    · funext i
      exact hyKeep _ (fun k => termSetupBank_outside_units r k i)
    · exact hyMem
  refine ⟨y, hy, ?_, ?_, (hyVals 14).trans inputs.modulus, (hyVals 15).trans inputs.degree, hUnit, ?_, hyMem⟩
  · exact ⟨hSource, (hyVals 0).trans inputs.count, (hyVals 1).trans inputs.rows,
      (hyVals 2).trans inputs.metadata, (hyVals 3).trans inputs.targets, bounds.stride_fit,
      bounds.source_fit, bounds.rows_fit, bounds.meta_fit, bounds.source_bound, bounds.rows_bound,
      bounds.meta_bound, bounds.source_rows, bounds.source_meta, bounds.source_scratch,
      bounds.rows_meta, bounds.rows_scratch, bounds.meta_scratch⟩
  · exact ⟨(hyVals 4).trans inputs.targets, (hyVals 5).trans inputs.scratch_eq,
      (hyVals 6).trans inputs.descriptors, (hyVals 7).trans inputs.metadata, hMetaEnd,
      (hyVals 9).trans inputs.one_eq, hyVals 10,
      (hyVals 11).trans (show 1 = maskLength N 0 by simp [maskLength]),
      (hyVals 12).trans inputs.rank, (hyVals 13).trans inputs.count⟩
  · constructor
    · exact hSource
    · exact (hFormal 0).trans inputs.count
    · exact (hFormal 1).trans inputs.rows
    · exact (hFormal 2).trans inputs.metadata
    · exact (hFormal 3).trans inputs.targets
    · exact (hFormal 4).trans inputs.scratch_eq
    · exact (hFormal 5).trans inputs.descriptors
    · exact (hFormal 6).trans inputs.one_eq
    · exact (hFormal 7).trans inputs.rank
    · exact (hFormal 8).trans inputs.modulus
    · exact (hFormal 9).trans inputs.degree

end DesignPIR.Lib.Summaries
