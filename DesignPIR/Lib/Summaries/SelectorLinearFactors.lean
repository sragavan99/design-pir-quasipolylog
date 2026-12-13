import DesignPIR.Lib.SummariesAlt.SummaryLinearRows
import DesignPIR.Lib.SummariesAlt.SelectorProductPrep
import DesignPIR.Lib.Summaries.BoundedPathStack

/-! Build the cap-one factor rows for a terminal selector product by unit-target evaluation. -/

namespace DesignPIR.Lib.Summaries

open Cslib.WordRAM DesignPIR.Lib.SummariesAlt DesignPIR.Lib.Tables RamKit

/-- The factor masks are read from source. Each result row has stride N+1,
and the corresponding factor descriptor holds its base and cap one. -/
structure SelectorFactorRegions where
  source : ℕ
  rows : ℕ
  descriptors : ℕ
  scratch : ℕ
  scratchWords : ℕ

private def linearFactorReg (r : ℕ) (i : Fin 11) : Fin (r + 16) :=
  ⟨i.val, by have := i.isLt; omega⟩

private abbrev factorSource {r : ℕ} := linearFactorReg r 0
private abbrev factorCount {r : ℕ} := linearFactorReg r 1
private abbrev factorRows {r : ℕ} := linearFactorReg r 2
private abbrev factorMeta {r : ℕ} := linearFactorReg r 3
private abbrev factorTargets {r : ℕ} := linearFactorReg r 4
private abbrev factorIndex {r : ℕ} := linearFactorReg r 5
private abbrev factorRowCursor {r : ℕ} := linearFactorReg r 6
private abbrev factorMetaCursor {r : ℕ} := linearFactorReg r 7
private abbrev factorOne {r : ℕ} := linearFactorReg r 8
private abbrev factorStride {r : ℕ} := linearFactorReg r 9
private abbrev factorAddress {r : ℕ} := linearFactorReg r 10

private def linearFactorRowBank (r : ℕ) (i : Fin (r + 5)) : Fin (r + 16) :=
  ⟨i.val + 11, Nat.add_lt_add_right i.isLt 11⟩

private theorem linearFactorRowBank_inj (r : ℕ) : (linearFactorRowBank r).Injective := by
  intro i k h
  exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))

/-- Bank of the caller's unit-target routine inside the factor writer. -/
def selectorFactorUnitBank (r : ℕ) : Fin r → Fin (r + 16) :=
  linearFactorRowBank r ∘ summaryUnitBank r

private theorem selectorFactorUnitBank_inj (r : ℕ) : (selectorFactorUnitBank r).Injective :=
  (linearFactorRowBank_inj r).comp (summary_unit_bank_injective r)

private theorem linearFactorRowBank_outside {r : ℕ} {i : Fin (r + 16)} (h : i.val < 11) :
    ∀ k, linearFactorRowBank r k ≠ i := by
  intro k he
  have hv : k.val + 11 = i.val := congrArg Fin.val he
  omega

private theorem selectorFactorUnitBank_outside {r : ℕ} {i : Fin (r + 16)} (h : i.val < 16) :
    ∀ k, selectorFactorUnitBank r k ≠ i := by
  intro k he
  have hv : k.val + 5 + 11 = i.val := congrArg Fin.val he
  omega

private theorem linearFactorReg_inj (r : ℕ) : (linearFactorReg r).Injective := by
  intro i k h
  apply Fin.ext
  exact congrArg (fun x : Fin (r + 16) => x.val) h

private theorem linearFactor_unit_outer {r : ℕ} (x : Data (r + 16)) (i : Fin 11) (value : ℕ) :
    (x.set (linearFactorReg r i) value).comap (selectorFactorUnitBank r) =
      x.comap (selectorFactorUnitBank r) :=
  Data.comap_set_of_forall_ne x _ value
    (selectorFactorUnitBank_outside (by have := i.isLt; change i.val < 16; omega))

private theorem linearFactor_unit_rowParams {r : ℕ} (x : Data (r + 16))
    (i : Fin (r + 5)) (hi : i.val < 5) (value : ℕ) :
    (x.set (linearFactorRowBank r i) value).comap (selectorFactorUnitBank r) =
      x.comap (selectorFactorUnitBank r) :=
  Data.comap_set_of_forall_ne x _ value
    (selectorFactorUnitBank_outside (by change i.val + 11 < 16; omega))

private def linearFactorInit (r : ℕ) : Code Basis.standard (r + 16) :=
  .seq (.op (.const factorIndex 0)) <|
  .seq (.op (.const factorOne 1)) <|
  .seq (.op (.bin .add factorStride factorTargets factorOne)) <|
  .seq (.op (.copy factorRowCursor factorRows)) (.op (.copy factorMetaCursor factorMeta))

private def linearFactorFetch {r : ℕ} (mask : Fin r) : Code Basis.standard (r + 16) :=
  .seq (.op (.bin .add factorAddress factorSource factorIndex))
    (.op (.load (selectorFactorUnitBank r mask) factorAddress))

private def linearFactorSetRow (r : ℕ) : Code Basis.standard (r + 16) :=
  .seq (.op (.copy (linearFactorRowBank r 0) factorRowCursor))
    (.op (.copy (linearFactorRowBank r 1) factorTargets))

private def linearFactorStore (r : ℕ) : Code Basis.standard (r + 16) :=
  storeRegistersCode factorMetaCursor factorOne [factorRowCursor, factorOne]

private def linearFactorAdvance (r : ℕ) : Code Basis.standard (r + 16) :=
  .seq (.op (.bin .add factorRowCursor factorRowCursor factorStride))
    (.op (.bin .add factorIndex factorIndex factorOne))

private def linearFactorStep {r : ℕ} (unitCall : Code Basis.standard r)
    (slots : SummaryUnitSlots r) (mask : Fin r) : Code Basis.standard (r + 16) :=
  .seq (.seq (linearFactorFetch mask) (linearFactorSetRow r)) <|
  .seq ((summaryLinearRowCode unitCall slots).rename (linearFactorRowBank r)) <|
  .seq (linearFactorStore r) (linearFactorAdvance r)

/-- Build the factor rows of one term. Registers 0–4 take the mask array base,
factor count, factor row base, descriptor base, and target count. The
unit-target routine receives the selected ambient subset mask at mask
and receives the target ordinal through its existing slots. -/
def selectorLinearFactorsCode {r : ℕ} (unitCall : Code Basis.standard r)
    (slots : SummaryUnitSlots r) (mask : Fin r) : Code Basis.standard (r + 16) :=
  .seq (linearFactorInit r) (.loop (.lt factorIndex factorCount) (linearFactorStep unitCall slots mask))

/-- Time includes one completed linear row per factor, its descriptor and loop control. -/
def selectorLinearFactorsTime (F N cost : ℕ) : ℕ :=
  F * (summaryLinearRowTime N cost + 13) + 7

/-- The cap-one coefficient rows and base addresses expected by the product preparation. -/
noncomputable def selectorLinearFactors {Y : Type} [DecidableEq Y] {F N jStar : ℕ}
    (base : ℕ) (coord : Y ≃ Fin N) (forms : Fin F → (Y → F2) →ₗ[F2] StageField jStar) :
    List (SelectorFactor N jStar) :=
  List.ofFn fun i : Fin F =>
    ⟨base + i.val * (N + 1), 1, fun t => cubeCoeff (forms i) (selectorDictionary coord 1 t)⟩

private def linearFactorMetadata (base N F : ℕ) : List ℕ :=
  (List.ofFn fun i : Fin F => [base + i.val * (N + 1), 1]).flatten

private theorem linearFactorMetadata_succ (base N k : ℕ) :
    linearFactorMetadata base N (k + 1) =
      linearFactorMetadata base N k ++ [base + k * (N + 1), 1] := by
  unfold linearFactorMetadata
  rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append]
  simp

private theorem linearFactorMetadata_length (base N F : ℕ) :
    (linearFactorMetadata base N F).length = 2 * F := by
  induction F with
  | zero => rfl
  | succ F ih =>
    simp only [linearFactorMetadata_succ, List.length_append, ih, List.length_cons, List.length_nil]
    omega

private theorem linearFactorMetadata_eq {Y : Type} [DecidableEq Y] {F N jStar : ℕ}
    (base : ℕ) (coord : Y ≃ Fin N) (forms : Fin F → (Y → F2) →ₗ[F2] StageField jStar) :
    linearFactorMetadata base N F = selectorFactorWords (selectorLinearFactors base coord forms) := by
  simp [linearFactorMetadata, selectorFactorWords, selectorLinearFactors, List.flatMap, List.map_ofFn, Function.comp_def]

/-- One bounded oracle call evaluates the form for the selected terminal set and unit target.
The completed record and any decoded ancestor data are part of the caller's ready predicate. -/
structure SelectorLinearFactorUnits {r F N jStar : ℕ}
    (W L cost : ℕ) (regions : SelectorFactorRegions) (unitCall : Code Basis.standard r)
    (slots : SummaryUnitSlots r) (mask : Fin r) (masks : Fin F → ℕ)
    (values : Fin F → Fin N → StageField jStar) (ready : Data r → Prop) : Prop where
  choose : ∀ x (i : Fin F), ready x → ready (x.set mask (masks i))
  exec : ∀ x (i : Fin F) (t : Fin N), ready x → x.regs mask = masks i →
    ∃ y, ExecBounded W L unitCall (x.set slots.ordinal t.val) y cost ∧ ready y ∧
      y.regs mask = masks i ∧ y.regs slots.result = stageWord jStar (values i t) ∧
      FrameWords x y regions.scratch regions.scratchWords
  store_row : ∀ x {a value : ℕ}, ready x → regions.rows ≤ a →
    a < regions.rows + F * (N + 1) → Fits W value → ready (x.write a value)
  store_descriptors : ∀ x y, ready x → y.regs = x.regs →
    FrameWords x y regions.descriptors (2 * F) → ready y

/-- Word fit, frontier and disjointness facts for the source, factor rows and descriptors. -/
structure SelectorLinearFactorsInput {r : ℕ} (W L F N : ℕ) (regions : SelectorFactorRegions)
    (x : Data (r + 16)) : Prop where
  source : x.regs factorSource = regions.source
  count : x.regs factorCount = F
  rows : x.regs factorRows = regions.rows
  meta_eq : x.regs factorMeta = regions.descriptors
  targets : x.regs factorTargets = N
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

/-- Region frame for the factor construction. -/
def SelectorLinearFactorsFrame {r : ℕ} (x y : Data (r + 16))
    (regions : SelectorFactorRegions) (F N : ℕ) : Prop :=
  ∀ p, OutsideWords regions.rows (F * (N + 1)) p →
    OutsideWords regions.descriptors (2 * F) p →
    OutsideWords regions.scratch regions.scratchWords p → y.mem p = x.mem p

private theorem factor_region_of_disjoint {a len b width k n : ℕ}
    (h : DisjointWords a len b width) (h₁ : b ≤ k) (h₂ : k + n ≤ b + width) :
    DisjointWords a len k n := by
  unfold DisjointWords at *
  omega

private theorem factor_regions_symm {a len b width : ℕ} (h : DisjointWords a len b width) :
    DisjointWords b width a len := h.symm

private theorem factor_outside_subrange {a len b width p : ℕ}
    (h₁ : a ≤ b) (h₂ : b + width ≤ a + len) (hp : OutsideWords a len p) :
    OutsideWords b width p := by
  unfold OutsideWords at *
  omega

private structure LinearFactorRegisters {r : ℕ} (regions : SelectorFactorRegions) (F N k : ℕ)
    (x : Data (r + 16)) : Prop where
  index : x.regs factorIndex = k
  one : x.regs factorOne = 1
  stride : x.regs factorStride = N + 1
  source : x.regs factorSource = regions.source
  count : x.regs factorCount = F
  targets : x.regs factorTargets = N
  row : x.regs factorRowCursor = regions.rows + k * (N + 1)
  meta_cursor : x.regs factorMetaCursor = regions.descriptors + 2 * k

private theorem linearFactorInit_exec {r W L F N : ℕ} {regions : SelectorFactorRegions} {x : Data (r + 16)}
    (h : SelectorLinearFactorsInput W L F N regions x) :
    ∃ y, ExecBounded W L (linearFactorInit r) x y 5 ∧
      LinearFactorRegisters regions F N 0 y ∧
      y.comap (selectorFactorUnitBank r) = x.comap (selectorFactorUnitBank r) := by
  have hW : 0 < W := by
    have := h.stride_fit
    unfold Fits at this
    by_contra hn
    have he : W = 0 := by omega
    simp [he] at this
  have h1 := fits_one hW.ne'
  let a := x.set factorIndex 0
  let b := a.set factorOne 1
  let c := b.set factorStride (N + 1)
  let d := c.set factorRowCursor (x.regs factorRows)
  let y := d.set factorMetaCursor (x.regs factorMeta)
  have ha : ExecBounded (B := Basis.standard) W L (.op (.const factorIndex 0)) x a 1 :=
    ExecBounded.const (fits_zero W)
  have hb : ExecBounded (B := Basis.standard) W L (.op (.const factorOne 1)) a b 1 :=
    ExecBounded.const h1
  have hc : ExecBounded W L (.op (.bin .add factorStride factorTargets factorOne)) b c 1 := by
    have hvalue : BinOp.eval .add (b.regs factorTargets) (b.regs factorOne) = N + 1 := by
      change x.regs factorTargets + 1 = N + 1
      rw [h.targets]
    have hfit : Fits W (BinOp.eval .add (b.regs factorTargets) (b.regs factorOne)) :=
      hvalue.symm ▸ h.stride_fit
    simpa only [c, hvalue] using
      (ExecBounded.bin (L := L) (x := b) (d := factorStride) (i := factorTargets) (j := factorOne) hfit)
  have hd : ExecBounded (B := Basis.standard) W L (.op (.copy factorRowCursor factorRows)) c d 1 := by
    have hr : c.regs factorRows = x.regs factorRows := by simp [c, b, a, linearFactorReg]
    simpa only [d, hr] using
      (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := c)
        (s := factorRows) (d := factorRowCursor))
  have hy : ExecBounded (B := Basis.standard) W L (.op (.copy factorMetaCursor factorMeta)) d y 1 := by
    have hr : d.regs factorMeta = x.regs factorMeta := by simp [d, c, b, a, linearFactorReg]
    simpa only [y, hr] using
      (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := d)
        (s := factorMeta) (d := factorMetaCursor))
  refine ⟨y, ha.seq (hb.seq (hc.seq (hd.seq hy))), ?_, ?_⟩
  · exact ⟨rfl, rfl, rfl, h.source, h.count, h.targets,
      by change x.regs factorRows = _; simpa only [Nat.zero_mul, Nat.add_zero] using h.rows,
      by change x.regs factorMeta = _; simpa only [Nat.mul_zero, Nat.add_zero] using h.meta_eq⟩
  · simp only [y, d, c, b, a, linearFactor_unit_outer]

private theorem linearFactorBefore_exec {r W L : ℕ} (x : Data (r + 16)) (mask : Fin r)
    (hfit : Fits W (x.regs factorSource + x.regs factorIndex))
    (hL : x.regs factorSource + x.regs factorIndex < L) :
    ∃ y, ExecBounded W L (.seq (linearFactorFetch mask) (linearFactorSetRow r)) x y 4 ∧
      y.comap (selectorFactorUnitBank r) =
        (x.comap (selectorFactorUnitBank r)).set mask (x.mem (x.regs factorSource + x.regs factorIndex)) ∧
      (y.comap (linearFactorRowBank r)).regs 0 = x.regs factorRowCursor ∧
      (y.comap (linearFactorRowBank r)).regs 1 = x.regs factorTargets ∧
      (∀ i : Fin 11, i ≠ 10 → y.regs (linearFactorReg r i) = x.regs (linearFactorReg r i)) ∧ y.mem = x.mem := by
  let addr := x.regs factorSource + x.regs factorIndex
  let a := x.set factorAddress addr
  let b := a.set (selectorFactorUnitBank r mask) (x.mem addr)
  let c := b.set (linearFactorRowBank r 0) (x.regs factorRowCursor)
  let y := c.set (linearFactorRowBank r 1) (x.regs factorTargets)
  have ha : ExecBounded W L (.op (.bin .add factorAddress factorSource factorIndex)) x a 1 := ExecBounded.bin hfit
  have hb : ExecBounded (B := Basis.standard) W L (.op (.load (selectorFactorUnitBank r mask) factorAddress)) a b 1 := by
    have haddr : a.regs factorAddress = addr := Data.set_regs_self ..
    have hm : a.mem = x.mem := rfl
    simpa only [b, haddr, hm] using
      (ExecBounded.load (B := Basis.standard) (w := W) (L := L) (x := a)
        (d := selectorFactorUnitBank r mask) (a := factorAddress) (by rwa [haddr]))
  have houter (i : Fin 11) (hi : i ≠ 10) :
      b.regs (linearFactorReg r i) = x.regs (linearFactorReg r i) := by
    have hmask : linearFactorReg r i ≠ selectorFactorUnitBank r mask :=
      (selectorFactorUnitBank_outside (by have := i.isLt; change i.val < 16; omega) mask).symm
    have haddr : linearFactorReg r i ≠ factorAddress := by
      intro h; exact hi (linearFactorReg_inj r h)
    simp only [b, a, Data.set_regs, Function.update_of_ne hmask, Function.update_of_ne haddr]
  have hc : ExecBounded (B := Basis.standard) W L (.op (.copy (linearFactorRowBank r 0) factorRowCursor)) b c 1 := by
    simpa only [houter 6 (by decide), c] using
      (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := b)
        (d := linearFactorRowBank r 0) (s := factorRowCursor))
  have hy : ExecBounded (B := Basis.standard) W L (.op (.copy (linearFactorRowBank r 1) factorTargets)) c y 1 := by
    have hn : factorTargets ≠ linearFactorRowBank r 0 :=
      (linearFactorRowBank_outside (show (4 : ℕ) < 11 by decide) 0).symm
    simpa only [c, y, Data.set_regs, Function.update_of_ne hn, houter 4 (by decide)] using
      (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := c)
        (d := linearFactorRowBank r 1) (s := factorTargets))
  refine ⟨y, (ha.seq hb).seq (hc.seq hy), ?_, ?_, ?_, ?_, rfl⟩
  · dsimp only [y, c, b, a]
    rw [linearFactor_unit_rowParams _ _ (show (1 : ℕ) < 5 by decide),
      linearFactor_unit_rowParams _ _ (show (0 : ℕ) < 5 by decide),
      Data.comap_set (selectorFactorUnitBank_inj r), linearFactor_unit_outer]
  · have hn : linearFactorRowBank r 0 ≠ linearFactorRowBank r 1 := by
      intro e
      have hv : (11 : ℕ) = 12 := congrArg Fin.val e
      omega
    change y.regs (linearFactorRowBank r 0) = _
    exact (Data.set_regs_of_ne hn _).trans (Data.set_regs_self ..)
  · change y.regs (linearFactorRowBank r 1) = _
    exact Data.set_regs_self ..
  · intro i hi
    have h₀ : linearFactorReg r i ≠ linearFactorRowBank r 0 :=
      (linearFactorRowBank_outside i.isLt 0).symm
    have h₁ : linearFactorReg r i ≠ linearFactorRowBank r 1 :=
      (linearFactorRowBank_outside i.isLt 1).symm
    simpa only [y, c, Data.set_regs, Function.update_of_ne h₀, Function.update_of_ne h₁] using houter i hi

private theorem linearFactorAdvance_exec {r W L : ℕ} (x : Data (r + 16))
    (hrow : Fits W (x.regs factorRowCursor + x.regs factorStride))
    (hidx : Fits W (x.regs factorIndex + x.regs factorOne)) :
    ∃ y, ExecBounded W L (linearFactorAdvance r) x y 2 ∧
      y.regs factorRowCursor = x.regs factorRowCursor + x.regs factorStride ∧
      y.regs factorIndex = x.regs factorIndex + x.regs factorOne ∧
      (∀ i : Fin (r + 16), i ≠ factorRowCursor → i ≠ factorIndex → y.regs i = x.regs i) ∧
      y.comap (selectorFactorUnitBank r) = x.comap (selectorFactorUnitBank r) := by
  let a := x.set factorRowCursor (x.regs factorRowCursor + x.regs factorStride)
  let y := a.set factorIndex (x.regs factorIndex + x.regs factorOne)
  have ha : ExecBounded W L (.op (.bin .add factorRowCursor factorRowCursor factorStride)) x a 1 :=
    ExecBounded.bin hrow
  have hy : ExecBounded W L (.op (.bin .add factorIndex factorIndex factorOne)) a y 1 := by
    have hf : Fits W (BinOp.eval .add (a.regs factorIndex) (a.regs factorOne)) := by
      simpa [a, linearFactorReg, BinOp.eval] using hidx
    simpa [a, y, linearFactorReg, BinOp.eval] using
      (ExecBounded.bin (L := L) (x := a) (d := factorIndex) (i := factorIndex) (j := factorOne) hf)
  exact ⟨y, ha.seq hy, by simp [y, a, linearFactorReg], by simp [y, linearFactorReg],
    fun i h₁ h₂ => by simp [y, a, h₁, h₂],
    by simp only [y, a, linearFactor_unit_outer]⟩

private theorem linearFactorStep_exec {Y : Type} [DecidableEq Y] {r W L F N jStar cost : ℕ}
    {regions : SelectorFactorRegions} {origin x : Data (r + 16)}
    {unitCall : Code Basis.standard r} {slots : SummaryUnitSlots r} {mask : Fin r} {masks : Fin F → ℕ}
    {ready : Data r → Prop} {coord : Y ≃ Fin N} {forms : Fin F → (Y → F2) →ₗ[F2] StageField jStar}
    (units : SelectorLinearFactorUnits W L cost regions unitCall slots mask masks
      (fun i t => forms i (Pi.single (coord.symm t) 1)) ready)
    (bounds : SelectorLinearFactorsInput W L F N regions origin) (hW : stageFieldDegree jStar ≤ W)
    (i : Fin F) (hregs : LinearFactorRegisters regions F N i.val x)
    (hmask : x.mem (regions.source + i.val) = masks i)
    (hready : ready (x.comap (selectorFactorUnitBank r))) :
    let rowBase := regions.rows + i.val * (N + 1)
    let descBase := regions.descriptors + 2 * i.val
    ∃ y, ExecBounded W L (linearFactorStep unitCall slots mask) x y (summaryLinearRowTime N cost + 11) ∧
      LinearFactorRegisters regions F N (i.val + 1) y ∧ ready (y.comap (selectorFactorUnitBank r)) ∧
      (∀ t : Fin (TreeClient.maskLength N 1),
        y.mem (rowBase + t.val) = stageWord jStar (cubeCoeff (forms i) (selectorDictionary coord 1 t))) ∧
      Block.HoldsList descBase [rowBase, 1] y.mem ∧
      ∀ p, OutsideWords rowBase (N + 1) p → OutsideWords descBase 2 p →
        OutsideWords regions.scratch regions.scratchWords p → y.mem p = x.mem p := by
  dsimp only
  let rowBase := regions.rows + i.val * (N + 1)
  let descBase := regions.descriptors + 2 * i.val
  have hrowLower : regions.rows ≤ rowBase := Nat.le_add_right .. 
  have hmetaLower : regions.descriptors ≤ descBase := Nat.le_add_right ..
  have hrowEnd : rowBase + (N + 1) ≤ regions.rows + F * (N + 1) := by
    have h := Nat.mul_le_mul_right (N + 1) i.isLt
    rw [Nat.succ_mul] at h
    dsimp only [rowBase]
    omega
  have hmetaEnd : descBase + 2 ≤ regions.descriptors + 2 * F := by
    have := i.isLt
    dsimp only [descBase]
    omega
  have hsrcFit : Fits W (x.regs factorSource + x.regs factorIndex) := by
    rw [hregs.source, hregs.index]
    exact bounds.source_fit.of_le (Nat.add_le_add_left i.isLt.le _)
  have hsrcL : x.regs factorSource + x.regs factorIndex < L := by
    rw [hregs.source, hregs.index]
    exact (Nat.add_lt_add_left i.isLt _).trans_le bounds.source_bound
  obtain ⟨a, ha, haUnit, haBase, haCount, haRegs, haMem⟩ := linearFactorBefore_exec x mask hsrcFit hsrcL
  rw [hregs.source, hregs.index, hmask] at haUnit
  let factorReady (a : Data r) := ready a ∧ a.regs mask = masks i
  have haReady : factorReady ((a.comap (linearFactorRowBank r)).comap (summaryUnitBank r)) := by
    change factorReady (a.comap (selectorFactorUnitBank r))
    rw [haUnit]
    exact ⟨units.choose _ i hready, Data.set_regs_self ..⟩
  have hSpec : SummaryUnitSpec W L cost rowBase regions.scratch regions.scratchWords unitCall slots
      (fun t => forms i (Pi.single (coord.symm t) 1)) factorReady := by
    refine ⟨?_, ?_⟩
    · intro z t hz
      obtain ⟨y, hy, hyr, hym, hv, hf⟩ := units.exec z i t hz.1 hz.2
      exact ⟨y, hy, ⟨hyr, hym⟩, hv, hf⟩
    · intro z p val hz hp hend hval
      exact ⟨units.store_row z hz.1 (hrowLower.trans hp) (hend.trans_le hrowEnd) hval, hz.2⟩
  have hsep : DisjointWords regions.scratch regions.scratchWords rowBase (N + 1) :=
    factor_region_of_disjoint (factor_regions_symm bounds.rows_scratch) hrowLower hrowEnd
  obtain ⟨b, hb, ⟨hbRow, hbFrame, hbReady, _, _⟩, hbOutside⟩ :=
    TreeMain.execBounded_rename_post (linearFactorRowBank_inj r)
      (summary_linear_row_code_exec coord (forms i) hSpec hW (bounds.rows_fit.of_le hrowEnd)
        (hrowEnd.trans bounds.rows_bound) hsep (haBase.trans hregs.row) (haCount.trans hregs.targets) haReady)
  have hbRegs (t : Fin 11) (ht : t ≠ 10) : b.regs (linearFactorReg r t) = x.regs (linearFactorReg r t) :=
    (hbOutside _ (linearFactorRowBank_outside t.isLt)).trans (haRegs t ht)
  have hbOne : b.regs factorOne = 1 := (hbRegs 8 (by decide)).trans hregs.one
  have hbBase : b.regs factorRowCursor = rowBase := (hbRegs 6 (by decide)).trans hregs.row
  have hbMeta : b.regs factorMetaCursor = descBase := (hbRegs 7 (by decide)).trans hregs.meta_cursor
  have hbReady' : ready (b.comap (selectorFactorUnitBank r)) := hbReady.1
  have hone_ne : factorOne (r := r) ≠ factorMetaCursor := by
    intro h; have hv : (8 : ℕ) = 7 := congrArg Fin.val h; omega
  have hsources : ∀ s ∈ ([factorRowCursor, factorOne] : List (Fin (r + 16))), s ≠ factorMetaCursor := by
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · intro h; have hv : (6 : ℕ) = 7 := congrArg Fin.val h; omega
    · exact hone_ne
  have hmEnd : b.regs factorMetaCursor + ([factorRowCursor, factorOne] : List (Fin (r + 16))).length ≤
      regions.descriptors + 2 * F := by simpa only [hbMeta, List.length_cons, List.length_nil] using hmetaEnd
  obtain ⟨c, hc, hcCursor, hcRegs, hcMeta, hcMem⟩ :=
    storeRegistersCode_exec factorMetaCursor factorOne [factorRowCursor, factorOne] b
      hone_ne hbOne hsources (bounds.meta_fit.of_le hmEnd)
  obtain ⟨c', hc'⟩ := storeRegistersCode_execBounded factorMetaCursor factorOne [factorRowCursor, factorOne] b
    hone_ne hbOne (bounds.meta_fit.of_le hmEnd) (hmEnd.trans bounds.meta_bound)
  obtain ⟨rfl, _⟩ := hc.unique hc'.toExec
  have hstore : ExecBounded W L (linearFactorStore r) b c 5 := hc'.within
  have hcReg (t : Fin 11) (ht : t ≠ 7) (ht' : t ≠ 10) :
      c.regs (linearFactorReg r t) = x.regs (linearFactorReg r t) :=
    (hcRegs _ (fun e => ht (linearFactorReg_inj r e))).trans (hbRegs t ht')
  have hcReady : ready (c.comap (selectorFactorUnitBank r)) := by
    apply units.store_descriptors _ _ hbReady'
    · funext t
      exact hcRegs _ (selectorFactorUnitBank_outside (show (7 : ℕ) < 16 by decide) t)
    · intro p hp
      apply hcMem p
      rw [hbMeta, List.length_cons, List.length_cons, List.length_nil]
      exact factor_outside_subrange hmetaLower hmetaEnd hp
  have hcRowFit : Fits W (c.regs factorRowCursor + c.regs factorStride) := by
    rw [hcReg 6 (by decide) (by decide), hcReg 9 (by decide) (by decide), hregs.row, hregs.stride]
    exact bounds.rows_fit.of_le hrowEnd
  have hcIdxFit : Fits W (c.regs factorIndex + c.regs factorOne) := by
    rw [hcReg 5 (by decide) (by decide), hcReg 8 (by decide) (by decide), hregs.index, hregs.one]
    exact bounds.source_fit.of_le (i.isLt.trans_le (Nat.le_add_left F regions.source))
  obtain ⟨y, hy, hyRow, hyIndex, hyRegs, hyUnit⟩ := linearFactorAdvance_exec (L := L) c hcRowFit hcIdxFit
  have hyMem : y.mem = c.mem := congrArg (fun a : Data r => a.mem) hyUnit
  have hyReg (t : Fin 11) (hr : t ≠ 6) (hi : t ≠ 5) :
      y.regs (linearFactorReg r t) = c.regs (linearFactorReg r t) :=
    hyRegs _ (fun e => hr (linearFactorReg_inj r e)) (fun e => hi (linearFactorReg_inj r e))
  have hcMeta' : c.regs factorMetaCursor = descBase + 2 := by simpa [hbMeta] using hcCursor
  have hcMemory (p : ℕ) (hp : OutsideWords descBase 2 p) : c.mem p = b.mem p := by
    apply hcMem p
    rw [hbMeta]
    exact hp
  have hbMemory (p : ℕ) (hf : OutsideWords rowBase (N + 1) p)
      (hs : OutsideWords regions.scratch regions.scratchWords p) : b.mem p = x.mem p :=
    (hbFrame p hf hs).trans (congrFun haMem p)
  refine ⟨y, (ha.seq (hb.seq (hstore.seq hy))).mono (by omega), ?_, hyUnit.symm ▸ hcReady, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hyIndex, hcReg 5 (by decide) (by decide), hcReg 8 (by decide) (by decide), hregs.index, hregs.one]
    · rw [hyReg 8 (by decide) (by decide), hcReg 8 (by decide) (by decide), hregs.one]
    · rw [hyReg 9 (by decide) (by decide), hcReg 9 (by decide) (by decide), hregs.stride]
    · rw [hyReg 0 (by decide) (by decide), hcReg 0 (by decide) (by decide), hregs.source]
    · rw [hyReg 1 (by decide) (by decide), hcReg 1 (by decide) (by decide), hregs.count]
    · rw [hyReg 4 (by decide) (by decide), hcReg 4 (by decide) (by decide), hregs.targets]
    · rw [hyRow, hcReg 6 (by decide) (by decide), hcReg 9 (by decide) (by decide), hregs.row, hregs.stride,
        Nat.succ_mul, Nat.add_assoc]
    · rw [hyReg 7 (by decide) (by decide), hcMeta']
      dsimp only [descBase]
      omega
  · intro t
    have ht : t.val < N + 1 := by simpa only [selector_linear_length] using t.isLt
    have hsep := factor_region_of_disjoint (factor_regions_symm bounds.rows_meta) hrowLower hrowEnd
    have hd := outside_words_of_disjoint
      (factor_regions_symm (factor_region_of_disjoint (factor_regions_symm hsep) hmetaLower hmetaEnd)) ht
    rw [hyMem, hcMemory _ hd]
    exact hbRow t
  · simpa only [hyMem, hbMeta, List.map_cons, List.map_nil, hbBase, hbOne] using hcMeta
  · intro p hrow hdesc hs
    rw [hyMem, hcMemory p hdesc, hbMemory p hrow hs]

/-- Produce every factor row and the ready-to-read factor metadata from the
unit-target callback. There are no input coefficient rows. -/
theorem selector_linear_factors_execBounded {Y : Type} [DecidableEq Y] {r W L F N jStar cost : ℕ}
    {regions : SelectorFactorRegions} {x : Data (r + 16)} {unitCall : Code Basis.standard r}
    {slots : SummaryUnitSlots r} {mask : Fin r} {masks : Fin F → ℕ} {ready : Data r → Prop}
    (coord : Y ≃ Fin N) (forms : Fin F → (Y → F2) →ₗ[F2] StageField jStar)
    (units : SelectorLinearFactorUnits W L cost regions unitCall slots mask masks
      (fun i t => forms i (Pi.single (coord.symm t) 1)) ready)
    (bounds : SelectorLinearFactorsInput W L F N regions x) (hW : stageFieldDegree jStar ≤ W)
    (hMasks : Block.HoldsList regions.source (List.ofFn masks) x.mem)
    (hReady : ready (x.comap (selectorFactorUnitBank r))) :
    let factors := selectorLinearFactors regions.rows coord forms
    ∃ y, ExecBounded W L (selectorLinearFactorsCode unitCall slots mask) x y
        (selectorLinearFactorsTime F N cost) ∧
      SelectorFactorsAt factors y.mem ∧
      Block.HoldsList regions.descriptors (selectorFactorWords factors) y.mem ∧
      ready (y.comap (selectorFactorUnitBank r)) ∧ SelectorLinearFactorsFrame x y regions F N := by
  dsimp only
  let rows (k : ℕ) (y : Data (r + 16)) :=
    ∀ i : Fin F, i.val < k → ∀ t : Fin (TreeClient.maskLength N 1),
      y.mem (regions.rows + i.val * (N + 1) + t.val) =
        stageWord jStar (cubeCoeff (forms i) (selectorDictionary coord 1 t))
  let state (k : ℕ) (y : Data (r + 16)) :=
    LinearFactorRegisters regions F N k y ∧ ready (y.comap (selectorFactorUnitBank r)) ∧
      rows k y ∧ Block.HoldsList regions.descriptors (linearFactorMetadata regions.rows N k) y.mem ∧
      SelectorLinearFactorsFrame x y regions F N
  obtain ⟨a, ha, haRegs, haReady⟩ := linearFactorInit_exec bounds
  have haMem : a.mem = x.mem := congrArg (fun z : Data r => z.mem) haReady
  have hinit : state (a.regs factorIndex) a := by
    rw [haRegs.index]
    refine ⟨haRegs, haReady.symm ▸ hReady, ?_, ?_, fun p _ _ _ => congrFun haMem p⟩
    · intro i hi
      omega
    · change Block.HoldsList regions.descriptors [] a.mem
      exact Block.holdsList_nil regions.descriptors a.mem
  have hstep (z : Data (r + 16)) (hs : state (z.regs factorIndex) z) (hk : z.regs factorIndex < F) :
      ∃ y, ExecBounded W L (linearFactorStep unitCall slots mask) z y (summaryLinearRowTime N cost + 11) ∧
        state (z.regs factorIndex + 1) y ∧ y.regs factorIndex = z.regs factorIndex + 1 := by
    let i : Fin F := ⟨z.regs factorIndex, hk⟩
    obtain ⟨hr, hzReady, hzRows, hzMeta, hzFrame⟩ := hs
    have hiMem : z.mem (regions.source + i.val) = masks i := by
      have hloc : i.val < (List.ofFn masks).length := by simp
      have hs := hMasks.get i.val hloc
      rw [hzFrame _ (outside_words_of_disjoint (factor_regions_symm bounds.source_rows) i.isLt)
        (outside_words_of_disjoint (factor_regions_symm bounds.source_meta) i.isLt)
        (outside_words_of_disjoint (factor_regions_symm bounds.source_scratch) i.isLt)]
      simpa using hs
    obtain ⟨y, hy, hyRegs, hyReady, hyRow, hyMeta, hyFrame⟩ :=
      linearFactorStep_exec units bounds hW i hr hiMem hzReady
    let rowBase := regions.rows + i.val * (N + 1)
    let descBase := regions.descriptors + 2 * i.val
    have hrowLower : regions.rows ≤ rowBase := Nat.le_add_right ..
    have hdescLower : regions.descriptors ≤ descBase := Nat.le_add_right ..
    have hrowEnd : rowBase + (N + 1) ≤ regions.rows + F * (N + 1) := by
      have h := Nat.mul_le_mul_right (N + 1) i.isLt
      rw [Nat.succ_mul] at h
      dsimp only [rowBase]
      omega
    have hdescEnd : descBase + 2 ≤ regions.descriptors + 2 * F := by
      have := i.isLt
      dsimp only [descBase]
      omega
    have hout : SelectorLinearFactorsFrame z y regions F N := by
      intro p hr hd hs
      exact hyFrame p (factor_outside_subrange hrowLower hrowEnd hr)
        (factor_outside_subrange hdescLower hdescEnd hd) hs
    have hyRows : rows (i.val + 1) y := by
      intro j hj t
      by_cases hji : j = i
      · subst j
        exact hyRow t
      · have hne : j.val ≠ i.val := fun e => hji (Fin.ext e)
        have hj' : j.val < i.val := by omega
        have hstride : j.val * (N + 1) + (N + 1) ≤ i.val * (N + 1) := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right _ hj'
        have ht : t.val < N + 1 := by simpa only [selector_linear_length] using t.isLt
        have hpos : j.val * (N + 1) + t.val < F * (N + 1) := by
          have h := Nat.mul_le_mul_right (N + 1) i.isLt.le
          omega
        have hloc : regions.rows + j.val * (N + 1) + t.val < rowBase := by
          dsimp only [rowBase]
          omega
        rw [Nat.add_assoc] at hloc ⊢
        have hd := outside_words_of_disjoint (factor_regions_symm bounds.rows_meta) hpos
        have hs := outside_words_of_disjoint (factor_regions_symm bounds.rows_scratch) hpos
        rw [hyFrame _ (Or.inl hloc) (factor_outside_subrange hdescLower hdescEnd hd) hs,
          ← Nat.add_assoc]
        exact hzRows j hj' t
    have hyEarlier : Block.HoldsList regions.descriptors
        (linearFactorMetadata regions.rows N i.val) y.mem := by
      refine hzMeta.frame fun p hlo hhi => ?_
      rw [linearFactorMetadata_length] at hhi
      have hhi' : p < descBase := hhi
      have hr := bounds.rows_meta
      have hs := bounds.meta_scratch
      unfold DisjointWords at hr hs
      exact hyFrame p
        (factor_outside_subrange hrowLower hrowEnd (by unfold OutsideWords; omega))
        (Or.inl hhi') (by unfold OutsideWords; omega)
    have hyHere : Block.HoldsList (regions.descriptors + (linearFactorMetadata regions.rows N i.val).length)
        [rowBase, 1] y.mem := by
      rw [linearFactorMetadata_length]
      exact hyMeta
    have hyDesc : Block.HoldsList regions.descriptors
        (linearFactorMetadata regions.rows N (i.val + 1)) y.mem := by
      rw [linearFactorMetadata_succ]
      exact hyEarlier.append hyHere
    exact ⟨y, hy, ⟨hyRegs, hyReady, hyRows, hyDesc,
      fun p hr hd hs => (hout p hr hd hs).trans (hzFrame p hr hd hs)⟩, hyRegs.index⟩
  obtain ⟨y, hy, ⟨_, hyReady, hyRows, hyMeta, hyFrame⟩, _⟩ :=
    TreeMain.execBounded_loop_count state (fun z h => h.1.count) hstep (by rw [haRegs.index]; omega) hinit
  refine ⟨y, (ha.seq hy).mono ?_, ?_, ?_, hyReady, hyFrame⟩
  · rw [haRegs.index, Nat.sub_zero, selectorLinearFactorsTime,
      show summaryLinearRowTime N cost + 11 + 2 = summaryLinearRowTime N cost + 13 by omega]
    omega
  · intro f hf
    rw [selectorLinearFactors, List.mem_ofFn] at hf
    obtain ⟨i, rfl⟩ := hf
    exact hyRows i i.isLt
  · rw [← linearFactorMetadata_eq]
    exact hyMeta

section

open DesignPIR.Lib.TreeClient Finset

/-- Every generated factor fits in the reserved coefficient interval. -/
theorem selectorLinearFactors_row_end {Y : Type} [DecidableEq Y] {F N jStar : ℕ}
    (base : ℕ) (coord : Y ≃ Fin N) (forms : Fin F → (Y → F2) →ₗ[F2] StageField jStar)
    (f : SelectorFactor N jStar) (hf : f ∈ selectorLinearFactors base coord forms) :
    f.base + maskLength N f.cap ≤ base + F * (N + 1) := by
  rw [selectorLinearFactors, List.mem_ofFn] at hf
  obtain ⟨i, rfl⟩ := hf
  change base + i.val * (N + 1) + maskLength N 1 ≤ _
  rw [selector_linear_length, Nat.add_assoc, ← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ i.isLt) _

private theorem selectorPrepCaps_of_sum {N jStar : ℕ} (target aCap : ℕ)
    (factors : List (SelectorFactor N jStar))
    (h : aCap + (factors.map SelectorFactor.cap).sum ≤ target) :
    SelectorPrepCaps target aCap factors := by
  induction factors generalizing aCap with
  | nil => trivial
  | cons f rest ih =>
    simp only [SelectorPrepCaps, List.map_cons, List.sum_cons] at h ⊢
    by_cases hnil : rest = []
    · subst rest
      change min N (aCap + f.cap) ≤ target ∧ True
      exact ⟨(min_le_right N (aCap + f.cap)).trans (by simpa using h), trivial⟩
    · have hcap : selectorPrepNextCap target aCap f.cap rest = aCap + f.cap := by
        cases rest <;> simp_all [selectorPrepNextCap]
      rw [hcap]
      exact ⟨min_le_right _ _, ih _ (by simpa only [Nat.add_assoc] using h)⟩

/-- One unit-target form contributes degree at most one to the product. -/
theorem selectorLinearFactors_caps {Y : Type} [DecidableEq Y] {F N jStar : ℕ}
    (base target : ℕ) (coord : Y ≃ Fin N) (forms : Fin F → (Y → F2) →ₗ[F2] StageField jStar)
    (hF : F ≤ target) : SelectorPrepCaps target 0 (selectorLinearFactors base coord forms) := by
  apply selectorPrepCaps_of_sum
  simpa [selectorLinearFactors, List.map_ofFn, Function.comp_def, List.ofFn_const] using hF

/-- Evaluating a prepared cap-one row gives its selected linear form, and the
factor plan multiplies those same values in order. -/
theorem selectorLinearFactors_eval {Y : Type} [Fintype Y] [DecidableEq Y] {F N jStar : ℕ}
    (base : ℕ) (coord : Y ≃ Fin N) (forms : Fin F → (Y → F2) →ₗ[F2] StageField jStar)
    (x : Fin N → F2) :
    selectorPrepProduct (selectorLinearFactors base coord forms) x = ∏ i, forms i (x ∘ coord) := by
  unfold selectorPrepProduct selectorLinearFactors
  rw [List.map_ofFn, List.prod_ofFn]
  apply Finset.prod_congr rfl
  intro i _
  change (∑ t : Fin (maskLength N 1),
      cubeMono (sparseMaskDictionary N 1 t) x • cubeCoeff (forms i) (selectorDictionary coord 1 t)) =
    forms i (x ∘ coord)
  rw [selectorLinearRow_expansion coord (forms i) (x ∘ coord)]
  apply Finset.sum_congr rfl
  intro t _
  rw [selector_linear_row_eq_cubeCoeff, ← selectorDictionary_map coord t, cubeMono, cubeMono, Finset.prod_map]
  rfl

private theorem linearFactor_cubeCoeff_reindex {Y V : Type} [DecidableEq Y] [AddCommMonoid V]
    {N : ℕ} (coord : Y ≃ Fin N) (f : (Y → F2) → V) (s : Finset Y) :
    cubeCoeff (fun x => f (x ∘ coord)) (s.map coord.toEmbedding) = cubeCoeff f s := by
  let emb := coord.toEmbedding
  let mapSet : Finset Y ↪ Finset (Fin N) := ⟨fun a => a.map emb, Finset.map_injective emb⟩
  have hPowers : (s.map emb).powerset = s.powerset.map mapSet := by
    ext t
    simp only [Finset.mem_powerset, Finset.mem_map]
    constructor
    · intro ht
      refine ⟨t.map coord.symm.toEmbedding, Finset.map_symm_subset.mpr ht, ?_⟩
      change (t.map coord.symm.toEmbedding).map emb = t
      have hInv : coord.symm.toEmbedding.trans emb = Function.Embedding.refl _ :=
        Function.Embedding.ext coord.apply_symm_apply
      rw [Finset.map_map, hInv, Finset.map_refl]
    · rintro ⟨u, hu, rfl⟩
      exact Finset.map_subset_map.mpr hu
  change cubeCoeff (fun x => f (x ∘ coord)) (s.map emb) = _
  rw [cubeCoeff, hPowers, Finset.sum_map, cubeCoeff]
  apply Finset.sum_congr rfl
  intro t _
  congr 2
  funext i
  change ind (t.map emb) (emb i) = ind t i
  simp [ind]

private theorem linearFactor_zero_dictionary {N : ℕ} (i : Fin (maskLength N 0)) :
    sparseMaskDictionary N 0 i = ∅ :=
  Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (sparseMaskDictionary_card_le N 0 i))

/-- With the one row as the initial left operand, the prepared product gives
the exact colex coefficient of the corresponding matching tower term. -/
theorem selectorLinearTerm_plan_coefficients {Y : Type} [Fintype Y] [DecidableEq Y]
    {F N jStar : ℕ} {answer : Finset (Fin (lagrangeWidth jStar))}
    (rowBase oneBase rankBase target : ℕ) (coord : Y ≃ Fin N)
    (entry : Finset (Fin (lagrangeWidth jStar)) → (Y → F2) →ₗ[F2] StageField jStar)
    (term : SelectorMatchingTerm jStar answer) (terms : Fin F ≃ term.val.2)
    (h : SelectorPrepCaps target 0
      (selectorLinearFactors rowBase coord (fun i => entry (terms i).val))) :
    let p := selectorPrepPlan target 0 oneBase rankBase
      (selectorLinearFactors rowBase coord (fun i => entry (terms i).val)) h
    ∀ t : Fin (maskLength N p.cap), p.plan.coefficients (fun _ => 1) t =
      cubeCoeff (selectorTermFunction (fun u => entry u) term) (selectorDictionary coord p.cap t) := by
  let factors := selectorLinearFactors rowBase coord (fun i => entry (terms i).val)
  let p := selectorPrepPlan target 0 oneBase rankBase factors h
  change ∀ t : Fin (maskLength N p.cap), p.plan.coefficients (fun _ => 1) t = _
  have hr := selectorPrepPlan_ranks (aBase := oneBase) (rankBase := rankBase) factors h
  intro t
  have hOne : ∀ x : Fin N → F2,
      (1 : StageField jStar) =
        ∑ i : Fin (maskLength N 0), cubeMono (sparseMaskDictionary N 0 i) x • (1 : StageField jStar) := by
    intro x
    simp only [linearFactor_zero_dictionary, cubeMono, Finset.prod_empty, one_smul]
    rw [show maskLength N 0 = 1 by simp [maskLength]]
    simp
  rw [hr.coefficient (fun _ => 1) (fun _ => 1) hOne, ← selectorDictionary_map coord t]
  have hProduct (x : Fin N → F2) :
      1 * selectorPrepProduct factors x = selectorTermFunction (fun u => entry u) term (x ∘ coord) := by
    rw [one_mul, selectorLinearFactors_eval, selectorTermFunction]
    rw [terms.prod_comp (fun u => entry u.val (x ∘ coord))]
    exact Finset.prod_coe_sort term.val.2 (fun u => entry u (x ∘ coord))
  rw [funext hProduct]
  exact linearFactor_cubeCoeff_reindex coord _ _

end

end DesignPIR.Lib.Summaries
