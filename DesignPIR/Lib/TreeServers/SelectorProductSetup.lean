import DesignPIR.Lib.TreeServers.SelectorProductBounds
import DesignPIR.Lib.TreeServers.SelectedFactorRows

/-! Start a selector product from the ordinary two-word factor metadata. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM Finset RamKit SummariesAlt Tables TreeClient

private abbrev preparedProductBank : Fin 56 → Fin 64 := Fin.castLE (by decide)

private def preparedProductRegisters : Code Basis.standard 64 :=
  .seq (.op (.copy 29 56)) <|
  .seq (.op (.copy 30 57)) <|
  .seq (.op (.copy 31 58)) <|
  .seq (.op (.copy 32 59)) <|
  .seq (.op (.bin .add 33 60 60)) <|
  .seq (.op (.bin .add 33 32 33)) <|
  .seq (.op (.copy 34 61)) <|
  .seq (.op (.const 35 0)) <|
  .seq (.op (.const 36 1)) <|
  .seq (.op (.copy 37 62)) (.op (.copy 38 63))

private def appendProductIdentity : Code Basis.standard 64 :=
  .seq (.op (.store 33 34)) <|
  .seq (.op (.bin .add 33 33 36)) <|
  .seq (.op (.store 33 35)) <|
  .seq (.op (.bin .add 33 33 36)) (.op (.store 34 36))

/-- Registers 54 and 55 supply the field modulus and degree. Registers 56–63 give
in order the ambient length, scratch base, product descriptor base, input
metadata base, factor count, identity address, rank base, and target cap.
Registers 34–37 return the cap-target row base, cap, length, and frontier. -/
def preparedSelectorProductCode : Code Basis.standard 64 :=
  .seq preparedProductRegisters <|
  .seq appendProductIdentity (selectorProductCode.rename preparedProductBank)

/-- The fixed register setup and identity append cost sixteen instructions. -/
def preparedSelectorProductTime (N cap count degree : ℕ) : ℕ :=
  16 + selectorProductTimeBound N cap (count + 1) degree

/-- The setup accepts the metadata and row count from the factor emitter. -/
structure PreparedSelectorProductInputs (N scratch desc ptr count oneBase rankBase target j : ℕ)
    (x : Data 64) : Prop where
  ambient : x.regs 56 = N
  scratch_eq : x.regs 57 = scratch
  descriptor : x.regs 58 = desc
  metadata : x.regs 59 = ptr
  count_eq : x.regs 60 = count
  identity : x.regs 61 = oneBase
  rank : x.regs 62 = rankBase
  target_eq : x.regs 63 = target
  modulus : x.regs 54 = stageModulus j
  degree : x.regs 55 = stageFieldDegree j

/-- The factor emitter leaves a two-word suffix slot and a one-word identity
slot before the workspace. The descriptor allocation uses the uniform count. -/
structure PreparedSelectorProductWorkspace
    (N cap count limit ptr oneBase scratch cells desc rankBase : ℕ) : Prop where
  metadata_end : ptr + 2 * (count + 1) ≤ scratch
  identity_end : oneBase + 1 ≤ scratch
  metadata_identity : DisjointWords oneBase 1 ptr (2 * (count + 1))
  scratch_size : selectorProductScratchBound N cap ≤ cells
  scratch_end : scratch + cells ≤ desc
  descriptor_end : desc + 7 * (limit + 1) ≤ rankBase

private theorem prepared_product_registers_exec {W L N ptr count oneBase scratch desc rankBase target j : ℕ}
    {x : Data 64} (hInput : PreparedSelectorProductInputs N scratch desc ptr count oneBase rankBase target j x)
    (hOne : Fits W 1) (hEnd : Fits W (ptr + 2 * count)) :
    ∃ y, ExecBounded W L preparedProductRegisters x y 11 ∧
      SelectorPrepRegisters N scratch desc ptr (ptr + 2 * count) oneBase 0 rankBase target
        ((y.comap preparedProductBank).comap selectorProductPrepBank) ∧ y.regs 36 = 1 ∧ y.mem = x.mem := by
  have hCount : Fits W (count + count) := hEnd.of_le (by omega)
  have hEq : ptr + (count + count) = ptr + 2 * count := by omega
  have hAdd : Fits W (ptr + (count + count)) := hEq ▸ hEnd
  have hZero : Fits W 0 := fits_zero W
  obtain ⟨y, hy, hr, hSize, hm⟩ : ∃ y, ExecWithin W preparedProductRegisters x y 11 ∧
      SelectorPrepRegisters N scratch desc ptr (ptr + 2 * count) oneBase 0 rankBase target
        ((y.comap preparedProductBank).comap selectorProductPrepBank) ∧ y.regs 36 = 1 ∧ y.mem = x.mem := by
    apply WP.exists_execWithin
    unfold preparedProductRegisters
    wram_exec [hInput.count_eq, hInput.metadata, hCount, hAdd, hOne, hZero]
    refine ⟨?_, ?_, ?_⟩
    · constructor <;> wram_simp [hInput.ambient, hInput.metadata, hInput.identity, hInput.scratch_eq,
        hInput.descriptor, hInput.rank, hInput.target_eq, hInput.count_eq, hEq,
        preparedProductBank, selectorProductPrepBank, Data.comap, Function.comp_apply, Fin.castLE, maskLength]
      simp
    · wram_simp
    · wram_simp
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by decide) hy, hr, hSize, hm⟩

private theorem append_product_identity_exec {W L stop oneBase : ℕ} {x : Data 64}
    (hStop : x.regs 33 = stop) (hOneAddr : x.regs 34 = oneBase)
    (hZero : x.regs 35 = 0) (hOne : x.regs 36 = 1)
    (hFit : Fits W (stop + 2)) (hBelow : stop + 2 ≤ L) (hOneBelow : oneBase < L) :
    ∃ y, ExecBounded W L appendProductIdentity x y 5 ∧ y.regs 33 = stop + 2 ∧
      y.mem = (((x.write stop oneBase).write (stop + 1) 0).write oneBase 1).mem := by
  have hFirstFit : Fits W (stop + 1) := hFit.of_le (by omega)
  have hSecondFit : Fits W (stop + 1 + 1) := hFit
  have hFirst : stop < L := by omega
  have hSecond : stop + 1 < L := by omega
  unfold appendProductIdentity
  refine ⟨?next, ?run, ?post⟩
  case run =>
    refine (ExecBoundedExact.within (ExecBoundedExact.seq (y := ?step1)
      (op_execBoundedExact ?_ ?_) (ExecBoundedExact.seq (y := ?step2)
      (op_execBoundedExact ?_ ?_) (ExecBoundedExact.seq (y := ?step3)
      (op_execBoundedExact ?_ ?_) (ExecBoundedExact.seq (y := ?step4)
      (op_execBoundedExact ?_ ?_) (op_execBoundedExact ?_ ?_)))))).mono (by decide)
    all_goals try first
      | (wram_exec [hStop, hOneAddr, hZero, hOne, hFirstFit, hSecondFit]; rfl)
      | exact True.intro
      | (simp only [Op.BoundedAccess]; first | assumption | wram_simp [hStop, hOneAddr, hOne, hFirst, hSecond, hOneBelow])
  case post => wram_simp [hStop, hOneAddr, hZero, hOne, Data.write_mem]

private theorem outside_product_slot {base len a offset : ℕ}
    (h : OutsideWords base len a) (hi : offset < len) : a ≠ base + offset := by
  unfold OutsideWords at h
  omega

private theorem selector_mask_zero (N : ℕ) : maskLength N 0 = 1 := by simp [maskLength]

/-- Append the cap-zero identity and run the product from the factor emitter's
metadata. Only the reserved suffix, identity, scratch, descriptor, and rank
regions may change. -/
theorem prepared_selector_product_execBounded
    {N j W L target cap ptr oneBase scratch cells desc rankBase limit : ℕ} {x : Data 64}
    (factors : List (SelectorFactor N j)) (hW : stageFieldDegree j < W)
    (hCount : factors.length ≤ limit)
    (hCap : min N ((factors.map SelectorFactor.cap).sum) ≤ target)
    (hTarget : target ≤ cap) (hCapSum : (factors.map SelectorFactor.cap).sum ≤ cap)
    (hInput : PreparedSelectorProductInputs N scratch desc ptr factors.length oneBase rankBase target j x)
    (hLayout : PreparedSelectorProductWorkspace N cap factors.length limit ptr oneBase scratch cells desc rankBase)
    (hFit : Fits W (rankBase + selectorProductRankBound N cap (limit + 1)))
    (hBound : rankBase + selectorProductRankBound N cap (limit + 1) ≤ L)
    (hMetadata : Block.HoldsList ptr (selectorFactorWords factors) x.mem)
    (hRows : SelectorFactorsAt factors x.mem)
    (hFactorBounds : ∀ f ∈ factors, f.base + maskLength N f.cap ≤ scratch)
    (hSuffix : ∀ f ∈ factors, DisjointWords (ptr + 2 * factors.length) 2 f.base (maskLength N f.cap))
    (hIdentity : ∀ f ∈ factors, DisjointWords oneBase 1 f.base (maskLength N f.cap)) :
    let extended := factors ++ [constantSelectorFactor oneBase 1]
    let hc := selector_prep_caps_append_one (target := target) (aCap := 0) (oneBase := oneBase) factors
      (by simpa using hCap)
    let p := selectorPrepPlan target 0 oneBase rankBase extended hc
    ∃ y, ExecBounded W L preparedSelectorProductCode x y
        (preparedSelectorProductTime N cap limit (stageFieldDegree j)) ∧
      y.regs 34 = p.base ∧ y.regs 35 = target ∧ y.regs 36 = maskLength N target ∧ y.regs 37 = p.endAddr ∧
      (∀ i : Fin (maskLength N p.cap), y.mem (p.base + i) = stageWord j (p.plan.coefficients (fun _ => 1) i)) ∧
      (∀ i : Fin 64, 54 ≤ i.val → y.regs i = x.regs i) ∧
      ∀ addr, OutsideWords (ptr + 2 * factors.length) 2 addr → OutsideWords oneBase 1 addr →
        OutsideWords scratch cells addr → OutsideWords desc (7 * (limit + 1)) addr →
        OutsideWords rankBase (selectorProductRankBound N cap (limit + 1)) addr → y.mem addr = x.mem addr := by
  intro extended hc p
  let stop := ptr + 2 * factors.length
  let finish := rankBase + selectorProductRankBound N cap (limit + 1)
  have hLength : extended.length = factors.length + 1 := by simp [extended]
  have hLimit : extended.length ≤ limit + 1 := hLength ▸ Nat.succ_le_succ hCount
  have hTotal : 0 + (extended.map SelectorFactor.cap).sum ≤ cap := by
    simpa [extended, constantSelectorFactor] using hCapSum
  have hRank : rankBase ≤ finish := Nat.le_add_right _ _
  obtain ⟨hMetaEnd, hOneEnd, hMetaOne, hSpace, hScratchEnd, hDescEnd⟩ := hLayout
  have hStopScratch : stop + 2 ≤ scratch := by dsimp only [stop]; omega
  have hStopFit : Fits W (stop + 2) := hFit.of_le (show stop + 2 ≤ finish by omega)
  have hOneFit : Fits W 1 := hFit.of_le (show 1 ≤ finish by omega)
  have hStopBound : stop + 2 ≤ L := by change finish ≤ L at hBound; omega
  have hOneBound : oneBase < L := by change finish ≤ L at hBound; omega
  obtain ⟨u, hu, huRegs, huSize, huMem⟩ := prepared_product_registers_exec (L := L) hInput hOneFit
    (hStopFit.of_le (show stop ≤ stop + 2 by omega))
  obtain ⟨v, hv, hvStop, hvMem⟩ := append_product_identity_exec huRegs.factor_end_eq
    huRegs.left_base_eq huRegs.left_cap_eq huSize hStopFit hStopBound hOneBound
  have hBefore := hu.seq hv
  have hvRegs : SelectorPrepRegisters N scratch desc ptr (ptr + 2 * extended.length) oneBase 0 rankBase target
      ((v.comap preparedProductBank).comap selectorProductPrepBank) := by
    constructor
    · exact (hv.regs_eq (by decide)).trans huRegs.ambient_eq
    · exact (hv.regs_eq (by decide)).trans huRegs.scratch_eq
    · exact (hv.regs_eq (by decide)).trans huRegs.descriptor_eq
    · exact (hv.regs_eq (by decide)).trans huRegs.factor_eq
    · change v.regs 33 = _
      rw [hvStop, hLength]
      omega
    · exact (hv.regs_eq (by decide)).trans huRegs.left_base_eq
    · exact (hv.regs_eq (by decide)).trans huRegs.left_cap_eq
    · exact (hv.regs_eq (by decide)).trans huRegs.left_size_eq
    · exact (hv.regs_eq (by decide)).trans huRegs.frontier_eq
    · exact (hv.regs_eq (by decide)).trans huRegs.target_eq
  have hvOne : v.mem oneBase = 1 := by rw [hvMem, Data.write_mem_self]
  have hvFrame (addr : ℕ) (hSlot : OutsideWords stop 2 addr) (hOne : OutsideWords oneBase 1 addr) :
      v.mem addr = x.mem addr := by
    have hZero : addr ≠ stop := by simpa using outside_product_slot hSlot (offset := 0) (by decide)
    have hSucc := outside_product_slot hSlot (offset := 1) (by decide)
    have hAddr : addr ≠ oneBase := by simpa using outside_product_slot hOne (offset := 0) (by decide)
    rw [hvMem, Data.write_mem_of_ne hAddr, Data.write_mem_of_ne hSucc, Data.write_mem_of_ne hZero, huMem]
  have hvMeta : Block.HoldsList ptr (selectorFactorWords extended) v.mem := by
    have hWords : selectorFactorWords extended = selectorFactorWords factors ++ [oneBase, 0] :=
      List.flatMap_append ..
    rw [hWords, Block.holdsList_append_iff, selectorFactorWords_length]
    constructor
    · apply hMetadata.frame
      intro addr hLow hHigh
      rw [selectorFactorWords_length] at hHigh
      have hBeforeStop : addr < stop := hHigh
      apply hvFrame addr (Or.inl hBeforeStop)
      unfold DisjointWords at hMetaOne
      unfold OutsideWords
      rcases hMetaOne with h | h
      · exact Or.inr (h.trans hLow)
      · exact Or.inl (by dsimp only [stop] at hBeforeStop; omega)
    · change Block.HoldsList stop [oneBase, 0] v.mem
      have hOneSlot : stop ≠ oneBase ∧ stop + 1 ≠ oneBase := by
        unfold DisjointWords at hMetaOne
        dsimp only [stop]
        omega
      intro i
      fin_cases i
      · change v.mem stop = oneBase
        rw [hvMem, Data.write_mem_of_ne hOneSlot.1, Data.write_mem_of_ne (by omega), Data.write_mem_self]
      · change v.mem (stop + 1) = 0
        rw [hvMem, Data.write_mem_of_ne hOneSlot.2, Data.write_mem_self]
  have hvInitial (i : Fin (maskLength N 0)) : v.mem (oneBase + i) = stageWord j 1 := by
    have hi : i.val < 1 := i.isLt.trans_eq (selector_mask_zero N)
    have hz : i.val = 0 := by omega
    simpa [hz, stage_word_one] using hvOne
  have hvRows : SelectorFactorsAt extended v.mem := by
    intro f hf i
    rcases List.mem_append.mp hf with hf | hf
    · exact (hvFrame _ (outside_words_of_disjoint (hSuffix f hf) i.isLt)
        (outside_words_of_disjoint (hIdentity f hf) i.isLt)).trans (hRows f hf i)
    · rw [List.mem_singleton] at hf
      subst f
      simpa [constantSelectorFactor] using hvInitial i
  have hEnds : ∀ f ∈ extended, f.base + maskLength N f.cap ≤ scratch := by
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact hFactorBounds f hf
    · rw [List.mem_singleton] at hf
      subst f
      simpa [constantSelectorFactor, selector_mask_zero] using hOneEnd
  have hRankBudget : selectorProductRankBound N cap extended.length ≤ selectorProductRankBound N cap (limit + 1) :=
    Nat.mul_le_mul_right _ hLimit
  have hFinal : p.cap = target := selectorPrepPlan_cap extended hc (by simp [extended])
  have hDescSize := Nat.mul_le_mul_left 7 hLimit
  have hDescActual : desc + 7 * extended.length ≤ rankBase :=
    (Nat.add_le_add_left hDescSize desc).trans hDescEnd
  have hExtendedMeta : ptr + 2 * extended.length ≤ scratch := by simpa only [hLength] using hMetaEnd
  have hInitBound : oneBase + maskLength N 0 ≤ scratch := by rwa [selector_mask_zero]
  have hEndBound := Nat.add_le_add_left hRankBudget rankBase
  obtain ⟨y, hy, ⟨hyBase, hyCap, hyLen, hyEnd, hyRow, hyMem⟩, _⟩ := TreeMain.execBounded_rename_post
    (Fin.castLE_injective (show 56 ≤ 64 by decide)) (x := v)
    (selectorProductCode_execBounded_of_bound (x := v.comap preparedProductBank)
      extended hc (fun _ => 1) hW hTarget hTotal hSpace hScratchEnd hDescActual hExtendedMeta hInitBound hEnds
      (hFit.of_le hEndBound) (hEndBound.trans hBound) hvRegs
      ((hBefore.regs_eq (by decide)).trans hInput.modulus) ((hBefore.regs_eq (by decide)).trans hInput.degree)
      hvMeta hvRows hvInitial)
  have hTime : selectorProductTimeBound N cap extended.length (stageFieldDegree j) ≤
      selectorProductTimeBound N cap (limit + 1) (stageFieldDegree j) :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ hLimit) _
  have hRun : ExecBounded W L preparedSelectorProductCode x y
      (preparedSelectorProductTime N cap limit (stageFieldDegree j)) :=
    (hu.seq (hv.seq hy)).mono (by unfold preparedSelectorProductTime; omega)
  refine ⟨y, hRun, hyBase, hyCap.trans hFinal, hyLen.trans (congrArg (maskLength N) hFinal), hyEnd, hyRow,
    fun i hi => hRun.regs_eq ((show ∀ i : Fin 64, 54 ≤ i.val → preparedSelectorProductCode.Preserves i from by decide) i hi), ?_⟩
  intro addr hslot hone hs hd hr
  refine (hyMem addr hs (hd.imp id (fun h => (Nat.add_le_add_left hDescSize desc).trans h))
    (hr.imp id (fun h => hEndBound.trans h))).trans (hvFrame addr hslot hone)

private theorem selector_prep_final_row {N j target aCap aBase rankBase : ℕ}
    (factors : List (SelectorFactor N j)) (hc : SelectorPrepCaps target aCap factors)
    (hn : factors ≠ []) :
    let p := selectorPrepPlan target aCap aBase rankBase factors hc
    rankBase ≤ p.base ∧ p.base + maskLength N p.cap = p.endAddr := by
  induction factors generalizing aCap aBase rankBase with
  | nil => exact (hn rfl).elim
  | cons f tail ih =>
    let c := selectorPrepNextCap target aCap f.cap tail
    let d := selectorPrepDescriptor aCap aBase rankBase c f
    let p := selectorPrepPlan target c d.outBase (d.outBase + d.C) tail hc.2
    change rankBase ≤ p.base ∧ p.base + maskLength N p.cap = p.endAddr
    cases tail with
    | nil => exact ⟨Nat.le_add_right .., rfl⟩
    | cons g tail =>
      obtain ⟨hstart, hstop⟩ := ih hc.2 (List.cons_ne_nil _ _)
      exact ⟨(Nat.le_add_right rankBase _).trans ((Nat.le_add_right d.outBase d.C).trans hstart), hstop⟩

/-- If the emitted factors evaluate to the selected padded table entry, the
prepared product returns its exact binary colex coefficient row. -/
theorem prepared_selector_product_table_execBounded
    {DB Alphabet X I O : Type} [DecidableEq X] [DecidableEq Alphabet]
    {D w N j W L target cap ptr oneBase scratch cells desc rankBase limit : ℕ}
    {U : Finset (Finset (Fin w))} {x : Data 64}
    (task : PolynomialSelectorTask DB Alphabet X I O D) (hD : D ≤ w)
    (diamond : Alphabet) (κ : I) (position : X ≃ Fin N) (a : TableCoordinate Alphabet U)
    (factors : List (SelectorFactor N j)) (hW : stageFieldDegree j < W)
    (hCount : factors.length ≤ limit)
    (hCap : min N ((factors.map SelectorFactor.cap).sum) ≤ target)
    (hTarget : target ≤ cap) (hCapSum : (factors.map SelectorFactor.cap).sum ≤ cap)
    (hInput : PreparedSelectorProductInputs N scratch desc ptr factors.length oneBase rankBase target j x)
    (hLayout : PreparedSelectorProductWorkspace N cap factors.length limit ptr oneBase scratch cells desc rankBase)
    (hFit : Fits W (rankBase + selectorProductRankBound N cap (limit + 1)))
    (hBound : rankBase + selectorProductRankBound N cap (limit + 1) ≤ L)
    (hMetadata : Block.HoldsList ptr (selectorFactorWords factors) x.mem)
    (hRows : SelectorFactorsAt factors x.mem)
    (hFactorBounds : ∀ f ∈ factors, f.base + maskLength N f.cap ≤ scratch)
    (hSuffix : ∀ f ∈ factors, DisjointWords (ptr + 2 * factors.length) 2 f.base (maskLength N f.cap))
    (hIdentity : ∀ f ∈ factors, DisjointWords oneBase 1 f.base (maskLength N f.cap))
    (hEval : ∀ bits, selectorPrepProduct (factors ++ [constantSelectorFactor oneBase 1]) bits =
      algebraMap F2 (StageField j) (selectorVector (padSelectors hD diamond (task.selectors (bits ∘ position) κ)) a)) :
    ∃ y, ExecBounded W L preparedSelectorProductCode x y
        (preparedSelectorProductTime N cap limit (stageFieldDegree j)) ∧
      y.regs 35 = target ∧ y.regs 36 = maskLength N target ∧
      rankBase ≤ y.regs 34 ∧ y.regs 34 + maskLength N target = y.regs 37 ∧
      y.regs 37 ≤ rankBase + selectorProductRankBound N cap (limit + 1) ∧
      BitsAt (y.regs 34) y.mem (maskedTableCoefficientRow task hD diamond κ (selectorOrdinal position target) a) ∧
      (∀ i : Fin 64, 54 ≤ i.val → y.regs i = x.regs i) ∧
      ∀ addr, OutsideWords (ptr + 2 * factors.length) 2 addr → OutsideWords oneBase 1 addr →
        OutsideWords scratch cells addr → OutsideWords desc (7 * (limit + 1)) addr →
        OutsideWords rankBase (selectorProductRankBound N cap (limit + 1)) addr → y.mem addr = x.mem addr := by
  let extended := factors ++ [constantSelectorFactor oneBase 1]
  let hc := selector_prep_caps_append_one (target := target) (aCap := 0) (oneBase := oneBase) factors
      (by simpa using hCap)
  let p := selectorPrepPlan target 0 oneBase rankBase extended hc
  obtain ⟨y, hy, hyBase, hyCap, hyLen, hyEnd, hyRow, hyRegs, hyFrame⟩ :=
    prepared_selector_product_execBounded factors hW hCount hCap hTarget hCapSum hInput hLayout
      hFit hBound hMetadata hRows hFactorBounds hSuffix hIdentity
  change y.regs 34 = p.base at hyBase
  change y.regs 37 = p.endAddr at hyEnd
  have hNonempty : extended ≠ [] := by simp [extended]
  have hFinal : p.cap = target := selectorPrepPlan_cap extended hc hNonempty
  have hGeometry := selector_prep_final_row (aBase := oneBase) (rankBase := rankBase) extended hc hNonempty
  have hTotal : 0 + (extended.map SelectorFactor.cap).sum ≤ cap := by
    simpa [extended, constantSelectorFactor] using hCapSum
  have hLen : extended.length ≤ limit + 1 := by simpa [extended] using Nat.succ_le_succ hCount
  have hRank : selectorProductRankBound N cap extended.length ≤ selectorProductRankBound N cap (limit + 1) :=
    Nat.mul_le_mul_right _ hLen
  have hEnd := (selector_prep_plan_end_le (aBase := oneBase) (rankBase := rankBase)
    extended hc hTarget hTotal).trans (Nat.add_le_add_left hRank rankBase)
  refine ⟨y, hy, hyCap, hyLen, hyBase ▸ hGeometry.1, ?_, hyEnd ▸ hEnd, ?_, hyRegs, hyFrame⟩
  · rw [hyBase, hyEnd, ← hFinal]
    exact hGeometry.2
  · rw [hyBase, ← hFinal]
    intro i
    rw [hyRow i, selectorProductFactors_coefficient task hD diamond κ position oneBase rankBase target a extended hc hEval i,
      stage_word_algebra_map_bit]

private theorem selector_record_pairs_product {Alphabet R : Type*} [CommMonoid R] {w : ℕ}
    (record : Fin w → Alphabet) (positions : Finset (Fin w)) (value : Fin w → Alphabet → R) :
    ((selectorPairsOfRecord record positions).map fun p => value p.1 p.2).prod =
      ∏ p ∈ positions, value p (record p) := by
  let pair (i : ℕ) : Option (Fin w × Alphabet) :=
    if hi : i < w then
      let p : Fin w := ⟨i, hi⟩
      if p ∈ positions then some (p, record p) else none
    else none
  let val (p : Fin w × Alphabet) := value p.1 p.2
  let f (i : ℕ) := (pair i).elim 1 val
  have hprefix (k : ℕ) : (((List.range k).filterMap pair).map val).prod =
      ∏ i ∈ Finset.range k, f i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.filterMap_append, List.map_append, List.prod_append,
        Finset.prod_range_succ, ih]
      cases h : pair k <;> simp [f, h]
  change (((List.range w).filterMap pair).map val).prod = _
  rw [hprefix, ← Fin.prod_univ_eq_prod_range f]
  have h (i : Fin w) : f i.val = if i ∈ positions then value i (record i) else 1 := by
    by_cases hi : i ∈ positions <;> simp [f, pair, val, i.isLt, hi]
  simp_rw [h]
  rw [← Finset.prod_filter]
  congr 1
  ext i
  simp

/-- The exact cap-uniform rows in the runtime factor order evaluate to the
selected padded table entry. Their physical row bases do not affect evaluation. -/
theorem selected_factor_rows_product_eq_table
    {DB Alphabet X I O : Type} [Fintype X] [DecidableEq X] [DecidableEq Alphabet]
    {D w N e j row oneBase : ℕ} {U : Finset (Finset (Fin w))}
    (task : PolynomialSelectorTask DB Alphabet X I O D) (hD : D ≤ w)
    (diamond : Alphabet) (κ : I) (position : X ≃ Fin N) (a : TableCoordinate Alphabet U)
    (hDegree : task.hasSelectorDegree e) (record : Fin w → Alphabet)
    (hRecord : ∀ p : a.1.val, record p = a.2 p) (bits : Fin N → F2) :
    let coeff (p : Fin w) (letter : Alphabet) : Fin (maskLength N e) → StageField j :=
      (uniformPaddedSelectorFactor task hD diamond κ position 0 e j p letter).coefficients
    let factors := selectedFactorRows coeff row (selectorPairsOfRecord record a.1.val)
    selectorPrepProduct (factors ++ [constantSelectorFactor oneBase 1]) bits =
      algebraMap F2 (StageField j) (selectorVector (padSelectors hD diamond (task.selectors (bits ∘ position) κ)) a) := by
  let coeff (p : Fin w) (letter : Alphabet) : Fin (maskLength N e) → StageField j :=
      (uniformPaddedSelectorFactor task hD diamond κ position 0 e j p letter).coefficients
  let pairs := selectorPairsOfRecord record a.1.val
  let factors := selectedFactorRows coeff row pairs
  let value (p : Fin w) (letter : Alphabet) :=
    padSelectors hD diamond (task.selectors (bits ∘ position) κ) p letter
  have hEval (p : Fin w) (letter : Alphabet) :
      (⟨0, e, coeff p letter⟩ : SelectorFactor N j).eval bits =
        algebraMap F2 (StageField j) (value p letter) :=
    uniform_padded_selector_factor_eval task hD diamond κ position hDegree 0 p letter bits
  change selectorPrepProduct (factors ++ [constantSelectorFactor oneBase 1]) bits = _
  rw [selectorPrepProduct, List.map_append, List.prod_append]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    constantSelectorFactor_eval, map_one, mul_one]
  rw [← selectorPrepProduct]
  change selectorPrepProduct (selectedFactorRows coeff row pairs) bits = _
  rw [selected_factor_rows_product]
  have hList : (pairs.map fun (p, letter) => (⟨0, e, coeff p letter⟩ : SelectorFactor N j).eval bits) =
      (pairs.map fun p => algebraMap F2 (StageField j) (value p.1 p.2)) := by
    apply List.map_congr_left
    rintro ⟨p, letter⟩ _
    exact hEval p letter
  rw [hList]
  change (pairs.map (algebraMap F2 (StageField j) ∘ fun p => value p.1 p.2)).prod = _
  rw [List.prod_map_hom]
  rw [show (pairs.map fun p => value p.1 p.2).prod = ∏ p ∈ a.1.val, value p (record p) from
    selector_record_pairs_product record a.1.val value]
  apply congrArg (algebraMap F2 (StageField j))
  unfold selectorVector
  rw [← Finset.prod_attach]
  apply Finset.prod_congr rfl
  intro p _
  rw [hRecord p]

end DesignPIR.Lib.TreeServers
