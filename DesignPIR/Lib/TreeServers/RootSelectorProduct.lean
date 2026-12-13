import DesignPIR.Lib.TreeServers.RootSelectorFactors
import DesignPIR.Lib.TreeServers.SelectorProductBounds
import DesignPIR.Lib.TreeServers.ComponentDecode

/-! Write a root table row from the packed record and the selected position mask. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM TreeBuild TreeClient SummariesAlt RamKit Tables Finset

private abbrev rootWidth (n : ℕ) := lagrangeWidth (firstTreeStage n)

private theorem root_pairs_length {n : ℕ} (record : Fin (rootWidth n) → F2)
    (positions : Finset (Fin (rootWidth n))) :
    (rootSelectorPairsOfRecord record positions).length = positions.card := by
  have h := congrArg List.length
    (root_selector_pair_words_of_record rootLetterCoord (fun _ => rfl) record positions)
  rw [root_selector_pair_words_length, selected_factor_words_length,
    shared_rank_eq_card positions (record_position_mask_testBit positions)] at h
  omega

private theorem root_factor_eval {n j : ℕ} (row : ℕ) (p : Fin (rootWidth n))
    (a : F2) (x : Fin (rootWidth n) → F2) :
    (realSelectorFactor (rootTask n) () (Equiv.refl _) row 1 j p a).eval x =
      algebraMap F2 (StageField j) (pointSelectors x p a) := by
  let g (y : Fin (rootWidth n) → F2) := pointSelectors y p a
  have h := TreeParts.eq_sum_maskCoordinate (g := g) (e := 1) (cap := 1)
    (by simpa [g, rootTask] using rootTask_degree n () p a) x
  let term (s : MaskCoordinate (Fin (rootWidth n)) 1 1) := cubeMono s.val x * cubeCoeff g s.val
  let coord := selectorOrdinal (Equiv.refl (Fin (rootWidth n))) 1
  have hs : (∑ s, term s) = ∑ i, term (coord.symm i) := (coord.symm.sum_comp term).symm
  have hd (i : Fin (maskLength (rootWidth n) 1)) :
      sparseMaskDictionary (rootWidth n) 1 i = selectorDictionary (Equiv.refl _) 1 i := by
    simpa using (selectorDictionary_map (Equiv.refl (Fin (rootWidth n))) i).symm
  change g x = ∑ s, term s at h
  change (realSelectorFactor (rootTask n) () (Equiv.refl _) row 1 j p a).eval x =
    algebraMap F2 (StageField j) (g x)
  rw [h, hs, map_sum]
  unfold SelectorFactor.eval
  apply Finset.sum_congr rfl
  intro i _
  change Fin (maskLength (rootWidth n) 1) at i
  change cubeMono (sparseMaskDictionary (rootWidth n) 1 i) x •
    algebraMap F2 (StageField j) (cubeCoeff g (selectorDictionary (Equiv.refl _) 1 i)) =
    algebraMap F2 (StageField j) (cubeMono (selectorDictionary (Equiv.refl _) 1 i) x *
      cubeCoeff g (selectorDictionary (Equiv.refl _) 1 i))
  rw [hd, map_mul, Algebra.smul_def]

private theorem root_factors_eval {n j : ℕ} (row : ℕ) (pairs : List (RootSelectorPair n))
    (x : Fin (rootWidth n) → F2) :
    selectorPrepProduct (rootSelectorFactors n j row pairs) x =
      algebraMap F2 (StageField j) ((pairs.map fun p => pointSelectors x p.1 p.2).prod) := by
  induction pairs generalizing row with
  | nil => simp [rootSelectorFactors, selectorPrepProduct]
  | cons p tail ih =>
    obtain ⟨p, a⟩ := p
    change (realSelectorFactor (rootTask n) () (Equiv.refl _) row 1 j p a).eval x *
      selectorPrepProduct (rootSelectorFactors n j (row + (rootWidth n + 1)) tail) x = _
    rw [root_factor_eval, ih]
    simp only [List.map_cons, List.prod_cons, map_mul]

private theorem root_mask_zero (N : ℕ) : maskLength N 0 = 1 := by simp [maskLength]

private theorem root_identity_eval {N j : ℕ} (one : ℕ) (x : Fin N → F2) :
    (constantSelectorFactor (j := j) one 1).eval x = 1 := by
  have hEmpty (i : Fin (maskLength N 0)) : sparseMaskDictionary N 0 i = ∅ :=
    Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (sparseMaskDictionary_card_le _ _ i))
  change (∑ i : Fin (maskLength N 0), cubeMono (sparseMaskDictionary N 0 i) x •
    algebraMap F2 (StageField j) (1 : F2)) = 1
  simp only [hEmpty, cubeMono, Finset.prod_empty, map_one, one_smul]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, root_mask_zero, one_nsmul]

private theorem root_pair_product {n : ℕ} (record x : Fin (rootWidth n) → F2)
    (positions : Finset (Fin (rootWidth n))) :
    ((rootSelectorPairsOfRecord record positions).map fun p => pointSelectors x p.1 p.2).prod =
      ∏ p ∈ positions, pointSelectors x p (record p) := by
  let pair (i : ℕ) : Option (RootSelectorPair n) :=
    if hi : i < rootWidth n then
      let p : Fin (rootWidth n) := ⟨i, hi⟩
      if p ∈ positions then some (p, record p) else none
    else none
  let val (p : RootSelectorPair n) := pointSelectors x p.1 p.2
  let f (i : ℕ) := (pair i).elim 1 val
  have hprefix (k : ℕ) : (((List.range k).filterMap pair).map val).prod =
      ∏ i ∈ Finset.range k, f i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.filterMap_append, List.map_append, List.prod_append,
        Finset.prod_range_succ, ih]
      cases h : pair k <;> simp [f, h]
  change (((List.range (rootWidth n)).filterMap pair).map val).prod = _
  rw [hprefix, ← Fin.prod_univ_eq_prod_range f]
  have h (i : Fin (rootWidth n)) : f i.val =
      if i ∈ positions then pointSelectors x i (record i) else 1 := by
    by_cases hi : i ∈ positions <;> simp [f, pair, val, i.isLt, hi]
  simp_rw [h]
  rw [← Finset.prod_filter]
  congr 1
  ext i
  simp

private theorem root_factors_product {n j : ℕ} {U : Finset (Finset (Fin (rootWidth n)))}
    (row one : ℕ) (record : Fin (rootWidth n) → F2) (a : TableCoordinate F2 U)
    (hAgree : ∀ p : a.1.val, record p = a.2 p) (x : Fin (rootWidth n) → F2) :
    selectorPrepProduct (rootSelectorFactors n j row (rootSelectorPairsOfRecord record a.1.val) ++
      [constantSelectorFactor one 1]) x =
      algebraMap F2 (StageField j) (selectorVector
        (padSelectors le_rfl 0 ((rootTask n).selectors (x ∘ Equiv.refl _) ())) a) := by
  rw [selectorPrepProduct, List.map_append, List.prod_append]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    root_identity_eval, mul_one]
  rw [← selectorPrepProduct, root_factors_eval, root_pair_product]
  apply congrArg (algebraMap F2 (StageField j))
  unfold selectorVector
  rw [← Finset.prod_attach]
  apply Finset.prod_congr rfl
  intro p _
  rw [hAgree p]
  change pointSelectors x p (a.2 p) = padSelectors le_rfl 0 (pointSelectors x) p (a.2 p)
  let q : Fin (rootWidth n) := p
  have hCast : Fin.cast (Nat.add_sub_of_le (le_rfl : rootWidth n ≤ rootWidth n)).symm q =
      Fin.castAdd (rootWidth n - rootWidth n) q := Fin.ext rfl
  unfold padSelectors
  rw [hCast, Fin.addCases_left]

private theorem root_mask_one (N : ℕ) : maskLength N 1 = N + 1 := by
  cases N with
  | zero => simp [maskLength]
  | succ k => simp [maskLength, Finset.sum_range_succ, Nat.add_comm]

private theorem root_factor_span {n j : ℕ} (pairs : List (RootSelectorPair n)) (row : ℕ) :
    ∀ f ∈ rootSelectorFactors n j row pairs,
      row ≤ f.base ∧ f.base + maskLength (rootWidth n) f.cap ≤ row + pairs.length * (rootWidth n + 1) := by
  induction pairs generalizing row with
  | nil => simp [rootSelectorFactors]
  | cons p tail ih =>
    obtain ⟨p, a⟩ := p
    intro f hf
    rw [rootSelectorFactors, List.mem_cons] at hf
    rcases hf with rfl | hf
    · simp only [realSelectorFactor, root_mask_one, List.length_cons, Nat.succ_mul]
      omega
    · obtain ⟨hbase, hend⟩ := ih (row + (rootWidth n + 1)) f hf
      simp only [List.length_cons, Nat.succ_mul]
      omega

private abbrev rootSelectionBank : Fin 12 → Fin 67 := Fin.castLE (by decide)
private abbrev rootFactorBank : Fin 21 → Fin 67 := Fin.castLE (by decide)
private abbrev rootProductBank : Fin 56 → Fin 67 := Fin.castLE (by decide)

private def rootSelectionSetup : Code Basis.standard 67 :=
  .seq (.op (.copy 0 56)) <|
  .seq (.op (.copy 1 57)) <|
  .seq (.op (.copy 2 58)) <|
  .seq (.op (.const 3 1)) (.op (.copy 4 60))

private def rootFactorSetup : Code Basis.standard 67 :=
  .seq (.op (.copy 0 60)) <|
  .seq (.op (.bin .sub 1 4 0)) <|
  .seq (.op (.const 5 2)) <|
  .seq (.op (.bin .div 1 1 5)) <|
  .seq (.op (.copy 2 61)) <|
  .seq (.op (.copy 3 62)) (.op (.copy 4 58))

private def rootProductSetup : Code Basis.standard 67 :=
  .seq (.op (.copy 29 58)) <|
  .seq (.op (.copy 30 64)) <|
  .seq (.op (.copy 31 65)) <|
  .seq (.op (.copy 32 62)) <|
  .seq (.op (.bin .add 33 1 1)) <|
  .seq (.op (.bin .add 33 32 33)) <|
  .seq (.op (.copy 34 63)) <|
  .seq (.op (.const 35 0)) <|
  .seq (.op (.const 36 1)) <|
  .seq (.op (.copy 37 66)) (.op (.copy 38 59))

private def rootWriteIdentity : Code Basis.standard 67 :=
  .seq (.op (.store 33 34)) <|
  .seq (.op (.bin .add 33 33 36)) <|
  .seq (.op (.store 33 35)) <|
  .seq (.op (.bin .add 33 33 36)) (.op (.store 34 36))

/-- Registers 54 and 55 give the field modulus and degree. Registers 56–66 give
in order the packed root record, selected position mask, root width, desired cap,
pair base, factor-row base, factor metadata base, identity word, product scratch
base, product descriptor base, and rank-grid base. Registers 34–37 return the
row base, cap, length, and allocation end. -/
def rootSelectorProductCode : Code Basis.standard 67 :=
  .seq rootSelectionSetup <|
  .seq (factorSelectionCode.rename rootSelectionBank) <|
  .seq rootFactorSetup <|
  .seq (rootSelectorFactorsCode.rename rootFactorBank) <|
  .seq rootProductSetup <|
  .seq rootWriteIdentity (selectorProductCode.rename rootProductBank)

/-- Ordered regions for the root row provider, sharing the existing product work bounds. -/
structure RootSelectorProductWorkspace (N cap pairBase rowBase metaBase oneBase scratch cells desc rankBase : ℕ) : Prop where
  pairs_end : pairBase + 2 * N ≤ rowBase
  rows_end : rowBase + cap * (N + 1) ≤ metaBase
  metadata_end : metaBase + 2 * (cap + 1) ≤ oneBase
  identity_end : oneBase + 1 ≤ scratch
  scratch_size : selectorProductScratchBound N cap ≤ cells
  scratch_end : scratch + cells ≤ desc
  descriptor_end : desc + 7 * (cap + 1) ≤ rankBase

/-- A uniform frontier for every root table row of the requested cap. -/
def rootSelectorProductEnd (N cap rankBase : ℕ) : ℕ :=
  rankBase + selectorProductRankBound N cap (cap + 1)

/-- Count scanning, affine row generation, preparation, and convolution. -/
def rootSelectorProductTime (N cap degree : ℕ) : ℕ :=
  14 * N + 7 + rootSelectorFactorsBudget N cap + selectorProductTimeBound N cap (cap + 1) degree + 28

/-- Runtime inputs to the root row provider. -/
structure RootSelectorProductInputs (record mask N cap pairBase rowBase metaBase oneBase scratch desc rankBase j : ℕ)
    (x : Data 67) : Prop where
  record_reg : x.regs 56 = record
  mask_reg : x.regs 57 = mask
  width_reg : x.regs 58 = N
  cap_reg : x.regs 59 = cap
  pair_reg : x.regs 60 = pairBase
  row_reg : x.regs 61 = rowBase
  metadata_reg : x.regs 62 = metaBase
  identity_reg : x.regs 63 = oneBase
  scratch_reg : x.regs 64 = scratch
  desc_reg : x.regs 65 = desc
  rank_reg : x.regs 66 = rankBase
  modulus_reg : x.regs 54 = stageModulus j
  degree_reg : x.regs 55 = stageFieldDegree j

private theorem root_selection_setup_exec {W L : ℕ} (x : Data 67) (hOne : Fits W 1) :
    ∃ y, ExecBounded W L rootSelectionSetup x y 5 ∧
      y.regs 0 = x.regs 56 ∧ y.regs 1 = x.regs 57 ∧ y.regs 2 = x.regs 58 ∧
      y.regs 3 = 1 ∧ y.regs 4 = x.regs 60 ∧ y.mem = x.mem := by
  obtain ⟨y, hy, hp⟩ : ∃ y, ExecWithin W rootSelectionSetup x y 5 ∧
      y.regs 0 = x.regs 56 ∧ y.regs 1 = x.regs 57 ∧ y.regs 2 = x.regs 58 ∧
      y.regs 3 = 1 ∧ y.regs 4 = x.regs 60 ∧ y.mem = x.mem := by
    apply WP.exists_execWithin
    unfold rootSelectionSetup
    wram_exec [hOne]
    wram_simp
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by decide) hy, hp⟩

private theorem root_factor_setup_exec {W L count : ℕ} (x : Data 67)
    (hPair : x.regs 4 = x.regs 60 + 2 * count)
    (hTwo : Fits W 2) (hCount : Fits W (2 * count)) :
    ∃ y, ExecBounded W L rootFactorSetup x y 7 ∧
      y.regs 0 = x.regs 60 ∧ y.regs 1 = count ∧ y.regs 2 = x.regs 61 ∧
      y.regs 3 = x.regs 62 ∧ y.regs 4 = x.regs 58 ∧ y.mem = x.mem := by
  have hDiff : x.regs 4 - x.regs 60 = 2 * count := by omega
  have hQuot : (2 * count) / 2 = count := by omega
  have hCountFit : Fits W count := hCount.of_le (by omega)
  obtain ⟨y, hy, hp⟩ : ∃ y, ExecWithin W rootFactorSetup x y 7 ∧
      y.regs 0 = x.regs 60 ∧ y.regs 1 = count ∧ y.regs 2 = x.regs 61 ∧
      y.regs 3 = x.regs 62 ∧ y.regs 4 = x.regs 58 ∧ y.mem = x.mem := by
    apply WP.exists_execWithin
    unfold rootFactorSetup
    wram_exec [hDiff, hTwo, hCount, hQuot, hCountFit]
    wram_simp [hDiff, hQuot]
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by decide) hy, hp⟩

private theorem root_product_setup_exec {W L N count metaBase one scratch desc rank cap : ℕ} (x : Data 67)
    (hc : x.regs 1 = count) (hN : x.regs 58 = N) (hMeta : x.regs 62 = metaBase)
    (hOneAddr : x.regs 63 = one) (hScratch : x.regs 64 = scratch) (hDesc : x.regs 65 = desc)
    (hRank : x.regs 66 = rank) (hCap : x.regs 59 = cap)
    (hOne : Fits W 1) (hEnd : Fits W (metaBase + 2 * count)) :
    ∃ y, ExecBounded W L rootProductSetup x y 11 ∧
      SelectorPrepRegisters N scratch desc metaBase (metaBase + 2 * count) one 0 rank cap
        ((y.comap rootProductBank).comap selectorProductPrepBank) ∧ y.regs 36 = 1 ∧ y.mem = x.mem := by
  have hCount : Fits W (count + count) := hEnd.of_le (by omega)
  have hAdd : Fits W (metaBase + (count + count)) := hEnd.of_le (by omega)
  have hEq : metaBase + (count + count) = metaBase + 2 * count := by omega
  have hZero : Fits W 0 := fits_zero W
  obtain ⟨y, hy, hr, hOne, hm⟩ : ∃ y, ExecWithin W rootProductSetup x y 11 ∧
      SelectorPrepRegisters N scratch desc metaBase (metaBase + 2 * count) one 0 rank cap
        ((y.comap rootProductBank).comap selectorProductPrepBank) ∧ y.regs 36 = 1 ∧ y.mem = x.mem := by
    apply WP.exists_execWithin
    unfold rootProductSetup
    wram_exec [hc, hMeta, hCount, hAdd, hOne, hZero]
    refine ⟨?_, ?_, ?_⟩
    · constructor <;> wram_simp [Data.comap, Function.comp_def, hN, hMeta, hOneAddr, hScratch,
        hDesc, hRank, hCap, hc, hEq, rootProductBank, selectorProductPrepBank, Fin.castLE, root_mask_zero]
    · wram_simp
    · wram_simp
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by decide) hy, hr, hOne, hm⟩

private theorem root_write_identity_exec {W L stop one : ℕ} (x : Data 67)
    (hStop : x.regs 33 = stop) (hOneAddr : x.regs 34 = one)
    (hZero : x.regs 35 = 0) (hOne : x.regs 36 = 1)
    (hFit : Fits W (stop + 2)) (hBelow : stop + 2 ≤ L) (hOneBelow : one < L) :
    ∃ y, ExecBounded W L rootWriteIdentity x y 5 ∧ y.regs 33 = stop + 2 ∧
      y.mem = (((x.write stop one).write (stop + 1) 0).write one 1).mem := by
  have hFirstFit : Fits W (stop + 1) := hFit.of_le (by omega)
  have hSecondFit : Fits W (stop + 1 + 1) := hFit
  have hFirst : stop < L := by omega
  have hSecond : stop + 1 < L := by omega
  unfold rootWriteIdentity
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

private theorem root_plan_output {N j target aCap aBase rankBase : ℕ}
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

private theorem root_count_rank_bound {N cap count : ℕ} (hCount : count ≤ cap + 1) :
    selectorProductRankBound N cap count ≤ selectorProductRankBound N cap (cap + 1) := by
  unfold selectorProductRankBound
  exact Nat.mul_le_mul_right _ hCount

private theorem root_count_time_bound {N cap count degree : ℕ} (hCount : count ≤ cap + 1) :
    selectorProductTimeBound N cap count degree ≤ selectorProductTimeBound N cap (cap + 1) degree := by
  unfold selectorProductTimeBound
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hCount) _

private theorem root_selector_input_preserved (r : Fin 67) (hr : 56 ≤ r.val) :
    rootSelectorProductCode.Preserves r :=
  (show ∀ i : Fin 67, 56 ≤ i.val → rootSelectorProductCode.Preserves i from by decide) r hr

/-- Compute the requested cap-query colex coefficient row directly from the packed root
record, preserving every cell outside the caller's workspace. -/
theorem root_selector_product_execBounded
    {n j W L cap pairBase rowBase metaBase oneBase scratch cells desc rankBase : ℕ}
    {U : Finset (Finset (Fin (rootWidth n)))} {x : Data 67}
    (record : Fin (rootWidth n) → F2) (a : TableCoordinate F2 U)
    (hAgree : ∀ p : a.1.val, record p = a.2 p) (hCard : a.1.val.card ≤ cap)
    (hW : stageFieldDegree j < W)
    (hRecord : Fits W (recordCode rootLetterCoord record).val) (hMask : Fits W (recordPositionMask a.1.val))
    (hLayout : RootSelectorProductWorkspace (rootWidth n) cap pairBase rowBase metaBase oneBase scratch cells desc rankBase)
    (hFit : Fits W (rootSelectorProductEnd (rootWidth n) cap rankBase))
    (hBound : rootSelectorProductEnd (rootWidth n) cap rankBase ≤ L)
    (hInput : RootSelectorProductInputs (recordCode rootLetterCoord record).val (recordPositionMask a.1.val)
      (rootWidth n) cap pairBase rowBase metaBase oneBase scratch desc rankBase j x) :
    ∃ y, ExecBounded W L rootSelectorProductCode x y (rootSelectorProductTime (rootWidth n) cap (stageFieldDegree j)) ∧
      y.regs 35 = cap ∧ y.regs 36 = maskLength (rootWidth n) cap ∧
      rankBase ≤ y.regs 34 ∧ y.regs 34 + maskLength (rootWidth n) cap = y.regs 37 ∧
      y.regs 37 ≤ rootSelectorProductEnd (rootWidth n) cap rankBase ∧
      BitsAt (y.regs 34) y.mem (maskedTableCoefficientRow (rootTask n) le_rfl 0 ()
        (selectorOrdinal (Equiv.refl _) cap) a) ∧
      (∀ i : Fin 67, 56 ≤ i.val → y.regs i = x.regs i) ∧
      ∀ addr, addr < pairBase ∨ rootSelectorProductEnd (rootWidth n) cap rankBase ≤ addr → y.mem addr = x.mem addr := by
  let N := rootWidth n
  let pairs := rootSelectorPairsOfRecord record a.1.val
  let count := pairs.length
  let stop := metaBase + 2 * count
  let initial : List (SelectorFactor N j) := rootSelectorFactors n j rowBase pairs
  let factors := initial ++ [constantSelectorFactor oneBase 1]
  let finish := rootSelectorProductEnd N cap rankBase
  have hCountCard : count = a.1.val.card := root_pairs_length record a.1.val
  have hCount : count ≤ cap := hCountCard.trans_le hCard
  have hCountN : count ≤ N := hCountCard.trans_le (by simpa using Finset.card_le_univ a.1.val)
  have hInitLength : initial.length = count := root_selector_factors_length pairs
  have hFactorLen : factors.length = count + 1 := by
    rw [show factors = initial ++ [constantSelectorFactor oneBase 1] from rfl, List.length_append, hInitLength]
    rfl
  have hSum : (initial.map SelectorFactor.cap).sum = count := root_selector_factors_cap_sum_eq_length pairs
  have hTotal : 0 + (factors.map SelectorFactor.cap).sum ≤ cap := by
    simpa [factors, constantSelectorFactor, hSum] using hCount
  have hc : SelectorPrepCaps cap 0 factors := selector_prep_caps_append_one initial
    (by rw [Nat.zero_add, hSum]; exact (min_le_right N count).trans hCount)
  have hn : factors ≠ [] := by simp [factors]
  let product := selectorPrepPlan cap 0 oneBase rankBase factors hc
  change Fits W finish at hFit
  change finish ≤ L at hBound
  change RootSelectorProductWorkspace N cap pairBase rowBase metaBase oneBase scratch cells desc rankBase at hLayout
  obtain ⟨hPairsEnd, hRowsEnd, hMetaEnd, hOneEnd, hSpace, hScratchEnd, hDescEnd⟩ := hLayout
  have hRankFinish : rankBase ≤ finish := Nat.le_add_right ..
  have hPairEnd : pairBase + 2 * N ≤ finish := by omega
  have hRowEnd : rowBase + count * (N + 1) ≤ metaBase :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hCount) _).trans hRowsEnd
  have hMetaStop : stop + 2 ≤ oneBase := by
    dsimp [stop]
    omega
  have hOneRank : oneBase + 1 ≤ finish := by omega
  have hStride : Fits W (N + 1) := hFit.of_le (show N + 1 ≤ finish by omega)
  have hFitTwo : Fits W 2 := by
    have hDegree : 4 ≤ stageFieldDegree j := by unfold stageFieldDegree; omega
    exact (show 2 < 2 ^ 2 by decide).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hFitOne : Fits W 1 := hFitTwo.of_le (by decide)
  have hWidthFit : Fits W (1 * N) := hStride.of_le (by omega)
  obtain ⟨s, hs, hsRec, hsMask, hsWidth, hsBits, hsBase, hsMem⟩ := root_selection_setup_exec (L := L) x hFitOne
  obtain ⟨u, hu, ⟨huPtr, huWords, huFrame⟩, _⟩ := TreeMain.execBounded_rename_post
    (Fin.castLE_injective (show 12 ≤ 67 by decide)) (x := s)
    (factor_selection_code_execBounded (x := s.comap rootSelectionBank) (bits := 1) (width := N)
      (Nat.zero_lt_of_lt hW) (hsRec.trans hInput.record_reg) (hsMask.trans hInput.mask_reg)
      (hsWidth.trans hInput.width_reg) hsBits (hsBase.trans hInput.pair_reg)
      hRecord hMask hFitTwo hWidthFit (hFit.of_le hPairEnd) (hPairEnd.trans hBound))
  have hPairWords : rootSelectorPairWords pairs = selectedFactorWords
      (recordCode rootLetterCoord record).val (recordPositionMask a.1.val) 1 N :=
    root_selector_pair_words_of_record rootLetterCoord (fun _ => rfl) record a.1.val
  rw [← hPairWords] at huPtr huWords huFrame
  rw [root_selector_pair_words_length] at huPtr huFrame
  have huPair : u.regs 60 = pairBase := ((hs.seq hu).regs_eq (by decide)).trans hInput.pair_reg
  obtain ⟨v, hv, hvPair, hvCount, hvRow, hvMeta, hvN, hvMem⟩ := root_factor_setup_exec (count := count) u
    ((show u.regs 4 = pairBase + 2 * count from huPtr).trans (by rw [huPair])) hFitTwo
    (hFit.of_le (show 2 * count ≤ finish by omega))
  have hBeforeFactors := hs.seq (hu.seq hv)
  have hvPair' : v.regs 0 = pairBase := hvPair.trans huPair
  have hvRow' : v.regs 2 = rowBase := hvRow.trans (((hs.seq hu).regs_eq (by decide)).trans hInput.row_reg)
  have hvMeta' : v.regs 3 = metaBase := hvMeta.trans (((hs.seq hu).regs_eq (by decide)).trans hInput.metadata_reg)
  have hvN' : v.regs 4 = N := hvN.trans (((hs.seq hu).regs_eq (by decide)).trans hInput.width_reg)
  have hPairExact : pairBase + 2 * count ≤ rowBase := (Nat.add_le_add_left (Nat.mul_le_mul_left _ hCountN) _).trans hPairsEnd
  have hFitRow : Fits W (rowBase + count * (N + 1)) := hFit.of_le (show rowBase + count * (N + 1) ≤ finish by omega)
  have hFitMeta : Fits W (stop + 2) := hFit.of_le (show stop + 2 ≤ finish by omega)
  have hStopL : stop + 2 ≤ L := (show stop + 2 ≤ finish by omega).trans hBound
  have hPairFit : Fits W (pairBase + 2 * count) := hFit.of_le (show pairBase + 2 * count ≤ finish by omega)
  obtain ⟨w, hw, ⟨hwRows, hwMeta, hwReg, hwFrame⟩, _⟩ := TreeMain.execBounded_rename_post
    (Fin.castLE_injective (show 21 ≤ 67 by decide)) (x := v)
    (root_selector_factors_execBounded (j := j) (x := v.comap rootFactorBank) pairs (Nat.zero_lt_of_lt hW)
      hvPair' hvCount hvRow' hvMeta' hvN' hStride hPairFit hFitRow (hFitMeta.of_le (by omega))
      ((show pairBase + 2 * count ≤ finish by omega).trans hBound)
      ((show rowBase + count * (N + 1) ≤ finish by omega).trans hBound)
      ((show stop ≤ finish by omega).trans hBound)
      (Or.inr hPairExact) (Or.inr (hPairExact.trans (by omega))) (Or.inr hRowEnd) (by
        change Block.HoldsList pairBase (rootSelectorPairWords pairs) v.mem
        rw [hvMem]
        exact huWords))
  have hBeforeProduct := hBeforeFactors.seq hw
  have hwCount : w.regs 1 = count := (hwReg 1 (by decide)).trans hvCount
  obtain ⟨b, hb, hbRegs, hbOne, hbMem⟩ := root_product_setup_exec (N := N) (metaBase := metaBase)
    (one := oneBase) (scratch := scratch) (desc := desc) (rank := rankBase) (cap := cap) w hwCount
    ((hBeforeProduct.regs_eq (by decide)).trans hInput.width_reg)
    ((hBeforeProduct.regs_eq (by decide)).trans hInput.metadata_reg)
    ((hBeforeProduct.regs_eq (by decide)).trans hInput.identity_reg)
    ((hBeforeProduct.regs_eq (by decide)).trans hInput.scratch_reg)
    ((hBeforeProduct.regs_eq (by decide)).trans hInput.desc_reg)
    ((hBeforeProduct.regs_eq (by decide)).trans hInput.rank_reg)
    ((hBeforeProduct.regs_eq (by decide)).trans hInput.cap_reg) hFitOne (hFitMeta.of_le (by omega))
  obtain ⟨c, hwrite, hcStop, hcMem⟩ := root_write_identity_exec b
    hbRegs.factor_end_eq hbRegs.left_base_eq hbRegs.left_cap_eq hbOne hFitMeta hStopL
    (show oneBase < L by omega)
  have hBeforeRun := hBeforeProduct.seq (hb.seq hwrite)
  have hcRegs : SelectorPrepRegisters N scratch desc metaBase (metaBase + 2 * factors.length) oneBase 0 rankBase cap
      ((c.comap rootProductBank).comap selectorProductPrepBank) := by
    constructor
    · exact (hwrite.regs_eq (by decide)).trans hbRegs.ambient_eq
    · exact (hwrite.regs_eq (by decide)).trans hbRegs.scratch_eq
    · exact (hwrite.regs_eq (by decide)).trans hbRegs.descriptor_eq
    · exact (hwrite.regs_eq (by decide)).trans hbRegs.factor_eq
    · rw [show ((c.comap rootProductBank).comap selectorProductPrepBank).regs 33 = c.regs 33 from rfl,
        hcStop, hFactorLen]
      omega
    · exact (hwrite.regs_eq (by decide)).trans hbRegs.left_base_eq
    · exact (hwrite.regs_eq (by decide)).trans hbRegs.left_cap_eq
    · exact (hwrite.regs_eq (by decide)).trans hbRegs.left_size_eq
    · exact (hwrite.regs_eq (by decide)).trans hbRegs.frontier_eq
    · exact (hwrite.regs_eq (by decide)).trans hbRegs.target_eq
  have hcOne : c.mem oneBase = 1 := by rw [hcMem, Data.write_mem_self]
  have hcKeep (addr : ℕ) (h0 : addr ≠ stop) (h1 : addr ≠ stop + 1) (hOne : addr ≠ oneBase) :
      c.mem addr = w.mem addr := by
    rw [hcMem, Data.write_mem_of_ne hOne, Data.write_mem_of_ne h1, Data.write_mem_of_ne h0, hbMem]
  have hMaskZero := root_mask_zero N
  have hcRows : SelectorFactorsAt factors c.mem := by
    intro f hf i
    rcases List.mem_append.mp hf with h | h
    · have hend : f.base + maskLength N f.cap ≤ rowBase + count * (N + 1) :=
        (root_factor_span pairs rowBase f h).2
      have hAddr : f.base + i.val < metaBase := (Nat.add_lt_add_left i.isLt _).trans_le (hend.trans hRowEnd)
      exact (hcKeep _ (by omega) (by omega) (by omega)).trans (hwRows f h i)
    · rw [List.mem_singleton] at h
      subst f
      have hi : i.val < maskLength N 0 := i.isLt
      rw [hMaskZero] at hi
      have hz : i.val = 0 := by omega
      simpa [constantSelectorFactor, hz, stage_word_one] using hcOne
  have hFactorWords : selectorFactorWords factors = selectorFactorWords initial ++ [oneBase, 0] :=
    List.flatMap_append ..
  have hInitialWords : (selectorFactorWords initial).length = 2 * count := by
    rw [selectorFactorWords_length, hInitLength]
  have hcMeta : Block.HoldsList metaBase (selectorFactorWords factors) c.mem := by
    rw [hFactorWords, Block.holdsList_append_iff, hInitialWords]
    constructor
    · apply (show Block.HoldsList metaBase (selectorFactorWords initial) w.mem from hwMeta).frame
      intro addr _ haddr
      rw [hInitialWords] at haddr
      exact hcKeep _ (by omega) (by omega) (by omega)
    · change Block.HoldsList stop [oneBase, 0] c.mem
      intro i
      fin_cases i
      · change c.mem stop = oneBase
        rw [hcMem, Data.write_mem_of_ne (by omega), Data.write_mem_of_ne (by omega), Data.write_mem_self]
      · change c.mem (stop + 1) = 0
        rw [hcMem, Data.write_mem_of_ne (by omega), Data.write_mem_self]
  have hRight : ∀ f ∈ factors, f.base + maskLength N f.cap ≤ scratch := by
    intro f hf
    rcases List.mem_append.mp hf with h | h
    · exact ((root_factor_span pairs rowBase f h).2.trans hRowEnd).trans (by omega)
    · rw [List.mem_singleton] at h
      subst f
      simpa [constantSelectorFactor, hMaskZero] using hOneEnd
  have hProductEnd : product.endAddr ≤ finish :=
    (selector_prep_plan_end_le (aBase := oneBase) (rankBase := rankBase) factors hc le_rfl hTotal).trans
      (Nat.add_le_add_left (root_count_rank_bound (by omega)) _)
  have hShape := root_plan_output (aBase := oneBase) (rankBase := rankBase) factors hc hn
  have hFinalCap : product.cap = cap := selectorPrepPlan_cap factors hc hn
  have hProductSize : product.base + maskLength N cap = product.endAddr := by
    rw [← hFinalCap]
    exact hShape.2
  have hCellsFit : Fits W cells := hFit.of_le (show cells ≤ finish by omega)
  have hWork := selector_prep_workspace_of_bound factors le_rfl hTotal hSpace hCellsFit
  have hAffine : ∀ bits, selectorPrepProduct factors bits = algebraMap F2 (StageField j)
      (selectorVector (padSelectors le_rfl 0 ((rootTask n).selectors (bits ∘ Equiv.refl _) ())) a) :=
    root_factors_product rowBase oneBase record a hAgree
  obtain ⟨y, hy, ⟨hyBase, hyCap, hyLen, hyEnd, hyRow, hyFrame⟩, _⟩ := TreeMain.execBounded_rename_post
    (Fin.castLE_injective (show 56 ≤ 67 by decide)) (x := c)
    (selectorProductFactors_execBounded (x := c.comap rootProductBank)
      (rootTask n) le_rfl 0 () (Equiv.refl _) a factors hc hn hAffine hW
      ((hBeforeRun.regs_eq (by decide)).trans hInput.modulus_reg)
      ((hBeforeRun.regs_eq (by decide)).trans hInput.degree_reg) hcOne hWork hScratchEnd
      (by omega) (by omega) (by rw [hMaskZero]; exact hOneEnd) hRight
      (hFit.of_le hProductEnd) (hProductEnd.trans hBound) hcRegs hcMeta hcRows)
  have hRunTime : selectorPrepTime cap 0 factors + product.plan.time + 8 ≤
      selectorProductTimeBound N cap (cap + 1) (stageFieldDegree j) :=
    (selector_prep_product_time_le (aBase := oneBase) (rankBase := rankBase) factors hc le_rfl hTotal).trans
      (root_count_time_bound (by omega))
  have hRowsTime : rootSelectorFactorsBudget N count ≤ rootSelectorFactorsBudget N cap := by
    unfold rootSelectorFactorsBudget
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hCount) _
  have hExec : ExecBounded W L rootSelectorProductCode x y (rootSelectorProductTime N cap (stageFieldDegree j)) := by
    apply (hs.seq (hu.seq (hv.seq (hw.seq (hb.seq (hwrite.seq hy)))))).mono
    change 5 + ((14 * N + 7) + (7 + (rootSelectorFactorsBudget N count +
      (11 + (5 + (selectorPrepTime cap 0 factors + product.plan.time + 8)))))) ≤ _
    unfold rootSelectorProductTime
    omega
  change y.regs 34 = product.base at hyBase
  change y.regs 37 = product.endAddr at hyEnd
  refine ⟨y, hExec, hyCap, hyLen, hyBase.symm ▸ hShape.1, ?_, hyEnd.symm ▸ hProductEnd,
    hyBase.symm ▸ hyRow, fun i hi => hExec.regs_eq (root_selector_input_preserved i hi), ?_⟩
  · rw [hyBase, hyEnd]
    exact hProductSize
  · intro addr ha
    change addr < pairBase ∨ finish ≤ addr at ha
    have hBaseEnd : product.base ≤ product.endAddr := hProductSize ▸ Nat.le_add_right ..
    have hSpan : rankBase + (product.endAddr - rankBase) = product.endAddr :=
      Nat.add_sub_of_le (hShape.1.trans hBaseEnd)
    have outside (base words : ℕ) (hStart : pairBase ≤ base) (hEnd : base + words ≤ finish) :
        OutsideWords base words addr := ha.imp (fun h => h.trans_le hStart) (fun h => hEnd.trans h)
    have hsOut := outside scratch cells (by omega) (by omega)
    have hdOut := outside desc (7 * factors.length) (by omega) (by omega)
    have hrOut := outside rankBase (product.endAddr - rankBase) (by omega) (by rwa [hSpan])
    have hRowOut := outside rowBase (count * (N + 1)) (by omega) (by omega)
    have hMetaOut := outside metaBase (2 * count) (by omega) (by omega)
    have hPairOut := outside pairBase (2 * count) le_rfl (by omega)
    have hAfterProduct : y.mem addr = c.mem addr := hyFrame addr hsOut hdOut hrOut
    have hAfterFactors : w.mem addr = v.mem addr := hwFrame addr hRowOut hMetaOut
    have hAfterSelect : u.mem addr = s.mem addr := huFrame addr hPairOut
    rw [hAfterProduct, hcKeep addr (by rcases ha with h | h <;> omega)
      (by rcases ha with h | h <;> omega) (by rcases ha with h | h <;> omega),
      hAfterFactors, hvMem, hAfterSelect, hsMem]

end DesignPIR.Lib.TreeServers
