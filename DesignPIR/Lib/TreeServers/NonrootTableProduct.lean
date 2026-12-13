import DesignPIR.Lib.TreeServers.SelectedTableProduct

/-! Compute a nonroot table row from the runtime record and answer mask. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM Finset RamKit SummariesAlt Tables TreeClient TreeMain

private def nonrootSourceRegister (s : ℕ) : Fin (s + 12) := ⟨0, by omega⟩
private def nonrootCountRegister (s : ℕ) : Fin (s + 12) := ⟨1, by omega⟩

private def nonrootTableProductCounts {s t : ℕ} (selectionBank : Fin 12 → Fin t)
    (rowBank : Fin (s + 12) → Fin t) (productBank : Fin 64 → Fin t) : Code Basis.standard t :=
  .seq (.op (.bin .sub (rowBank (nonrootCountRegister s)) (selectionBank 4) (rowBank (nonrootSourceRegister s)))) <|
  .seq (.op (.const (selectionBank 5) 2)) <|
  .seq (.op (.bin .div (rowBank (nonrootCountRegister s)) (rowBank (nonrootCountRegister s)) (selectionBank 5)))
    (.op (.copy (productBank 60) (rowBank (nonrootCountRegister s))))

/-- The selection bank supplies the packed record, answer mask, width, bits per
letter, and pair base in registers 0–4. The emitted cursor determines both
factor counts before the selected table product runs. -/
def nonrootTableProductCode {r s t : ℕ} (call : Code Basis.standard r)
    (callBank : Fin r → Fin (s + 12)) (slots : SelectedFactorRowSlots r)
    (selectionBank : Fin 12 → Fin t) (rowBank : Fin (s + 12) → Fin t)
    (productBank : Fin 64 → Fin t) : Code Basis.standard t :=
  .seq (factorSelectionCode.rename selectionBank) <|
    .seq (nonrootTableProductCounts selectionBank rowBank productBank)
      (selectedTableProductCode call callBank slots rowBank productBank)

/-- The complete scan is charged for every coordinate, with room for the
specified maximum number of factors in the subsequent product. -/
def nonrootTableProductTime (width N cap limit rowCost degree : ℕ) : ℕ :=
  14 * width + 7 + 4 + selectedTableProductTime N cap limit rowCost degree

/-- Input registers and bounds for preparing the selected position and letter pairs. -/
structure NonrootTableProductSelection (W L record mask width bits base : ℕ) (x : Data 12) : Prop where
  record_eq : x.regs 0 = record
  mask_eq : x.regs 1 = mask
  width_eq : x.regs 2 = width
  bits_eq : x.regs 3 = bits
  base_eq : x.regs 4 = base
  record_fit : Fits W record
  mask_fit : Fits W mask
  digit_fit : Fits W (2 ^ bits)
  shift_fit : Fits W (bits * width)
  output_fit : Fits W (base + 2 * width)
  output_bound : base + 2 * width ≤ L

/-- All writes lie in the emitted pair region or in a selected table product region. -/
def NonrootTableProductFrame {r : ℕ} (regions : SelectedTableProductRegions)
    (N e cap count limit : ℕ) (x y : Data r) : Prop :=
  ∀ addr, OutsideWords regions.factors.source (2 * count) addr →
    OutsideWords regions.factors.rows (count * maskLength N e) addr →
    OutsideWords regions.factors.descriptors (2 * (count + 1)) addr →
    OutsideWords regions.factors.scratch regions.factors.scratchWords addr →
    OutsideWords regions.identity 1 addr → OutsideWords regions.scratch regions.scratchWords addr →
    OutsideWords regions.descriptors (7 * (limit + 1)) addr →
    OutsideWords regions.rank (selectorProductRankBound N cap (limit + 1)) addr →
    y.mem addr = x.mem addr

/-- Set the count registers for the two nested routines. This describes their
input state before the runtime scan determines the count. -/
def nonrootFactorCountInput {s : ℕ} (x : Data (s + 12)) (count : ℕ) : Data (s + 12) :=
  x.set (nonrootCountRegister s) count

def nonrootProductCountInput (x : Data 64) (count : ℕ) : Data 64 := x.set 60 count

private theorem nonroot_table_product_counts_exec {s t W L count : ℕ}
    {x : Data t} {selectionBank : Fin 12 → Fin t} {rowBank : Fin (s + 12) → Fin t}
    {productBank : Fin 64 → Fin t}
    (hRowBank : rowBank.Injective) (hProductBank : productBank.Injective)
    (hSelectionRow : ∀ i k, selectionBank i ≠ rowBank k)
    (hSelectionProduct : ∀ i k, selectionBank i ≠ productBank k)
    (hRowProduct : ∀ i k, rowBank i ≠ productBank k)
    (hEnd : x.regs (selectionBank 4) = x.regs (rowBank (nonrootSourceRegister s)) + 2 * count)
    (hTwo : Fits W 2) (hDouble : Fits W (2 * count)) :
    ∃ y, ExecBounded W L (nonrootTableProductCounts selectionBank rowBank productBank) x y 4 ∧
      y.comap rowBank = nonrootFactorCountInput (x.comap rowBank) count ∧
      y.comap productBank = nonrootProductCountInput (x.comap productBank) count ∧
      y.mem = x.mem ∧
      ∀ q, q ≠ rowBank (nonrootCountRegister s) → q ≠ selectionBank 5 → q ≠ productBank 60 →
        y.regs q = x.regs q := by
  let rc := rowBank (nonrootCountRegister s)
  let tmp := selectionBank 5
  let pc := productBank 60
  let u := x.set rc (2 * count)
  let v := u.set tmp 2
  let z := v.set rc count
  let y := z.set pc count
  have hDiff : x.regs (selectionBank 4) - x.regs (rowBank (nonrootSourceRegister s)) = 2 * count := by
    omega
  have hQuot : (2 * count) / 2 = count := by omega
  have hCount := hDouble.of_le (show count ≤ 2 * count by omega)
  have hTmpRow : rc ≠ tmp := (hSelectionRow 5 _).symm
  have hu : ExecWithin W (.op (.bin .sub rc (selectionBank 4) (rowBank (nonrootSourceRegister s)))) x u 1 := by
    wram_exec [u, hDiff, hDouble]
  have hv : ExecWithin (B := Basis.standard) W (.op (.const tmp 2)) u v 1 := by
    wram_exec [v, hTwo]
  have hDivisor : v.regs tmp = 2 := Data.set_regs_self _ _ _
  have hDividend : v.regs rc = 2 * count := by simp [v, u, Data.set_regs, hTmpRow]
  have hz : ExecWithin W (.op (.bin .div rc rc tmp)) v z 1 := by
    wram_exec [z, hDividend, hDivisor, hQuot, hCount]
  have hSource : z.regs rc = count := Data.set_regs_self _ _ _
  have hy : ExecWithin (B := Basis.standard) W (.op (.copy pc rc)) z y 1 := by
    wram_exec [y, hSource]
  have hExec : ExecWithin W (nonrootTableProductCounts selectionBank rowBank productBank) x y 4 :=
    hu.seq (hv.seq (hz.seq hy))
  refine ⟨y, ExecBounded.of_execWithin_regOnly
    (by simp [nonrootTableProductCounts, IsRegOnlyCode, IsRegOnlyOp, Op.bin]) hExec, ?_, ?_, rfl, ?_⟩
  · simp only [y, z, v, u, rc, tmp, pc, Data.comap_set hRowBank,
      Data.comap_set_of_forall_ne _ _ _ (fun i => hRowProduct i 60),
      Data.comap_set_of_forall_ne _ _ _ (fun i => (hSelectionRow 5 i).symm),
      nonrootFactorCountInput]
    simp [Data.set]
  · simp only [y, z, v, u, rc, tmp, pc, Data.comap_set hProductBank,
      Data.comap_set_of_forall_ne _ _ _ (fun i => (hRowProduct _ i).symm),
      Data.comap_set_of_forall_ne _ _ _ (fun i => (hSelectionProduct 5 i).symm),
      nonrootProductCountInput]
  · intro q hrc htmp hpc
    simp [y, z, v, u, rc, tmp, pc, Data.set_regs, hrc, htmp, hpc]

/-- From a packed record and answer mask, produce the exact nonroot coefficient
row. The output preserves the record, mask, and callback preparation. -/
theorem nonroot_table_product_execBounded
    {DB Alphabet X I O : Type} [Fintype X] [DecidableEq X] [DecidableEq Alphabet]
    {D w N e j m W L target cap limit cost r s t : ℕ}
    {U : Finset (Finset (Fin w))} {x : Data t} {regions : SelectedTableProductRegions}
    {call : Code Basis.standard r} {callBank : Fin r → Fin (s + 12)} {slots : SelectedFactorRowSlots r}
    {selectionBank : Fin 12 → Fin t} {rowBank : Fin (s + 12) → Fin t} {productBank : Fin 64 → Fin t}
    {ready : Data r → Prop}
    (task : PolynomialSelectorTask DB Alphabet X I O D) (hD : D ≤ w)
    (diamond : Alphabet) (κ : I) (position : X ≃ Fin N) (a : TableCoordinate Alphabet U)
    (hDegree : task.hasSelectorDegree e)
    (letter : Alphabet ≃ Fin (2 ^ m)) (record : Fin w → Alphabet)
    (hRecord : ∀ p : a.1.val, record p = a.2 p)
    (hCallBank : callBank.Injective) (hCallOutside : ∀ i, 12 ≤ (callBank i).val)
    (hSelectionBank : selectionBank.Injective) (hRowBank : rowBank.Injective) (hProductBank : productBank.Injective)
    (hSelectionRow : ∀ i k, selectionBank i ≠ rowBank k)
    (hSelectionProduct : ∀ i k, selectionBank i ≠ productBank k)
    (hRowProduct : ∀ i k, rowBank i ≠ productBank k)
    (hW : stageFieldDegree j < W)
    (selection : NonrootTableProductSelection W L (recordCode letter record).val
      (recordPositionMask a.1.val) w m regions.factors.source (x.comap selectionBank)) :
    let pairs := selectorPairsOfRecord record a.1.val
    let coeff (p : Fin w) (letter : Alphabet) : Fin (maskLength N e) → StageField j :=
      (uniformPaddedSelectorFactor task hD diamond κ position 0 e j p letter).coefficients
    SelectedFactorRowCall W L cost pairs.length regions.factors call slots (fun a => (letter a).val) coeff ready →
    SelectedFactorRowsInput W L pairs.length (maskLength N e) e regions.factors
      (nonrootFactorCountInput (x.comap rowBank) pairs.length) →
    PreparedSelectorProductInputs N regions.scratch regions.descriptors
      regions.factors.descriptors pairs.length regions.identity regions.rank target j
      (nonrootProductCountInput (x.comap productBank) pairs.length) →
    SelectedTableProductLayout regions N e cap pairs.length limit →
    pairs.length ≤ limit → min N (pairs.length * e) ≤ target → target ≤ cap → pairs.length * e ≤ cap →
    Fits W (regions.rank + selectorProductRankBound N cap (limit + 1)) →
    regions.rank + selectorProductRankBound N cap (limit + 1) ≤ L →
    ready ((x.comap rowBank).comap callBank) →
    (∀ u v : Data r, ready u → v.regs = u.regs →
      FrameWords u v regions.factors.source (2 * pairs.length) → ready v) →
    (∀ u v : Data r, ready u → v.regs = u.regs →
      regions.ProductFrame N cap pairs.length limit u v → ready v) →
    ∃ y, ExecBounded W L (nonrootTableProductCode call callBank slots selectionBank rowBank productBank) x y
        (nonrootTableProductTime w N cap limit cost (stageFieldDegree j)) ∧
      ready ((y.comap rowBank).comap callBank) ∧
      y.regs (productBank 35) = target ∧
      y.regs (productBank 36) = maskLength N target ∧
      regions.rank ≤ y.regs (productBank 34) ∧
      y.regs (productBank 34) + maskLength N target = y.regs (productBank 37) ∧
      y.regs (productBank 37) ≤ regions.rank + selectorProductRankBound N cap (limit + 1) ∧
      BitsAt (y.regs (productBank 34)) y.mem
        (maskedTableCoefficientRow task hD diamond κ (selectorOrdinal position target) a) ∧
      (∀ i : Fin 12, i.val < 4 → y.regs (selectionBank i) = x.regs (selectionBank i)) ∧
      (∀ i : Fin 64, 54 ≤ i.val →
        y.regs (productBank i) = (nonrootProductCountInput (x.comap productBank) pairs.length).regs i) ∧
      (∀ q, (∀ i, selectionBank i ≠ q) → (∀ i, rowBank i ≠ q) → (∀ i, productBank i ≠ q) →
        y.regs q = x.regs q) ∧
      NonrootTableProductFrame regions N e cap pairs.length limit x y := by
  intro pairs coeff rowCall hRows hProduct hLayout hCount hCap hTarget hCapSum hFit hBound hReady hPairFrame hReadyFrame
  let words := selectedFactorWords (recordCode letter record).val (recordPositionMask a.1.val) m w
  have hLength : words.length = 2 * pairs.length := by
    have h := congrArg List.length (selector_pair_words_of_record letter record a.1.val)
    simpa only [selector_pair_words_length] using h.symm
  have hWidth : pairs.length ≤ w := by
    have hWordCount := selected_factor_words_length (recordCode letter record).val (recordPositionMask a.1.val) m w
    change words.length = _ at hWordCount
    have hRank := shared_rank_le (recordPositionMask a.1.val) w
    omega
  have hW0 : 0 < W := Nat.zero_lt_of_lt hW
  obtain ⟨u, hu, ⟨huEnd, huWords, huFrame⟩, huRegs⟩ := execBounded_rename_post hSelectionBank
    (factor_selection_code_execBounded hW0 selection.record_eq selection.mask_eq selection.width_eq
      selection.bits_eq selection.base_eq selection.record_fit selection.mask_fit selection.digit_fit
      selection.shift_fit selection.output_fit selection.output_bound)
  have huRowRegs : (u.comap rowBank).regs = (x.comap rowBank).regs := by
    funext i
    exact huRegs (rowBank i) (fun k => hSelectionRow k i)
  have huProductRegs : (u.comap productBank).regs = (x.comap productBank).regs := by
    funext i
    exact huRegs (productBank i) (fun k => hSelectionProduct k i)
  have huReady : ready ((u.comap rowBank).comap callBank) := by
    apply hPairFrame _ _ hReady
    · funext i
      exact congrFun huRowRegs (callBank i)
    · intro addr hout
      apply huFrame
      rwa [hLength]
  have hxSource : x.regs (rowBank (nonrootSourceRegister s)) = regions.factors.source := by
    have h := hRows.source
    change (nonrootFactorCountInput (x.comap rowBank) pairs.length).regs (nonrootSourceRegister s) = _ at h
    have hne : nonrootSourceRegister s ≠ nonrootCountRegister s := by
      intro he
      have hv : (0 : ℕ) = 1 := congrArg Fin.val he
      omega
    simpa [nonrootFactorCountInput, Data.set_regs, hne] using h
  have huSource : u.regs (rowBank (nonrootSourceRegister s)) = regions.factors.source :=
    (huRegs _ (fun k => hSelectionRow k _)).trans hxSource
  have huEnd' : u.regs (selectionBank 4) = u.regs (rowBank (nonrootSourceRegister s)) + 2 * pairs.length := by
    change u.regs (selectionBank 4) = regions.factors.source + words.length at huEnd
    rw [huEnd, huSource, hLength]
  have hTwo : Fits W 2 := by
    unfold Fits
    apply (show 2 < 2 ^ 2 by decide).trans_le
    apply Nat.pow_le_pow_right (by decide)
    unfold stageFieldDegree at hW
    omega
  have hDouble : Fits W (2 * pairs.length) := selection.output_fit.of_le (by omega)
  obtain ⟨z, hz, hzRows, hzProduct, hzMem, hzRegs⟩ := nonroot_table_product_counts_exec
    hRowBank hProductBank hSelectionRow hSelectionProduct hRowProduct huEnd' hTwo hDouble
  have hzRowRegs : (z.comap rowBank).regs = (nonrootFactorCountInput (x.comap rowBank) pairs.length).regs := by
    rw [hzRows]
    simp only [nonrootFactorCountInput, Data.set_regs, huRowRegs]
  have hzProductRegs : (z.comap productBank).regs = (nonrootProductCountInput (x.comap productBank) pairs.length).regs := by
    rw [hzProduct]
    simp only [nonrootProductCountInput, Data.set_regs, huProductRegs]
  have hRows' : SelectedFactorRowsInput W L pairs.length (maskLength N e) e regions.factors (z.comap rowBank) :=
    ⟨hzRowRegs.symm ▸ hRows.source, hzRowRegs.symm ▸ hRows.count_eq, hzRowRegs.symm ▸ hRows.row,
      hzRowRegs.symm ▸ hRows.descriptor, hzRowRegs.symm ▸ hRows.stride_eq, hzRowRegs.symm ▸ hRows.cap_eq,
      hRows.source_fit, hRows.rows_fit, hRows.descriptors_fit,
      hRows.source_bound, hRows.rows_bound, hRows.descriptors_bound,
      hRows.rows_source, hRows.descriptors_source, hRows.descriptors_rows,
      hRows.scratch_source, hRows.scratch_rows, hRows.scratch_descriptors⟩
  have hProduct' : PreparedSelectorProductInputs N regions.scratch regions.descriptors regions.factors.descriptors
      pairs.length regions.identity regions.rank target j (z.comap productBank) :=
    ⟨hzProductRegs.symm ▸ hProduct.ambient, hzProductRegs.symm ▸ hProduct.scratch_eq,
      hzProductRegs.symm ▸ hProduct.descriptor, hzProductRegs.symm ▸ hProduct.metadata,
      hzProductRegs.symm ▸ hProduct.count_eq, hzProductRegs.symm ▸ hProduct.identity, hzProductRegs.symm ▸ hProduct.rank,
      hzProductRegs.symm ▸ hProduct.target_eq, hzProductRegs.symm ▸ hProduct.modulus, hzProductRegs.symm ▸ hProduct.degree⟩
  have hzReady : ready ((z.comap rowBank).comap callBank) := by
    rw [hzRows]
    unfold nonrootFactorCountInput
    rw [Data.comap_set_of_forall_ne]
    · exact huReady
    · intro i he
      have hv : (callBank i).val = 1 := congrArg Fin.val he
      have hi := hCallOutside i
      omega
  have hzWords : Block.HoldsList regions.factors.source words z.mem := hzMem.symm ▸ huWords
  obtain ⟨y, hy, hyReady, hyCap, hySize, hyLo, hyEnd, hyBound, hyBits, hyInput, hyOuter, hyFrame⟩ :=
    selected_table_product_execBounded task hD diamond κ position a hDegree letter record hRecord
      hCallBank hCallOutside hRowBank hProductBank hRowProduct hW rowCall hRows' hProduct' hLayout
      hCount hCap hTarget hCapSum hFit hBound hzWords hzReady hReadyFrame
  have hRun : ExecBounded W L (nonrootTableProductCode call callBank slots selectionBank rowBank productBank) x y
      (nonrootTableProductTime w N cap limit cost (stageFieldDegree j)) :=
    (hu.seq (hz.seq hy)).mono (by unfold nonrootTableProductTime; omega)
  refine ⟨y, hRun, hyReady, hyCap, hySize, hyLo, hyEnd, hyBound, hyBits, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hne : selectionBank i ≠ selectionBank 5 := by
      intro he
      have hv : i.val = 5 := congrArg Fin.val (hSelectionBank he)
      omega
    have hpres : factorSelectionCode.Preserves i :=
      (show ∀ i : Fin 12, i.val < 4 → factorSelectionCode.Preserves i by decide) i hi
    exact (hyOuter _ (fun k => (hSelectionRow i k).symm) (fun k => (hSelectionProduct i k).symm)).trans
      ((hzRegs _ (hSelectionRow i _) hne (hSelectionProduct i _)).trans
      (hu.regs_eq (Code.preserves_rename hSelectionBank hpres)))
  · intro i hi
    exact (hyInput i hi).trans (congrFun hzProductRegs i)
  · intro q hs hr hp
    exact (hyOuter q hr hp).trans ((hzRegs q (hr _).symm (hs _).symm (hp _).symm).trans (huRegs q hs))
  · intro addr hs hr hd hsc hi hw hp hk
    have hOut : addr < regions.factors.source ∨ regions.factors.source + words.length ≤ addr := by
      rwa [hLength]
    exact (hyFrame addr hr hd hsc hi hw hp hk).trans ((congrFun hzMem addr).trans (huFrame addr hOut))

end DesignPIR.Lib.TreeServers
