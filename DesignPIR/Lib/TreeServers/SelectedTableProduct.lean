import DesignPIR.Lib.TreeServers.SelectorProductSetup

/-! Emit selected factor rows and multiply them to obtain a later-level table row. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM Finset RamKit Summaries SummariesAlt Tables TreeClient TreeMain

/-- The factor emitter's regions and the prepared product's workspace. -/
structure SelectedTableProductRegions where
  factors : SelectorFactorRegions
  identity : ℕ
  scratch : ℕ
  scratchWords : ℕ
  descriptors : ℕ
  rank : ℕ

/-- Memory preservation outside the suffix, identity, and prepared product workspace. -/
def SelectedTableProductRegions.ProductFrame {r : ℕ} (regions : SelectedTableProductRegions)
    (N cap count limit : ℕ) (x y : Data r) : Prop :=
  ∀ addr, OutsideWords (regions.factors.descriptors + 2 * count) 2 addr →
    OutsideWords regions.identity 1 addr → OutsideWords regions.scratch regions.scratchWords addr →
    OutsideWords regions.descriptors (7 * (limit + 1)) addr →
    OutsideWords regions.rank (selectorProductRankBound N cap (limit + 1)) addr →
    y.mem addr = x.mem addr

/-- Memory preservation outside the regions written by the factor and product routines. -/
def SelectedTableProductRegions.Frame {r : ℕ} (regions : SelectedTableProductRegions)
    (N e cap count limit : ℕ) (x y : Data r) : Prop :=
  ∀ addr, OutsideWords regions.factors.rows (count * maskLength N e) addr →
    OutsideWords regions.factors.descriptors (2 * (count + 1)) addr →
    OutsideWords regions.factors.scratch regions.factors.scratchWords addr →
    OutsideWords regions.identity 1 addr → OutsideWords regions.scratch regions.scratchWords addr →
    OutsideWords regions.descriptors (7 * (limit + 1)) addr →
    OutsideWords regions.rank (selectorProductRankBound N cap (limit + 1)) addr →
    y.mem addr = x.mem addr

/-- Input rows precede the product workspace and are separate from its identity
and the two-word suffix used to append that identity. -/
structure SelectedTableProductLayout (regions : SelectedTableProductRegions)
    (N e cap count limit : ℕ) : Prop where
  workspace : PreparedSelectorProductWorkspace N cap count limit regions.factors.descriptors
    regions.identity regions.scratch regions.scratchWords regions.descriptors regions.rank
  rows_end : regions.factors.rows + count * maskLength N e ≤ regions.scratch
  rows_suffix : DisjointWords (regions.factors.descriptors + 2 * count) 2
    regions.factors.rows (count * maskLength N e)
  rows_identity : DisjointWords regions.identity 1 regions.factors.rows (count * maskLength N e)

/-- Fill the factor rows in the row bank, then run the product in its own bank. -/
def selectedTableProductCode {r s t : ℕ} (call : Code Basis.standard r)
    (callBank : Fin r → Fin (s + 12)) (slots : SelectedFactorRowSlots r)
    (rowBank : Fin (s + 12) → Fin t) (productBank : Fin 64 → Fin t) : Code Basis.standard t :=
  .seq ((selectedFactorRowsCode call callBank slots).rename rowBank)
    (preparedSelectorProductCode.rename productBank)

/-- A uniform allowance for up to the specified number of selected factors. -/
def selectedTableProductTime (N cap limit rowCost degree : ℕ) : ℕ :=
  selectedFactorRowsBudget limit rowCost + preparedSelectorProductTime N cap limit degree

private theorem selectedFactorRows_mem {Alphabet : Type*} {w N e j : ℕ}
    (coefficients : Fin w → Alphabet → Fin (maskLength N e) → StageField j)
    (pairs : List (Fin w × Alphabet)) {row : ℕ} {f : SelectorFactor N j}
    (hf : f ∈ selectedFactorRows coefficients row pairs) :
    row ≤ f.base ∧ f.base + maskLength N f.cap ≤ row + pairs.length * maskLength N e := by
  induction pairs generalizing row with
  | nil => simp [selectedFactorRows] at hf
  | cons head tail ih =>
    obtain ⟨p, letter⟩ := head
    rw [selectedFactorRows, List.mem_cons] at hf
    have hEnd : row + maskLength N e + tail.length * maskLength N e =
        row + ((p, letter) :: tail).length * maskLength N e := by
      simp only [List.length_cons, Nat.succ_mul]
      omega
    rcases hf with rfl | hf
    · exact ⟨le_rfl, hEnd ▸ Nat.le_add_right _ _⟩
    · obtain ⟨hl, hu⟩ := ih hf
      exact ⟨(Nat.le_add_right row _).trans hl, hu.trans hEnd.le⟩

private theorem selected_product_disjoint_row {a n row length base width : ℕ}
    (h : DisjointWords a n row length) (hl : row ≤ base) (hu : base + width ≤ row + length) :
    DisjointWords a n base width := by
  unfold DisjointWords at *
  omega

/-- From selected position and letter words, emit the cap-uniform factors and
return the exact coefficient row of the chosen table entry. The row callback's
preparation survives the product through its stated memory frame. -/
theorem selected_table_product_execBounded
    {DB Alphabet X I O : Type} [Fintype X] [DecidableEq X] [DecidableEq Alphabet]
    {D w N e j m W L target cap limit cost r s t : ℕ}
    {U : Finset (Finset (Fin w))} {x : Data t} {regions : SelectedTableProductRegions}
    {call : Code Basis.standard r} {callBank : Fin r → Fin (s + 12)}
    {slots : SelectedFactorRowSlots r} {rowBank : Fin (s + 12) → Fin t}
    {productBank : Fin 64 → Fin t} {ready : Data r → Prop}
    (task : PolynomialSelectorTask DB Alphabet X I O D) (hD : D ≤ w)
    (diamond : Alphabet) (κ : I) (position : X ≃ Fin N) (a : TableCoordinate Alphabet U)
    (hDegree : task.hasSelectorDegree e)
    (letter : Alphabet ≃ Fin (2 ^ m)) (record : Fin w → Alphabet)
    (hRecord : ∀ p : a.1.val, record p = a.2 p)
    (hCallBank : callBank.Injective) (hCallOutside : ∀ i, 12 ≤ (callBank i).val)
    (hRowBank : rowBank.Injective) (hProductBank : productBank.Injective)
    (hBanks : ∀ i j, rowBank i ≠ productBank j)
    (hW : stageFieldDegree j < W) :
    let pairs := selectorPairsOfRecord record a.1.val
    let coeff (p : Fin w) (letter : Alphabet) : Fin (maskLength N e) → StageField j :=
      (uniformPaddedSelectorFactor task hD diamond κ position 0 e j p letter).coefficients
    SelectedFactorRowCall W L cost pairs.length regions.factors call slots (fun a => (letter a).val) coeff ready →
    SelectedFactorRowsInput W L pairs.length (maskLength N e) e regions.factors (x.comap rowBank) →
    PreparedSelectorProductInputs N regions.scratch regions.descriptors
      regions.factors.descriptors pairs.length regions.identity regions.rank target j (x.comap productBank) →
    SelectedTableProductLayout regions N e cap pairs.length limit →
    pairs.length ≤ limit → min N (pairs.length * e) ≤ target → target ≤ cap → pairs.length * e ≤ cap →
    Fits W (regions.rank + selectorProductRankBound N cap (limit + 1)) →
    regions.rank + selectorProductRankBound N cap (limit + 1) ≤ L →
    Block.HoldsList regions.factors.source
      (selectedFactorWords (recordCode letter record).val (recordPositionMask a.1.val) m w) x.mem →
    ready ((x.comap rowBank).comap callBank) →
    (∀ u v : Data r, ready u → v.regs = u.regs →
      regions.ProductFrame N cap pairs.length limit u v → ready v) →
      ∃ y, ExecBounded W L (selectedTableProductCode call callBank slots rowBank productBank) x y
          (selectedTableProductTime N cap limit cost (stageFieldDegree j)) ∧
        ready ((y.comap rowBank).comap callBank) ∧
        y.regs (productBank 35) = target ∧
        y.regs (productBank 36) = maskLength N target ∧
        regions.rank ≤ y.regs (productBank 34) ∧
        y.regs (productBank 34) + maskLength N target = y.regs (productBank 37) ∧
        y.regs (productBank 37) ≤ regions.rank + selectorProductRankBound N cap (limit + 1) ∧
        BitsAt (y.regs (productBank 34)) y.mem
          (maskedTableCoefficientRow task hD diamond κ (selectorOrdinal position target) a) ∧
        (∀ i : Fin 64, 54 ≤ i.val → y.regs (productBank i) = x.regs (productBank i)) ∧
        (∀ q, (∀ i, rowBank i ≠ q) → (∀ i, productBank i ≠ q) → y.regs q = x.regs q) ∧
        regions.Frame N e cap pairs.length limit x y := by
  intro pairs coeff rowCall hRows hProduct hLayout hCount hCap hTarget hCapSum hFit hBound hWords hReady hReadyFrame
  let factors := selectedFactorRows coeff regions.factors.rows pairs
  have hPairs : Block.HoldsList regions.factors.source
      (selectorPairWords (fun a => (letter a).val) pairs) (x.comap rowBank).mem := by
    change Block.HoldsList regions.factors.source
      (selectorPairWords (fun a => (letter a).val) (selectorPairsOfRecord record a.1.val)) x.mem
    rwa [selector_pair_words_of_record]
  have hW0 : 0 < W := Nat.zero_lt_of_lt hW
  obtain ⟨u, hu, ⟨huReady, huRows, huMeta, _, huFrame⟩, huRegs⟩ :=
    execBounded_rename_post hRowBank
      (selected_factor_rows_execBounded pairs rowCall hCallBank hCallOutside hW0 hRows hPairs hReady)
  have hLength : factors.length = pairs.length := selected_factor_rows_length coeff pairs
  have hSum : (factors.map SelectorFactor.cap).sum = pairs.length * e :=
    selected_factor_rows_cap_sum coeff pairs
  have hProductRegs : (u.comap productBank).regs = (x.comap productBank).regs := by
    funext i
    exact huRegs (productBank i) (fun k => hBanks k i)
  have hProduct' : PreparedSelectorProductInputs N regions.scratch regions.descriptors
      regions.factors.descriptors factors.length regions.identity regions.rank target j (u.comap productBank) := by
    constructor
    · simpa only [hProductRegs] using hProduct.ambient
    · simpa only [hProductRegs] using hProduct.scratch_eq
    · simpa only [hProductRegs] using hProduct.descriptor
    · simpa only [hProductRegs] using hProduct.metadata
    · simpa only [hProductRegs, hLength] using hProduct.count_eq
    · simpa only [hProductRegs] using hProduct.identity
    · simpa only [hProductRegs] using hProduct.rank
    · simpa only [hProductRegs] using hProduct.target_eq
    · simpa only [hProductRegs] using hProduct.modulus
    · simpa only [hProductRegs] using hProduct.degree
  have hLayout' : PreparedSelectorProductWorkspace N cap factors.length limit regions.factors.descriptors
      regions.identity regions.scratch regions.scratchWords regions.descriptors regions.rank :=
    hLength.symm ▸ hLayout.workspace
  have hFactorBounds (f : SelectorFactor N j) (hf : f ∈ factors) :
      f.base + maskLength N f.cap ≤ regions.scratch :=
    (selectedFactorRows_mem coeff pairs hf).2.trans hLayout.rows_end
  have hSuffix (f : SelectorFactor N j) (hf : f ∈ factors) :
      DisjointWords (regions.factors.descriptors + 2 * factors.length) 2 f.base (maskLength N f.cap) := by
    rw [hLength]
    obtain ⟨hl, hu⟩ := selectedFactorRows_mem coeff pairs hf
    exact selected_product_disjoint_row hLayout.rows_suffix hl hu
  have hIdentity (f : SelectorFactor N j) (hf : f ∈ factors) :
      DisjointWords regions.identity 1 f.base (maskLength N f.cap) := by
    obtain ⟨hl, hu⟩ := selectedFactorRows_mem coeff pairs hf
    exact selected_product_disjoint_row hLayout.rows_identity hl hu
  have hEval (bits : Fin N → F2) : selectorPrepProduct (factors ++ [constantSelectorFactor regions.identity 1]) bits =
      algebraMap F2 (StageField j) (selectorVector (padSelectors hD diamond (task.selectors (bits ∘ position) κ)) a) :=
    selected_factor_rows_product_eq_table task hD diamond κ position a hDegree record hRecord bits
  obtain ⟨y, hy, ⟨hyCap, hySize, hyLo, hyEnd, hyBound, hyBits, hyIn, hyFrame⟩, hyRegs⟩ :=
    execBounded_rename_post hProductBank
      (prepared_selector_product_table_execBounded task hD diamond κ position a factors hW
        (hLength.trans_le hCount) (hSum.symm ▸ hCap) hTarget (hSum.symm ▸ hCapSum)
        hProduct' hLayout' hFit hBound huMeta huRows hFactorBounds hSuffix hIdentity hEval)
  have hProductFrame : regions.ProductFrame N cap pairs.length limit
      ((u.comap rowBank).comap callBank) ((y.comap rowBank).comap callBank) := by
    intro addr hs hi hw hd hr
    exact hyFrame addr (hLength.symm ▸ hs) hi hw hd hr
  have hFinalReady : ready ((y.comap rowBank).comap callBank) := by
    apply hReadyFrame _ _ huReady _ hProductFrame
    funext i
    exact hyRegs (rowBank (callBank i)) (fun k => (hBanks (callBank i) k).symm)
  have hRowTime : selectedFactorRowsBudget pairs.length cost ≤ selectedFactorRowsBudget limit cost :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ hCount) _
  refine ⟨y, (hu.seq hy).mono (Nat.add_le_add_right hRowTime _), hFinalReady, hyCap, hySize, hyLo,
    hyEnd, hyBound, hyBits, ?_, ?_, ?_⟩
  · intro i hi
    exact (hyIn i hi).trans (huRegs (productBank i) (fun k => hBanks k i))
  · intro i hi hj
    exact (hyRegs i hj).trans (huRegs i hi)
  · intro addr hr hm hs hi hw hd hk
    have hSuffix : OutsideWords (regions.factors.descriptors + 2 * pairs.length) 2 addr := by
      unfold OutsideWords at *
      omega
    have hMeta : OutsideWords regions.factors.descriptors (2 * pairs.length) addr := by
      unfold OutsideWords at *
      omega
    exact (hProductFrame addr hSuffix hi hw hd hk).trans (huFrame addr hr hMeta hs)

end DesignPIR.Lib.TreeServers
