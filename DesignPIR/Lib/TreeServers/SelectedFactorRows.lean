import DesignPIR.Lib.Summaries.SelectorLinearFactors
import DesignPIR.Lib.TreeServers.FactorSelection

/-! Emit ordered TREE selector factors using a bounded row callback. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM Summaries SummariesAlt Tables TreeClient TreeMain RamKit

/-- Encode selected coordinates as consecutive position and letter words. -/
def selectorPairWords {Alphabet : Type*} {width : ℕ} (letterWord : Alphabet → ℕ)
    (pairs : List (Fin width × Alphabet)) : List ℕ :=
  pairs.flatMap fun (p, a) => [p.val, letterWord a]

@[simp] theorem selector_pair_words_length {Alphabet : Type*} {width : ℕ}
    (letterWord : Alphabet → ℕ) (pairs : List (Fin width × Alphabet)) :
    (selectorPairWords letterWord pairs).length = 2 * pairs.length := by
  induction pairs with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨p, a⟩ := head
    change ([p.val, letterWord a] ++ selectorPairWords letterWord tail).length = _
    rw [List.length_append, ih]
    simp
    omega

/-- The selected coordinates of a prepared record, listed in increasing position order. -/
def selectorPairsOfRecord {Alphabet : Type*} {width : ℕ} (record : Fin width → Alphabet)
    (answer : Finset (Fin width)) : List (Fin width × Alphabet) :=
  (List.range width).filterMap fun i =>
    if hi : i < width then
      let p : Fin width := ⟨i, hi⟩
      if p ∈ answer then some (p, record p) else none
    else none

theorem selector_pair_words_of_record {Alphabet : Type} {width m : ℕ}
    (letter : Alphabet ≃ Fin (2 ^ m)) (record : Fin width → Alphabet)
    (answer : Finset (Fin width)) :
    selectorPairWords (fun a => (letter a).val) (selectorPairsOfRecord record answer) =
      selectedFactorWords (recordCode letter record).val (recordPositionMask answer) m width := by
  rw [selected_factor_words_eq_record]
  unfold selectorPairWords selectorPairsOfRecord
  rw [List.filterMap_eq_flatMap_toList, List.flatMap_assoc]
  apply List.flatMap_congr
  intro i hi
  have h := List.mem_range.mp hi
  simp only [dite_eq_left h]
  by_cases hm : (⟨i, h⟩ : Fin width) ∈ answer <;> simp [hm]

/-- The rows have a common cap and occupy consecutive blocks. -/
def selectedFactorRows {Alphabet : Type*} {width N cap j : ℕ}
    (coefficients : Fin width → Alphabet → Fin (maskLength N cap) → StageField j) :
    ℕ → List (Fin width × Alphabet) → List (SelectorFactor N j)
  | _, [] => []
  | row, (p, a) :: tail =>
    ⟨row, cap, coefficients p a⟩ :: selectedFactorRows coefficients (row + maskLength N cap) tail

@[simp] theorem selected_factor_rows_length {Alphabet : Type*} {width N cap j row : ℕ}
    (coefficients : Fin width → Alphabet → Fin (maskLength N cap) → StageField j)
    (pairs : List (Fin width × Alphabet)) :
    (selectedFactorRows coefficients row pairs).length = pairs.length := by
  induction pairs generalizing row with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨p, a⟩ := head
    simp [selectedFactorRows, ih]

theorem selected_factor_rows_cap_sum {Alphabet : Type*} {width N cap j row : ℕ}
    (coefficients : Fin width → Alphabet → Fin (maskLength N cap) → StageField j)
    (pairs : List (Fin width × Alphabet)) :
    ((selectedFactorRows coefficients row pairs).map SelectorFactor.cap).sum = pairs.length * cap := by
  induction pairs generalizing row with
  | nil => simp [selectedFactorRows]
  | cons head tail ih =>
    obtain ⟨p, a⟩ := head
    simp only [selectedFactorRows, List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]
    exact Nat.add_comm _ _

/-- Evaluation follows the pair order and is independent of the storage addresses. -/
theorem selected_factor_rows_product {Alphabet : Type*} {width N cap j row : ℕ}
    (coefficients : Fin width → Alphabet → Fin (maskLength N cap) → StageField j)
    (pairs : List (Fin width × Alphabet)) (x : Fin N → F2) :
    selectorPrepProduct (selectedFactorRows coefficients row pairs) x =
      (pairs.map fun (p, a) => (⟨0, cap, coefficients p a⟩ : SelectorFactor N j).eval x).prod := by
  induction pairs generalizing row with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨p, a⟩ := head
    change (⟨row, cap, coefficients p a⟩ : SelectorFactor N j).eval x *
      selectorPrepProduct (selectedFactorRows coefficients (row + maskLength N cap) tail) x = _
    rw [ih]
    rfl

/-- The position, encoded letter, and destination slots of the row callback. -/
structure SelectedFactorRowSlots (r : ℕ) where
  position : Fin r
  letter : Fin r
  row : Fin r

/-- View of a callback's state after the three input registers have been loaded. -/
def SelectedFactorRowSlots.setInputs {r : ℕ} (slots : SelectedFactorRowSlots r) (x : Data r)
    (p a row : ℕ) : Data r :=
  (((x.set slots.row row).set slots.position p).set slots.letter a)

private def selectedReg (s : ℕ) (i : Fin 12) : Fin (s + 12) :=
  ⟨i.val, i.isLt.trans_le (Nat.le_add_left 12 s)⟩

@[simp] private theorem selectedReg_eq {s : ℕ} {i k : Fin 12} :
    selectedReg s i = selectedReg s k ↔ i = k := by
  constructor
  · intro h
    exact Fin.ext (congrArg (fun x : Fin (s + 12) => x.val) h)
  · exact congrArg _

private theorem selectedReg_outside {r s : ℕ} {bank : Fin r → Fin (s + 12)}
    (hbank : ∀ i, 12 ≤ (bank i).val) (i : Fin 12) (k : Fin r) :
    bank k ≠ selectedReg s i := by
  intro h
  have he : (bank k).val = i.val := congrArg Fin.val h
  exact (Nat.not_lt_of_le (hbank k)) (he.symm ▸ i.isLt)

private abbrev pairInput {s : ℕ} := selectedReg s 0
private abbrev countInput {s : ℕ} := selectedReg s 1
private abbrev rowInput {s : ℕ} := selectedReg s 2
private abbrev descInput {s : ℕ} := selectedReg s 3
private abbrev strideInput {s : ℕ} := selectedReg s 4
private abbrev capInput {s : ℕ} := selectedReg s 5
private abbrev pairPtr {s : ℕ} := selectedReg s 6
private abbrev rowPtr {s : ℕ} := selectedReg s 7
private abbrev descPtr {s : ℕ} := selectedReg s 8
private abbrev oneReg {s : ℕ} := selectedReg s 9
private abbrev stopPtr {s : ℕ} := selectedReg s 10
private abbrev addrReg {s : ℕ} := selectedReg s 11

private def selectedFactorRowsInit (s : ℕ) : Code Basis.standard (s + 12) :=
  .seq (.op (.const oneReg 1)) <|
  .seq (.op (.bin .add stopPtr countInput countInput)) <|
  .seq (.op (.bin .add stopPtr pairInput stopPtr)) <|
  .seq (.op (.copy pairPtr pairInput)) <|
  .seq (.op (.copy rowPtr rowInput)) (.op (.copy descPtr descInput))

private def selectedFactorRowsRead {r s : ℕ} (bank : Fin r → Fin (s + 12))
    (slots : SelectedFactorRowSlots r) : Code Basis.standard (s + 12) :=
  .seq (.op (.copy (bank slots.row) rowPtr)) <|
  .seq (.op (.bin .add addrReg pairPtr oneReg)) <|
  .seq (.op (.load (bank slots.position) pairPtr)) (.op (.load (bank slots.letter) addrReg))

private def selectedFactorRowsAdvance (s : ℕ) : Code Basis.standard (s + 12) :=
  .seq (.op (.bin .add descPtr descPtr oneReg)) <|
  .seq (.op (.bin .add pairPtr pairPtr oneReg)) <|
  .seq (.op (.bin .add pairPtr pairPtr oneReg)) (.op (.bin .add rowPtr rowPtr strideInput))

private def selectedFactorRowsWrite (s : ℕ) : Code Basis.standard (s + 12) :=
  .seq (.op (.store descPtr rowPtr)) <|
  .seq (.op (.bin .add descPtr descPtr oneReg)) <|
  .seq (.op (.store descPtr capInput)) (selectedFactorRowsAdvance s)

private def selectedFactorRowsStep {r s : ℕ} (call : Code Basis.standard r)
    (bank : Fin r → Fin (s + 12)) (slots : SelectedFactorRowSlots r) : Code Basis.standard (s + 12) :=
  .seq (selectedFactorRowsRead bank slots) <| .seq (call.rename bank) (selectedFactorRowsWrite s)

/-- Registers 0–5 supply the pair base, count, row base, descriptor base, row
stride and cap. The caller assigns the row callback a separate register bank. -/
def selectedFactorRowsCode {r s : ℕ} (call : Code Basis.standard r)
    (bank : Fin r → Fin (s + 12)) (slots : SelectedFactorRowSlots r) : Code Basis.standard (s + 12) :=
  .seq (selectedFactorRowsInit s) (.loop (.lt pairPtr stopPtr) (selectedFactorRowsStep call bank slots))

def selectedFactorRowsBudget (count cost : ℕ) : ℕ := count * (cost + 13) + 8

/-- Initial registers, address bounds, and separation for the four factor regions. -/
structure SelectedFactorRowsInput {s : ℕ} (W L count stride cap : ℕ)
    (regions : SelectorFactorRegions) (x : Data (s + 12)) : Prop where
  source : x.regs pairInput = regions.source
  count_eq : x.regs countInput = count
  row : x.regs rowInput = regions.rows
  descriptor : x.regs descInput = regions.descriptors
  stride_eq : x.regs strideInput = stride
  cap_eq : x.regs capInput = cap
  source_fit : Fits W (regions.source + 2 * count)
  rows_fit : Fits W (regions.rows + count * stride)
  descriptors_fit : Fits W (regions.descriptors + 2 * count)
  source_bound : regions.source + 2 * count ≤ L
  rows_bound : regions.rows + count * stride ≤ L
  descriptors_bound : regions.descriptors + 2 * count ≤ L
  rows_source : DisjointWords regions.rows (count * stride) regions.source (2 * count)
  descriptors_source : DisjointWords regions.descriptors (2 * count) regions.source (2 * count)
  descriptors_rows : DisjointWords regions.descriptors (2 * count) regions.rows (count * stride)
  scratch_source : DisjointWords regions.scratch regions.scratchWords regions.source (2 * count)
  scratch_rows : DisjointWords regions.scratch regions.scratchWords regions.rows (count * stride)
  scratch_descriptors : DisjointWords regions.scratch regions.scratchWords regions.descriptors (2 * count)

/-- The prepared callback writes one coefficient row and may update its scratch
region. Its preparation remains valid after the factor loop stores descriptors. -/
structure SelectedFactorRowCall {Alphabet : Type*} {r width N cap j : ℕ}
    (W L cost count : ℕ) (regions : SelectorFactorRegions) (call : Code Basis.standard r)
    (slots : SelectedFactorRowSlots r) (letterWord : Alphabet → ℕ)
    (coefficients : Fin width → Alphabet → Fin (maskLength N cap) → StageField j)
    (ready : Data r → Prop) : Prop where
  exec : ∀ (x : Data r) (p : Fin width) (a : Alphabet) (row : ℕ), ready x →
    regions.rows ≤ row → row + maskLength N cap ≤ regions.rows + count * maskLength N cap →
    Fits W (row + maskLength N cap) → row + maskLength N cap ≤ L →
    ∃ y, ExecBounded W L call (slots.setInputs x p.val (letterWord a) row) y cost ∧ ready y ∧
      SelectorFactorsAt ([⟨row, cap, coefficients p a⟩] : List (SelectorFactor N j)) y.mem ∧
      ∀ addr, OutsideWords row (maskLength N cap) addr →
        OutsideWords regions.scratch regions.scratchWords addr → y.mem addr = x.mem addr
  store_descriptors : ∀ x y, ready x → y.regs = x.regs →
    FrameWords x y regions.descriptors (2 * count) → ready y

private structure FactorCursors {s : ℕ} (stride cap pair row desc stop : ℕ)
    (x : Data (s + 12)) : Prop where
  stride_eq : x.regs strideInput = stride
  cap_eq : x.regs capInput = cap
  pair_eq : x.regs pairPtr = pair
  row_eq : x.regs rowPtr = row
  desc_eq : x.regs descPtr = desc
  one_eq : x.regs oneReg = 1
  stop_eq : x.regs stopPtr = stop

private theorem selectedFactorRowsInit_exec {r s W L pair count row desc stride cap : ℕ}
    {bank : Fin r → Fin (s + 12)} {x : Data (s + 12)}
    (hbank : ∀ i, 12 ≤ (bank i).val) (hW : 0 < W)
    (hp : x.regs pairInput = pair) (hc : x.regs countInput = count)
    (hr : x.regs rowInput = row) (hd : x.regs descInput = desc)
    (hs : x.regs strideInput = stride) (hcap : x.regs capInput = cap)
    (hFit : Fits W (pair + 2 * count)) :
    ∃ y, ExecBounded W L (selectedFactorRowsInit s) x y 6 ∧
      FactorCursors stride cap pair row desc (pair + 2 * count) y ∧
      y.comap bank = x.comap bank := by
  have hone := fits_one hW.ne'
  have hcount : Fits W (count + count) := hFit.of_le (by omega)
  have hstop : Fits W (pair + (count + count)) := hFit.of_le (by omega)
  let y := ((((((x.set oneReg 1).set stopPtr (count + count)).set
    stopPtr (pair + (count + count))).set pairPtr pair).set rowPtr row).set descPtr desc)
  have hy : ExecWithin W (selectedFactorRowsInit s) x y 6 := by
    unfold selectedFactorRowsInit
    wram_exec [y, hp, hc, hr, hd, hone, hcount, hstop]
  refine ⟨y, ExecBounded.of_execWithin_regOnly
    (by simp [selectedFactorRowsInit, IsRegOnlyCode, IsRegOnlyOp, Op.bin]) hy, ?_, ?_⟩
  · exact ⟨by simpa [y, Data.set_regs] using hs, by simpa [y, Data.set_regs] using hcap,
      by simp [y, Data.set_regs], by simp [y, Data.set_regs], by simp [y, Data.set_regs],
      by simp [y, Data.set_regs], by simp [y, Data.set_regs, two_mul]⟩
  · simp only [y, Data.comap_set_of_forall_ne _ _ _ (selectedReg_outside hbank _)]

private theorem selectedFactorRowsRead_exec {r s W L stride cap pair row desc stop p a : ℕ}
    {bank : Fin r → Fin (s + 12)} (slots : SelectedFactorRowSlots r) {x : Data (s + 12)}
    (hinj : bank.Injective) (hbank : ∀ i, 12 ≤ (bank i).val)
    (h : FactorCursors stride cap pair row desc stop x) (hfit : Fits W (pair + 1))
    (hL : pair + 2 ≤ L) (hp : x.mem pair = p) (ha : x.mem (pair + 1) = a) :
    ∃ y, ExecBounded W L (selectedFactorRowsRead bank slots) x y 4 ∧
      FactorCursors stride cap pair row desc stop y ∧
      y.comap bank = slots.setInputs (x.comap bank) p a row := by
  let u := x.set (bank slots.row) row
  let v := u.set addrReg (pair + 1)
  let b := v.set (bank slots.position) p
  let y := b.set (bank slots.letter) a
  have hu : ExecBounded (B := Basis.standard) W L (.op (.copy (bank slots.row) rowPtr)) x u 1 := by
    simpa only [u, h.row_eq] using (ExecBounded.copy (w := W) (L := L) (x := x)
      (d := bank slots.row) (s := rowPtr))
  have huv : ExecWithin W (.op (.bin .add addrReg pairPtr oneReg)) u v 1 := by
    have hpair : u.regs pairPtr = pair := by
      simpa [u, Data.set_regs, (selectedReg_outside hbank 6 slots.row).symm] using h.pair_eq
    have hone : u.regs oneReg = 1 := by
      simpa [u, Data.set_regs, (selectedReg_outside hbank 9 slots.row).symm] using h.one_eq
    wram_exec [v, hpair, hone, hfit]
  have hvPair : v.regs pairPtr = pair := by
    simpa [v, u, Data.set_regs, (selectedReg_outside hbank 6 slots.row).symm] using h.pair_eq
  have hbAddr : b.regs addrReg = pair + 1 := by
    simp [b, v, Data.set_regs, (selectedReg_outside hbank 11 slots.position).symm]
  have hb : ExecBounded (B := Basis.standard) W L (.op (.load (bank slots.position) pairPtr)) v b 1 := by
    have he := ExecBounded.load (B := Basis.standard) (w := W) (L := L) (x := v)
      (a := pairPtr) (d := bank slots.position) (by rw [hvPair]; omega)
    simpa only [b, v, u, hvPair, Data.set_mem_apply, hp] using he
  have hy : ExecBounded (B := Basis.standard) W L (.op (.load (bank slots.letter) addrReg)) b y 1 := by
    have he := ExecBounded.load (B := Basis.standard) (w := W) (L := L) (x := b)
      (a := addrReg) (d := bank slots.letter) (by rw [hbAddr]; omega)
    simpa only [y, b, v, u, hbAddr, Data.set_mem_apply, ha] using he
  refine ⟨y, hu.seq ((ExecBounded.of_execWithin_regOnly (by trivial) huv).seq (hb.seq hy)), ?_, ?_⟩
  · have houter (i : Fin 12) (hi : i ≠ 11) : y.regs (selectedReg s i) = x.regs (selectedReg s i) := by
      simp [y, b, v, u, Data.set_regs, hi, (selectedReg_outside hbank i _).symm]
    exact ⟨(houter 4 (by decide)).trans h.stride_eq, (houter 5 (by decide)).trans h.cap_eq,
      (houter 6 (by decide)).trans h.pair_eq, (houter 7 (by decide)).trans h.row_eq,
      (houter 8 (by decide)).trans h.desc_eq, (houter 9 (by decide)).trans h.one_eq,
      (houter 10 (by decide)).trans h.stop_eq⟩
  · simp only [y, b, v, u, SelectedFactorRowSlots.setInputs, Data.comap_set hinj,
      Data.comap_set_of_forall_ne _ _ _ (selectedReg_outside hbank 11)]

private theorem selectedFactorRowsWrite_exec {r s W L stride cap pair row desc stop : ℕ}
    {bank : Fin r → Fin (s + 12)} {x : Data (s + 12)}
    (hbank : ∀ i, 12 ≤ (bank i).val) (h : FactorCursors stride cap pair row desc stop x)
    (hPair : Fits W (pair + 2)) (hRow : Fits W (row + stride)) (hDesc : Fits W (desc + 2))
    (hL : desc + 2 ≤ L) :
    ∃ y, ExecBounded W L (selectedFactorRowsWrite s) x y 7 ∧
      FactorCursors stride cap (pair + 2) (row + stride) (desc + 2) stop y ∧
      Block.HoldsList desc [row, cap] y.mem ∧ FrameWords x y desc 2 ∧
      (y.comap bank).regs = (x.comap bank).regs := by
  let v := x.write desc row
  let w := v.set descPtr (desc + 1)
  let b := w.write (desc + 1) cap
  let y := ((((b.set descPtr (desc + 2)).set pairPtr (pair + 1)).set
    pairPtr (pair + 2)).set rowPtr (row + stride))
  have hv : ExecBounded (B := Basis.standard) W L (.op (.store descPtr rowPtr)) x v 1 := by
    have he := ExecBounded.store (B := Basis.standard) (w := W) (L := L) (x := x)
      (a := descPtr) (s := rowPtr) (by rw [h.desc_eq]; omega)
    simpa only [v, h.desc_eq, h.row_eq] using he
  have hfDesc : Fits W (desc + 1) := hDesc.of_le (by omega)
  have hfPair : Fits W (pair + 1) := hPair.of_le (by omega)
  have hw : ExecBounded W L (.op (.bin .add descPtr descPtr oneReg)) v w 1 := by
    have hvDesc : v.regs descPtr = desc := h.desc_eq
    have hvOne : v.regs oneReg = 1 := h.one_eq
    refine ExecBounded.of_execWithin_regOnly (by trivial) ?_
    wram_exec [w, hvDesc, hvOne, hfDesc]
  have hwDesc : w.regs descPtr = desc + 1 := Data.set_regs_self _ _ _
  have hwCap : w.regs capInput = cap := by simpa [w, v, Data.set_regs, Data.write_regs] using h.cap_eq
  have hb : ExecBounded (B := Basis.standard) W L (.op (.store descPtr capInput)) w b 1 := by
    have he := ExecBounded.store (B := Basis.standard) (w := W) (L := L) (x := w)
      (a := descPtr) (s := capInput) (by rw [hwDesc]; omega)
    simpa only [b, hwDesc, hwCap] using he
  have hy : ExecWithin W (selectedFactorRowsAdvance s) b y 4 := by
    have hbPair : b.regs pairPtr = pair := by simpa [b, w, v, Data.set_regs, Data.write_regs] using h.pair_eq
    have hbRow : b.regs rowPtr = row := by simpa [b, w, v, Data.set_regs, Data.write_regs] using h.row_eq
    have hbDesc : b.regs descPtr = desc + 1 := hwDesc
    have hbOne : b.regs oneReg = 1 := by simpa [b, w, v, Data.set_regs, Data.write_regs] using h.one_eq
    have hbStride : b.regs strideInput = stride := by
      simpa [b, w, v, Data.set_regs, Data.write_regs] using h.stride_eq
    unfold selectedFactorRowsAdvance
    wram_exec [y, hbPair, hbRow, hbDesc, hbOne, hbStride, hPair, hfPair, hRow, hDesc]
  refine ⟨y, hv.seq (hw.seq (hb.seq (ExecBounded.of_execWithin_regOnly
    (by simp [selectedFactorRowsAdvance, IsRegOnlyCode, IsRegOnlyOp, Op.bin]) hy))), ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [y, b, w, v, Data.set_regs, Data.write_regs, h.stride_eq, h.cap_eq, h.one_eq, h.stop_eq]
  · apply Block.holdsList_cons_iff.mpr
    refine ⟨?_, Block.holdsList_cons_iff.mpr ⟨?_, Block.holdsList_nil _ _⟩⟩
    · change b.mem desc = row
      simp [b, w, v, Data.write]
    · exact Data.write_mem_self _ _ _
  · intro addr hout
    have h0 : addr ≠ desc := by unfold OutsideWords at hout; omega
    have h1 : addr ≠ desc + 1 := by unfold OutsideWords at hout; omega
    change b.mem addr = x.mem addr
    simp [b, w, v, Data.write, h0, h1]
  · funext i
    change y.regs (bank i) = x.regs (bank i)
    simp [y, b, w, v, Data.set_regs, Data.write_regs, selectedReg_outside hbank _ i]

private theorem outside_subrange {base span subBase subSpan addr : ℕ}
    (hbase : base ≤ subBase) (hspan : subBase + subSpan ≤ base + span)
    (h : OutsideWords base span addr) : OutsideWords subBase subSpan addr := by
  unfold OutsideWords at *
  omega

private theorem outside_of_separation {base span other otherSpan addr : ℕ}
    (h : DisjointWords base span other otherSpan) (hlo : other ≤ addr)
    (hhi : addr < other + otherSpan) : OutsideWords base span addr := by
  unfold DisjointWords OutsideWords at *
  omega

private theorem selectedFactorRowsStep_exec {Alphabet : Type*} {r s W L width N cap j cost count : ℕ}
    {regions : SelectorFactorRegions} {call : Code Basis.standard r} {bank : Fin r → Fin (s + 12)}
    {slots : SelectedFactorRowSlots r} {letterWord : Alphabet → ℕ}
    {coefficients : Fin width → Alphabet → Fin (maskLength N cap) → StageField j}
    {ready : Data r → Prop}
    (rowCall : SelectedFactorRowCall W L cost count regions call slots letterWord coefficients ready)
    (hinj : bank.Injective) (hbank : ∀ i, 12 ≤ (bank i).val)
    (p : Fin width) (a : Alphabet) {pair row desc stop : ℕ} {x : Data (s + 12)}
    (hc : FactorCursors (maskLength N cap) cap pair row desc stop x)
    (hReady : ready (x.comap bank))
    (hPairFit : Fits W (pair + 2)) (hRowFit : Fits W (row + maskLength N cap))
    (hDescFit : Fits W (desc + 2))
    (hPairL : pair + 2 ≤ L) (hRowL : row + maskLength N cap ≤ L) (hDescL : desc + 2 ≤ L)
    (hRowLo : regions.rows ≤ row) (hRowHi : row + maskLength N cap ≤ regions.rows + count * maskLength N cap)
    (hDescLo : regions.descriptors ≤ desc) (hDescHi : desc + 2 ≤ regions.descriptors + 2 * count)
    (hSep : DisjointWords regions.descriptors (2 * count) regions.rows (count * maskLength N cap))
    (hWords : Block.HoldsList pair [p.val, letterWord a] x.mem) :
    ∃ y, ExecBounded W L (selectedFactorRowsStep call bank slots) x y (cost + 11) ∧
      FactorCursors (maskLength N cap) cap (pair + 2) (row + maskLength N cap) (desc + 2) stop y ∧
      ready (y.comap bank) ∧
      SelectorFactorsAt ([⟨row, cap, coefficients p a⟩] : List (SelectorFactor N j)) y.mem ∧
      Block.HoldsList desc [row, cap] y.mem ∧
      ∀ addr, OutsideWords row (maskLength N cap) addr → OutsideWords desc 2 addr →
        OutsideWords regions.scratch regions.scratchWords addr → y.mem addr = x.mem addr := by
  obtain ⟨u, hu, huC, huBank⟩ := selectedFactorRowsRead_exec slots hinj hbank hc
    (hPairFit.of_le (by omega)) hPairL
    (by simpa using hWords.get 0 (by simp)) (by simpa using hWords.get 1 (by simp))
  have hcall := rowCall.exec (x.comap bank) p a row hReady hRowLo hRowHi hRowFit hRowL
  rw [← huBank] at hcall
  obtain ⟨v, hv, ⟨hvReady, hvRow, hvFrame⟩, hvRegs⟩ := execBounded_rename_post hinj hcall
  have hvC : FactorCursors (maskLength N cap) cap pair row desc stop v :=
    ⟨(hvRegs _ (selectedReg_outside hbank 4)).trans huC.stride_eq,
      (hvRegs _ (selectedReg_outside hbank 5)).trans huC.cap_eq,
      (hvRegs _ (selectedReg_outside hbank 6)).trans huC.pair_eq,
      (hvRegs _ (selectedReg_outside hbank 7)).trans huC.row_eq,
      (hvRegs _ (selectedReg_outside hbank 8)).trans huC.desc_eq,
      (hvRegs _ (selectedReg_outside hbank 9)).trans huC.one_eq,
      (hvRegs _ (selectedReg_outside hbank 10)).trans huC.stop_eq⟩
  obtain ⟨y, hy, hyC, hyDesc, hyFrame, hyRegs⟩ :=
    selectedFactorRowsWrite_exec hbank hvC hPairFit hRowFit hDescFit hDescL
  have hyReady : ready (y.comap bank) := rowCall.store_descriptors _ _ hvReady hyRegs
    (fun addr hout => hyFrame addr (outside_subrange hDescLo hDescHi hout))
  refine ⟨y, (hu.seq (hv.seq hy)).mono (by omega), hyC, hyReady, ?_, hyDesc, ?_⟩
  · intro f hf i
    simp only [List.mem_singleton] at hf
    subst f
    have hi := i.isLt
    change i.val < maskLength N cap at hi
    have hout := outside_of_separation hSep
      (show regions.rows ≤ row + i.val by omega) (show row + i.val < regions.rows + count * maskLength N cap by omega)
    exact (hyFrame _ (outside_subrange hDescLo hDescHi hout)).trans
      (hvRow _ (List.mem_singleton_self _) i)
  · intro addr hrow hdesc hscratch
    exact (hyFrame addr hdesc).trans (hvFrame addr hrow hscratch)

private theorem selectedFactorRowsLoop_exec {Alphabet : Type*} {r s W L width N cap j cost count : ℕ}
    {regions : SelectorFactorRegions} {call : Code Basis.standard r} {bank : Fin r → Fin (s + 12)}
    {slots : SelectedFactorRowSlots r} {letterWord : Alphabet → ℕ}
    {coefficients : Fin width → Alphabet → Fin (maskLength N cap) → StageField j}
    {ready : Data r → Prop} {initial : Data (s + 12)}
    (rowCall : SelectedFactorRowCall W L cost count regions call slots letterWord coefficients ready)
    (hinj : bank.Injective) (hbank : ∀ i, 12 ≤ (bank i).val)
    (bounds : SelectedFactorRowsInput W L count (maskLength N cap) cap regions initial)
    (pairs : List (Fin width × Alphabet)) {pair row desc : ℕ} {x : Data (s + 12)}
    (hc : FactorCursors (maskLength N cap) cap pair row desc (pair + 2 * pairs.length) x)
    (hPairLo : regions.source ≤ pair) (hRowLo : regions.rows ≤ row) (hDescLo : regions.descriptors ≤ desc)
    (hPairEnd : pair + 2 * pairs.length = regions.source + 2 * count)
    (hRowEnd : row + pairs.length * maskLength N cap = regions.rows + count * maskLength N cap)
    (hDescEnd : desc + 2 * pairs.length = regions.descriptors + 2 * count)
    (hWords : Block.HoldsList pair (selectorPairWords letterWord pairs) x.mem)
    (hReady : ready (x.comap bank)) :
    let factors := selectedFactorRows coefficients row pairs
    ∃ y, ExecBounded W L (.loop (.lt pairPtr stopPtr) (selectedFactorRowsStep call bank slots)) x y
      (pairs.length * (cost + 13) + 2) ∧ ready (y.comap bank) ∧
      SelectorFactorsAt factors y.mem ∧ Block.HoldsList desc (selectorFactorWords factors) y.mem ∧
      ∀ addr, OutsideWords row (pairs.length * maskLength N cap) addr → OutsideWords desc (2 * pairs.length) addr →
        OutsideWords regions.scratch regions.scratchWords addr → y.mem addr = x.mem addr := by
  induction pairs generalizing pair row desc x with
  | nil =>
    have hstop : ¬ (Cond.lt pairPtr stopPtr).Holds x := by simp [Cond.holds_lt, hc.pair_eq, hc.stop_eq]
    refine ⟨x, ?_, hReady, ?_, Block.holdsList_nil _ _, fun _ _ _ _ => rfl⟩
    · simpa using (ExecBounded.loop_exit (w := W) (L := L) (body := selectedFactorRowsStep call bank slots) hstop)
    · simp [selectedFactorRows, SelectorFactorsAt]
  | cons head tail ih =>
    obtain ⟨p, a⟩ := head
    let stride := maskLength N cap
    let nextPair := pair + 2
    let nextRow := row + stride
    let nextDesc := desc + 2
    have hpEnd : nextPair + 2 * tail.length = pair + 2 * ((p, a) :: tail).length := by
      simp only [nextPair, List.length_cons]
      omega
    have hrEnd : nextRow + tail.length * stride = row + ((p, a) :: tail).length * stride := by
      simp only [nextRow, List.length_cons, Nat.succ_mul]
      omega
    have hdEnd : nextDesc + 2 * tail.length = desc + 2 * ((p, a) :: tail).length := by
      simp only [nextDesc, List.length_cons]
      omega
    have hpStep : nextPair ≤ pair + 2 * ((p, a) :: tail).length := by rw [← hpEnd]; omega
    have hrStep : nextRow ≤ row + ((p, a) :: tail).length * stride := by rw [← hrEnd]; omega
    have hdStep : nextDesc ≤ desc + 2 * ((p, a) :: tail).length := by rw [← hdEnd]; omega
    have hpLimit := hpStep.trans hPairEnd.le
    have hrLimit := hrStep.trans hRowEnd.le
    have hdLimit := hdStep.trans hDescEnd.le
    have hactive : (Cond.lt pairPtr stopPtr).Holds x := by
      rw [Cond.holds_lt, hc.pair_eq, hc.stop_eq, ← hpEnd]
      dsimp only [nextPair]
      omega
    have hPieces : Block.HoldsList pair [p.val, letterWord a] x.mem ∧
        Block.HoldsList nextPair (selectorPairWords letterWord tail) x.mem :=
      Block.holdsList_append_iff.mp hWords
    obtain ⟨u, hu, huC, huReady, huRow, huDesc, huFrame⟩ := selectedFactorRowsStep_exec
      rowCall hinj hbank p a hc hReady
      (bounds.source_fit.of_le hpLimit) (bounds.rows_fit.of_le hrLimit) (bounds.descriptors_fit.of_le hdLimit)
      (hpLimit.trans bounds.source_bound) (hrLimit.trans bounds.rows_bound)
      (hdLimit.trans bounds.descriptors_bound) hRowLo hrLimit hDescLo hdLimit bounds.descriptors_rows hPieces.1
    have hPairBase : pair ≤ nextPair := Nat.le_add_right _ _
    have hRowBase : row ≤ nextRow := Nat.le_add_right _ _
    have hDescBase : desc ≤ nextDesc := Nat.le_add_right _ _
    have hWords' : Block.HoldsList nextPair (selectorPairWords letterWord tail) u.mem := by
      apply hPieces.2.frame
      intro addr hl hh
      have hl' := (hPairLo.trans hPairBase).trans hl
      rw [selector_pair_words_length, hpEnd, hPairEnd] at hh
      exact huFrame addr
        (outside_subrange hRowLo hrLimit (outside_of_separation bounds.rows_source hl' hh))
        (outside_subrange hDescLo hdLimit (outside_of_separation bounds.descriptors_source hl' hh))
        (outside_of_separation bounds.scratch_source hl' hh)
    have huC' : FactorCursors stride cap nextPair nextRow nextDesc (nextPair + 2 * tail.length) u := by
      rwa [hpEnd]
    obtain ⟨y, hy, hyReady, hyRows, hyDesc, hyFrame⟩ := ih huC'
      (hPairLo.trans hPairBase) (hRowLo.trans hRowBase) (hDescLo.trans hDescBase)
      (hpEnd.trans hPairEnd) (hrEnd.trans hRowEnd) (hdEnd.trans hDescEnd) hWords' huReady
    let f : SelectorFactor N j := ⟨row, cap, coefficients p a⟩
    refine ⟨y, (ExecBounded.loop_iter hactive hu hy).mono ?_, hyReady, ?_, ?_, ?_⟩
    · simp only [List.length_cons, Nat.succ_mul]
      omega
    · intro g hg i
      change g ∈ f :: selectedFactorRows coefficients nextRow tail at hg
      rcases List.mem_cons.mp hg with hgf | hgtail
      · subst g
        have hi := i.isLt
        change i.val < stride at hi
        change y.mem (row + i.val) = stageWord j (f.coefficients i)
        have hlo : regions.rows ≤ row + i.val := by omega
        have hhi : row + i.val < regions.rows + count * stride :=
          (Nat.add_lt_add_left hi _).trans_le hrLimit
        have hoRow : OutsideWords nextRow (tail.length * stride) (row + i.val) :=
          Or.inl (Nat.add_lt_add_left hi _)
        have hoDesc : OutsideWords nextDesc (2 * tail.length) (row + i.val) :=
          outside_subrange (hDescLo.trans hDescBase) (hdEnd.trans hDescEnd).le
            (outside_of_separation bounds.descriptors_rows hlo hhi)
        have hoScratch := outside_of_separation bounds.scratch_rows hlo hhi
        exact (hyFrame _ hoRow hoDesc hoScratch).trans (huRow _ (List.mem_singleton_self _) i)
      · exact hyRows g hgtail i
    · change Block.HoldsList desc ([row, cap] ++ selectorFactorWords (selectedFactorRows coefficients nextRow tail)) y.mem
      have hh : Block.HoldsList desc [row, cap] y.mem := by
        apply huDesc.frame
        intro addr hl hh
        change addr < desc + 2 at hh
        have hlo := hDescLo.trans hl
        have hhi := hh.trans_le hdLimit
        have hoRow : OutsideWords nextRow (tail.length * stride) addr :=
          outside_subrange (hRowLo.trans hRowBase) (hrEnd.trans hRowEnd).le
            (outside_of_separation (Or.symm bounds.descriptors_rows) hlo hhi)
        exact hyFrame addr hoRow (Or.inl hh) (outside_of_separation bounds.scratch_descriptors hlo hhi)
      exact hh.append hyDesc
    · intro addr hr hd hs
      exact (hyFrame addr (outside_subrange hRowBase hrEnd.le hr)
        (outside_subrange hDescBase hdEnd.le hd) hs).trans
        (huFrame addr (outside_subrange le_rfl hrStep hr) (outside_subrange le_rfl hdStep hd) hs)

private theorem selectedFactorRows_preserves {r s : ℕ} (call : Code Basis.standard r)
    (bank : Fin r → Fin (s + 12)) (slots : SelectedFactorRowSlots r) (q : Fin (s + 12))
    (hq : q.val < 6 ∨ 12 ≤ q.val) (hb : ∀ i, bank i ≠ q) :
    (selectedFactorRowsCode call bank slots).Preserves q := by
  have hreg (i : Fin 12) (hi : 6 ≤ i.val) : selectedReg s i ≠ q := by
    intro h
    have hv : i.val = q.val := congrArg Fin.val h
    have hlt := i.isLt
    omega
  have hcall := Code.preserves_rename_of_forall_ne call bank q hb
  simp [selectedFactorRowsCode, selectedFactorRowsInit, selectedFactorRowsStep, selectedFactorRowsRead,
    selectedFactorRowsWrite, selectedFactorRowsAdvance, Code.Preserves, Op.dest, Op.bin, hcall, hb,
    hreg 6 (by decide), hreg 7 (by decide), hreg 8 (by decide), hreg 9 (by decide),
    hreg 10 (by decide), hreg 11 (by decide)]

/-- Run the row callback on each prepared pair. The emitted factors and their
descriptors follow pair order, and the callback's preparation is preserved. -/
theorem selected_factor_rows_execBounded {Alphabet : Type*} {r s W L width N cap j cost : ℕ}
    {regions : SelectorFactorRegions} {call : Code Basis.standard r} {bank : Fin r → Fin (s + 12)}
    {slots : SelectedFactorRowSlots r} {letterWord : Alphabet → ℕ}
    {coefficients : Fin width → Alphabet → Fin (maskLength N cap) → StageField j}
    {ready : Data r → Prop} {x : Data (s + 12)}
    (pairs : List (Fin width × Alphabet))
    (rowCall : SelectedFactorRowCall W L cost pairs.length regions call slots letterWord coefficients ready)
    (hinj : bank.Injective) (hbank : ∀ i, 12 ≤ (bank i).val) (hW : 0 < W)
    (bounds : SelectedFactorRowsInput W L pairs.length (maskLength N cap) cap regions x)
    (hWords : Block.HoldsList regions.source (selectorPairWords letterWord pairs) x.mem)
    (hReady : ready (x.comap bank)) :
    let factors := selectedFactorRows coefficients regions.rows pairs
    ∃ y, ExecBounded W L (selectedFactorRowsCode call bank slots) x y
        (selectedFactorRowsBudget pairs.length cost) ∧ ready (y.comap bank) ∧
      SelectorFactorsAt factors y.mem ∧ Block.HoldsList regions.descriptors (selectorFactorWords factors) y.mem ∧
      (∀ q : Fin (s + 12), (q.val < 6 ∨ 12 ≤ q.val) → (∀ i, bank i ≠ q) → y.regs q = x.regs q) ∧
      ∀ addr, OutsideWords regions.rows (pairs.length * maskLength N cap) addr →
        OutsideWords regions.descriptors (2 * pairs.length) addr →
        OutsideWords regions.scratch regions.scratchWords addr → y.mem addr = x.mem addr := by
  obtain ⟨u, hu, huC, huBank⟩ := selectedFactorRowsInit_exec hbank hW bounds.source bounds.count_eq
    bounds.row bounds.descriptor bounds.stride_eq bounds.cap_eq bounds.source_fit
  have huMem : u.mem = x.mem := congrArg (fun d : Data r => d.mem) huBank
  obtain ⟨y, hy, hyReady, hyRows, hyDesc, hyFrame⟩ :=
    selectedFactorRowsLoop_exec rowCall hinj hbank bounds pairs huC le_rfl le_rfl le_rfl rfl rfl rfl
      (by rwa [huMem]) (huBank ▸ hReady)
  have hRun : ExecBounded W L (selectedFactorRowsCode call bank slots) x y
      (selectedFactorRowsBudget pairs.length cost) :=
    (hu.seq hy).mono (by unfold selectedFactorRowsBudget; omega)
  exact ⟨y, hRun, hyReady, hyRows, hyDesc,
    fun q hq hb => hRun.regs_eq (selectedFactorRows_preserves call bank slots q hq hb),
    fun addr hr hd hs => (hyFrame addr hr hd hs).trans (congrFun huMem addr)⟩

end DesignPIR.Lib.TreeServers
