import DesignPIR.Lib.TreeServers.CanonicalSelectorTermSetup

/-! Matching terms with a widened unit evaluator and the canonical selector workspace. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM Finset RamKit Summaries SummariesAlt Tables TreeClient TreeServers

/-- The writer and matching term use separate banks, with the mask-row base
and row stride supplied by the factor setup. -/
structure DirectMatchingTermBanks (unitRegs size : ℕ) where
  writer : Fin 56 → Fin size
  term : Fin (unitRegs + 82) → Fin size
  masks : Fin size
  stride : Fin size

/-- Placement needed to preserve the caller and the matching-term arguments. -/
structure DirectMatchingTermPlacement {u s : ℕ} (banks : DirectMatchingTermBanks u s) : Prop where
  writer : banks.writer.Injective
  term : banks.term.Injective
  writer_term : ∀ i k, banks.writer i ≠ banks.term k
  mask_writer : ∀ i, banks.masks ≠ banks.writer i
  mask_term : ∀ i, banks.masks ≠ banks.term i
  stride_writer : ∀ i, banks.stride ≠ banks.writer i
  stride_term : ∀ i, banks.stride ≠ banks.term i

/-- Keep the canonical factor's outer slots while extending its unit bank to
the width of the direct entry program. -/
def directCanonicalMatchingTermBanks (u : ℕ) : DirectMatchingTermBanks u (u + 216) where
  writer i := ⟨78 + i.val, by have := i.isLt; omega⟩
  term i := ⟨134 + i.val, by have := i.isLt; omega⟩
  masks := ⟨20, by omega⟩
  stride := ⟨3, by omega⟩

theorem direct_canonical_matching_term_placement (u : ℕ) :
    DirectMatchingTermPlacement (directCanonicalMatchingTermBanks u) := by
  constructor
  · intro i k h
    apply Fin.ext
    have hval := congrArg Fin.val h
    change 78 + i.val = 78 + k.val at hval
    omega
  · intro i k h
    apply Fin.ext
    have hval := congrArg Fin.val h
    change 134 + i.val = 134 + k.val at hval
    omega
  · intro i k h
    have hval := congrArg Fin.val h
    change 78 + i.val = 134 + k.val at hval
    have := i.isLt
    omega
  · intro i h
    have hval := congrArg Fin.val h
    change 20 = 78 + i.val at hval
    omega
  · intro i h
    have hval := congrArg Fin.val h
    change 20 = 134 + i.val at hval
    omega
  · intro i h
    have hval := congrArg Fin.val h
    change 3 = 78 + i.val at hval
    omega
  · intro i h
    have hval := congrArg Fin.val h
    change 3 = 134 + i.val at hval
    omega

/-- The unit evaluator is inside the linear-factor bank of the term. -/
abbrev directMatchingTermUnitBank {u s : ℕ} (banks : DirectMatchingTermBanks u s) : Fin u → Fin s :=
  banks.term ∘ selectorTermSetupCoreBank u ∘ selectorTermUnitBank u

/-- Select a runtime mask row, run the widened unit calls, and form the term product. -/
def directMatchingTermCode {u s : ℕ} (banks : DirectMatchingTermBanks u s)
    (unit : Code Basis.standard u) (slots : SummaryUnitSlots u) (mask : Fin u) : Code Basis.standard s :=
  selectorMatchingTermCallCode banks.writer banks.term banks.masks banks.stride unit slots mask

/-- Persistent term operands and the widened unit's state, at the point where
the writer begins a matching-term call. -/
structure DirectMatchingTermReady {u s : ℕ} (banks : DirectMatchingTermBanks u s)
    (base stride level j N maskBase : ℕ) (answer : Finset (Fin (lagrangeWidth j)))
    (unitReady : Data u → Prop) (x : Data s) : Prop where
  inputs : ∀ i, x.regs (banks.term (selectorTermSetupInputBank u i)) =
    canonicalSelectorTermInputValues base stride level j N i
  mask_base : x.regs banks.masks = maskBase
  mask_stride : x.regs banks.stride = 2 ^ j
  mask_words : Block.HoldsList maskBase (terminalTermMaskWords j answer) x.mem
  identity : x.mem (canonicalSelectorTermWorkspace base stride level).one = stageWord j 1
  unit : unitReady (x.comap (directMatchingTermUnitBank banks))

/-- The writer pass preserves the matching-term arguments when its output
lies outside the masks, identity and unit's retained memory. -/
theorem direct_matching_term_stable {u s base stride level j N maskBase out : ℕ}
    {banks : DirectMatchingTermBanks u s} {answer : Finset (Fin (lagrangeWidth j))}
    {unitReady : Data u → Prop} {keep : Data s → Prop}
    (place : DirectMatchingTermPlacement banks) (tower : Legacy.Statements.lem_tower)
    (hMasks : DisjointWords out (maskLength N (2 ^ j)) maskBase
      (terminalMatchingTermCount j answer * 2 ^ j))
    (hOne : OutsideWords out (maskLength N (2 ^ j))
      (canonicalSelectorTermWorkspace base stride level).one)
    (hUnit : ∀ (x y : Data u), unitReady x → y.regs = x.regs →
      FrameWords x y out (maskLength N (2 ^ j)) → unitReady y)
    (hKeep : WideSelectorPreparedStable banks.writer out (maskLength N (2 ^ j)) keep) :
    WideSelectorPreparedStable banks.writer out (maskLength N (2 ^ j))
      (fun x => DirectMatchingTermReady banks base stride level j N maskBase answer unitReady x ∧ keep x) := by
  intro x y hm hr hx
  refine ⟨⟨fun i => (hr _ fun k => place.writer_term k _).trans (hx.1.inputs i),
    (hr _ fun k => (place.mask_writer k).symm).trans hx.1.mask_base,
    (hr _ fun k => (place.stride_writer k).symm).trans hx.1.mask_stride, hx.1.mask_words.frame ?_,
    (hm _ hOne).trans hx.1.identity, ?_⟩, hKeep x y hm hr hx.2⟩
  · intro a hlo hhi
    have hLen : (terminalTermMaskWords j answer).length = terminalMatchingTermCount j answer * 2 ^ j :=
      terminal_term_mask_words_length tower answer
    exact hm _ (hMasks.elim (fun h => .inr (h.trans hlo))
      (fun h => .inl ((hLen ▸ hhi).trans_le h)))
  · exact hUnit _ _ hx.1.unit (funext fun i => hr _ (fun k => place.writer_term k _)) hm

private theorem direct_matching_term_unit_ne_source (u : ℕ) (i : Fin u) :
    selectorTermSetupCoreBank u (selectorTermUnitBank u i) ≠ 0 := by
  intro h
  have hv : (i.val + 5 + 11) = 0 := congrArg Fin.val h
  omega

open Classical in
/-- Every selected matching term produces its exact field row at the canonical
source address and preserves the writer and the retained matching-term state. -/
theorem direct_matching_term_callback {Y : Type} [Fintype Y] [DecidableEq Y]
    {u s W L N j cost outer span maskBase base stride level : ℕ}
    {banks : DirectMatchingTermBanks u s} (place : DirectMatchingTermPlacement banks)
    (unit : Code Basis.standard u) (slots : SummaryUnitSlots u) (mask : Fin u)
    (tower : Legacy.Statements.lem_tower) (answer : Finset (Fin (lagrangeWidth j)))
    (coord : Y ≃ Fin N)
    (entry : Finset (Fin (lagrangeWidth j)) → (Y → F2) →ₗ[F2] StageField j)
    (origin : Data s) (unitReady : Data u → Prop) (keep : Data s → Prop) :
    let R := canonicalSelectorFactorRegions base stride level
    let ws := canonicalSelectorTermWorkspace base stride level
    let regions (i : ℕ) := { R with source := maskBase + i * 2 ^ j }
    outer + span ≤ maskBase →
    Fits W (maskBase + terminalMatchingTermCount j answer * 2 ^ j) →
    stageFieldDegree j < W →
    (∀ i : Fin (terminalMatchingTermCount j answer),
      let term := terminalMatchingTermEquiv j answer i
      let terms := terminalTermFactorEquiv tower term
      SelectorLinearFactorUnits W L cost (regions i.val) unit slots mask
        (fun t => finsetPositionMask (terms t).val)
        (fun t q => entry (terms t).val (Pi.single (coord.symm q) 1)) unitReady) →
    (∀ i : Fin (terminalMatchingTermCount j answer),
      SelectorLinearTermFactorBounds W L (2 ^ j) N (regions i.val)) →
    (∀ i : Fin (terminalMatchingTermCount j answer),
      SelectorLinearTermCallLayout W L N (2 ^ j) outer span (regions i.val) ws) →
    (∀ a b : Data u, unitReady a → a.regs = b.regs →
      SelectorLinearTermCallProductFrame ws N (2 ^ j) a b → unitReady b) →
    (∀ a b : Data s, keep a → FrameWords a b outer span →
      (∀ k, (∀ l, banks.term l ≠ k) → b.regs k = a.regs k) → keep b) →
    WideSelectorTermCallback banks.writer W L (selectorLinearTermCallBase j R.rows ws coord)
      outer span (selectorLinearTermCallTime j N cost + 2)
      (fun i => selectorTermRow coord (fun t v => entry t v) (terminalMatchingTermEquiv j answer i))
      (fun x => DirectMatchingTermReady banks base stride level j N maskBase answer unitReady x ∧ keep x)
      origin (directMatchingTermCode banks unit slots mask) := by
  intro R ws regions hMaskEnd hFit hW hUnits hBounds hLayout hUnitFrame hKeep
  refine selector_matching_term_call_callback banks.writer banks.term banks.masks banks.stride
    place.term (place.mask_term 0) place.writer_term tower answer coord entry regions R.rows
    (fun _ => rfl) ws origin _ unitReady (fun _ => rfl)
    (fun _ hx => ⟨hx.1.mask_base, hx.1.mask_stride, hx.1.mask_words⟩) hFit hW hUnits hBounds hLayout
    ?_ hUnitFrame ?_
  · intro x i hx
    let a := x.set (banks.term 0) (maskBase + i.val * 2 ^ j)
    have hIn (k : Fin 10) : a.regs (banks.term (selectorTermSetupInputBank u k)) =
        canonicalSelectorTermInputValues base stride level j N k := by
      have hOutside : selectorTermSetupInputBank u k ≠ 0 := by
        intro h
        have hv : k.val + (u + 72) = 0 := congrArg Fin.val h
        omega
      exact (Data.set_regs_of_ne (place.term.ne hOutside) _).trans (hx.1.inputs k)
    refine ⟨⟨Data.set_regs_self .., hIn 0, hIn 1, hIn 2, hIn 3, hIn 4,
      hIn 5, hIn 6, hIn 7, hIn 8, hIn 9⟩, ?_, hx.1.identity⟩
    have hUnit : a.comap (directMatchingTermUnitBank banks) = x.comap (directMatchingTermUnitBank banks) :=
      Data.comap_set_of_forall_ne _ _ _ (fun k => place.term.ne (direct_matching_term_unit_ne_source u k))
    change unitReady (a.comap (directMatchingTermUnitBank banks))
    exact hUnit.symm ▸ hx.1.unit
  · intro a b ha hm hr hi hu hOne
    refine ⟨⟨fun i => (hi i).trans (ha.1.inputs i),
      (hr _ fun k => (place.mask_term k).symm).trans ha.1.mask_base,
      (hr _ fun k => (place.stride_term k).symm).trans ha.1.mask_stride, ha.1.mask_words.frame ?_,
      hOne.trans ha.1.identity, hu⟩, hKeep a b ha.2 hm hr⟩
    intro addr hlo _
    exact hm addr (.inr (hMaskEnd.trans hlo))

end DesignPIR.Lib.RTreeTime
