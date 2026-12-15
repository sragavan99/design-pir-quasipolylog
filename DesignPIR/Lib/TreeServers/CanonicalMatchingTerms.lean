import DesignPIR.Lib.TreeServers.CanonicalSelectorTermSetup
import DesignPIR.Lib.TreeServers.CanonicalSelectorUnits

/-! Run each matching term while keeping the decoded path and persistent term inputs. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM Finset RamKit Summaries SummariesAlt Tables TreeClient

set_option autoImplicit false

/-- The factor retains the term operands and the native unit interpreter state. -/
structure CanonicalMatchingTermReady {parent : ℕ} (banks : RecursiveSelectorFactorBanks parent)
    (base stride level j N maskBase : ℕ) (answer : Finset (Fin (lagrangeWidth j)))
    (unitReady : Data (banks.oracle.size + 82) → Prop) (x : Data banks.size) : Prop where
  inputs : ∀ i, x.regs (banks.term (selectorTermSetupInputBank (banks.oracle.size + 82) i)) =
    canonicalSelectorTermInputValues base stride level j N i
  mask_base : x.regs (banks.emitter 1) = maskBase
  mask_stride : x.regs banks.stride = 2 ^ j
  mask_words : Block.HoldsList maskBase (terminalTermMaskWords j answer) x.mem
  identity : x.mem (canonicalSelectorTermWorkspace base stride level).one = stageWord j 1
  unit : unitReady (x.comap (recursiveSelectorUnitBank banks))

/-- The row writer modifies a disjoint bank and output interval. -/
theorem canonical_matching_term_stable {parent base stride level j N maskBase out : ℕ}
    {banks : RecursiveSelectorFactorBanks parent}
    {answer : Finset (Fin (lagrangeWidth j))}
    {unitReady : Data (banks.oracle.size + 82) → Prop}
    {keep : Data banks.size → Prop}
    (place : RecursiveSelectorFactorPlacement banks) (tower : Legacy.Statements.lem_tower)
    (hStride : ∀ i, banks.writer i ≠ banks.stride)
    (hMasks : DisjointWords out (maskLength N (2 ^ j)) maskBase
      (terminalMatchingTermCount j answer * 2 ^ j))
    (hOne : OutsideWords out (maskLength N (2 ^ j))
      (canonicalSelectorTermWorkspace base stride level).one)
    (hUnit : ∀ (x y : Data (banks.oracle.size + 82)), unitReady x → y.regs = x.regs →
      FrameWords x y out (maskLength N (2 ^ j)) → unitReady y)
    (hKeep : WideSelectorPreparedStable banks.writer out (maskLength N (2 ^ j)) keep) :
    WideSelectorPreparedStable banks.writer out (maskLength N (2 ^ j))
      (fun x => CanonicalMatchingTermReady banks base stride level j N maskBase answer unitReady x ∧ keep x) := by
  intro x y hm hr hx
  refine ⟨⟨fun i => (hr _ fun k => place.writer_term k _).trans (hx.1.inputs i),
    (hr _ fun k => (place.emitter_writer 1 k).symm).trans hx.1.mask_base,
    (hr _ hStride).trans hx.1.mask_stride, hx.1.mask_words.frame ?_,
    (hm _ hOne).trans hx.1.identity, ?_⟩, hKeep x y hm hr hx.2⟩
  · intro a hlo hhi
    have hLen : (terminalTermMaskWords j answer).length = terminalMatchingTermCount j answer * 2 ^ j :=
      terminal_term_mask_words_length tower answer
    exact hm _ (hMasks.elim (fun h => .inr (h.trans hlo))
      (fun h => .inl ((hLen ▸ hhi).trans_le h)))
  · exact hUnit _ _ hx.1.unit (funext fun i => hr _ (fun k => place.writer_term k _)) hm

private theorem term_core_unit_ne_zero (r : ℕ) (i : Fin r) :
    selectorTermSetupCoreBank r (selectorTermUnitBank r i) ≠ 0 := by
  intro h
  have hv : (i.val + 5 + 11) = 0 := congrArg Fin.val h
  omega

set_option maxHeartbeats 1200000 in
open Classical in
/-- The matching-term caller uses the fixed coordinates and the native parent
entry routine. Each invocation retains the mask words and the caller's state. -/
theorem canonical_matching_term_callback {Y : Type} [Fintype Y] [DecidableEq Y]
    {parent W L N j cost outer span maskBase base stride level : ℕ}
    {banks : RecursiveSelectorFactorBanks parent} (place : RecursiveSelectorFactorPlacement banks)
    (provider : Code Basis.standard parent)
    (hStride : ∀ i, banks.term i ≠ banks.stride)
    (tower : Legacy.Statements.lem_tower) (answer : Finset (Fin (lagrangeWidth j)))
    (coord : Y ≃ Fin N)
    (entry : Finset (Fin (lagrangeWidth j)) → (Y → F2) →ₗ[F2] StageField j)
    (origin : Data banks.size)
    (unitReady : Data (banks.oracle.size + 82) → Prop) (keep : Data banks.size → Prop) :
    let R := canonicalSelectorFactorRegions base stride level
    let ws := canonicalSelectorTermWorkspace base stride level
    let regs := banks.oracle.regs
    let unit := recursiveParentUnitCode banks.oracle provider
    let regions (i : ℕ) := { R with source := maskBase + i * 2 ^ j }
    outer + span ≤ maskBase →
    Fits W (maskBase + terminalMatchingTermCount j answer * 2 ^ j) →
    stageFieldDegree j < W →
    (∀ i : Fin (terminalMatchingTermCount j answer),
      let term := terminalMatchingTermEquiv j answer i
      let terms := terminalTermFactorEquiv tower term
      SelectorLinearFactorUnits W L cost (regions i.val) unit (selectorUnitEntrySlots regs.ordinal)
        (selectorUnitMask banks.oracle.size) (fun t => finsetPositionMask (terms t).val)
        (fun t q => entry (terms t).val (Pi.single (coord.symm q) 1)) unitReady) →
    (∀ i : Fin (terminalMatchingTermCount j answer),
      SelectorLinearTermFactorBounds W L (2 ^ j) N (regions i.val)) →
    (∀ i : Fin (terminalMatchingTermCount j answer),
      SelectorLinearTermCallLayout W L N (2 ^ j) outer span (regions i.val) ws) →
    (∀ a b : Data (banks.oracle.size + 82), unitReady a → a.regs = b.regs →
      SelectorLinearTermCallProductFrame ws N (2 ^ j) a b → unitReady b) →
    (∀ (a b : Data banks.size), keep a → FrameWords a b outer span →
      (∀ k, (∀ l, banks.term l ≠ k) → b.regs k = a.regs k) → keep b) →
    WideSelectorTermCallback banks.writer W L (selectorLinearTermCallBase j R.rows ws coord)
      outer span (selectorLinearTermCallTime j N cost + 2)
      (fun i => selectorTermRow coord (fun u x => entry u x) (terminalMatchingTermEquiv j answer i))
      (fun x => CanonicalMatchingTermReady banks base stride level j N maskBase answer unitReady x ∧ keep x)
      origin (recursiveMatchingTermCode banks provider) := by
  intro R ws regs unit regions hMaskEnd hFit hW hUnits hBounds hLayout hUnitFrame hKeep
  let r := banks.oracle.size + 82
  refine selector_matching_term_call_callback banks.writer banks.term (banks.emitter 1) banks.stride
    place.term (place.emitter_term 1 0) place.writer_term tower answer coord entry regions R.rows
    (fun _ => rfl) ws origin _ unitReady (fun _ => rfl)
    (fun _ hx => ⟨hx.1.mask_base, hx.1.mask_stride, hx.1.mask_words⟩) hFit hW hUnits hBounds hLayout
    ?_ hUnitFrame ?_
  · intro x i hx
    let a := x.set (banks.term 0) (maskBase + i.val * 2 ^ j)
    have ha (k : Fin (r + 82)) (hk : k ≠ 0) : a.regs (banks.term k) = x.regs (banks.term k) :=
      Data.set_regs_of_ne (place.term.ne hk) _
    have hIn (k : Fin 10) : a.regs (banks.term (selectorTermSetupInputBank r k)) =
        canonicalSelectorTermInputValues base stride level j N k := by
      apply (ha _ ?_).trans (hx.1.inputs k)
      intro h
      have hv : k.val + (r + 72) = 0 := congrArg Fin.val h
      omega
    refine ⟨⟨Data.set_regs_self .., hIn 0, hIn 1, hIn 2, hIn 3, hIn 4,
      hIn 5, hIn 6, hIn 7, hIn 8, hIn 9⟩, ?_, hx.1.identity⟩
    have hUnit : a.comap (recursiveSelectorUnitBank banks) = x.comap (recursiveSelectorUnitBank banks) :=
      Data.comap_set_of_forall_ne _ _ _ (fun k => place.term.ne (term_core_unit_ne_zero r k))
    change unitReady (a.comap (recursiveSelectorUnitBank banks))
    exact hUnit.symm ▸ hx.1.unit
  · intro a b ha hm hr hi hu hOne
    refine ⟨⟨fun i => (hi i).trans (ha.1.inputs i),
      (hr _ fun k => (place.emitter_term 1 k).symm).trans ha.1.mask_base,
      (hr _ hStride).trans ha.1.mask_stride, ha.1.mask_words.frame ?_,
      hOne.trans ha.1.identity, hu⟩, hKeep a b ha.2 hm hr⟩
    intro addr hlo _
    exact hm addr (.inr (hMaskEnd.trans hlo))

end DesignPIR.Lib.TreeServers
