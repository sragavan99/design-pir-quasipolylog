import DesignPIR.Lib.RTreeTime.DirectFinalCoordinateEval
import DesignPIR.Lib.RTreeTime.DirectSelectorAncestryBounds

/-! Use the exact retained component as the read-only source of the final summary. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit RTwoTime Summaries SummariesAlt Tables TreeBuild TreeMain TreeServers

open private DirectComponentAncestorsResult.frame_before_moduli from DesignPIR.Lib.RTreeTime.DirectComponentGeometry

set_option autoImplicit false

/-- The complete retained component resides in the prefix before the final
summary, and can be recovered from any state matching that prefix. -/
theorem DirectLeafPreparedComponent.summary_reference
    {r W H J jStar level slot span : ℕ} {decoder : Fin 144 → Fin r} {header : Fin 7 → Fin r}
    {trunc : Legacy.Statements.prop_truncation} {hStar : 1 ≤ jStar} {origin x : Data r}
    (hx : DirectLeafPreparedComponent decoder header W H J jStar level slot span trunc hStar origin x)
    (hj : jStar < J) (hJ : 3 ≤ J)
    (hWork : prepComponentWorkspaceEnd H J jStar (level + 1) ≤ H + span)
    (hModuli : J + 1 ≤ span) {memory : ℕ → ℕ}
    (hMem : ∀ addr < H + 3 * span, memory addr = x.mem addr) :
    DirectLeafPreparedComponent decoder header W H J jStar level slot span trunc hStar origin
      (⟨x.regs, memory⟩ : Data r) := by
  have hBase := hWork
  unfold prepComponentWorkspaceEnd prepComponentScalarBase at hBase
  refine ⟨DirectComponentAncestorsResult.frame_before_moduli hx.ancestors hj hJ (fun _ => rfl) ?_,
    ⟨hx.headerAt.initialStage, hx.headerAt.degree, hx.headerAt.scratchBase,
      hx.headerAt.sliceWidth, hx.headerAt.componentBase, hx.headerAt.stageModuliBase⟩, ?_⟩
  · intro addr ha
    exact hMem _ (ha.trans_le (by omega))
  · intro hv
    obtain ⟨hCut, hDegree, hStages⟩ := hx.modulus hv
    refine ⟨hCut, ?_, ?_⟩
    · intro m hm hle
      exact (hMem _ (by omega)).trans (hDegree m hm hle)
    · intro j hle
      exact (hMem _ (by omega)).trans (hStages j hle)

/-- Extract the exact final path, terminal position table, and stage moduli
from the occupied leaf's retained component. -/
theorem direct_final_summary_sources
    {r W n J jStar level j H span slot : ℕ}
    {decoder : Fin 144 → Fin r} {header : Fin 7 → Fin r} {origin x : Data r}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (u : TaskAt n J jStar level j) (hj : jStar < j)
    (κ : u.I) (p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j hj).labels)
    (hp : DirectLeafPreparedComponent decoder header W H J jStar level slot span trunc hStar origin x)
    (hv : x.regs (decoder 94) = 1)
    (hSlot : slot = ((u.leafLayout (configuration tower trunc hStar) hj).componentCoord (κ, p)).val) :
    let ws := directFinalSummaryWorkspace H J jStar level span
    let path := decodedPathOfTrace (j - jStar) ((certifiedStage trunc hStar hj).trace.label p.1).val
    Block.HoldsList ws.preorder (directFinalSummaryPathWords W level (j - jStar) path) x.mem ∧
      Block.HoldsList ws.geometry (path.geometryWords jStar) x.mem ∧ EntryModuliAt ws.moduli j x.mem := by
  let cfg := configuration tower trunc hStar
  let ws := directFinalSummaryWorkspace H J jStar level span
  let i : Fin (level + 1) := Fin.last level
  let path := decodedPathOfTrace (j - jStar) ((certifiedStage trunc hStar hj).trace.label p.1).val
  have hDigit : (cfg.pairCoord hj u.letterCoord p).val = componentPairDigit J jStar (level + 1) slot i := by
    change slot = (u.childComponentCoord cfg hj (κ, p)).val at hSlot
    rw [hSlot]
    exact (componentPairDigit_used_last u cfg hj κ p).symm
  have hRow := hp.selectorRow (tower := tower) hv i u hj p hDigit
  have hModuli : EntryModuliAt ws.moduli j x.mem := by
    intro k hk
    exact (hp.modulus hv).2.2 k (hk.trans (u.stage_eq.le.trans (Nat.sub_le ..)))
  have hVal : i.val = level := rfl
  simp only [DirectSelectorRetainedRow, hVal] at hRow
  by_cases h : level = 0
  · rw [ite_eq_left h] at hRow
    refine ⟨?_, ?_, hModuli⟩
    · rw [directFinalSummaryPathWords, ite_eq_left h]
      simpa only [ws, directFinalSummaryWorkspace, leafTerminalSummaryWorkspace, h] using hRow.preorder
    · simpa only [ws, directFinalSummaryWorkspace, leafTerminalSummaryWorkspace, h] using hRow.geometry
  · rw [ite_eq_right h] at hRow
    exact ⟨by simpa only [ws, directFinalSummaryWorkspace, leafTerminalSummaryWorkspace, directFinalSummaryPathWords, ite_eq_right h] using hRow.1, hRow.2.1, hModuli⟩

open Classical in
/-- Refresh the selector provider on each field call using the same retained prefix. -/
theorem direct_final_summary_provider_of_retained
    {r W L n jStar level j H maxDepth slot : ℕ}
    {decoder : Fin 144 → Fin r} {header : Fin 7 → Fin r} {origin x : Data r}
    (stages : DirectSelectorStages) (prepTime rowTime : ℕ → ℕ)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (u : TaskAt n (firstTreeStage n) jStar level j) (hj : jStar < j)
    (hu : CanonicalTaskAncestry (configuration tower trunc hStar) u)
    (κ : u.I) (p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j hj).labels)
    (hb : DirectSelectorAncestryBounds n jStar W L H maxDepth level)
    (hJ : 3 ≤ firstTreeStage n) :
    let J := firstTreeStage n
    let span := n / answerScratchSliceCount maxDepth
    DirectLeafPreparedComponent decoder header W H J jStar level slot span trunc hStar origin x →
    x.regs (decoder 94) = 1 →
    prepComponentWorkspaceEnd H J jStar (level + 1) ≤ H + span →
    J + 1 ≤ span →
    slot = ((u.leafLayout (configuration tower trunc hStar) hj).componentCoord (κ, p)).val →
    (∀ memory, (∀ a < H + 3 * span, memory a = x.mem a) →
      DirectSelectorContinuation (n := n) (W := W) (L := L) (H := H) (stride := span)
        (level := level) (slot := slot) stages prepTime rowTime tower trunc hStar memory) →
    ∀ memory, (∀ a < H + 3 * span, memory a = x.mem a) →
      DirectCanonicalSelectorProvider stages prepTime rowTime u κ W L H span memory := by
  dsimp only
  intro hp hv hWork hModuli hSlot hContinuation memory hMem
  have hTop := u.stage_eq.le.trans (Nat.sub_le ..)
  exact direct_selector_provider_of_retained_ancestors stages prepTime rowTime tower trunc hStar u hj hu κ p hb
    hSlot (hp.summary_reference (hj.trans_le hTop) hJ hWork hModuli hMem) hv (hContinuation memory hMem)

end DesignPIR.Lib.RTreeTime
