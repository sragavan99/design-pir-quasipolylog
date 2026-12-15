import DesignPIR.Lib.TreeServers.CanonicalSelectorFactorCall
import DesignPIR.Lib.TreeServers.LeafPreparationComposition

/-! Initialize and call the selected factor for an occupied canonical TREE ancestor. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM Finset RamKit Summaries SummariesAlt Tables TreeBuild TreeClient TreeMain

set_option autoImplicit false

set_option maxHeartbeats 425000 in
set_option maxRecDepth 2048 in
open Classical in
/-- Install the model from the normalized descriptor and supply the exact child
factor calls and persistent frame expected by the selector table product. -/
theorem canonical_task_selector_factor
    {n J jStar d W L count H stride parentCost : ℕ}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (u : TaskAt n J jStar d (J - d * jStar)) (hj : jStar < J - d * jStar)
    (hu : CanonicalTaskAncestry (configuration tower trunc hStar) u)
    (κ : u.I) (p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage _ hj).labels)
    (memory : ℕ → ℕ) (provider : Code Basis.standard (recursiveSelectorRegisters 7 d)) :
    let cfg := configuration tower trunc hStar
    let j := J - d * jStar
    let stage := certifiedStage trunc hStar hj
    let child := u.child cfg hj
    let native := recursiveSelectorProviderSlots 7 d
    let banks := canonicalSelectorFactorBanks jStar d
    let regions := (canonicalNonrootRegions H stride (d + 1)).factors
    let outer := canonicalSelectorProviderBase H stride
    let moduli := H + stride
    let geom := prepComponentGeometryBase H J jStar count d
    let preorder := prepComponentCandidateBase H J jStar count d + 1
    let row := inverseTaskDescriptor u cfg hj p (geom + truncationBlocks j jStar)
    let words := canonicalSelectorHeaderWords J jStar H stride H moduli
    let ζ := certifiedStageTerminalScalar stage p.1
    let N := targetLength J jStar (d + 1)
    let rowTime := max (canonicalActiveSelectorTime j jStar N parentCost)
      (4 * maskLength N (2 ^ jStar) + 8) + 2
    ExactSelectorTableProvider (W := W) (L := L) (cost := parentCost) (base := outer)
      (span := canonicalSelectorProviderSpan stride d) u.task u.arity_le u.diamond κ u.queryCoord
      u.letterCoord native.tableRegs provider (SelectorHeaderReady native.global words outer memory) →
    CanonicalActiveSelectorBounds W L J j jStar d (depirLevelBounds J jStar d).alphabetLog N H stride →
    CanonicalActiveSelectorAssets stage.trace p.1 outer geom preorder moduli memory →
    (∀ ν : Fin (truncationBlocks j jStar),
      selectorScalarAddress H stride J jStar d ν.val < outer ∧
      memory (selectorScalarAddress H stride J jStar d ν.val) = stageWord jStar (ζ ν)) →
    ∃ factorReady : Data banks.size → Prop,
      (∀ x v y : Data (CanonicalNonrootRegisters d),
        SelectorHeaderReady (recursiveSelectorProviderSlots 7 (d + 1)).global words outer memory x →
        CanonicalSelectorChildSetupAt W J jStar d H H stride moduli count row x v y →
        factorReady (y.comap (canonicalSelectorFactorMount d))) ∧
      (∀ active : ℕ, SelectedFactorRowCall W L rowTime active regions
        (canonicalSelectedFactorCode jStar d provider) banks.slots (fun a => (child.letterCoord a).val)
        (fun i a => (uniformPaddedSelectorFactor child.task child.arity_le child.diamond (κ, p)
          child.targetCoord 0 (selectorDegree jStar (d + 1)) jStar i a).coefficients) factorReady) ∧
      (∀ x y, factorReady x → y.regs = x.regs →
        (∀ addr < regions.source, y.mem addr = x.mem addr) → factorReady y) := by
  intro cfg j stage child native banks regions outer moduli geom preorder row words ζ N rowTime
    hParent hb assets hScalars
  let ready := CanonicalSelectorFactorReady (J := J) (d := d) (W := W) (base := H)
    (stride := stride) (preorder := preorder) (moduli := moduli) (component := H)
    (geom := geom) (padWord := (child.letterCoord child.diamond).val) p u.letterCoord u.queryCoord memory
  refine ⟨ready, ?_, ?_, ?_⟩
  · intro x v y hx hy
    let model := y.comap (canonicalSelectorFactorMount d)
    have hModel := hy.factor_model p u.letterCoord u.queryCoord rfl rfl rfl
    have hPad : (child.letterCoord child.diamond).val = 0 :=
      ((hu.child hj).inverse.letterCode child.diamond).symm.trans (inverse_path_letter_code_zero child.path)
    exact ⟨model, hModel, hy.installed 30, (hy.installed 32).trans hPad.symm, hy.factor_state hx⟩
  · intro active
    have hLayout := canonical_leaf_summary_layout tower trunc hStar u hj
    have hLetter (σ : Fin (lagrangeWidth jStar) → u.Alphabet) :
        (child.letterCoord σ).val = (recordCode u.letterCoord σ).val := by
      change (childLetterCoord u.letterCoord σ).val = _
      rw [childLetterCoord_val, record_code_val]
      simp only [← pow_mul]
    have hζ (ν : Fin (truncationBlocks j jStar)) :
        (cfg.stage j hj).data.functional p.1 ν =
          (stageProjection jStar).comp (LinearMap.mulLeft F2 (ζ ν)) := by
      ext v
      exact certified_stage_terminal_scalar_eq stage p.1 ν v
    have hCall := canonical_selector_factor_call (active := active) u.task u.arity_le u.diamond
      (cfg.stage j hj).valid.labels_valid (u.summaries cfg hj) (cfg.summaryLayout u.letterCoord)
      (cfg.stage j hj).data κ p u.letterCoord child.letterCoord hLetter child.arity_le child.diamond
      u.queryCoord stage.trace stage.trace_valid stage.trace_matches hLayout tower hStar hj.le memory
      provider ζ hζ (fun _ _ _ => rfl) hb hParent assets hScalars
    have hCoeff : (fun i a => (uniformPaddedSelectorFactor child.task child.arity_le child.diamond (κ, p)
        child.targetCoord 0 (selectorDegree jStar (d + 1)) jStar i a).coefficients) =
        nonrootTableCoefficients u.task u.arity_le u.diamond (cfg.stage j hj).valid.labels_valid
          (u.summaries cfg hj) κ p child.arity_le child.diamond u.queryCoord jStar := by
      funext i a k
      simp only [uniformPaddedSelectorFactor, nonrootTableCoefficients, nonrootTableFactorBits,
        selectorDictionary, child, TaskAt.child, TaskAt.childTask, selectorDegree]
      have hDec : (fun a b : Fin (lagrangeWidth jStar) → u.Alphabet => Classical.propDecidable (a = b)) =
          (inferInstance : DecidableEq (Fin (lagrangeWidth jStar) → u.Alphabet)) :=
        Subsingleton.elim _ _
      erw [hDec]
      rfl
    rw [hCoeff]
    exact hCall
  · intro x y hx hr hm
    have hStackRoom : canonicalSelectorStackWords jStar (j - jStar) ≤ stride := by
      rw [canonical_selector_stack_words_eq]
      exact (TwoServers.twoSummary_stack_le_slot (hStar.trans hj.le) hj.le).trans hb.summary_room
    exact canonical_selector_factor_ready_frame p u.letterCoord u.queryCoord memory hStackRoom
      hb.term_room.identity x y hx hr hm

end DesignPIR.Lib.TreeServers
