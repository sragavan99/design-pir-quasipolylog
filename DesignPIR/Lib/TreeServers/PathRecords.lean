import DesignPIR.Lib.TreeServers.PreparedProbe

/-! Identify a decoded record stream with the canonical typed ancestor path. -/

namespace DesignPIR.Lib.TreeServers

open TreeBuild

/-- Alphabet width of the records at a path's endpoint. -/
def pathLetterBits {n J jStar : ℕ} :
    {j e : ℕ} → {Alphabet X I O : Type} → {D : ℕ} →
    {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} → {diamond : Alphabet} →
    TreeArrayPath n J jStar j e task diamond → ℕ
  | _, _, _, _, _, _, _, _, _, .root .. => 1
  | _, _, _, _, _, _, _, _, _, @TreeArrayPath.child _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ parent _ _ _ _ _ _ => pathLetterBits parent * lagrangeWidth jStar

/-- Canonical low-first alphabet encoding at the endpoint. -/
noncomputable def pathLetterCoord {n J jStar : ℕ} :
    {j e : ℕ} → {Alphabet X I O : Type} → {D : ℕ} →
    {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} → {diamond : Alphabet} →
    (path : TreeArrayPath n J jStar j e task diamond) → Alphabet ≃ Fin (2 ^ pathLetterBits path)
  | _, _, _, _, _, _, _, _, _, .root .. => rootLetterCoord
  | _, _, _, _, _, _, _, _, _, @TreeArrayPath.child _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ parent _ _ _ _ _ _ => childLetterCoord (pathLetterCoord parent)

/-- The path alphabet encodes the all-padding letter as zero. -/
theorem path_letter_coord_diamond {n J jStar j e D : ℕ} {Alphabet X I O : Type}
    {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} {diamond : Alphabet}
    (path : TreeArrayPath n J jStar j e task diamond) :
    (pathLetterCoord path diamond).val = 0 := by
  induction path with
  | root => rfl
  | child parent _ _ _ _ _ _ ih =>
    change ((childLetterCoord (pathLetterCoord parent)) (fun _ => _)).val = 0
    simp [childLetterCoord_val, ih]

/-- The original record code before any ancestor transition. -/
noncomputable def pathRootRecord {n J jStar : ℕ} :
    {j e : ℕ} → {Alphabet X I O : Type} → {D : ℕ} →
    {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} → {diamond : Alphabet} →
    TreeArrayPath n J jStar j e task diamond → Fin n → ℕ
  | _, _, _, _, _, _, _, _, _, .root record .., i => (recordCode rootLetterCoord (record i)).val
  | _, _, _, _, _, _, _, _, _, @TreeArrayPath.child _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ parent _ _ _ _ _ _, i => pathRootRecord parent i

/-- Flat terminal-major geometry, with an arbitrary zero beyond the last position. -/
def flatTerminalPositions {j jStar : ℕ} {labels : TruncationLabels j jStar} (p : Fin labels.count)
    (i : ℕ) : ℕ :=
  if hi : i < truncationBlocks j jStar * lagrangeWidth jStar then
    let pair := finProdFinEquiv.symm ⟨i, hi⟩
    ((labels.path p).terminalEmbedding pair.1 pair.2).val
  else 0

theorem flat_terminal_positions_apply {j jStar : ℕ} {labels : TruncationLabels j jStar}
    (p : Fin labels.count) (ν : Fin (truncationBlocks j jStar)) (i : Fin (lagrangeWidth jStar)) :
    flatTerminalPositions p (ν.val * lagrangeWidth jStar + i.val) =
      ((labels.path p).terminalEmbedding ν i).val := by
  let a := finProdFinEquiv (ν, i)
  have ha : a.val = ν.val * lagrangeWidth jStar + i.val := by
    change i.val + lagrangeWidth jStar * ν.val = _
    ac_rfl
  rw [← ha, flatTerminalPositions, dite_eq_left a.isLt]
  have he : (⟨a.val, a.isLt⟩ : Fin (truncationBlocks j jStar * lagrangeWidth jStar)) = a := rfl
  rw [he]
  simp [a]

/-- Root-to-parent descriptors for one selected input component. The supplied positions
row bases are indexed in root-to-parent order. -/
noncomputable def canonicalForwardSteps {n J jStar : ℕ} :
    {j e : ℕ} → {Alphabet X I O : Type} → {D : ℕ} →
    {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} → {diamond : Alphabet} →
    TreeArrayPath n J jStar j e task diamond → I → (ℕ → ℕ) → List ForwardRecordStep
  | _, _, _, _, _, _, _, _, _, .root .., _, _ => []
  | _, _, _, _, _, _, _, _, _,
      @TreeArrayPath.child _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ parent _ stage _ _ _ _, κ, bases =>
    let steps := canonicalForwardSteps parent κ.1 bases
    steps ++ [⟨normalizedRecordDescriptor (pathLetterCoord parent) κ.2 (bases steps.length),
      flatTerminalPositions (labels := stage.labels) κ.2.1⟩]

/-- The numeric machine path encodes exactly the original record of this component after all
compatible forward restrictions, preserving rejection as an empty option. -/
theorem canonical_forward_steps_eq_component_record {n J jStar j e D : ℕ}
    {Alphabet X I O : Type} {task : PolynomialSelectorTask (Bits n) Alphabet X I O D}
    {diamond : Alphabet} (path : TreeArrayPath n J jStar j e task diamond) (κ : I)
    (bases : ℕ → ℕ) (i : Fin n) :
    forwardRecordPath (canonicalForwardSteps path κ bases) (some (pathRootRecord path i)) =
      (componentRecordAt path κ i).map (fun z => (recordCode (pathLetterCoord path) z).val) := by
  induction path with
  | root =>
    cases κ
    rfl
  | child parent _ stage _ _ _ _ ih =>
    classical
    rw [canonicalForwardSteps]
    simp only [forwardRecordPath, List.foldl_append, List.foldl_cons, List.foldl_nil, pathRootRecord]
    rw [show List.foldl (fun z s => s.apply z) (some (pathRootRecord parent i))
      (canonicalForwardSteps parent κ.1 bases) = _ from ih κ.1]
    cases h : componentRecordAt parent κ.1 i with
    | none => simp [componentRecordAt, h, ForwardRecordStep.apply]
    | some z =>
      simp only [Option.map_some]
      unfold normalizedRecordDescriptor
      rw [forward_record_step_eq_component (geom := bases (canonicalForwardSteps parent κ.1 bases).length) (pathLetterCoord parent) _
        (path_letter_coord_diamond parent) κ.2 z _ (flat_terminal_positions_apply κ.2.1)]
      rw [componentRecordAt, h]
      by_cases hmatch : (fun p : (stage.labels.path κ.2.1).sharedPositions => z p) = κ.2.2 <;>
        simp [Bind.bind, Option.bind, pathLetterCoord, hmatch]; rfl

end DesignPIR.Lib.TreeServers
