import DesignPIR.Lib.TreeServers.CanonicalActiveSelector
import DesignPIR.Lib.TreeServers.CanonicalSelectorModel
import DesignPIR.Lib.TreeServers.CanonicalSelectedFactor

/-! Lift the active selector's exact execution into the table provider's selected row scan. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM Finset RamKit Summaries SummariesAlt Tables TreeBuild TreeClient

set_option autoImplicit false

/-- The model installed by the stage setup may vary between provider calls.
Within one scan, all factor calls retain that same model. -/
def CanonicalSelectorFactorReady
    {Alphabet Y : Type} [DecidableEq Y] {J j jStar m d N W base stride preorder moduli component geom padWord : ℕ}
    {labels : TruncationLabels j jStar}
    (p : TabulationPair Alphabet labels) (letter : Alphabet ≃ Fin (2 ^ m))
    (position : Y ≃ Fin N) (memory : ℕ → ℕ)
    (x : Data (recursiveSelectorFactorRegisters 7 (recursiveSelectorRegisters 7 d))) : Prop :=
  let native := recursiveSelectorProviderSlots 7 d
  let banks := recursiveSelectorFactorBanks native
  let level := d + 1
  let A := canonicalSelectorSlice base stride level
  let R := canonicalSelectorFactorRegions base stride level
  let tws := canonicalSelectorTermWorkspace base stride level
  let src := selectorLinearTermCallBase jStar R.rows tws position
  ∃ model : Data banks.size,
    CanonicalGenuineFactorModel (N := N) native p letter geom (A 10) (A 11) src model ∧
    model.regs banks.arity = truncationBlocks j jStar ∧ model.regs banks.diamond = padWord ∧
    CanonicalFactorState native (canonicalSelectorHeaderWords J jStar base stride component moduli) memory
      (canonicalSelectorProviderBase base stride) j jStar preorder moduli (A 3)
      (canonicalSelectorStackWords jStar (j - jStar)) W base stride level N
      (canonicalSelectorEntryWorkspace base stride level jStar (j - jStar)) model x

/-- The uniform genuine bound pads only the number of matching terms. -/
noncomputable def canonicalActiveSelectorTime (j jStar N parentCost : ℕ) : ℕ :=
  (30 + terminalTermMasksTime jStar) + verifiedTerminalCompletionTime (lagrangeWidth jStar) (lagrangeWidth j) +
    (1 + (2 + selectorRowWriterTime jStar (maskLength N (2 ^ jStar)) (lagrangeTower jStar).terms.card
      (selectorLinearTermCallTime jStar N (recursiveSelectorUnitTime j jStar 7 parentCost) + 2)))

private theorem canonical_active_selector_time_ge (j jStar N parentCost : ℕ)
    (answer : Finset (Fin (lagrangeWidth jStar))) :
    recursiveGenuineSelectorFactorTime j jStar N (terminalMatchingTermCount jStar answer) 22
      (selectorLinearTermCallTime jStar N (recursiveSelectorUnitTime j jStar 7 parentCost) + 2) ≤
      canonicalActiveSelectorTime j jStar N parentCost := by
  have ht := terminal_matching_term_count_le jStar answer
  have hMul := Nat.mul_le_mul_right
    (selectorLinearTermCallTime jStar N (recursiveSelectorUnitTime j jStar 7 parentCost) + 2 +
      9 * maskLength N (2 ^ jStar) + 8) ht
  unfold canonicalActiveSelectorTime recursiveGenuineSelectorFactorTime selectorRowWriterTime
  omega

/-- Changing the selected input slots leaves all persistent factor state intact. -/
theorem CanonicalFactorState.set_inputs {parent : ℕ} {native : RecursiveSelectorProviderSlots 7 parent}
    {words : Fin 7 → ℕ} {memory : ℕ → ℕ}
    {readOnlyEnd j jStar preorder moduli stack stackWords W base stride level N p letter row : ℕ}
    {ws : SelectorUnitEntryWorkspace}
    {model x : Data (recursiveSelectorFactorRegisters 7 parent)}
    (h : CanonicalFactorState native words memory readOnlyEnd j jStar preorder moduli stack stackWords W
      base stride level N ws model x) :
    CanonicalFactorState native words memory readOnlyEnd j jStar preorder moduli stack stackWords W
      base stride level N ws model ((recursiveSelectorFactorBanks native).slots.setInputs x p letter row) := by
  refine h.frame (fun i hi => ?_) (fun _ _ => rfl) (fun _ _ => rfl) rfl
  have hIndex := canonical_factor_reg_away_from_padding hi
  unfold SelectedFactorRowSlots.setInputs
  refine (Data.set_regs_of_ne ?_ _).trans ((Data.set_regs_of_ne ?_ _).trans (Data.set_regs_of_ne ?_ _))
  · intro he
    have ht : i.val = 1 := congrArg Fin.val he
    omega
  · intro he
    have ht : i.val = 0 := congrArg Fin.val he
    omega
  · intro he
    have ht : i.val = 2 := congrArg Fin.val he
    omega

/-- Pair scans and the final product write only after the retained factor state. -/
theorem canonical_selector_factor_ready_frame
    {Alphabet Y : Type} [DecidableEq Y] {J j jStar m d N W base stride preorder moduli component geom padWord : ℕ}
    {labels : TruncationLabels j jStar}
    (p : TabulationPair Alphabet labels) (letter : Alphabet ≃ Fin (2 ^ m))
    (position : Y ≃ Fin N) (memory : ℕ → ℕ)
    (stackRoom : canonicalSelectorStackWords jStar (j - jStar) ≤ stride)
    (stride_pos : 1 ≤ stride) :
    let ready := CanonicalSelectorFactorReady (J := J) (d := d) (W := W) (base := base) (stride := stride)
      (preorder := preorder) (moduli := moduli) (component := component) (geom := geom) (padWord := padWord)
      p letter position memory
    ∀ x y, ready x → y.regs = x.regs →
      (∀ a < canonicalSelectorSlice base stride (d + 1) 12, y.mem a = x.mem a) → ready y := by
  intro ready x y hx hr hm
  obtain ⟨model, hModel, hArity, hPad, hState⟩ := hx
  refine ⟨model, hModel, hArity, hPad, hState.frame_below (fun k _ => congrFun hr k) hm
    (canonical_selector_slice_ge_outer _ _ _ _) ?_ ?_⟩
  · exact canonical_selector_slice_end_le (i := 3) (by decide) stackRoom
  · exact Nat.lt_of_succ_le (canonical_selector_slice_end_le (i := 6) (by decide) stride_pos)

set_option maxHeartbeats 1500000 in
open Classical in
/-- Exact selected table factors, including the retained model and the uniform time allowance. -/
theorem canonical_selector_factor_call
    {DB Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
    {D e J j jStar childStage m childBits d N W L base stride preorder moduli component geom parentCost active : ℕ}
    {labels : TruncationLabels j jStar}
    (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (hLabels : labels.Valid)
    (S : BlockSummaryFamily Alphabet labels) (layout : BlockSummaryLayout Alphabet jStar)
    (data : TruncationData labels) (κ : I) (p : TabulationPair Alphabet labels)
    (parentLetter : Alphabet ≃ Fin (2 ^ m))
    (childLetter : (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin (2 ^ childBits))
    (hChildLetter : ∀ σ, (childLetter σ).val = (recordCode parentLetter σ).val)
    (hChild : truncationBlocks j jStar ≤ lagrangeWidth childStage)
    (pad : Fin (lagrangeWidth jStar) → Alphabet)
    (position : SelectorTarget X e j ≃ Fin N)
    (construction : TruncationConstruction labels) (hValid : construction.Valid)
    {ψ : StageField j →ₗ[F2] F2} (hData : construction.MatchesData data ψ) (hLayout : IsSummaryLayout data S layout)
    (tower : Legacy.Statements.lem_tower) (hStar : 1 ≤ jStar) (hStage : jStar ≤ j)
    (memory : ℕ → ℕ) (provider : Code Basis.standard (recursiveSelectorRegisters 7 d))
    (ζ : Fin (truncationBlocks j jStar) → StageField jStar)
    (hζ : ∀ ν, data.functional p.1 ν = (stageProjection jStar).comp (LinearMap.mulLeft F2 (ζ ν)))
    (hEval : ∀ ν σ h, (S p ν).evaluate h σ =
      if wordConsistent ((labels.path p.1).terminalEmbedding ν) p.2 σ then
        data.functional p.1 ν ((lagrangeTower jStar).evalAnswerCoefficient
          ((labels.path p.1).terminalAnswerSet ν) (layout.entries h σ))
      else 0)
    (hb : CanonicalActiveSelectorBounds W L J j jStar d m N base stride) :
    let native := recursiveSelectorProviderSlots 7 d
    let banks := canonicalSelectorFactorBanks jStar d
    let regions := (canonicalNonrootRegions base stride (d + 1)).factors
    let outer := canonicalSelectorProviderBase base stride
    let words := canonicalSelectorHeaderWords J jStar base stride component moduli
    let ready := CanonicalSelectorFactorReady (J := J) (d := d) (W := W) (base := base) (stride := stride)
      (preorder := preorder) (moduli := moduli) (component := component) (geom := geom) (padWord := (childLetter pad).val)
      p parentLetter position memory
    ExactSelectorTableProvider (W := W) (L := L) (cost := parentCost) (base := outer)
      (span := canonicalSelectorProviderSpan stride d) task hD diamond κ position parentLetter native.tableRegs
      provider (SelectorHeaderReady native.global words outer memory) →
    CanonicalActiveSelectorAssets construction p.1 outer geom preorder moduli memory →
    (∀ ν : Fin (truncationBlocks j jStar),
      selectorScalarAddress base stride J jStar d ν.val < outer ∧
      memory (selectorScalarAddress base stride J jStar d ν.val) = stageWord jStar (ζ ν)) →
    SelectedFactorRowCall W L (max (canonicalActiveSelectorTime j jStar N parentCost)
      (4 * maskLength N (2 ^ jStar) + 8) + 2) active regions (canonicalSelectedFactorCode jStar d provider)
      banks.slots (fun a => (childLetter a).val) (nonrootTableCoefficients task hD diamond hLabels S κ p
      hChild pad position jStar) ready := by
  intro native banks regions outer words ready hProvider assets hScalars
  let A := canonicalSelectorSlice base stride (d + 1)
  have hStackRoom : canonicalSelectorStackWords jStar (j - jStar) ≤ stride := by
    rw [canonical_selector_stack_words_eq]
    exact (TwoServers.twoSummary_stack_le_slot (hStar.trans hStage) hStage).trans hb.summary_room
  have hStack (i : Fin 20) (hi : (3 : Fin 20) < i) :
      A 3 + canonicalSelectorStackWords jStar (j - jStar) ≤ A i :=
    canonical_selector_slice_end_le hi hStackRoom
  have hOne (i : Fin 20) (hi : (6 : Fin 20) < i) :
      (canonicalSelectorTermWorkspace base stride (d + 1)).one < A i :=
    Nat.lt_of_succ_le (canonical_selector_slice_end_le hi hb.term_room.identity)
  have hOuter (i : Fin 20) : outer ≤ A i := canonical_selector_slice_ge_outer _ _ _ _
  have hCall (model : Data banks.size)
      (hm : CanonicalGenuineFactorModel (N := N) native p parentLetter geom (A 10) (A 11)
        (selectorLinearTermCallBase jStar (canonicalSelectorFactorRegions base stride (d + 1)).rows
          (canonicalSelectorTermWorkspace base stride (d + 1)) position) model)
      (hArity : model.regs banks.arity = truncationBlocks j jStar)
      (hPad : model.regs banks.diamond = (childLetter pad).val) :=
    canonical_selected_factor_row_call (count := active) (cost := canonicalActiveSelectorTime j jStar N parentCost)
      (base := base) (stride := stride) (preorder := preorder) (moduli := moduli)
      (stack := A 3) (stackWords := canonicalSelectorStackWords jStar (j - jStar)) (readOnlyEnd := outer)
      task hD diamond hLabels S κ p hChild pad position childLetter
      words memory (canonicalSelectorEntryWorkspace base stride (d + 1) jStar (j - jStar)) regions
      provider hb.width_pos model hArity hm.len hPad (hOuter 13) (hStack 13 (by decide)) (hOne 13 (by decide))
      (hOuter 14) (hStack 14 (by decide)) (hOne 14 (by decide)) (fun x ν σ row hx hRow _ hFit hBelow => by
        let a := banks.slots.setInputs x ν.val (childLetter σ).val row
        have ha : CanonicalFactorState native words memory outer j jStar preorder moduli (A 3)
            (canonicalSelectorStackWords jStar (j - jStar)) W base stride (d + 1) N
            (canonicalSelectorEntryWorkspace base stride (d + 1) jStar (j - jStar)) model a :=
          hx.set_inputs
        have hp : banks.slots.position ≠ banks.slots.letter := by
          intro he
          have hh : (0 : ℕ) = 1 := congrArg Fin.val he
          omega
        have hr : banks.slots.row ≠ banks.slots.letter := by
          intro he
          have hh : (2 : ℕ) = 1 := congrArg Fin.val he
          omega
        have hpr : banks.slots.row ≠ banks.slots.position := by
          intro he
          have hh : (2 : ℕ) = 0 := congrArg Fin.val he
          omega
        have hPos : a.regs banks.slots.position = ν.val := by
          simp only [a, SelectedFactorRowSlots.setInputs, Data.set_regs_of_ne hp, Data.set_regs_self]
        have hRow' : a.regs banks.slots.row = row := by
          simp only [a, SelectedFactorRowSlots.setInputs, Data.set_regs_of_ne hr,
            Data.set_regs_of_ne hpr, Data.set_regs_self]
        obtain ⟨y, hy, hyReady, hyBits, hyFrame⟩ :=
          canonical_active_selector_execBounded task hD diamond hLabels S layout data κ p ν σ parentLetter position
            construction hValid hData hLayout tower hStar hStage memory provider (ζ ν) (hζ ν) (hEval ν σ) hb
            hProvider hm assets ha hPos ((Data.set_regs_self ..).trans (hChildLetter σ)) hRow' hRow hFit hBelow
            (hScalars ν).1 (hScalars ν).2
        exact ⟨y, hy.mono (canonical_active_selector_time_ge j jStar N parentCost _), hyReady, hyBits, hyFrame⟩)
  refine ⟨?_, ?_⟩
  · intro x q a row hx hRow hEnd hFit hBelow
    obtain ⟨model, hm, hArity, hPad, hState⟩ := hx
    obtain ⟨y, hy, hyState, hyBits, hyFrame⟩ := (hCall model hm hArity hPad).exec x q a row hState
      hRow hEnd hFit hBelow
    exact ⟨y, hy, ⟨model, hm, hArity, hPad, hyState⟩, hyBits, hyFrame⟩
  · intro x y hx hr hMem
    apply canonical_selector_factor_ready_frame p parentLetter position memory hStackRoom hb.term_room.identity x y hx hr
    intro a ha
    exact hMem a (.inl (ha.trans_le (canonical_selector_slice_mono _ _ _ (by decide : (12 : Fin 20) ≤ 14))))

end DesignPIR.Lib.TreeServers
