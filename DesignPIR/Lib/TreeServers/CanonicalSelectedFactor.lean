import DesignPIR.Lib.TreeServers.CanonicalGenuineFactor
import DesignPIR.Lib.TreeServers.NonrootTableFactors

/-! Connect the selected factor scan to the genuine and padded selector rows. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM Finset RamKit Summaries SummariesAlt Tables TreeBuild TreeClient

set_option autoImplicit false

noncomputable def canonicalSelectedFactorCode (jStar d : ℕ)
    (parent : Code Basis.standard (recursiveSelectorRegisters 7 d)) :
    Code Basis.standard (recursiveSelectorFactorRegisters 7 (recursiveSelectorRegisters 7 d)) :=
  let banks := canonicalSelectorFactorBanks jStar d
  selectedNonrootFactorCode banks.slots banks.arity banks.len banks.diamond banks.padding
    (recursiveGenuineSelectorFactorCode jStar banks parent)

theorem canonical_factor_reg_away_from_padding {parent i : ℕ}
    (h : canonicalFactorPersistentReg parent i) :
    (3 ≤ i ∧ i ≤ 6) ∨ 13 ≤ i := by
  simp only [canonicalFactorPersistentReg, canonicalFactorFixedReg, List.mem_cons, List.not_mem_nil, or_false] at h
  omega

set_option maxHeartbeats 1200000 in
open Classical in
/-- Each genuine position uses the selector row from the corresponding terminal word.
The padded positions remain executable with the same stage invariant. -/
theorem canonical_selected_factor_row_call
    {DB Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
    {D e j jStar childStage m d W L N base stride preorder moduli stack stackWords readOnlyEnd count cost : ℕ}
    {labels : TruncationLabels j jStar}
    (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (hLabels : labels.Valid)
    (S : BlockSummaryFamily Alphabet labels) (κ : I) (p : TabulationPair Alphabet labels)
    (hChild : truncationBlocks j jStar ≤ lagrangeWidth childStage)
    (pad : Fin (lagrangeWidth jStar) → Alphabet)
    (position : SelectorTarget X e j ≃ Fin N)
    (letter : (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin (2 ^ m))
    (words : Fin 7 → ℕ) (memory : ℕ → ℕ) (ws : SelectorUnitEntryWorkspace)
    (regions : SelectorFactorRegions)
    (provider : Code Basis.standard (recursiveSelectorRegisters 7 d))
    (hW : 0 < W) :
    let native := recursiveSelectorProviderSlots 7 d
    let banks := canonicalSelectorFactorBanks jStar d
    let C := maskLength N (2 ^ jStar)
    let ready := CanonicalFactorState native words memory readOnlyEnd j jStar preorder moduli stack stackWords
      W base stride (d + 1) N ws
    ∀ model : Data banks.size,
    model.regs banks.arity = truncationBlocks j jStar →
    model.regs banks.len = C →
    model.regs banks.diamond = (letter pad).val →
    readOnlyEnd ≤ regions.rows → stack + stackWords ≤ regions.rows →
    (canonicalSelectorTermWorkspace base stride (d + 1)).one < regions.rows →
    readOnlyEnd ≤ regions.descriptors → stack + stackWords ≤ regions.descriptors →
    (canonicalSelectorTermWorkspace base stride (d + 1)).one < regions.descriptors →
    (∀ (x : Data banks.size) (ν : Fin (truncationBlocks j jStar)) (σ : Fin (lagrangeWidth jStar) → Alphabet)
      (row : ℕ), ready model x →
      regions.rows ≤ row → row + C ≤ regions.rows + count * C →
      Fits W (row + C) → row + C ≤ L →
      ∃ y, ExecBounded W L (recursiveGenuineSelectorFactorCode jStar banks provider)
        (banks.slots.setInputs x ν.val (letter σ).val row) y cost ∧ ready model y ∧
        BitsAt row y.mem (fun t => cubeCoeff
          (fun q => (TreeTasks.maskedChild task hD diamond hLabels S).selectors q (κ, p) ν σ)
          (((selectorOrdinal position (2 ^ jStar)).symm t).val)) ∧
        ∀ addr, OutsideWords row C addr → OutsideWords regions.scratch regions.scratchWords addr →
          y.mem addr = x.mem addr) →
    SelectedFactorRowCall W L (max cost (4 * C + 8) + 2) count regions
      (canonicalSelectedFactorCode jStar d provider) banks.slots (fun a => (letter a).val)
      (nonrootTableCoefficients task hD diamond hLabels S κ p hChild pad position jStar) (ready model) := by
  intro native banks C ready model hArity hLen hDiamond hRead hStack hOne hDescRead hDescStack hDescOne hActive
  have place : RecursiveSelectorFactorPlacement banks := canonical_selector_factor_placement jStar d
  have hLenPos : 0 < C := by
    have hZero : 0 ∈ Finset.range (min N (2 ^ jStar) + 1) := mem_range.mpr (Nat.zero_lt_succ _)
    have h : N.choose 0 ≤ C :=
      Finset.single_le_sum (f := N.choose) (fun _ _ => Nat.zero_le _) hZero
    rw [Nat.choose_zero_right] at h
    exact (by decide : 0 < 1).trans_le h
  have hSlots (x : Data banks.size) (i : Fin banks.size) (hi : canonicalFactorPersistentReg (recursiveSelectorRegisters 7 d) i.val)
      (p a row : ℕ) : (banks.slots.setInputs x p a row).regs i = x.regs i := by
    have hVal := canonical_factor_reg_away_from_padding hi
    unfold SelectedFactorRowSlots.setInputs
    apply (Data.set_regs_of_ne (show i ≠ banks.slots.letter from fun h => by
      have hEq : i.val = 1 := congrArg Fin.val h
      omega) _).trans
    apply (Data.set_regs_of_ne (show i ≠ banks.slots.position from fun h => by
      have hEq : i.val = 0 := congrArg Fin.val h
      omega) _).trans
    exact Data.set_regs_of_ne (fun h => by have hEq : i.val = 2 := congrArg Fin.val h; omega) _
  have hPad (i : Fin banks.size) (hi : canonicalFactorPersistentReg (recursiveSelectorRegisters 7 d) i.val) :
      ∀ k, banks.padding k ≠ i := by
    have hVal := canonical_factor_reg_away_from_padding hi
    intro k he
    have hv := congrArg Fin.val he
    fin_cases k <;> first
      | change 2 = i.val at hv; omega
      | change 7 = i.val at hv; omega
      | change 1 = i.val at hv; omega
      | change 8 = i.val at hv; omega
      | change 9 = i.val at hv; omega
      | change 10 = i.val at hv; omega
      | change 11 = i.val at hv; omega
      | change 12 = i.val at hv; omega
  refine selected_nonroot_factor_row_call (D := truncationBlocks j jStar) regions banks.slots banks.arity banks.len banks.diamond banks.padding
    place.padding place.pad_row place.pad_letter place.pad_diamond _ (fun a => (letter a).val) pad _ (ready model)
    hW hLenPos ?_ ?_ ?_ ?_ ?_
  · intro x p σ row hx
    have hFix (i : Fin banks.size) (hi : canonicalFactorFixedReg i.val) :
        (banks.slots.setInputs x p.val (letter σ).val row).regs i = model.regs i :=
      (hSlots x i (.inl hi) _ _ _).trans (hx.fixed i hi)
    refine ⟨?_, Data.set_regs_self .., ?_, (hFix _ (by change 4 ∈ _; decide)).trans hArity,
      (hFix _ (by change 5 ∈ _; decide)).trans hLen, (hFix _ (by change 6 ∈ _; decide)).trans hDiamond⟩
    · exact (Data.set_regs_of_ne (fun h => by have he : (0 : ℕ) = 1 := congrArg Fin.val h; omega) _).trans
        (Data.set_regs_self ..)
    · exact (Data.set_regs_of_ne (fun h => by have he : (2 : ℕ) = 1 := congrArg Fin.val h; omega) _).trans
        ((Data.set_regs_of_ne (fun h => by have he : (2 : ℕ) = 0 := congrArg Fin.val h; omega) _).trans
          (Data.set_regs_self ..))
  · intro x q σ row hx hν hRow hEnd hFit hBelow
    let ν : Fin (truncationBlocks j jStar) := ⟨q.val, hν⟩
    have hCast : Fin.castLE hChild ν = q := Fin.ext rfl
    obtain ⟨y, hy, hyReady, hyBit, hyFrame⟩ := hActive x ν σ row hx hRow hEnd hFit hBelow
    refine ⟨y, hy, hyReady, ?_, hyFrame⟩
    intro t
    rw [nonrootTableCoefficients, stage_word_algebra_map_bit, ← hCast,
      nonroot_table_factor_bits_active]
    exact hyBit t
  · intro q σ t hq
    rw [nonrootTableCoefficients, stage_word_algebra_map_bit, nonroot_table_factor_bits_padding _ _ _ _ _ _ _ _ _ _ _ _ hq]
    by_cases he : σ = pad
    · subst σ
      split <;> simp_all
      decide
    · have hne : (letter σ).val ≠ (letter pad).val := fun h => he (letter.injective (Fin.ext h))
      simp [he, hne]
  · intro x y q σ row hx hRow hm hr
    exact hx.frame_below (limit := regions.rows)
      (fun i hi => (hr i (hPad i hi)).trans (hSlots x i hi _ _ _))
      (fun addr ha => hm addr (.inl (ha.trans_le hRow))) hRead hStack hOne
  · intro x y hx hr hm
    exact hx.frame_below (limit := regions.descriptors) (fun k _ => congrFun hr k)
      (fun addr ha => hm addr (.inl ha)) hDescRead hDescStack hDescOne

end DesignPIR.Lib.TreeServers
