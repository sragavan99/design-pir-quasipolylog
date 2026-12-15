import DesignPIR.Lib.RTreeTime.DirectFinalSummaryInit
import DesignPIR.Lib.TreeServers.CanonicalLeafOccupiedTime

/-! Initialize the direct terminal summary interpreter's stack from arbitrary memory. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM RamKit Summaries SummariesAlt Tables TreeMain TreeServers TwoServers

open private leaf_stage_budget_of_cube from DesignPIR.Lib.TreeServers.CanonicalLeafOccupiedTime

set_option autoImplicit false

private abbrev directFinalSummaryStackSetupSlots (level : ℕ) :
    Fin 8 → Fin (directFinalSummaryOracleRegisters level + 194) :=
  ![4, 5, 6, 7, 8, 9, 76, 11]

/-- The clear pass uses the six vacant loop registers before the sweep starts. -/
abbrev directFinalSummaryStackClearBank {r level : ℕ}
    (native : Fin (directFinalSummaryOracleRegisters level + 194) → Fin r) : Fin 6 → Fin r :=
  native ∘ directFinalSummaryStackSetupSlots level ∘ Fin.castAdd 2

private theorem direct_final_summary_stack_clear_bank_val (level : ℕ) (i : Fin 6) :
    (directFinalSummaryStackClearBank (level := level) id i).val = 4 + i.val := by
  fin_cases i <;> rfl

/-- The stack setup scratch registers are disjoint from the whole coordinate callback. -/
theorem direct_final_summary_stack_clear_ne_callback {r level : ℕ}
    {native : Fin (directFinalSummaryOracleRegisters level + 194) → Fin r}
    (hNative : native.Injective) (i : Fin 6) (k : Fin (directFinalSummaryOracleRegisters level + 184)) :
    directFinalSummaryStackClearBank native i ≠ directFinalSummaryCallbackBank native k := by
  intro h
  have hv := congrArg Fin.val (hNative h)
  change (directFinalSummaryStackClearBank (level := level) id i).val = k.val + 10 at hv
  rw [direct_final_summary_stack_clear_bank_val] at hv
  have := i.isLt
  omega

/-- The stack setup scratch registers are disjoint from the loop's four inputs. -/
theorem direct_final_summary_stack_clear_ne_output {r level : ℕ}
    {native : Fin (directFinalSummaryOracleRegisters level + 194) → Fin r}
    (hNative : native.Injective) (i : Fin 6) (k : Fin 4) :
    directFinalSummaryStackClearBank native i ≠ directFinalSummaryOutputBank native k := by
  intro h
  have hv := congrArg Fin.val (hNative h)
  change (directFinalSummaryStackClearBank (level := level) id i).val = k.val at hv
  rw [direct_final_summary_stack_clear_bank_val] at hv
  have := k.isLt
  omega

private def directFinalSummaryStackSizeCode (jStar : ℕ) : Code Basis.standard 8 :=
  .seq (.op (.copy 0 6)) <|
  .seq (.op (.const 2 jStar)) <|
  .seq (.op (.bin .sub 1 7 2)) <|
  .seq (.op (.const 2 (2 * jStar + 1))) <|
  .seq (.op (.bin .add 2 1 2)) <|
  .seq (.op (.bin .mul 1 1 2)) <|
  .seq (.op (.const 2 1)) (.op (.bin .add 1 1 2))

/-- Size and zero the exact interpreter stack block before reading any saved stack word. -/
def directFinalSummaryStackClearCode {r level : ℕ}
    (native : Fin (directFinalSummaryOracleRegisters level + 194) → Fin r) (jStar : ℕ) :
    Code Basis.standard r :=
  .seq ((directFinalSummaryStackSizeCode jStar).rename (native ∘ directFinalSummaryStackSetupSlots level))
    (nonrootEntryStackClearCode.rename (directFinalSummaryStackClearBank native))

/-- Eight instructions derive the stack length before the shared clear loop. -/
def directFinalSummaryStackClearTime (j jStar : ℕ) : ℕ :=
  4 * canonicalSelectorStackWords jStar (j - jStar) + 14

private theorem direct_final_summary_stack_setup_injective (level : ℕ) :
    (directFinalSummaryStackSetupSlots level).Injective := by
  have hVals : (![4, 5, 6, 7, 8, 9, 76, 11] : Fin 8 → ℕ).Injective := by decide
  intro i k h
  have hVal (i : Fin 8) : (directFinalSummaryStackSetupSlots level i).val =
      (![4, 5, 6, 7, 8, 9, 76, 11] : Fin 8 → ℕ) i := by fin_cases i <;> rfl
  apply hVals
  simpa only [hVal] using congrArg Fin.val h

private theorem direct_final_summary_stack_size_execBounded
    {W L j jStar stack : ℕ} {x : Data 8}
    (hStack : x.regs 6 = stack) (hStage : x.regs 7 = j) (hj : jStar < j)
    (hFit : Fits W (stack + canonicalSelectorStackWords jStar (j - jStar))) :
    ∃ y, ExecBounded W L (directFinalSummaryStackSizeCode jStar) x y 8 ∧
      y.regs 0 = stack ∧ y.regs 1 = canonicalSelectorStackWords jStar (j - jStar) ∧ y.mem = x.mem := by
  let depth := j - jStar
  let factor := depth + (2 * jStar + 1)
  let words := canonicalSelectorStackWords jStar depth
  change Fits W (stack + words) at hFit
  have hDepth : 0 < depth := Nat.sub_pos_of_lt hj
  have hWords : depth * factor + 1 = words := by
    unfold words factor canonicalSelectorStackWords
    rw [show depth + (2 * jStar + 1) = 2 * jStar + depth + 1 by omega]
  have hFactor : factor ≤ words :=
    (Nat.le_mul_of_pos_left factor hDepth).trans (Nat.le_add_right ..) |>.trans hWords.le
  have hSmall (k : ℕ) (hk : k ≤ factor) : Fits W k := hFit.of_le ((hk.trans hFactor).trans (Nat.le_add_left ..))
  have hProd : Fits W (depth * factor) := hFit.of_le (by omega)
  have hSum : Fits W (depth * factor + 1) := hFit.of_le (by omega)
  obtain ⟨y, hy, hPost⟩ : ∃ y, Exec W (directFinalSummaryStackSizeCode jStar) x y 8 ∧
      y.regs 0 = stack ∧ y.regs 1 = words ∧ y.mem = x.mem := by
    unfold directFinalSummaryStackSizeCode
    wram_exec (disch := first | assumption | apply hSmall; unfold factor; omega)
      [hStack, hStage, hProd, hSum, ← show depth = j - jStar from rfl,
        ← show factor = depth + (2 * jStar + 1) from rfl]
    wram_simp [hWords, depth, factor]
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by unfold directFinalSummaryStackSizeCode; repeat' constructor) hy.within, hPost⟩

/-- Clearing only the interpreter stack leaves the prepared coordinate and entry inputs available. -/
theorem direct_final_summary_stack_clear_execBounded
    {r level W L j jStar stack : ℕ} {x : Data r}
    (native : Fin (directFinalSummaryOracleRegisters level + 194) → Fin r)
    (hNative : native.Injective)
    (hW : 0 < W) (hStage : x.regs (directFinalSummaryGeneratorBank native 1) = j)
    (hStack : x.regs (directFinalSummaryStackReg native) = stack) (hj : jStar < j)
    (hFit : Fits W (stack + canonicalSelectorStackWords jStar (j - jStar)))
    (hBound : stack + canonicalSelectorStackWords jStar (j - jStar) ≤ L) :
    let words := canonicalSelectorStackWords jStar (j - jStar)
    ∃ y, ExecBounded W L (directFinalSummaryStackClearCode native jStar) x y
      (directFinalSummaryStackClearTime j jStar) ∧
      (∀ k < words, Fits W (y.mem (stack + k))) ∧ FrameWords x y stack words ∧
      (∀ k, (∀ i, directFinalSummaryStackClearBank native i ≠ k) → y.regs k = x.regs k) := by
  let bank := native ∘ directFinalSummaryStackSetupSlots level
  let clearBank := directFinalSummaryStackClearBank native
  have hBank : bank.Injective := hNative.comp (direct_final_summary_stack_setup_injective level)
  have hClear : clearBank.Injective := hBank.comp (Fin.castAdd_injective ..)
  obtain ⟨a, ha, ⟨haStack, haWords, haMem⟩, _⟩ := execBounded_rename_post (x := x) hBank
    (direct_final_summary_stack_size_execBounded (x := x.comap bank) hStack hStage hj hFit)
  obtain ⟨y, hy, _, hyFit, hyMem, _, _, hyKeep⟩ :=
    nonroot_entry_stack_clear_execBounded clearBank hClear hW haStack haWords hFit hBound
  refine ⟨y, (ha.seq hy).mono ?_, hyFit, ?_, ?_⟩
  · unfold directFinalSummaryStackClearTime
    omega
  · intro i hi
    exact (hyMem i hi).trans (congrFun haMem i)
  · intro k hk
    apply (hyKeep k hk).trans
    apply ha.regs_eq
    apply Code.preserves_rename_of_forall
    intro i hi
    have hNe (j : Fin 6) : Fin.castAdd 2 j ≠ i := by
      intro h
      apply hk j
      exact (congrArg bank h).trans hi
    have h0 : i ≠ 0 := (hNe 0).symm
    have h1 : i ≠ 1 := (hNe 1).symm
    have h2 : i ≠ 2 := (hNe 2).symm
    simp [directFinalSummaryStackSizeCode, Code.Preserves, Op.dest, Op.bin,
      Ne.symm h0, Ne.symm h1, Ne.symm h2]

/-- Stack initialization has a uniform stage-power allowance. -/
theorem direct_final_summary_stack_clear_time_le {J j jStar level : ℕ}
    (hStar : 1 ≤ jStar) (hj : jStar ≤ j) (hTop : j ≤ J) :
    (directFinalSummaryStackClearTime j jStar : ℝ) ≤
      (2 : ℝ) ^ (69 * (J : ℝ) ^ (2 * level + 3)) := by
  let S := twoSummarySlotWords J
  have hJ := hStar.trans (hj.trans hTop)
  have hS : 1 ≤ S := Nat.one_le_two_pow
  have hStack : canonicalSelectorStackWords jStar (j - jStar) ≤ S := by
    rw [canonical_selector_stack_words_eq]
    exact (twoSummary_stack_le_slot (hStar.trans hj) hj).trans (canonical_selector_summary_slot_le hTop)
  have hTime : directFinalSummaryStackClearTime j jStar ≤ 32 * S := by
    unfold directFinalSummaryStackClearTime
    omega
  have hCube : 1 ≤ J ^ 3 := Nat.one_le_pow _ _ hJ
  apply leaf_stage_budget_of_cube hJ
  refine hTime.trans ?_
  change 2 ^ 5 * 2 ^ (64 * J ^ 3) ≤ 2 ^ (69 * J ^ 3)
  rw [← pow_add]
  exact Nat.pow_le_pow_right two_pos (by omega)

end DesignPIR.Lib.RTreeTime
