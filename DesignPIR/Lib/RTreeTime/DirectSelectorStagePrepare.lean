import DesignPIR.Lib.RTreeTime.DirectSelectorAncestry
import DesignPIR.Lib.RTreeTime.DirectSelectorStageFactor
import DesignPIR.Lib.RTreeTime.DirectTreeEntryGenerator
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-! Prepare the native selection, row and product banks of an array-backed successor. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM Finset RamKit Summaries SummariesAlt Tables TreeBuild TreeClient TreeMain TreeServers

open private copyBank_preserves_register from DesignPIR.Lib.TreeServers.RecursiveSelectorBanks
open private selectorScalarAddressCode selector_scalar_address_exec
  from DesignPIR.Lib.TreeServers.RecursiveSelectorScalar
open private termKernelCode term_kernel_exec termAddressBank
  from DesignPIR.Lib.TreeServers.CanonicalSelectorTermSetup
open private nonroot_slice_end_le destination_value destinationNumbers componentBank
    componentBank_val componentBank_injective outside_component_bank layoutArgs layout_args_exec
    layout_regOnly select_row_regOnly canonical_nonroot_layout_bound rowArgs row_args_exec
    ancestorNumbersCode canonical_ancestor_numbers_exec sliceCode canonical_slice_code_exec
  from DesignPIR.Lib.TreeServers.CanonicalNonrootRowSetup

set_option autoImplicit false

private abbrev stageBanks (d : ℕ) := recursiveSelectorLevelBanks 7 d
private abbrev stageHeader (d : ℕ) := (recursiveSelectorProviderSlots 7 (d + 1)).global
private abbrev stageFactor (d : ℕ) := (stageBanks d).rows ∘ (stageBanks d).call

private def stageDimensionBank (d : ℕ) (i : Fin 16) : Fin (CanonicalNonrootRegisters d) :=
  (stageBanks d).product (Fin.castLE (by decide) i)

private def stageAddressBank (d : ℕ) (i : Fin 16) : Fin (CanonicalNonrootRegisters d) :=
  (stageBanks d).product ⟨16 + i.val, by have := i.isLt; omega⟩

private theorem stage_dimension_value (d : ℕ) (i : Fin 16) :
    (stageDimensionBank d i).val = i.val := Nat.zero_add _

private theorem stage_address_value (d : ℕ) (i : Fin 16) :
    (stageAddressBank d i).val = 16 + i.val := Nat.zero_add _

private theorem stage_dimension_injective (d : ℕ) : (stageDimensionBank d).Injective :=
  fun i k h => Fin.ext ((stage_dimension_value d i).symm.trans
    ((congrArg Fin.val h).trans (stage_dimension_value d k)))

private theorem stage_address_injective (d : ℕ) : (stageAddressBank d).Injective :=
  fun i k h => Fin.ext (Nat.add_left_cancel ((stage_address_value d i).symm.trans
    ((congrArg Fin.val h).trans (stage_address_value d k))))

private def stageAddressCode (jStar level : ℕ) : Code Basis.standard 16 :=
  .seq (.op (.const 3 (answerProviderSlice level 12))) <|
  .seq (.op (.bin .mul 3 3 1)) <|
  .seq (.op (.bin .add 4 0 3)) <|
  .seq (.op (.bin .add 5 4 1)) <|
  .seq (.op (.bin .add 6 5 1)) <|
  .seq (.op (.bin .add 7 6 1)) <|
  .seq (.op (.bin .add 8 7 1)) <|
  .seq (.op (.bin .add 9 8 1)) <|
  .seq (.op (.bin .add 10 9 1)) <|
  .seq (.op (.const 11 1)) <|
  .seq (.op (.const 3 (level * jStar))) <|
  .seq (.op (.bin .sub 12 2 3)) <|
  .seq (.op (.bin .add 12 12 11)) <|
  .seq (.op (.bin .shiftLeft 12 11 12)) <|
  .seq (.op (.bin .sub 12 12 11)) (.op (.const 13 (alphabetBits jStar level)))

private def stageInitSources (d : ℕ) : Fin 4 → Fin (CanonicalNonrootRegisters d) :=
  ![stageHeader d 0, stageHeader d 3, stageHeader d 4, stageHeader d 0]

private def stageInitTargets (d : ℕ) : Fin 4 → Fin (CanonicalNonrootRegisters d) :=
  ![stageDimensionBank d 0, stageAddressBank d 0, stageAddressBank d 1, stageAddressBank d 2]

private def stageInstallSource (d : ℕ) : Fin 17 → Fin (CanonicalNonrootRegisters d) :=
  ![stageAddressBank d 12, stageAddressBank d 13, stageAddressBank d 4,
    stageAddressBank d 4, stageAddressBank d 5, stageAddressBank d 6, stageDimensionBank d 3,
    stageDimensionBank d 2, stageHeader d 1, stageHeader d 2, stageDimensionBank d 1,
    stageAddressBank d 8, stageAddressBank d 9, stageAddressBank d 6, stageAddressBank d 7,
    stageAddressBank d 10, stageDimensionBank d 10]

private def stageInstallTarget (d : ℕ) (i : Fin 17) : Fin (CanonicalNonrootRegisters d) :=
  canonicalNonrootSetupDestinations d (Fin.castLE (by decide) i)

/-- Compute the address and numeric inputs of the array selector and its product in the native banks. -/
def directSelectorStagePreludeCode (jStar d : ℕ) : Code Basis.standard (CanonicalNonrootRegisters d) :=
  .seq (copyBank (stageInitSources d) (stageInitTargets d) (stageAddressBank d 3)) <|
  .seq ((canonicalRowDimensionsCode jStar (d + 1)).rename (stageDimensionBank d)) <|
  .seq ((stageAddressCode jStar (d + 1)).rename (stageAddressBank d))
    (copyBank (stageInstallSource d) (stageInstallTarget d) (stageAddressBank d 3))

/-- The stage installs its factor state before setting up the outer row and product banks. -/
def directSelectorStagePrepareCode (jStar d : ℕ)
    (factorPrepare : Code Basis.standard (CanonicalNonrootRegisters d)) :
    Code Basis.standard (CanonicalNonrootRegisters d) :=
  .seq factorPrepare (directSelectorStagePreludeCode jStar d)

def directSelectorStagePreludeTime (J jStar d : ℕ) : ℕ :=
  canonicalRowDimensionsTime J jStar (d + 1) + 39

/-- Word and slice bounds for the array selector and its native product. -/
structure DirectSelectorStagePreludeBounds (W L J jStar d H stride : ℕ) : Prop where
  stage : (d + 1) * jStar ≤ J
  power : Fits W (2 ^ (J + 1))
  digit : Fits W (2 ^ alphabetBits jStar (d + 1))
  caps : ∀ i ≤ d + 1, Fits W ((selectorDegree jStar i + 2) * (J + 1) ^ 2)
  dimensions : ∀ i ≤ d + 1, Fits W (targetLength J jStar (i + 1) * (targetLength J jStar i + 1))
  room : CanonicalNonrootSliceRoom stride (lagrangeWidth (J - (d + 1) * jStar))
    (targetLength J jStar (d + 1)) (selectorDegree jStar (d + 1)) (queryCap J jStar (d + 1))
    (lagrangeQueryCap (J - (d + 1) * jStar))
  fits : Fits W (canonicalSelectorProviderBase H stride + canonicalSelectorProviderSpan stride (d + 1))
  bound : canonicalSelectorProviderBase H stride + canonicalSelectorProviderSpan stride (d + 1) ≤ L

private theorem stage_install_value (d : ℕ) (i : Fin 17) :
    (stageInstallTarget d i).val = destinationNumbers (Fin.castLE (by decide) i) :=
  destination_value d _

private theorem stage_install_injective (d : ℕ) : (stageInstallTarget d).Injective := by
  have hi : ∀ i k : Fin 17, destinationNumbers (Fin.castLE (by decide) i) =
      destinationNumbers (Fin.castLE (by decide) k) → i = k := by decide
  intro i k h
  exact hi i k ((stage_install_value d i).symm.trans ((congrArg Fin.val h).trans (stage_install_value d k)))

private theorem stage_install_target_range (d : ℕ) (i : Fin 17) :
    (stageInstallTarget d i).val < 76 ∧ 32 ≤ (stageInstallTarget d i).val ∧
    (stageInstallTarget d i).val ≠ 64 ∧ (stageInstallTarget d i).val ≠ 65 ∨
    83 ≤ (stageInstallTarget d i).val ∧ (stageInstallTarget d i).val < 95 := by
  rw [stage_install_value]
  fin_cases i <;> decide

private def stageSourceNumbers : Fin 17 → ℕ :=
  ![28, 29, 20, 20, 21, 22, 3, 2, 77, 78, 1, 24, 25, 22, 23, 26, 10]

private theorem stage_install_source_value (d : ℕ) (i : Fin 17) :
    (stageInstallSource d i).val = stageSourceNumbers i := by
  fin_cases i <;> rfl

private def stageInitNumbers : Fin 4 → ℕ := ![0, 16, 17, 18]

private theorem stage_init_target_value (d : ℕ) (i : Fin 4) :
    (stageInitTargets d i).val = stageInitNumbers i := by
  fin_cases i <;> rfl

private theorem stage_init_target_lt (d : ℕ) (i : Fin 4) : (stageInitTargets d i).val < 32 := by
  rw [stage_init_target_value]
  fin_cases i <;> decide

private theorem stage_install_separate (d : ℕ) (i k : Fin 17) :
    stageInstallSource d i ≠ stageInstallTarget d k := by
  have hs : (stageInstallSource d i).val < 32 ∨
      76 ≤ (stageInstallSource d i).val ∧ (stageInstallSource d i).val < 83 := by
    rw [stage_install_source_value]
    fin_cases i <;> decide
  have ht := stage_install_target_range d k
  intro h
  have hv := congrArg Fin.val h
  rcases hs with hs | hs <;> rcases ht with ht | ht <;> omega

private theorem stage_init_injective (d : ℕ) : (stageInitTargets d).Injective := by
  have hi : ∀ i k : Fin 4, stageInitNumbers i = stageInitNumbers k → i = k := by decide
  intro i k h
  exact hi i k ((stage_init_target_value d i).symm.trans ((congrArg Fin.val h).trans (stage_init_target_value d k)))

private theorem stage_init_separate (d : ℕ) (i k : Fin 4) :
    stageInitSources d i ≠ stageInitTargets d k := by
  have hs : 76 ≤ (stageInitSources d i).val := by
    fin_cases i
    · exact Nat.le_refl 76
    · exact (show 76 ≤ 79 by decide)
    · exact (show 76 ≤ 80 by decide)
    · exact Nat.le_refl 76
  have ht := stage_init_target_lt d k
  intro h
  have hv := congrArg Fin.val h
  omega

private theorem stage_prelude_preserves {d jStar : ℕ} (i : Fin (CanonicalNonrootRegisters d))
    (hi : 32 ≤ i.val) (ht : ∀ k, stageInstallTarget d k ≠ i) :
    (directSelectorStagePreludeCode jStar d).Preserves i := by
  unfold directSelectorStagePreludeCode
  have hInit (k : Fin 4) : stageInitTargets d k ≠ i := by
    have hk := stage_init_target_lt d k
    intro h
    have hv := congrArg Fin.val h
    omega
  have hDim (k : Fin 16) : stageDimensionBank d k ≠ i := by
    intro h
    have hv := congrArg Fin.val h
    rw [stage_dimension_value] at hv
    have := k.isLt
    omega
  have hAddr (k : Fin 16) : stageAddressBank d k ≠ i := by
    intro h
    have hv := congrArg Fin.val h
    rw [stage_address_value] at hv
    have := k.isLt
    omega
  exact ⟨copyBank_preserves_register _ _ _ _ (hAddr 3) hInit,
    Code.preserves_rename_of_forall_ne _ _ _ hDim,
    Code.preserves_rename_of_forall_ne _ _ _ hAddr,
    copyBank_preserves_register _ _ _ _ (hAddr 3) ht⟩

/-- The outer prelude leaves the provider header available to each subsequent call. -/
theorem direct_selector_stage_prelude_preserves_global (jStar d : ℕ) (i : Fin 7) :
    (directSelectorStagePreludeCode jStar d).Preserves (stageHeader d i) := by
  have hi : (stageHeader d i).val = 76 + i.val := rfl
  refine stage_prelude_preserves _ (by omega) ?_
  intro k he
  have ht := stage_install_target_range d k
  have hv := congrArg Fin.val he
  have := i.isLt
  rcases ht with ht | ht <;> omega

/-- A mounted factor preparation that keeps the global header gives a stage with the same frame. -/
theorem direct_selector_stage_prepare_preserves_global (jStar d : ℕ)
    (factorPrepare : Code Basis.standard (CanonicalNonrootRegisters d))
    (i : Fin 7) (hFactor : factorPrepare.Preserves (stageHeader d i)) :
    (directSelectorStagePrepareCode jStar d factorPrepare).Preserves (stageHeader d i) :=
  ⟨hFactor, direct_selector_stage_prelude_preserves_global jStar d i⟩

private theorem stage_prelude_preserves_record (jStar d : ℕ) (i : Fin 2) :
    (directSelectorStagePreludeCode jStar d).Preserves ((stageBanks d).selection (Fin.castLE (by decide) i)) := by
  let r := (stageBanks d).selection (Fin.castLE (by decide) i)
  have hi : r.val = 64 + i.val := rfl
  refine stage_prelude_preserves r (by omega) ?_
  intro k he
  have ht := stage_install_target_range d k
  have hv := congrArg Fin.val he
  have := i.isLt
  rcases ht with ht | ht <;> omega

/-- The mounted factor setup and outer prelude preserve the incoming record pointer. -/
theorem direct_selector_stage_prepare_preserves_record (jStar d : ℕ)
    (factorPrepare : Code Basis.standard (CanonicalNonrootRegisters d))
    (hFactor : factorPrepare.Preserves (decodingWeightProviderRegs (d + 1)).record) :
    (directSelectorStagePrepareCode jStar d factorPrepare).Preserves
      (decodingWeightProviderRegs (d + 1)).record :=
  ⟨hFactor, stage_prelude_preserves_record jStar d 0⟩

/-- The mounted factor setup and outer prelude preserve the incoming selection mask. -/
theorem direct_selector_stage_prepare_preserves_mask (jStar d : ℕ)
    (factorPrepare : Code Basis.standard (CanonicalNonrootRegisters d))
    (hFactor : factorPrepare.Preserves (decodingWeightProviderRegs (d + 1)).mask) :
    (directSelectorStagePrepareCode jStar d factorPrepare).Preserves
      (decodingWeightProviderRegs (d + 1)).mask :=
  ⟨hFactor, stage_prelude_preserves_record jStar d 1⟩

private theorem stage_prelude_preserves_factor (jStar d : ℕ) (i : Fin (stageBanks d).factor.size) :
    (directSelectorStagePreludeCode jStar d).Preserves (stageFactor d i) := by
  have hi : (stageFactor d i).val = 83 + (12 + i.val) := rfl
  refine stage_prelude_preserves _ (by omega) ?_
  intro k he
  have ht := stage_install_target_range d k
  have hv := congrArg Fin.val he
  rcases ht with ht | ht <;> omega

private structure StageAddressValues (H stride J jStar level : ℕ) (x : Data 16) : Prop where
  source : x.regs 4 = nonrootSliceBase H stride level 12
  row : x.regs 5 = nonrootSliceBase H stride level 13
  metadata : x.regs 6 = nonrootSliceBase H stride level 14
  identity : x.regs 7 = nonrootSliceBase H stride level 15
  scratch : x.regs 8 = nonrootSliceBase H stride level 16
  descriptor : x.regs 9 = nonrootSliceBase H stride level 17
  rank : x.regs 10 = nonrootSliceBase H stride level 18
  width : x.regs 12 = lagrangeWidth (J - level * jStar)
  bits : x.regs 13 = (depirLevelBounds J jStar level).alphabetLog

private theorem direct_stage_address_exec {W L H stride J jStar level : ℕ} {x : Data 16}
    (hH : x.regs 0 = H) (hStride : x.regs 1 = stride) (hJ : x.regs 2 = J)
    (hPositive : 1 ≤ stride) (hStage : level * jStar ≤ J) (hPower : Fits W (2 ^ (J + 1)))
    (hBits : Fits W (alphabetBits jStar level))
    (hEnd : Fits W (nonrootSliceBase H stride level 18)) :
    ∃ y, ExecBounded W L (stageAddressCode jStar level) x y 16 ∧
      StageAddressValues H stride J jStar level y ∧ y.mem = x.mem := by
  let k := answerProviderSlice level 12
  have hK : answerProviderSlice level 12 = k := rfl
  have hKle : k ≤ k * stride := Nat.le_mul_of_pos_right _ hPositive
  have hSlice (i : Fin 20) (hi : 12 ≤ i.val) :
      nonrootSliceBase H stride level i = H + k * stride + (i.val - 12) * stride := by
    change H + answerProviderSlice level i * stride = _
    rw [show answerProviderSlice level i = k + (i.val - 12) by
      unfold k answerProviderSlice; omega, Nat.add_mul, Nat.add_assoc]
  have hEnd' : Fits W (H + k * stride + 6 * stride) := by
    rw [hSlice 18 (by decide)] at hEnd
    exact hEnd
  have hSmall (v : ℕ) (hv : v ≤ J + 1) : Fits W v :=
    hPower.of_le (hv.trans Nat.lt_two_pow_self.le)
  have hExp : Fits W (2 ^ (J - level * jStar + 1)) :=
    hPower.of_le (Nat.pow_le_pow_right two_pos (by omega))
  have hWidth := hExp.of_le (Nat.sub_le (2 ^ (J - level * jStar + 1)) 1)
  obtain ⟨y, hy, hPost⟩ : ∃ y, Exec W (stageAddressCode jStar level) x y 16 ∧
      StageAddressValues H stride J jStar level y ∧ y.mem = x.mem := by
    unfold stageAddressCode
    wram_exec (disch := first | assumption | apply hSmall; omega | apply hEnd'.of_le; omega)
      [hH, hStride, hJ, hK, Nat.shiftLeft_eq, Nat.one_mul]
    refine ⟨?_, rfl⟩
    constructor <;> wram_simp [hH, hStride, hJ, hK, Nat.shiftLeft_eq, Nat.one_mul,
      lagrangeWidth, nonroot_alphabet_log, alphabetBits]
    all_goals
      rw [hSlice _ (by decide)]
      norm_num
    all_goals omega
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by unfold stageAddressCode; repeat' constructor)
    hy.within, hPost⟩

private theorem stage_region_bound (H stride d : ℕ) (i : Fin 20) (hi : i.val < 19)
    {words : ℕ} (hw : words ≤ stride) :
    nonrootSliceBase H stride (d + 1) i + words ≤
      canonicalSelectorProviderBase H stride + canonicalSelectorProviderSpan stride (d + 1) := by
  have hend := nonroot_slice_end_le (base := H) (cells := stride) (level := d + 1)
    (i := i) (k := 19) hi hw
  have hspan : (20 * (d + 1) + 19) * stride ≤ (20 * (d + 1 + 1)) * stride :=
    Nat.mul_le_mul_right stride (by omega)
  exact hend.trans (by
    unfold nonrootSliceBase answerProviderSlice canonicalSelectorProviderBase canonicalSelectorProviderSpan
    change H + (16 + 20 * (d + 1) + 19) * stride ≤ H + 16 * stride + _
    rw [Nat.add_assoc 16, Nat.add_mul, ← Nat.add_assoc]
    exact Nat.add_le_add_left hspan _)

private noncomputable def stageInstallValues (J jStar d H stride : ℕ) : Fin 17 → ℕ :=
  let N := targetLength J jStar (d + 1)
  let e := selectorDegree jStar (d + 1)
  let R := canonicalNonrootRegions H stride (d + 1)
  ![lagrangeWidth (J - (d + 1) * jStar), (depirLevelBounds J jStar (d + 1)).alphabetLog,
    R.factors.source, R.factors.source, R.factors.rows, R.factors.descriptors, maskLength N e, e,
    stageModulus jStar, stageFieldDegree jStar, N, R.scratch, R.descriptors, R.factors.descriptors,
    R.identity, R.rank, queryCap J jStar (d + 1)]

private theorem stage_prelude_exec {W L J jStar d H stride : ℕ} {x : Data (CanonicalNonrootRegisters d)}
    (h : DirectSelectorStagePreludeBounds W L J jStar d H stride)
    (hHeader : ∀ i, x.regs (stageHeader d i) =
      canonicalSelectorHeaderWords J jStar H stride H (H + stride) i) :
    ∃ y, ExecBounded W L (directSelectorStagePreludeCode jStar d) x y
      (directSelectorStagePreludeTime J jStar d) ∧
      (∀ i, y.regs (stageInstallTarget d i) = stageInstallValues J jStar d H stride i) ∧
      y.mem = x.mem := by
  let dim := stageDimensionBank d
  let addr := stageAddressBank d
  obtain ⟨a, ha, haMem, haRegs, haKeep⟩ := copyBank_execBounded (B := Basis.standard)
    (stageInitSources d) (stageInitTargets d) (addr 3) (stage_init_injective d)
    (stage_init_separate d) W L x
  have haJ : a.regs (dim 0) = J := (haRegs 0).trans (hHeader 0)
  have haH : a.regs (addr 0) = H := (haRegs 1).trans (hHeader 3)
  have haStride : a.regs (addr 1) = stride := (haRegs 2).trans (hHeader 4)
  have haAddrJ : a.regs (addr 2) = J := (haRegs 3).trans (hHeader 0)
  have hKeepInit (i : Fin (CanonicalNonrootRegisters d)) (hi : 32 ≤ i.val) :
      a.regs i = x.regs i := by
    apply haKeep
    intro k he
    have hv := congrArg Fin.val he
    have := stage_init_target_lt d k
    omega
  obtain ⟨b, hb, ⟨_, hbN, hbE, hbStride, _, hbCap, hbMem⟩, hbKeep⟩ := execBounded_rename_post
    (stage_dimension_injective d)
    (canonical_row_dimensions_execBounded (L := L) (x := a.comap dim)
      (jStar := jStar) (level := d + 1) h.stage haJ h.caps h.dimensions)
  have hbOutside (i : Fin (CanonicalNonrootRegisters d)) (hi : 16 ≤ i.val) :
      b.regs i = a.regs i := by
    apply hbKeep
    intro k he
    have hv := congrArg Fin.val he
    rw [stage_dimension_value] at hv
    have := k.isLt
    omega
  have hbAddr (i : Fin 16) : b.regs (addr i) = a.regs (addr i) :=
    hbOutside _ (by change 16 ≤ (stageAddressBank d i).val; rw [stage_address_value]; omega)
  have hRank : Fits W (nonrootSliceBase H stride (d + 1) 18) := h.fits.of_le
    (by simpa only [Nat.add_zero] using (stage_region_bound H stride d 18 (by decide) (Nat.zero_le stride)))
  obtain ⟨c, hc, ⟨hcVals, hcMem⟩, hcKeep⟩ := execBounded_rename_post (stage_address_injective d)
    (direct_stage_address_exec (L := L) (x := b.comap addr) (jStar := jStar) (level := d + 1)
      ((hbAddr 0).trans haH) ((hbAddr 1).trans haStride) ((hbAddr 2).trans haAddrJ)
      h.room.identity h.stage h.power (h.digit.of_le Nat.lt_two_pow_self.le)
      hRank)
  have hcOutside (i : Fin (CanonicalNonrootRegisters d)) (hi : i.val < 16 ∨ 32 ≤ i.val) :
      c.regs i = b.regs i := by
    apply hcKeep
    intro k he
    have hv := congrArg Fin.val he
    rw [stage_address_value] at hv
    have := k.isLt
    rcases hi with hi | hi <;> omega
  have hcDim (i : Fin 16) : c.regs (dim i) = b.regs (dim i) :=
    hcOutside _ (Or.inl (by change (stageDimensionBank d i).val < 16; rw [stage_dimension_value]; exact i.isLt))
  have hcHeader (i : Fin 7) : c.regs (stageHeader d i) =
      canonicalSelectorHeaderWords J jStar H stride H (H + stride) i := by
    have hi : (stageHeader d i).val = 76 + i.val := rfl
    exact (hcOutside _ (Or.inr (by omega))).trans ((hbOutside _ (by omega)).trans
      ((hKeepInit _ (by omega)).trans (hHeader i)))
  obtain ⟨y, hy, hyMem, hyRegs, _⟩ := copyBank_execBounded (B := Basis.standard)
    (stageInstallSource d) (stageInstallTarget d) (addr 3) (stage_install_injective d)
    (stage_install_separate d) W L c
  refine ⟨y, (ha.seq (hb.seq (hc.seq hy))).mono ?_, ?_, hyMem.trans (hcMem.trans (hbMem.trans haMem))⟩
  · unfold directSelectorStagePreludeTime
    omega
  · intro i
    rw [hyRegs]
    fin_cases i
    · exact hcVals.width
    · exact hcVals.bits
    · exact hcVals.source
    · exact hcVals.source
    · exact hcVals.row
    · exact hcVals.metadata
    · exact (hcDim 3).trans hbStride
    · exact (hcDim 2).trans hbE
    · exact hcHeader 1
    · exact hcHeader 2
    · exact (hcDim 1).trans hbN
    · exact hcVals.scratch
    · exact hcVals.descriptor
    · exact hcVals.metadata
    · exact hcVals.identity
    · exact hcVals.rank
    · exact (hcDim 10).trans hbCap

private theorem stage_rows_input {W L J jStar d H stride active : ℕ}
    {y : Data (CanonicalNonrootRegisters d)}
    (h : DirectSelectorStagePreludeBounds W L J jStar d H stride)
    (hy : ∀ i, y.regs (stageInstallTarget d i) = stageInstallValues J jStar d H stride i)
    (hw : active ≤ lagrangeWidth (J - (d + 1) * jStar))
    (hl : active ≤ lagrangeQueryCap (J - (d + 1) * jStar)) :
    let N := targetLength J jStar (d + 1)
    let e := selectorDegree jStar (d + 1)
    let R := canonicalNonrootRegions H stride (d + 1)
    SelectedFactorRowsInput W L active (maskLength N e) e R.factors
      (nonrootFactorCountInput (y.comap (stageBanks d).rows) active) := by
  intro N e R
  have hPairs := (Nat.mul_le_mul_left 2 hw).trans h.room.pairs
  have hRows := (Nat.mul_le_mul_right (maskLength N e) hl).trans h.room.rows
  have hMetadata := (Nat.mul_le_mul_left 2 (hl.trans (Nat.le_succ _))).trans h.room.metadata
  have hpe := stage_region_bound H stride d 12 (by decide) hPairs
  have hre := stage_region_bound H stride d 13 (by decide) hRows
  have hme := stage_region_bound H stride d 14 (by decide) hMetadata
  have hScratch : R.factors.scratch + R.factors.scratchWords = R.factors.source := by
    simp [R, canonicalNonrootRegions, nonrootSliceBase, answerProviderSlice, Nat.add_mul, Nat.add_assoc]
  have hSourceRows : R.factors.source + 2 * active ≤ R.factors.rows :=
    nonroot_slice_end_le (i := 12) (k := 13) (by decide) hPairs
  have hSourceMeta : R.factors.source + 2 * active ≤ R.factors.descriptors :=
    nonroot_slice_end_le (i := 12) (k := 14) (by decide) hPairs
  have hRowsMeta : R.factors.rows + active * maskLength N e ≤ R.factors.descriptors :=
    nonroot_slice_end_le (i := 13) (k := 14) (by decide) hRows
  refine ⟨?_, Data.set_regs_self .., ?_, ?_, ?_, ?_, h.fits.of_le hpe, h.fits.of_le hre,
    h.fits.of_le hme, hpe.trans h.bound, hre.trans h.bound, hme.trans h.bound,
    Or.inr hSourceRows, Or.inr hSourceMeta, Or.inr hRowsMeta,
    Or.inl hScratch.le, Or.inl (hScratch.le.trans ((Nat.le_add_right ..).trans hSourceRows)),
    Or.inl (hScratch.le.trans ((Nat.le_add_right ..).trans hSourceMeta))⟩
  · exact (Data.set_regs_of_ne (by intro e; exact Nat.zero_ne_one (congrArg Fin.val e)) _).trans (hy 3)
  · exact (Data.set_regs_of_ne (by intro e; exact (by decide : 2 ≠ 1) (congrArg Fin.val e)) _).trans (hy 4)
  · exact (Data.set_regs_of_ne (by intro e; exact (by decide : 3 ≠ 1) (congrArg Fin.val e)) _).trans (hy 5)
  · exact (Data.set_regs_of_ne (by intro e; exact (by decide : 4 ≠ 1) (congrArg Fin.val e)) _).trans (hy 6)
  · exact (Data.set_regs_of_ne (by intro e; exact (by decide : 5 ≠ 1) (congrArg Fin.val e)) _).trans (hy 7)

private theorem stage_product_input {J jStar d H stride active : ℕ}
    {y : Data (CanonicalNonrootRegisters d)}
    (hy : ∀ i, y.regs (stageInstallTarget d i) = stageInstallValues J jStar d H stride i) :
    let N := targetLength J jStar (d + 1)
    let R := canonicalNonrootRegions H stride (d + 1)
    PreparedSelectorProductInputs N R.scratch R.descriptors R.factors.descriptors
      active R.identity R.rank (queryCap J jStar (d + 1)) jStar
      (nonrootProductCountInput (y.comap (stageBanks d).product) active) := by
  have hg (i : Fin 64) (hi : i ≠ 60) :
      (nonrootProductCountInput (y.comap (stageBanks d).product) active).regs i =
        y.regs ((stageBanks d).product i) := Data.set_regs_of_ne hi _
  exact ⟨(hg 56 (by decide)).trans (hy 10), (hg 57 (by decide)).trans (hy 11),
    (hg 58 (by decide)).trans (hy 12), (hg 59 (by decide)).trans (hy 13),
    Data.set_regs_self .., (hg 61 (by decide)).trans (hy 14), (hg 62 (by decide)).trans (hy 15),
    (hg 63 (by decide)).trans (hy 16), (hg 54 (by decide)).trans (hy 8),
    (hg 55 (by decide)).trans (hy 9)⟩

/-- The direct successor installs the exact array selector and both normalized consumer banks.
The factor state and memory are preserved by this prelude. -/
theorem direct_selector_stage_prelude_execBounded
    {n W L J jStar d j H stride : ℕ} {memory : ℕ → ℕ}
    (u : TaskAt n J jStar (d + 1) j) [DecidableEq u.Alphabet]
    (a : Finset (Fin (lagrangeWidth j))) (ha : a ∈ lagrangeQueryDictionary j)
    (z : Fin (lagrangeWidth j) → u.Alphabet) {x : Data (CanonicalNonrootRegisters d)}
    (hb : DirectSelectorStagePreludeBounds W L J jStar d H stride)
    (hx : DirectSelectorReady (d + 1) J jStar H stride memory x)
    (hz : DirectSelectorArguments u W L H stride a z x) :
    let regs := decodingWeightProviderRegs (d + 1)
    let banks := stageBanks d
    let regions := canonicalNonrootRegions H stride (d + 1)
    let e := selectorDegree jStar (d + 1)
    let N := targetLength J jStar (d + 1)
    let active := (selectorPairsOfRecord z a).length
    ∃ y, ExecBounded W L (directSelectorStagePreludeCode jStar d) x y
      (directSelectorStagePreludeTime J jStar d) ∧ y.mem = x.mem ∧
      (y.comap banks.rows).comap banks.call = (x.comap banks.rows).comap banks.call ∧
      NonrootArraySelection W L (recordCode u.letterCoord z).val (x.regs regs.record)
        (recordPositionMask a) (lagrangeWidth j) (depirLevelBounds J jStar (d + 1)).alphabetLog
        regions.factors.source (y.comap banks.selection) ∧
      SelectedFactorRowsInput W L active (maskLength N e) e regions.factors
        (nonrootFactorCountInput (y.comap banks.rows) active) ∧
      PreparedSelectorProductInputs N regions.scratch regions.descriptors regions.factors.descriptors
        active regions.identity regions.rank (e * lagrangeQueryCap j) jStar
        (nonrootProductCountInput (y.comap banks.product) active) := by
  intro regs banks regions e N active
  obtain ⟨y, hy, hyRegs, hyMem⟩ := stage_prelude_exec hb hx.registers
  obtain ⟨hRecord, hMask, hMaskFit, hSeparate⟩ := hz
  have hActive : active = a.card := selector_pairs_card u.letterCoord z a
  have hWidth : active ≤ lagrangeWidth j := hActive.trans_le (by simpa using card_le_univ a)
  have hLimit : active ≤ lagrangeQueryCap j := hActive.trans_le (mem_filter.mp ha).2
  have hRecordEnd := stage_region_bound H stride d 12 (by decide) hb.room.pairs
  rw [← u.stage_eq] at hRecordEnd
  have hPairStart : canonicalSelectorProviderBase H stride ≤ regions.factors.source := by
    exact Nat.add_le_add_left (Nat.mul_le_mul_right stride (by unfold answerProviderSlice; omega)) H
  have hPairSeparate : DisjointWords regions.factors.source (2 * lagrangeWidth j)
      (x.regs regs.record) (lagrangeWidth j) :=
    hSeparate.imp (fun h => hRecordEnd.trans h) (fun h => h.trans hPairStart)
  refine ⟨y, hy, hyMem, ?_, ?_, stage_rows_input hb hyRegs (u.stage_eq ▸ hWidth) (u.stage_eq ▸ hLimit), ?_⟩
  · cases y with
    | mk yRegs yMem =>
      cases x with
      | mk xRegs xMem =>
        apply congrArg₂ Data.mk
        · funext i
          exact hy.regs_eq (stage_prelude_preserves_factor jStar d i)
        · exact hyMem
  · refine ⟨hy.regs_eq (stage_prelude_preserves_record jStar d 0),
      (hy.regs_eq (stage_prelude_preserves_record jStar d 1)).trans hMask,
      (hyRegs 0).trans (congrArg lagrangeWidth u.stage_eq).symm, hyRegs 1, hyRegs 2,
      hMaskFit, ?_, hRecord.2.1, hRecord.2.2.1, hb.fits.of_le hRecordEnd, hRecordEnd.trans hb.bound,
      hPairSeparate, ?_⟩
    · simpa only [nonroot_alphabet_log, alphabetBits] using hb.digit
    · intro i hi
      exact (congrFun hyMem _).trans (hRecord.array_digit hi)
  · simpa only [u.stage_eq, queryCap] using (stage_product_input (active := active) hyRegs)

/-- The mounted factor setup establishes its persistent inputs and keeps the incoming
array readable. All heap writes lie inside the current provider. -/
def DirectSelectorFactorPreparation {n W L J jStar d j H stride factorTime : ℕ}
    (u : TaskAt n J jStar (d + 1) j) [DecidableEq u.Alphabet] (memory : ℕ → ℕ)
    (factorPrepare : Code Basis.standard (CanonicalNonrootRegisters d))
    (factorReady : Data (stageBanks d).factor.size → Prop) : Prop :=
  let regs := decodingWeightProviderRegs (d + 1)
  ∀ (x : Data (CanonicalNonrootRegisters d)) (a : Finset (Fin (lagrangeWidth j)))
    (_ : a ∈ lagrangeQueryDictionary j) (z : Fin (lagrangeWidth j) → u.Alphabet),
    DirectSelectorReady (d + 1) J jStar H stride memory x →
    DirectSelectorArguments u W L H stride a z x →
    ∃ y, ExecBounded W L factorPrepare x y factorTime ∧
      FrameWords x y (canonicalSelectorProviderBase H stride) (canonicalSelectorProviderSpan stride (d + 1)) ∧
      y.regs regs.record = x.regs regs.record ∧
      DirectSelectorArguments u W L H stride a z y ∧ factorReady (y.comap (stageFactor d))

/-- Compose native array setup with a mounted factor preparation in the fixed successor banks. -/
theorem direct_selector_stage_prepare_execBounded
    {n W L J jStar d j H stride factorTime : ℕ} {memory : ℕ → ℕ}
    (u : TaskAt n J jStar (d + 1) j) [DecidableEq u.Alphabet]
    (factorPrepare : Code Basis.standard (CanonicalNonrootRegisters d))
    (factorReady : Data (stageBanks d).factor.size → Prop)
    (hb : DirectSelectorStagePreludeBounds W L J jStar d H stride)
    (hHeader : ∀ i, factorPrepare.Preserves (stageHeader d i))
    (hFactor : DirectSelectorFactorPreparation (W := W) (L := L) (H := H) (stride := stride)
      (factorTime := factorTime) u memory factorPrepare factorReady)
    (x : Data (CanonicalNonrootRegisters d)) (a : Finset (Fin (lagrangeWidth j)))
    (ha : a ∈ lagrangeQueryDictionary j) (z : Fin (lagrangeWidth j) → u.Alphabet)
    (hx : DirectSelectorReady (d + 1) J jStar H stride memory x)
    (hz : DirectSelectorArguments u W L H stride a z x) :
    let regs := decodingWeightProviderRegs (d + 1)
    let banks := stageBanks d
    let regions := canonicalNonrootRegions H stride (d + 1)
    let e := selectorDegree jStar (d + 1)
    let N := targetLength J jStar (d + 1)
    let active := (selectorPairsOfRecord z a).length
    ∃ y, ExecBounded W L (directSelectorStagePrepareCode jStar d factorPrepare) x y
      (factorTime + directSelectorStagePreludeTime J jStar d) ∧
      FrameWords x y (canonicalSelectorProviderBase H stride) (canonicalSelectorProviderSpan stride (d + 1)) ∧
      NonrootArraySelection W L (recordCode u.letterCoord z).val (x.regs regs.record)
        (recordPositionMask a) (lagrangeWidth j) (depirLevelBounds J jStar (d + 1)).alphabetLog
        regions.factors.source (y.comap banks.selection) ∧
      SelectedFactorRowsInput W L active (maskLength N e) e regions.factors
        (nonrootFactorCountInput (y.comap banks.rows) active) ∧
      PreparedSelectorProductInputs N regions.scratch regions.descriptors regions.factors.descriptors
        active regions.identity regions.rank (e * lagrangeQueryCap j) jStar
        (nonrootProductCountInput (y.comap banks.product) active) ∧
      factorReady ((y.comap banks.rows).comap banks.call) := by
  intro regs banks regions e N active
  obtain ⟨v, hv, hvFrame, hvRecord, hvArgs, hvFactor⟩ := hFactor x a ha z hx hz
  have hvHeader := hx.of_frame (fun i => hv.regs_eq (hHeader i)) (fun a ha => hvFrame a (Or.inl ha))
  obtain ⟨y, hy, hyMem, hyFactor, hySelection, hyRows, hyProduct⟩ :=
    direct_selector_stage_prelude_execBounded u a ha z hb hvHeader hvArgs
  refine ⟨y, hv.seq hy, fun k hk => (congrFun hyMem k).trans (hvFrame k hk), ?_, hyRows, hyProduct, ?_⟩
  · rw [hvRecord] at hySelection
    exact hySelection
  · rw [hyFactor]
    exact hvFactor

private def factorTermScratch (d : ℕ) (i : Fin 30) : Fin (CanonicalNonrootRegisters d) :=
  (stageBanks d).product (Fin.castLE (by decide) i)

private theorem factor_term_scratch_value (d : ℕ) (i : Fin 30) :
    (factorTermScratch d i).val = i.val := Nat.zero_add _

private theorem factor_term_scratch_injective (d : ℕ) : (factorTermScratch d).Injective := by
  intro i k h
  exact Fin.ext ((factor_term_scratch_value d i).symm.trans
    ((congrArg Fin.val h).trans (factor_term_scratch_value d k)))

/-- Persistent term inputs in the remounted matching-term bank. -/
def directSelectorFactorTermInput (d : ℕ) (i : Fin 10) : Fin (DirectStageFactorSize d) :=
  directStageFactorTermBank d (selectorTermSetupInputBank (directStageFactorUnitRegs d) i)

private theorem direct_factor_term_input_injective (d : ℕ) : (directSelectorFactorTermInput d).Injective := by
  intro i k h
  have he := (direct_stage_factor_matching_placement d).term h
  exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val he))

private def factorTermOutputs (d : ℕ) : Fin 5 → Fin (DirectStageFactorSize d) :=
  let gen := directStageFactorUnitBank d ∘ directSelectorUnitGeneratorBank (directStageFactorOracleRegs d)
  ![gen 6, gen 7, gen 8,
    directStageFactorUnitBank d (directSelectorUnitInterpreterBank _ EntryRegs.stackBase),
    (stageBanks d).factor.writer 3]

private def factorTermOutputNumbers : Fin 5 → ℕ := ![156, 157, 158, 216, 81]

private theorem factor_term_output_val (d : ℕ) (i : Fin 5) :
    (factorTermOutputs d i).val = factorTermOutputNumbers i := by
  fin_cases i
  all_goals
    first
    | change (directStageFactorUnitBank d _).val = _
      rw [direct_stage_factor_unit_bank_val]
      rfl
    | rfl

private theorem factor_term_output_injective (d : ℕ) : (factorTermOutputs d).Injective := by
  have he : ∀ i k, factorTermOutputNumbers i = factorTermOutputNumbers k → i = k := by decide
  intro i k h
  exact he i k ((factor_term_output_val d i).symm.trans
    ((congrArg Fin.val h).trans (factor_term_output_val d k)))

private def factorTermSeedRegs : Fin 4 → Fin 30 := ![14, 15, 16, 17]

private def factorTermReturnRegs : Fin 5 → Fin 30 := ![10, 11, 12, 13, termAddressBank 10]

/-- Initialize the matching-term arguments, three generator buffers, and interpreter stack.
The source registers carry the leaf's scratch base, stride, target length and parent path depth. -/
noncomputable def directSelectorFactorTermPrepareCode {d : ℕ} (jStar : ℕ)
    (src : Fin 4 → Fin (CanonicalNonrootRegisters d)) :
    Code Basis.standard (CanonicalNonrootRegisters d) :=
  let tmp := factorTermScratch d
  .seq (copyBank src (tmp ∘ factorTermSeedRegs) (tmp 19)) <|
  .seq ((termKernelCode (d + 1) jStar).rename tmp) <|
  .seq (copyBank (tmp ∘ Fin.castLE (by decide : 10 ≤ 30))
    (stageFactor d ∘ directSelectorFactorTermInput d) (tmp 19))
    (copyBank (tmp ∘ factorTermReturnRegs) (stageFactor d ∘ factorTermOutputs d) (tmp 19))

def directSelectorFactorTermPrepareTime (jStar depth : ℕ) : ℕ :=
  71 + 4 * canonicalSelectorStackWords jStar depth + canonicalSelectorTermAddressTime (2 ^ jStar)

/-- The native term arguments and heap cells installed by one factor preparation. -/
structure DirectSelectorFactorTermsAt (W H stride d jStar N depth source : ℕ)
    (x : Data (DirectStageFactorSize d)) : Prop where
  inputs : ∀ i, x.regs (directSelectorFactorTermInput d i) =
    canonicalSelectorTermInputValues H stride (d + 1) jStar N i
  descriptors : x.regs (factorTermOutputs d 0) = canonicalSelectorSlice H stride (d + 1) 0
  frames : x.regs (factorTermOutputs d 1) = canonicalSelectorSlice H stride (d + 1) 1
  stream : x.regs (factorTermOutputs d 2) = canonicalSelectorSlice H stride (d + 1) 2
  stack : x.regs (factorTermOutputs d 3) = canonicalSelectorSlice H stride (d + 1) 3
  writer_source : x.regs (factorTermOutputs d 4) = source
  identity : x.mem (canonicalSelectorTermWorkspace H stride (d + 1)).one = stageWord jStar 1
  stack_fit : ∀ k < canonicalSelectorStackWords jStar depth,
    Fits W (x.mem (canonicalSelectorSlice H stride (d + 1) 3 + k))

private theorem stage_factor_reg_value (d : ℕ) (i : Fin (DirectStageFactorSize d)) :
    (stageFactor d i).val = 83 + (12 + i.val) := rfl

private theorem factor_term_banks_disjoint (d : ℕ) (i : Fin 30) (k : Fin (DirectStageFactorSize d)) :
    factorTermScratch d i ≠ stageFactor d k := by
  intro he
  have hv := congrArg Fin.val he
  rw [factor_term_scratch_value, stage_factor_reg_value] at hv
  have := i.isLt
  omega

theorem factor_term_input_val (d : ℕ) (i : Fin 10) :
    (directSelectorFactorTermInput d i).val = 110 + (i.val + (directStageFactorUnitRegs d + 72)) := by
  have hSlot : (selectorTermSetupInputBank (directStageFactorUnitRegs d) i).val =
      i.val + (directStageFactorUnitRegs d + 72) := rfl
  unfold directSelectorFactorTermInput directStageFactorTermBank
  dsimp only
  rw [hSlot]
  have h1 : ¬ i.val + (directStageFactorUnitRegs d + 72) < directStageFactorUnitRegs d + 16 := by omega
  have h2 : ¬ i.val + (directStageFactorUnitRegs d + 72) < directStageFactorUnitRegs d + 40 := by omega
  rw [ite_eq_right h1, ite_eq_right h2]

private theorem factor_term_inputs_above (d : ℕ) (i : Fin 10) :
    277 + recursiveSelectorRegisters 7 d ≤ (directSelectorFactorTermInput d i).val := by
  rw [factor_term_input_val]
  unfold directStageFactorUnitRegs directStageFactorOracleRegs
  omega

private theorem factor_term_output_separate (d : ℕ) (i : Fin 5) (k : Fin 10) :
    directSelectorFactorTermInput d k ≠ factorTermOutputs d i := by
  have hi : factorTermOutputNumbers i ≤ 216 := by fin_cases i <;> decide
  have hk := factor_term_inputs_above d k
  intro he
  have hv := congrArg Fin.val he
  rw [factor_term_output_val] at hv
  omega

private theorem factor_term_prepare_preserves {d jStar : ℕ}
    (src : Fin 4 → Fin (CanonicalNonrootRegisters d)) (i : Fin (CanonicalNonrootRegisters d))
    (hi : 30 ≤ i.val)
    (hIn : ∀ k, stageFactor d (directSelectorFactorTermInput d k) ≠ i)
    (hOut : ∀ k, stageFactor d (factorTermOutputs d k) ≠ i) :
    (directSelectorFactorTermPrepareCode jStar src).Preserves i := by
  have ht (k : Fin 30) : factorTermScratch d k ≠ i := by
    intro he
    have hv := congrArg Fin.val he
    rw [factor_term_scratch_value] at hv
    have := k.isLt
    omega
  exact ⟨copyBank_preserves_register _ _ _ _ (ht 19) (fun k => ht (factorTermSeedRegs k)),
    Code.preserves_rename_of_forall_ne _ _ _ ht,
    copyBank_preserves_register _ _ _ _ (ht 19) hIn,
    copyBank_preserves_register _ _ _ _ (ht 19) hOut⟩

/-- The term installer only writes low product temporaries and the mounted factor bank. -/
theorem direct_selector_factor_term_prepare_preserves {d jStar : ℕ}
    (src : Fin 4 → Fin (CanonicalNonrootRegisters d)) (i : Fin (CanonicalNonrootRegisters d))
    (hi : 30 ≤ i.val) (hk : i.val < 95) :
    (directSelectorFactorTermPrepareCode jStar src).Preserves i := by
  have hf (k : Fin (DirectStageFactorSize d)) : stageFactor d k ≠ i := by
    intro he
    have hv := congrArg Fin.val he
    rw [stage_factor_reg_value] at hv
    omega
  exact factor_term_prepare_preserves src i hi (fun k => hf _) (fun k => hf _)

/-- Term preparation writes the identity and clears the fitted interpreter stack.
Its register arguments are copied into the matching-term and direct path banks. -/
theorem direct_selector_factor_term_prepare_execBounded
    {Y : Type} [DecidableEq Y] {d W L H stride jStar depth N : ℕ}
    {x : Data (CanonicalNonrootRegisters d)} (coord : Y ≃ Fin N)
    (src : Fin 4 → Fin (CanonicalNonrootRegisters d))
    (hSrc : ∀ i, x.regs (src i) = (![H, stride, N, depth] : Fin 4 → ℕ) i)
    (hSep : ∀ i k, src i ≠ factorTermScratch d (factorTermSeedRegs k))
    (hIndex : Fits W (answerProviderSlice (d + 1) 9))
    (hMod : Fits W (stageModulus jStar)) (hDegree : Fits W (stageFieldDegree jStar))
    (hW : 0 < W) (hDepth : Fits W (depth + (2 * jStar + 1)))
    (hStack : canonicalSelectorStackWords jStar depth ≤ stride)
    (hRank : Fits W ((canonicalSelectorTermWorkspace H stride (d + 1)).rankBase +
      selectorProductRankBound N (2 ^ jStar) (2 ^ jStar)))
    (hIdentity : (canonicalSelectorTermWorkspace H stride (d + 1)).one < L) :
    ∃ y, ExecBounded W L (directSelectorFactorTermPrepareCode jStar src) x y
        (directSelectorFactorTermPrepareTime jStar depth) ∧
      DirectSelectorFactorTermsAt W H stride d jStar N depth
        (selectorLinearTermCallBase jStar (canonicalSelectorFactorRegions H stride (d + 1)).rows
          (canonicalSelectorTermWorkspace H stride (d + 1)) coord) (y.comap (stageFactor d)) ∧
      ∀ a, a ≠ (canonicalSelectorTermWorkspace H stride (d + 1)).one →
        OutsideWords (canonicalSelectorSlice H stride (d + 1) 3) (canonicalSelectorStackWords jStar depth) a →
        y.mem a = x.mem a := by
  let tmp := factorTermScratch d
  let f := stageFactor d
  have hf : f.Injective := by
    have hp := recursive_selector_row_placement (recursiveSelectorProviderSlots 7 d)
    exact hp.rows.comp hp.call
  have hSeed : factorTermSeedRegs.Injective := by decide
  obtain ⟨a, ha, haMem, haIn, _⟩ := copyBank_execBounded (B := Basis.standard)
    src (tmp ∘ factorTermSeedRegs) (tmp 19) ((factor_term_scratch_injective d).comp hSeed) hSep W L x
  obtain ⟨b, hb, ⟨hbTerm, hbDesc, hbFrames, hbStream, hbStack, _, hbSource, hbOne, _, hbFit, hbFrame⟩, _⟩ :=
    execBounded_rename_post (factor_term_scratch_injective d)
      (term_kernel_exec (base := H) (stride := stride) (N := N) (depth := depth)
        (x := a.comap tmp) ((haIn 0).trans (hSrc 0))
        ((haIn 1).trans (hSrc 1)) ((haIn 2).trans (hSrc 2)) ((haIn 3).trans (hSrc 3))
        hIndex hMod hDegree hW hDepth hStack hRank hIdentity)
  obtain ⟨c, hc, hcMem, hcTerm, hcKeep⟩ := copyBank_execBounded (B := Basis.standard)
    (tmp ∘ Fin.castLE (by decide : 10 ≤ 30)) (f ∘ directSelectorFactorTermInput d) (tmp 19)
    (hf.comp (direct_factor_term_input_injective d)) (fun i k => factor_term_banks_disjoint d _ _) W L b
  have hcSrc (i : Fin 5) : c.regs (tmp (factorTermReturnRegs i)) = b.regs (tmp (factorTermReturnRegs i)) :=
    hcKeep _ (fun k => (factor_term_banks_disjoint d _ (directSelectorFactorTermInput d k)).symm)
  obtain ⟨y, hy, hyMem, hyOut, hyKeep⟩ := copyBank_execBounded (B := Basis.standard)
    (tmp ∘ factorTermReturnRegs) (f ∘ factorTermOutputs d) (tmp 19)
    (hf.comp (factor_term_output_injective d)) (fun i k => factor_term_banks_disjoint d _ _) W L c
  have hyTerm (i : Fin 10) : (y.comap f).regs (directSelectorFactorTermInput d i) =
      canonicalSelectorTermInputValues H stride (d + 1) jStar N i :=
    (hyKeep _ (fun k he => factor_term_output_separate d k i (hf he).symm)).trans ((hcTerm i).trans (hbTerm i))
  have hyReg (i : Fin 5) : (y.comap f).regs (factorTermOutputs d i) =
      b.regs (tmp (factorTermReturnRegs i)) := (hyOut i).trans (hcSrc i)
  have hyMem' := hyMem.trans hcMem
  refine ⟨y, (ha.seq (hb.seq (hc.seq hy))).mono ?_, ⟨hyTerm, (hyReg 0).trans hbDesc,
    (hyReg 1).trans hbFrames, (hyReg 2).trans hbStream, (hyReg 3).trans hbStack, ?_, ?_, ?_⟩, ?_⟩
  · unfold directSelectorFactorTermPrepareTime
    omega
  · simpa only [selector_linear_term_call_base_eq] using (hyReg 4).trans hbSource
  · exact (congrFun hyMem' _).trans hbOne
  · intro k hk
    rw [Data.comap_mem, hyMem']
    exact hbFit k hk
  · intro k hk hOut
    exact (congrFun hyMem' k).trans ((hbFrame k hk hOut).trans (congrFun haMem k))

/-- Compute retained parent-row pointers and dimensions from the native header. -/
def directSelectorRetainedLayoutCode (jStar count d : ℕ) : Code Basis.standard (CanonicalNonrootRegisters d) :=
  .seq (layoutArgs d) <|
  .seq ((prepComponentLayoutCode jStar count).rename (componentBank d)) <|
  .seq ((prepComponentSelectRowCode d).rename (componentBank d)) <|
  .seq (rowArgs d) <|
  .seq ((ancestorNumbersCode jStar d).rename (componentBank d))
    ((sliceCode (d + 1)).rename (componentBank d))

/-- The retained layout uses a scratch bank above the selector's header and row registers. -/
theorem direct_selector_retained_layout_preserves (jStar count d : ℕ)
    (i : Fin (CanonicalNonrootRegisters d)) (hi : i.val < 229) :
    (directSelectorRetainedLayoutCode jStar count d).Preserves i := by
  have hOutside := outside_component_bank d hi
  unfold directSelectorRetainedLayoutCode
  refine ⟨?_, Code.preserves_rename_of_forall_ne _ _ _ hOutside,
    Code.preserves_rename_of_forall_ne _ _ _ hOutside, ?_,
    Code.preserves_rename_of_forall_ne _ _ _ hOutside, Code.preserves_rename_of_forall_ne _ _ _ hOutside⟩
  · simp [layoutArgs, Code.Preserves, Op.dest, hOutside]
  · simp [rowArgs, canonicalNonrootModulusBase, Code.Preserves, Op.dest, hOutside]

/-- The fitted retained row data used by both physical parent-record layouts. -/
structure DirectSelectorRetainedLayoutAt (H J jStar count d stride : ℕ) (x : Data 144) : Prop where
  component : x.regs 104 = H + 6 * d
  ancestry : x.regs 108 = prepComponentAncestryBase H J jStar count d
  header : x.regs 109 = prepComponentHeaderBase H count + 5 * d
  geometry : x.regs 107 = prepComponentGeometryBase H J jStar count d
  preorder : x.regs 11 = prepComponentCandidateBase H J jStar count d + 1
  depth : x.regs 12 = J - d * jStar - jStar
  modulus_base : x.regs 13 = H + stride
  parent_width : x.regs 6 = lagrangeWidth (J - d * jStar)
  parent_cap : x.regs 7 = lagrangeQueryCap (J - d * jStar)
  terminal_count : x.regs 8 = truncationBlocks (J - d * jStar) jStar
  cutoff_width : x.regs 25 = lagrangeWidth jStar
  parent_bits : x.regs 27 = (depirLevelBounds J jStar d).alphabetLog
  cutoff_arity : x.regs 29 = 2 ^ jStar
  zero : x.regs 30 = 0
  one : x.regs 131 = 1
  record_buffer : x.regs 23 = nonrootSliceBase H stride (d + 1) 10
  masks_buffer : x.regs 24 = nonrootSliceBase H stride (d + 1) 11

/-- The parent-layout calculation uses existing component code and preserves the outer banks. -/
theorem direct_selector_retained_layout_execBounded {W L H J jStar count d stride : ℕ}
    {x : Data (CanonicalNonrootRegisters d)}
    (hHeader : ∀ i, x.regs (stageHeader d i) = canonicalSelectorHeaderWords J jStar H stride H (H + stride) i)
    (hStage : (d + 1) * jStar ≤ J) (hCount : d < count) (hStride : 1 ≤ stride)
    (hLayoutFit : Fits W (prepComponentWorkspaceEnd H J jStar count))
    (hPower : Fits W (2 ^ (J + 1))) (hSquare : Fits W ((J + 1) ^ 2))
    (hBits : Fits W (alphabetBits jStar (d + 1)))
    (hSlices : Fits W (nonrootSliceBase H stride (d + 1) 18)) :
    ∃ y, ExecBounded W L (directSelectorRetainedLayoutCode jStar count d) x y 84 ∧
      DirectSelectorRetainedLayoutAt H J jStar count d stride (y.comap (componentBank d)) ∧ y.mem = x.mem ∧
      ∀ i, i.val < 229 → y.regs i = x.regs i := by
  let localBank := componentBank d
  have hLayout := canonical_nonroot_layout_bound (H := H) (J := J) (jStar := jStar) hCount
  have hJStar : jStar ≤ J := by rw [Nat.succ_mul] at hStage; omega
  have hOneFit := hPower.of_le (Nat.one_le_two_pow (n := J + 1))
  obtain ⟨a, ha, haH, haJ, haZero, haOne, haMem, haFrame⟩ :=
    layout_args_exec (L := L) (hHeader 5) (hHeader 0) hOneFit
  have hInit : ∃ b, ExecBounded W L (prepComponentLayoutCode jStar count) (a.comap localBank) b 32 ∧
      PrepComponentLayoutRegisters H J jStar count 0 b ∧ b.mem = a.mem := by
    obtain ⟨b, hb, hbLayout, _, hbMem⟩ :=
      prep_component_layout_code_execWithin hJStar (by omega) haH haJ haZero haOne hLayoutFit
    exact ⟨b, ExecBounded.of_execWithin_regOnly (layout_regOnly jStar count) hb, hbLayout, hbMem⟩
  obtain ⟨b, hb, ⟨hbLayout, hbMem⟩, hbKeep⟩ := execBounded_rename_post (componentBank_injective d) hInit
  have hSelect : ∃ c, ExecBounded W L (prepComponentSelectRowCode d) (b.comap localBank) c 11 ∧
      PrepComponentRowRegisters H J jStar count d c ∧ c.regs 129 = J ∧ c.regs 131 = 1 ∧ c.mem = b.mem := by
    obtain ⟨c, hc, hcSelect, hcMem⟩ :=
      prep_component_select_row_code_execWithin hbLayout hCount (hLayoutFit.of_le hLayout.1)
    have hKeep (i : Fin 144) (hi : 110 ≤ i.val) : c.regs i = (b.comap localBank).regs i := by
      apply hc.regs_eq
      unfold prepComponentSelectRowCode
      simp only [Code.Preserves, Op.dest, Op.bin]
      repeat' constructor
      all_goals
        intro he
        have hv := congrArg Fin.val (Option.some.inj he)
        first | change 104 = i.val at hv | change 105 = i.val at hv | change 106 = i.val at hv |
          change 107 = i.val at hv | change 108 = i.val at hv | change 109 = i.val at hv
        omega
    exact ⟨c, ExecBounded.of_execWithin_regOnly (select_row_regOnly d) hc, hcSelect,
      (hKeep 129 (by decide)).trans hbLayout.stage, (hKeep 131 (by decide)).trans hbLayout.one, hcMem⟩
  obtain ⟨c, hc, ⟨hcSelect, hcJ, hcOne, hcMem⟩, hcKeep⟩ := execBounded_rename_post
    (componentBank_injective d) hSelect
  have hcOuter (i : Fin (CanonicalNonrootRegisters d)) (hi : i.val < 229) : c.regs i = x.regs i :=
    (hcKeep i (outside_component_bank d hi)).trans ((hbKeep i (outside_component_bank d hi)).trans (haFrame i hi))
  have hcHeader (i : Fin 7) : c.regs (stageHeader d i) =
      canonicalSelectorHeaderWords J jStar H stride H (H + stride) i := by
    have hi : (stageHeader d i).val = 76 + i.val := rfl
    exact (hcOuter _ (by have := i.isLt; omega)).trans (hHeader i)
  obtain ⟨s, hs, hsBase, hsStride, hsMods, hsMem, hsKeep⟩ :=
    row_args_exec (L := L) (hcHeader 3) (hcHeader 4) (hcHeader 6)
  have hsHigh (i : Fin 144) (hi : 104 ≤ i.val) :
      (s.comap localBank).regs i = (c.comap localBank).regs i := by
    apply hsKeep <;> intro he
    all_goals
      have hv := congrArg Fin.val (componentBank_injective d he)
      omega
  obtain ⟨t, ht, ⟨htValues, htMem, htKeep⟩, htFrame⟩ := execBounded_rename_post (componentBank_injective d)
    (canonical_ancestor_numbers_exec (L := L) hStage ((hsHigh 129 (by decide)).trans hcJ)
      ((hsHigh 131 (by decide)).trans hcOne) ((hsHigh 105 (by decide)).trans hcSelect.candidate)
      (hLayoutFit.of_le (hLayout.2.1.trans hLayout.1)) hPower hSquare hBits)
  obtain ⟨y, hy, ⟨hyValues, hyMem, hyKeep⟩, hyFrame⟩ := execBounded_rename_post (componentBank_injective d)
    (canonical_slice_code_exec (L := L) (level := d + 1) ((htKeep 0 (by decide)).trans hsBase)
      ((htKeep 1 (by decide)).trans hsStride) hStride hSlices)
  have hyStable (i : Fin 144) (hRange : i.val < 16 ∨ 25 ≤ i.val) (hTwo : i ≠ 2) (hNine : i ≠ 9) :
      (y.comap localBank).regs i = (t.comap localBank).regs i :=
    hyKeep i hTwo hNine hRange
  have hyHigh (i : Fin 144) (hi : 104 ≤ i.val) :
      (y.comap localBank).regs i = (c.comap localBank).regs i := by
    have h2 : i ≠ 2 := fun he => by have hh := congrArg Fin.val he; omega
    have h9 : i ≠ 9 := fun he => by have hh := congrArg Fin.val he; omega
    exact (hyStable i (Or.inr (by omega)) h2 h9).trans
      ((htKeep i (Or.inr (Or.inr (Or.inr hi)))).trans (hsHigh i hi))
  have hyNumber (i : Fin 144) (hRange : i.val < 16 ∨ 25 ≤ i.val) (h2 : i ≠ 2) (h9 : i ≠ 9) :=
    hyStable i hRange h2 h9
  obtain ⟨htPreorder, htDepth, htCount, htWidth, htCap, _, htCutoffWidth, htCutoffArity,
    htBits, _, htZero⟩ := htValues
  refine ⟨y, ha.seq (hb.seq (hc.seq (hs.seq (ht.seq hy)))), ?_,
    hyMem.trans (htMem.trans (hsMem.trans (hcMem.trans (hbMem.trans haMem)))), ?_⟩
  · exact ⟨(hyHigh 104 (by decide)).trans hcSelect.component, (hyHigh 108 (by decide)).trans hcSelect.ancestry,
      (hyHigh 109 (by decide)).trans hcSelect.header, (hyHigh 107 (by decide)).trans hcSelect.geometry,
      (hyNumber 11 (by decide) (by decide) (by decide)).trans htPreorder,
      (hyNumber 12 (by decide) (by decide) (by decide)).trans htDepth,
      (hyNumber 13 (by decide) (by decide) (by decide)).trans ((htKeep 13 (by decide)).trans hsMods),
      (hyNumber 6 (by decide) (by decide) (by decide)).trans htWidth,
      (hyNumber 7 (by decide) (by decide) (by decide)).trans htCap,
      (hyNumber 8 (by decide) (by decide) (by decide)).trans htCount,
      (hyNumber 25 (by decide) (by decide) (by decide)).trans htCutoffWidth,
      (hyNumber 27 (by decide) (by decide) (by decide)).trans htBits,
      (hyNumber 29 (by decide) (by decide) (by decide)).trans htCutoffArity,
      (hyNumber 30 (by decide) (by decide) (by decide)).trans htZero,
      (hyHigh 131 (by decide)).trans hcOne, hyValues.2.2.2.2.2.2.2.1, hyValues.2.2.2.2.2.2.2.2⟩
  · intro i hi
    have hk := outside_component_bank d hi
    exact (hyFrame i hk).trans ((htFrame i hk).trans
      ((hsKeep i (hk 0).symm (hk 1).symm (hk 13).symm).trans (hcOuter i hi)))

private def stageScalarScratch (d : ℕ) (i : Fin 8) : Fin (CanonicalNonrootRegisters d) :=
  (stageBanks d).product ⟨32 + i.val, by have := i.isLt; omega⟩

private theorem stage_scalar_scratch_value (d : ℕ) (i : Fin 8) :
    (stageScalarScratch d i).val = 32 + i.val := Nat.zero_add _

private theorem stage_scalar_scratch_injective (d : ℕ) : (stageScalarScratch d).Injective := by
  intro i k h
  exact Fin.ext (Nat.add_left_cancel ((stage_scalar_scratch_value d i).symm.trans
    ((congrArg Fin.val h).trans (stage_scalar_scratch_value d k))))

private def stageScalarArgs (d : ℕ) : Fin 4 → Fin (CanonicalNonrootRegisters d) :=
  ![stageHeader d 0, stageHeader d 3, stageHeader d 4, componentBank d 30]

private def stageScalarTarget (d : ℕ) : Fin (CanonicalNonrootRegisters d) :=
  stageFactor d (directStageFactorScalarBase d)

/-- Compute the retained scalar row address from the runtime root stage and stride. -/
def directSelectorFactorScalarPrepareCode (jStar d : ℕ) : Code Basis.standard (CanonicalNonrootRegisters d) :=
  let tmp := stageScalarScratch d
  .seq (copyBank (stageScalarArgs d) (tmp ∘ Fin.castLE (by decide : 4 ≤ 8)) (tmp 7)) <|
  .seq ((selectorScalarAddressCode jStar d).rename tmp)
    (.op (.copy (stageScalarTarget d) (tmp 6)))

/-- The scalar address calculation preserves all non-scratch registers except its output. -/
theorem direct_selector_factor_scalar_prepare_preserves (jStar d : ℕ)
    (i : Fin (CanonicalNonrootRegisters d)) (hi : i.val < 32 ∨ 40 ≤ i.val)
    (ht : stageScalarTarget d ≠ i) :
    (directSelectorFactorScalarPrepareCode jStar d).Preserves i := by
  have ht' (k : Fin 8) : stageScalarScratch d k ≠ i := by
    intro he
    have hv := congrArg Fin.val he
    rw [stage_scalar_scratch_value] at hv
    have := k.isLt
    rcases hi with hi | hi <;> omega
  exact ⟨copyBank_preserves_register _ _ _ _ (ht' 7) (fun k => ht' _),
    Code.preserves_rename_of_forall_ne _ _ _ ht', by simpa [Code.Preserves, Op.dest] using ht⟩

/-- Install the scalar row base read by genuine factors, with no memory accesses. -/
theorem direct_selector_factor_scalar_prepare_execBounded {W L H J jStar d stride : ℕ}
    {x : Data (CanonicalNonrootRegisters d)}
    (hHeader : ∀ i, x.regs (stageHeader d i) = canonicalSelectorHeaderWords J jStar H stride H (H + stride) i)
    (hZero : x.regs (componentBank d 30) = 0) (hCut : jStar ≤ J)
    (hPower : Fits W (2 ^ (J + 1))) (hFit : Fits W (selectorScalarAddress H stride J jStar d 0)) :
    ∃ y, ExecBounded W L (directSelectorFactorScalarPrepareCode jStar d) x y 17 ∧
      (y.comap (stageFactor d)).regs (directStageFactorScalarBase d) = selectorScalarAddress H stride J jStar d 0 ∧
      y.mem = x.mem := by
  let tmp := stageScalarScratch d
  have hSep (i k : Fin 4) : stageScalarArgs d i ≠ tmp (Fin.castLE (by decide) k) := by
    have hi : 76 ≤ (stageScalarArgs d i).val := by
      fin_cases i
      · exact Nat.le_refl 76
      · exact (show 76 ≤ 79 by decide)
      · exact (show 76 ≤ 80 by decide)
      · exact (show 76 ≤ 259 by decide)
    intro he
    have hv := congrArg Fin.val he
    change (stageScalarArgs d i).val = (stageScalarScratch d (Fin.castLE (by decide) k)).val at hv
    rw [stage_scalar_scratch_value] at hv
    have := k.isLt
    omega
  obtain ⟨a, ha, haMem, haIn, _⟩ := copyBank_execBounded (B := Basis.standard)
    (stageScalarArgs d) (tmp ∘ Fin.castLE (by decide : 4 ≤ 8)) (tmp 7)
    ((stage_scalar_scratch_injective d).comp (Fin.castLE_injective _)) hSep W L x
  have hJ : Fits W J := hPower.of_le ((Nat.le_succ _).trans Nat.lt_two_pow_self.le)
  have hD : Fits W d := hFit.of_le (by
    have hd : d ≤ d * truncationBlocks J jStar := Nat.le_mul_of_pos_right d (Nat.two_pow_pos _)
    unfold selectorScalarAddress
    omega)
  have hTwo : Fits W 2 := hPower.of_le (by
    rw [pow_succ]
    have := Nat.one_le_two_pow (n := J)
    omega)
  have hBlocks : Fits W (truncationBlocks J jStar) :=
    hPower.of_le (Nat.pow_le_pow_right two_pos (by omega))
  have hExec : ∃ b, ExecBounded W L (selectorScalarAddressCode jStar d) (a.comap tmp) b 11 ∧
      b.regs 6 = selectorScalarAddress H stride J jStar d 0 ∧ b.mem = a.mem := by
    obtain ⟨b, hb, hbAddr, hbMem, _⟩ := selector_scalar_address_exec (x := a.comap tmp)
      ((haIn 0).trans (hHeader 0)) ((haIn 1).trans (hHeader 3)) ((haIn 2).trans (hHeader 4))
      ((haIn 3).trans hZero) (hJ.of_le hCut) hD hTwo (hJ.of_le (Nat.sub_le ..)) hBlocks hFit
    exact ⟨b, ExecBounded.of_execWithin_regOnly (by unfold selectorScalarAddressCode; repeat' constructor)
      hb, hbAddr, hbMem⟩
  obtain ⟨b, hb, ⟨hbAddr, hbMem⟩, _⟩ := execBounded_rename_post (stage_scalar_scratch_injective d) hExec
  let y := b.set (stageScalarTarget d) (b.regs (tmp 6))
  have hy : ExecBounded (B := Basis.standard) W L (.op (.copy (stageScalarTarget d) (tmp 6))) b y 1 :=
    ExecBounded.copy
  refine ⟨y, ha.seq (hb.seq hy), ?_, hbMem.trans haMem⟩
  change y.regs (stageScalarTarget d) = _
  exact (Data.set_regs_self b (stageScalarTarget d) (b.regs (tmp 6))).trans hbAddr

private structure StageRead (r : ℕ) where
  dest : Fin r
  base : Fin r
  offset : ℕ

private def stageReadCode {r : ℕ} (tmp : Fin r) (read : StageRead r) : Code Basis.standard r :=
  .seq (.op (.const tmp read.offset)) <|
  .seq (.op (.bin .add tmp read.base tmp)) (.op (.load read.dest tmp))

private theorem stage_read_code_preserves {r : ℕ} (tmp : Fin r) (read : StageRead r)
    (i : Fin r) (ht : tmp ≠ i) (hd : read.dest ≠ i) : (stageReadCode tmp read).Preserves i := by
  simp [stageReadCode, Code.Preserves, Op.dest, Op.bin, ht, hd]

private theorem stage_read_exec {r W L : ℕ} (tmp : Fin r) (read : StageRead r) {x : Data r}
    (hBase : read.base ≠ tmp) (hFit : Fits W (x.regs read.base + read.offset))
    (hBound : x.regs read.base + read.offset < L) :
    ∃ y, ExecBounded W L (stageReadCode tmp read) x y 3 ∧
      y.regs read.dest = x.mem (x.regs read.base + read.offset) ∧ y.mem = x.mem := by
  let a := x.set tmp read.offset
  let b := a.set tmp (x.regs read.base + read.offset)
  let y := b.set read.dest (b.mem (b.regs tmp))
  have ha : ExecBounded (B := Basis.standard) W L (.op (.const tmp read.offset)) x a 1 :=
    ExecBounded.const (hFit.of_le (Nat.le_add_left ..))
  have haBase : a.regs read.base = x.regs read.base := Data.set_regs_of_ne hBase _
  have haOffset : a.regs tmp = read.offset := Data.set_regs_self ..
  have hb : ExecBounded W L (.op (.bin .add tmp read.base tmp)) a b 1 := by
    simpa only [BinOp.eval, haBase, haOffset] using
      (ExecBounded.bin (L := L) (x := a) (d := tmp) (i := read.base) (j := tmp) (f := .add)
        (by simpa only [BinOp.eval, haBase, haOffset] using hFit))
  have hbAddr : b.regs tmp = x.regs read.base + read.offset := Data.set_regs_self ..
  have hy : ExecBounded (B := Basis.standard) W L (.op (.load read.dest tmp)) b y 1 :=
    ExecBounded.load (hbAddr.symm ▸ hBound)
  exact ⟨y, ha.seq (hb.seq hy), (Data.set_regs_self ..).trans (congrArg x.mem hbAddr), rfl⟩

private def stageReadListCode {r : ℕ} (tmp : Fin r) : List (StageRead r) → Code Basis.standard r
  | [] => .op (.copy tmp tmp)
  | read :: tail => .seq (stageReadCode tmp read) (stageReadListCode tmp tail)

private theorem stage_read_list_preserves {r : ℕ}
    (tmp i : Fin r) (reads : List (StageRead r)) (ht : tmp ≠ i) (hd : ∀ read ∈ reads, read.dest ≠ i) :
    (stageReadListCode tmp reads).Preserves i := by
  induction reads with
  | nil => simpa [stageReadListCode, Code.Preserves, Op.dest] using ht
  | cons read tail ih =>
    exact ⟨stage_read_code_preserves tmp read i ht (hd read (List.mem_cons_self ..)),
      ih (fun q hq => hd q (List.mem_cons_of_mem _ hq))⟩

private theorem stage_read_list_exec {r W L : ℕ} (tmp : Fin r) (reads : List (StageRead r))
    {x : Data r} (hDest : (reads.map StageRead.dest).Nodup)
    (hTmp : ∀ read ∈ reads, read.dest ≠ tmp)
    (hBase : ∀ read ∈ reads, read.base ≠ tmp ∧ read.base ∉ reads.map StageRead.dest)
    (hFit : ∀ read ∈ reads, Fits W (x.regs read.base + read.offset))
    (hBound : ∀ read ∈ reads, x.regs read.base + read.offset < L) :
    ∃ y, ExecBounded W L (stageReadListCode tmp reads) x y (3 * reads.length + 1) ∧
      y.mem = x.mem ∧ ∀ read ∈ reads, y.regs read.dest = x.mem (x.regs read.base + read.offset) := by
  induction reads generalizing x with
  | nil =>
    refine ⟨x, ?_, rfl, by simp⟩
    simpa [stageReadListCode, Data.set] using
      (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := x) (d := tmp) (s := tmp))
  | cons read tail ih =>
    have hHead : read ∈ read :: tail := List.mem_cons_self
    have hH := hBase read hHead
    obtain ⟨a, ha, haWord, haMem⟩ := stage_read_exec tmp read hH.1 (hFit read hHead) (hBound read hHead)
    have hTail q (hq : q ∈ tail) := hBase q (List.mem_cons_of_mem read hq)
    have haBase (q : StageRead r) (hq : q ∈ tail) : a.regs q.base = x.regs q.base := by
      have hqBase := hTail q hq
      have hd : read.dest ≠ q.base := fun he => hqBase.2 (List.mem_map.mpr ⟨read, hHead, he⟩)
      exact ha.regs_eq (stage_read_code_preserves tmp read q.base hqBase.1.symm hd)
    have hNodup := List.nodup_cons.mp hDest
    obtain ⟨y, hy, hyMem, hyRead⟩ := ih hNodup.2 (fun q hq => hTmp q (List.mem_cons_of_mem read hq))
      (fun q hq => ⟨(hTail q hq).1, fun he =>
        (hTail q hq).2 (by simpa only [List.map_cons] using List.mem_cons_of_mem _ he)⟩)
      (fun q hq => by rw [haBase q hq]; exact hFit q (List.mem_cons_of_mem _ hq))
      (fun q hq => by rw [haBase q hq]; exact hBound q (List.mem_cons_of_mem _ hq))
    refine ⟨y, (ha.seq hy).mono (by simp; omega), hyMem.trans haMem, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with he | ht
    · subst q
      refine (hy.regs_eq (stage_read_list_preserves tmp read.dest tail (hTmp read hHead).symm ?_)).trans haWord
      intro item hi he
      exact hNodup.1 (List.mem_map.mpr ⟨item, hi, he⟩)
    · rw [hyRead q ht, haMem, haBase q ht]

private def stageSharedScratch (d : ℕ) : Fin (CanonicalNonrootRegisters d) := (stageBanks d).product 40

private def stageSharedReads : (d : ℕ) → List (StageRead (CanonicalNonrootRegisters d))
  | 0 => [
    ⟨stageFactor 0 (directStageRootLiftBank 35), componentBank 0 109, 1⟩,
    ⟨stageFactor 0 (directStageRootLiftBank 36), componentBank 0 108, 0⟩,
    ⟨stageFactor 0 (directStageRootLiftBank 37), componentBank 0 108, 3⟩,
    ⟨stageFactor 0 (directStageRootLiftBank 38), componentBank 0 108, 4⟩]
  | d + 1 => [
    ⟨stageFactor (d + 1) (directStageNonrootLiftBank d 3), componentBank (d + 1) 109, 1⟩,
    ⟨stageFactor (d + 1) (directStageNonrootLiftBank d 4), componentBank (d + 1) 104, 5⟩]

/-- Read the split root masks or the compact descendant assignment in the parent-lift bank. -/
def directSelectorFactorSharedPrepareCode : (d : ℕ) → Code Basis.standard (CanonicalNonrootRegisters d)
  | 0 => .seq (stageReadListCode (stageSharedScratch 0) (stageSharedReads 0))
      (.op (.width (stageFactor 0 (directStageRootLiftBank 32))))
  | d + 1 => stageReadListCode (stageSharedScratch (d + 1)) (stageSharedReads (d + 1))

def directSelectorFactorSharedPrepareTime : ℕ → ℕ
  | 0 => 14
  | _ + 1 => 7

/-- The shared words loaded from the retained row, in the selected factor's native layout. -/
def DirectSelectorFactorSharedAt (W H J jStar count : ℕ) (memory : ℕ → ℕ) :
    (d : ℕ) → Data (DirectStageFactorSize d) → Prop
  | 0, y =>
    let b := directRootMaskBase H J jStar count
    y.regs (directStageRootLiftBank 35) = memory (prepComponentHeaderBase H count + 1) ∧
      y.regs (directStageRootLiftBank 36) = memory b ∧
      y.regs (directStageRootLiftBank 37) = memory (b + 3) ∧
      y.regs (directStageRootLiftBank 38) = memory (b + 4) ∧
      y.regs (directStageRootLiftBank 32) = W
  | d + 1, y =>
    y.regs (directStageNonrootLiftBank d 3) =
      memory (prepComponentHeaderBase H count + 5 * (d + 1) + 1) ∧
    y.regs (directStageNonrootLiftBank d 4) = memory (H + 6 * (d + 1) + 5)

private theorem stage_shared_destination_range (d : ℕ) (read : StageRead (CanonicalNonrootRegisters d))
    (h : read ∈ stageSharedReads d) : 95 ≤ read.dest.val ∧ read.dest.val < 229 := by
  cases d with
  | zero =>
    simp only [stageSharedReads, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide
  | succ d =>
    simp only [stageSharedReads, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact (show 95 ≤ 124 ∧ 124 < 229 by decide)
    · exact (show 95 ≤ 125 ∧ 125 < 229 by decide)

private theorem stage_shared_base_range (d : ℕ) (read : StageRead (CanonicalNonrootRegisters d))
    (h : read ∈ stageSharedReads d) : 229 ≤ read.base.val := by
  cases d with
  | zero =>
    simp only [stageSharedReads, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide
  | succ d =>
    simp only [stageSharedReads, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact (show 229 ≤ 338 by decide)
    · exact (show 229 ≤ 333 by decide)

private theorem stage_shared_nodup (d : ℕ) : ((stageSharedReads d).map StageRead.dest).Nodup := by
  cases d with
  | zero => decide
  | succ d =>
    simp only [stageSharedReads, List.map_cons, List.map_nil, List.nodup_cons, List.nodup_nil,
      List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, and_true]
    intro he
    exact (by decide : 124 ≠ 125) (congrArg Fin.val he)

private theorem stage_shared_address_lt {H J jStar count d stride : ℕ}
    {x : Data (CanonicalNonrootRegisters d)}
    (hLayout : DirectSelectorRetainedLayoutAt H J jStar count d stride (x.comap (componentBank d)))
    (hLevel : d < count) (hJ : d = 0 → 3 ≤ J)
    (read : StageRead (CanonicalNonrootRegisters d)) (h : read ∈ stageSharedReads d) :
    x.regs read.base + read.offset < prepComponentWorkspaceEnd H J jStar count := by
  let M := prepComponentModuliBase H J jStar count
  have hBounds := canonical_nonroot_layout_bound (H := H) (J := J) (jStar := jStar) hLevel
  have hComponent : H + 6 * d + 5 < M := by
    unfold M prepComponentModuliBase prepComponentCandidateBase prepComponentPathBase
    omega
  have hHeader : prepComponentHeaderBase H count + 5 * d + 1 < M := by
    unfold M prepComponentModuliBase prepComponentCandidateBase prepComponentPathBase prepComponentHeaderBase
    omega
  have hAncestry (hd : d = 0) : prepComponentAncestryBase H J jStar count d + 4 < M := by
    have hj := hJ hd
    have hm : (d + 1) * prepComponentPathStride J jStar ≤ count * prepComponentPathStride J jStar :=
      Nat.mul_le_mul_right _ hLevel
    rw [Nat.succ_mul] at hm
    unfold M prepComponentModuliBase prepComponentAncestryBase prepComponentGeometryBase
      prepComponentStackBase prepComponentCandidateBase
    unfold prepComponentPathStride at hm ⊢
    omega
  have hBelow : x.regs read.base + read.offset < M := by
    cases d with
    | zero =>
      simp only [stageSharedReads, List.mem_cons, List.not_mem_nil, or_false] at h
      have ha := hAncestry rfl
      rcases h with rfl | rfl | rfl | rfl
      · change (x.comap (componentBank 0)).regs 109 + 1 < M
        rw [hLayout.header]
        exact hHeader
      all_goals
        change (x.comap (componentBank 0)).regs 108 + _ < M
        rw [hLayout.ancestry]
        dsimp only
        omega
    | succ d =>
      simp only [stageSharedReads, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · change (x.comap (componentBank (d + 1))).regs 109 + 1 < M
        rw [hLayout.header]
        exact hHeader
      · change (x.comap (componentBank (d + 1))).regs 104 + 5 < M
        rw [hLayout.component]
        exact hComponent
  exact hBelow.trans_le hBounds.1

/-- Shared-assignment loads preserve the header, incoming array, and all memory. -/
theorem direct_selector_factor_shared_prepare_execBounded {W L H J jStar count d stride : ℕ}
    {x : Data (CanonicalNonrootRegisters d)}
    (hLayout : DirectSelectorRetainedLayoutAt H J jStar count d stride (x.comap (componentBank d)))
    (hd : d < count) (hJ : d = 0 → 3 ≤ J)
    (hFit : Fits W (prepComponentWorkspaceEnd H J jStar count))
    (hBound : prepComponentWorkspaceEnd H J jStar count ≤ L) :
    ∃ y, ExecBounded W L (directSelectorFactorSharedPrepareCode d) x y (directSelectorFactorSharedPrepareTime d) ∧
      DirectSelectorFactorSharedAt W H J jStar count x.mem d (y.comap (stageFactor d)) ∧ y.mem = x.mem := by
  have hTmp (read : StageRead (CanonicalNonrootRegisters d)) (h : read ∈ stageSharedReads d) :
      read.dest ≠ stageSharedScratch d := by
    have hr := stage_shared_destination_range d read h
    intro he
    have hv : read.dest.val = 40 := congrArg Fin.val he
    omega
  have hBase (read : StageRead (CanonicalNonrootRegisters d)) (h : read ∈ stageSharedReads d) :
      read.base ≠ stageSharedScratch d ∧ read.base ∉ (stageSharedReads d).map StageRead.dest := by
    have hb := stage_shared_base_range d read h
    constructor
    · intro he
      have hv : read.base.val = 40 := congrArg Fin.val he
      omega
    · intro hm
      obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp hm
      have hqDest := stage_shared_destination_range d q hq
      have hv := congrArg Fin.val hqEq
      omega
  have hAddr := stage_shared_address_lt hLayout hd hJ
  obtain ⟨a, ha, haMem, haRead⟩ := stage_read_list_exec (stageSharedScratch d) (stageSharedReads d)
    (stage_shared_nodup d) hTmp hBase (fun q hq => hFit.of_le (hAddr q hq).le)
    (fun q hq => (hAddr q hq).trans_le hBound)
  cases d with
  | zero =>
    let out := stageFactor 0 (directStageRootLiftBank 32)
    let y := a.set out W
    have hy : ExecBounded (B := Basis.standard) W L (.op (.width out)) a y 1 := ExecBounded.width
    have hLow := haRead _ (by simp [stageSharedReads] : (⟨stageFactor 0 (directStageRootLiftBank 35),
      componentBank 0 109, 1⟩ : StageRead _) ∈ stageSharedReads 0)
    have hHigh := haRead _ (by simp [stageSharedReads] : (⟨stageFactor 0 (directStageRootLiftBank 36),
      componentBank 0 108, 0⟩ : StageRead _) ∈ stageSharedReads 0)
    have hExpanded := haRead _ (by simp [stageSharedReads] : (⟨stageFactor 0 (directStageRootLiftBank 37),
      componentBank 0 108, 3⟩ : StageRead _) ∈ stageSharedReads 0)
    have hExpandedHigh := haRead _ (by simp [stageSharedReads] : (⟨stageFactor 0 (directStageRootLiftBank 38),
      componentBank 0 108, 4⟩ : StageRead _) ∈ stageSharedReads 0)
    change a.regs (stageFactor 0 (directStageRootLiftBank 35)) =
      x.mem ((x.comap (componentBank 0)).regs 109 + 1) at hLow
    have hHigh' : a.regs (stageFactor 0 (directStageRootLiftBank 36)) =
      x.mem ((x.comap (componentBank 0)).regs 108) := by simpa using hHigh
    change a.regs (stageFactor 0 (directStageRootLiftBank 37)) =
      x.mem ((x.comap (componentBank 0)).regs 108 + 3) at hExpanded
    change a.regs (stageFactor 0 (directStageRootLiftBank 38)) =
      x.mem ((x.comap (componentBank 0)).regs 108 + 4) at hExpandedHigh
    rw [hLayout.header, Nat.mul_zero, Nat.add_zero] at hLow
    rw [hLayout.ancestry] at hHigh' hExpanded hExpandedHigh
    exact ⟨y, ha.seq hy,
      ⟨(Data.set_regs_of_ne (x := a) (by decide : stageFactor 0 (directStageRootLiftBank 35) ≠ out) W).trans hLow,
        (Data.set_regs_of_ne (x := a) (by decide : stageFactor 0 (directStageRootLiftBank 36) ≠ out) W).trans hHigh',
        (Data.set_regs_of_ne (x := a) (by decide : stageFactor 0 (directStageRootLiftBank 37) ≠ out) W).trans hExpanded,
        (Data.set_regs_of_ne (x := a) (by decide : stageFactor 0 (directStageRootLiftBank 38) ≠ out) W).trans hExpandedHigh,
        (show y.regs out = W from Data.set_regs_self a out W)⟩, haMem⟩
  | succ d =>
    have hMask := haRead _ (by simp [stageSharedReads] : (⟨stageFactor (d + 1) (directStageNonrootLiftBank d 3),
      componentBank (d + 1) 109, 1⟩ : StageRead _) ∈ stageSharedReads (d + 1))
    have hWord := haRead _ (by simp [stageSharedReads] : (⟨stageFactor (d + 1) (directStageNonrootLiftBank d 4),
      componentBank (d + 1) 104, 5⟩ : StageRead _) ∈ stageSharedReads (d + 1))
    change a.regs (stageFactor (d + 1) (directStageNonrootLiftBank d 3)) =
      x.mem ((x.comap (componentBank (d + 1))).regs 109 + 1) at hMask
    change a.regs (stageFactor (d + 1) (directStageNonrootLiftBank d 4)) =
      x.mem ((x.comap (componentBank (d + 1))).regs 104 + 5) at hWord
    rw [hLayout.header] at hMask
    rw [hLayout.component] at hWord
    exact ⟨a, ha, ⟨hMask, hWord⟩, haMem⟩

private abbrev stageFactorGenerator (d : ℕ) :=
  directStageFactorUnitBank d ∘ directSelectorUnitGeneratorBank (directStageFactorOracleRegs d)

private def stageFactorOperandSources (d : ℕ) : Fin 14 → Fin (CanonicalNonrootRegisters d) :=
  let c := componentBank d
  let row := recursiveSelectorRowRegister 7 (recursiveSelectorRegisters 7 d)
  ![c 107, c 8, c 25, c 24, c 29, c 8, (stageBanks d).rows (row 4), c 30,
    stageHeader d 1, stageHeader d 2, c 11, c 13, c 6, c 7]

private def stageFactorOperandTargets (d : ℕ) : Fin 14 → Fin (DirectStageFactorSize d) :=
  let b := (stageBanks d).factor
  ![b.geometry 0, b.geometry 2, b.geometry 3, b.emitter 1, b.stride, b.arity, b.len, b.diamond,
    b.writer 18, b.writer 19, stageFactorGenerator d 4, stageFactorGenerator d 5,
    directStageFactorOracleBank d 4, directStageFactorOracleBank d 5]

private def stageFactorOperandSourceValues : Fin 14 → ℕ :=
  ![336, 237, 254, 253, 258, 237, 87, 259, 77, 78, 240, 242, 235, 236]

private def stageFactorOperandTargetValues : Fin 14 → ℕ :=
  ![13, 15, 16, 20, 3, 4, 5, 6, 96, 97, 154, 155, 250, 251]

private theorem stage_factor_operand_source_val (d : ℕ) (i : Fin 14) :
    (stageFactorOperandSources d i).val = stageFactorOperandSourceValues i := by
  fin_cases i <;> rfl

private theorem stage_factor_operand_target_val (d : ℕ) (i : Fin 14) :
    (stageFactorOperandTargets d i).val = stageFactorOperandTargetValues i := by
  fin_cases i
  all_goals
    first
    | change (directStageFactorUnitBank d _).val = _
      rw [direct_stage_factor_unit_bank_val]
      rfl
    | rfl

private theorem stage_factor_operand_injective (d : ℕ) : (stageFactorOperandTargets d).Injective := by
  have h : ∀ i k, stageFactorOperandTargetValues i = stageFactorOperandTargetValues k → i = k := by decide
  intro i k he
  exact h i k ((stage_factor_operand_target_val d i).symm.trans
    ((congrArg Fin.val he).trans (stage_factor_operand_target_val d k)))

private theorem stage_factor_operand_separate (d : ℕ) (i k : Fin 14) :
    stageFactorOperandSources d i ≠ stageFactor d (stageFactorOperandTargets d k) := by
  have h : ∀ i k, stageFactorOperandSourceValues i ≠ 83 + (12 + stageFactorOperandTargetValues k) := by decide
  intro he
  have hv := congrArg Fin.val he
  rw [stage_factor_operand_source_val, stage_factor_reg_value, stage_factor_operand_target_val] at hv
  exact h i k hv

private noncomputable def stageFactorOperandValues (H J jStar count d stride : ℕ) : Fin 14 → ℕ :=
  let j := J - d * jStar
  let N := targetLength J jStar (d + 1)
  let e := selectorDegree jStar (d + 1)
  ![prepComponentGeometryBase H J jStar count d, truncationBlocks j jStar, lagrangeWidth jStar,
    nonrootSliceBase H stride (d + 1) 11, 2 ^ jStar, truncationBlocks j jStar, maskLength N e, 0,
    stageModulus jStar, stageFieldDegree jStar, prepComponentCandidateBase H J jStar count d + 1,
    H + stride, lagrangeWidth j, lagrangeQueryCap j]

/-- The common static state of the genuine factor, writer, generator and parent oracle. -/
structure DirectSelectorFactorOperandsAt (H J jStar count d stride : ℕ) (x : Data (DirectStageFactorSize d)) : Prop where
  installed : ∀ i, x.regs (stageFactorOperandTargets d i) = stageFactorOperandValues H J jStar count d stride i

/-- Copy geometry and numeric arguments from the retained layout into the selected factor ABI. -/
def directSelectorFactorOperandCode (d : ℕ) : Code Basis.standard (CanonicalNonrootRegisters d) :=
  copyBank (stageFactorOperandSources d) (stageFactor d ∘ stageFactorOperandTargets d)
    (stageSharedScratch d)

/-- Copy the common persistent factor inputs without changing memory or the caller's banks. -/
theorem direct_selector_factor_operand_execBounded {W L H J jStar count d stride : ℕ}
    {x : Data (CanonicalNonrootRegisters d)}
    (hLayout : DirectSelectorRetainedLayoutAt H J jStar count d stride (x.comap (componentBank d)))
    (hHeader : ∀ i, x.regs (stageHeader d i) = canonicalSelectorHeaderWords J jStar H stride H (H + stride) i)
    (hStride : x.regs (stageInstallTarget d 6) = stageInstallValues J jStar d H stride 6) :
    ∃ y, ExecBounded W L (directSelectorFactorOperandCode d) x y 15 ∧
      DirectSelectorFactorOperandsAt H J jStar count d stride (y.comap (stageFactor d)) ∧ y.mem = x.mem ∧
      ∀ i, (∀ k, stageFactor d (stageFactorOperandTargets d k) ≠ i) → y.regs i = x.regs i := by
  have hp := recursive_selector_row_placement (recursiveSelectorProviderSlots 7 d)
  obtain ⟨y, hy, hyMem, hyRegs, hyKeep⟩ := copyBank_execBounded (B := Basis.standard)
    (stageFactorOperandSources d) (stageFactor d ∘ stageFactorOperandTargets d) (stageSharedScratch d)
    ((hp.rows.comp hp.call).comp (stage_factor_operand_injective d)) (stage_factor_operand_separate d) W L x
  refine ⟨y, hy, ⟨?_⟩, hyMem, hyKeep⟩
  intro i
  change y.regs ((stageFactor d ∘ stageFactorOperandTargets d) i) = _
  rw [hyRegs]
  fin_cases i
  · exact hLayout.geometry
  · exact hLayout.terminal_count
  · exact hLayout.cutoff_width
  · exact hLayout.masks_buffer
  · exact hLayout.cutoff_arity
  · exact hLayout.terminal_count
  · exact hStride
  · exact hLayout.zero
  · exact hHeader 1
  · exact hHeader 2
  · exact hLayout.preorder
  · exact hLayout.modulus_base
  · exact hLayout.parent_width
  · exact hLayout.parent_cap

/-- The common operands and retained scalar address give the genuine factor's initial contract. -/
theorem DirectSelectorFactorOperandsAt.factor_inputs {H J jStar count d stride : ℕ}
    {x : Data (DirectStageFactorSize d)}
    (h : DirectSelectorFactorOperandsAt H J jStar count d stride x)
    (hScalar : x.regs (directStageFactorScalarBase d) = selectorScalarAddress H stride J jStar d 0) :
    DirectStageFactorInputs d (J - d * jStar) jStar (prepComponentGeometryBase H J jStar count d)
      (canonicalSelectorSlice H stride (d + 1) 11) (selectorScalarAddress H stride J jStar d 0) x :=
  ⟨h.installed 0, h.installed 1, h.installed 2, h.installed 3, h.installed 4, hScalar⟩

/-- The embedded parent receives the original global header with no intermediate copy at runtime. -/
def directSelectorFactorParentGlobal (d : ℕ) (i : Fin 7) : Fin (DirectStageFactorSize d) :=
  let native := recursiveSelectorProviderSlots 7 d
  directStageFactorOracleBank d ⟨31 + (native.global i).val, by
    change 31 + (native.global i).val < recursiveSelectorRegisters 7 d + 31
    have hi := (native.global i).isLt
    omega⟩

theorem direct_selector_factor_parent_global_val (d : ℕ) (i : Fin 7) :
    (directSelectorFactorParentGlobal d i).val = 246 + (31 + ((recursiveSelectorProviderSlots 7 d).global i).val) :=
  direct_stage_factor_oracle_bank_val d _

/-- Install the cutoff, parent stage and forwarded header of the direct entry evaluator. -/
def directSelectorFactorHeaderCode (jStar d : ℕ) : Code Basis.standard (CanonicalNonrootRegisters d) :=
  let f := stageFactor d
  let gen := f ∘ stageFactorGenerator d
  .seq (.op (.const (gen 0) jStar)) <|
  .seq (.op (.const (gen 1) (d * jStar))) <|
  .seq (.op (.bin .sub (gen 1) (stageHeader d 0) (gen 1)))
    (copyBank (stageHeader d) (f ∘ directSelectorFactorParentGlobal d) (stageSharedScratch d))

/-- Entry header installation changes neither the retained prefix nor the caller's input record. -/
theorem direct_selector_factor_header_execBounded {W L H J jStar d stride : ℕ}
    {x : Data (CanonicalNonrootRegisters d)}
    (hHeader : ∀ i, x.regs (stageHeader d i) = canonicalSelectorHeaderWords J jStar H stride H (H + stride) i)
    (hStage : (d + 1) * jStar ≤ J) (hJ : Fits W J) :
    ∃ y, ExecBounded W L (directSelectorFactorHeaderCode jStar d) x y 11 ∧
      (y.comap (stageFactor d)).regs (stageFactorGenerator d 0) = jStar ∧
      (y.comap (stageFactor d)).regs (stageFactorGenerator d 1) = J - d * jStar ∧
      (∀ i, (y.comap (stageFactor d)).regs (directSelectorFactorParentGlobal d i) =
        canonicalSelectorHeaderWords J jStar H stride H (H + stride) i) ∧ y.mem = x.mem := by
  let f := stageFactor d
  let gen := f ∘ stageFactorGenerator d
  have hp := recursive_selector_row_placement (recursiveSelectorProviderSlots 7 d)
  have hf : f.Injective := hp.rows.comp hp.call
  have hGen (i : Fin 64) : (gen i).val = 83 + (12 + (150 + i.val)) := by
    change (stageFactor d (stageFactorGenerator d i)).val = _
    rw [stage_factor_reg_value]
    change 83 + (12 +
      (directStageFactorUnitBank d (directSelectorUnitGeneratorBank (directStageFactorOracleRegs d) i)).val) = _
    rw [direct_stage_factor_unit_bank_val]
    rfl
  have hGen0 : gen 0 ≠ gen 1 := by
    intro he
    exact (by decide : 245 ≠ 246) (congrArg Fin.val he)
  have hRead (i : Fin 7) (k : Fin 64) : stageHeader d i ≠ gen k := by
    intro he
    have hv := congrArg Fin.val he
    rw [hGen] at hv
    have hi : (stageHeader d i).val = 76 + i.val := rfl
    have := i.isLt
    omega
  have hF : (directSelectorFactorParentGlobal d).Injective := by
    intro i k he
    have hv := congrArg Fin.val he
    rw [direct_selector_factor_parent_global_val, direct_selector_factor_parent_global_val] at hv
    apply (recursiveSelectorProviderSlots 7 d).global_injective
    exact Fin.ext (by omega)
  have hSep (i k : Fin 7) : stageHeader d i ≠ f (directSelectorFactorParentGlobal d k) := by
    intro he
    have hv := congrArg Fin.val he
    change (stageHeader d i).val = (stageFactor d (directSelectorFactorParentGlobal d k)).val at hv
    rw [stage_factor_reg_value, direct_selector_factor_parent_global_val] at hv
    have hi : (stageHeader d i).val = 76 + i.val := rfl
    have := i.isLt
    omega
  have hKeepGen (i : Fin 7) (k : Fin 64) : f (directSelectorFactorParentGlobal d i) ≠ gen k := by
    intro he
    have hv := congrArg Fin.val he
    rw [hGen] at hv
    change (stageFactor d (directSelectorFactorParentGlobal d i)).val = _ at hv
    rw [stage_factor_reg_value, direct_selector_factor_parent_global_val] at hv
    have := k.isLt
    omega
  rw [Nat.succ_mul] at hStage
  let a := x.set (gen 0) jStar
  let b := a.set (gen 1) (d * jStar)
  let c := b.set (gen 1) (J - d * jStar)
  have ha : ExecBounded (B := Basis.standard) W L (.op (.const (gen 0) jStar)) x a 1 :=
    ExecBounded.const (hJ.of_le (by omega))
  have hb : ExecBounded (B := Basis.standard) W L (.op (.const (gen 1) (d * jStar))) a b 1 :=
    ExecBounded.const (hJ.of_le (by omega))
  have hbHeader (i : Fin 7) : b.regs (stageHeader d i) =
      canonicalSelectorHeaderWords J jStar H stride H (H + stride) i :=
    (Data.set_regs_of_ne (hRead i 1) _).trans ((Data.set_regs_of_ne (hRead i 0) _).trans (hHeader i))
  have hbShift : b.regs (gen 1) = d * jStar := Data.set_regs_self ..
  have hbJ : b.regs (stageHeader d 0) = J := hbHeader 0
  have hc : ExecBounded W L (.op (.bin .sub (gen 1) (stageHeader d 0) (gen 1))) b c 1 := by
    simpa only [BinOp.eval, hbJ, hbShift] using (ExecBounded.bin (L := L) (x := b)
      (d := gen 1) (i := stageHeader d 0) (j := gen 1) (f := .sub)
      (by simpa only [BinOp.eval, hbJ, hbShift] using hJ.of_le (Nat.sub_le J (d * jStar))))
  obtain ⟨y, hy, hyMem, hyHeader, hyKeep⟩ := copyBank_execBounded (B := Basis.standard)
    (stageHeader d) (f ∘ directSelectorFactorParentGlobal d) (stageSharedScratch d) (hf.comp hF) hSep W L c
  refine ⟨y, ha.seq (hb.seq (hc.seq hy)), ?_, ?_, ?_, hyMem⟩
  · change y.regs (gen 0) = jStar
    exact (hyKeep _ (fun k => hKeepGen k 0)).trans ((Data.set_regs_of_ne hGen0 _).trans
      ((Data.set_regs_of_ne hGen0 _).trans (Data.set_regs_self ..)))
  · change y.regs (gen 1) = J - d * jStar
    exact (hyKeep _ (fun k => hKeepGen k 1)).trans (Data.set_regs_self ..)
  · intro i
    exact (hyHeader i).trans ((Data.set_regs_of_ne (hRead i 1) _).trans (hbHeader i))

private def stageLiftSeedSources (d : ℕ) : Fin 4 → Fin (CanonicalNonrootRegisters (d + 1)) :=
  let c := componentBank (d + 1)
  ![c 23, c 6, c 27, c 25]

private def stageLiftSeedTargets (d : ℕ) : Fin 4 → Fin (CanonicalNonrootRegisters (d + 1)) :=
  stageFactor (d + 1) ∘ directStageNonrootLiftBank d ∘ ![0, 1, 2, 6]

/-- Finish the root or descendant completion inputs from the computed layout. -/
def directSelectorFactorLiftPrepareCode : (d : ℕ) → Code Basis.standard (CanonicalNonrootRegisters d)
  | 0 => .op (.copy (stageFactor 0 (directStageRootLiftBank 31)) (componentBank 0 25))
  | d + 1 => copyBank (stageLiftSeedSources d) (stageLiftSeedTargets d) (stageSharedScratch (d + 1))

def directSelectorFactorLiftPrepareTime : ℕ → ℕ
  | 0 => 1
  | _ + 1 => 5

/-- The parent-lift arguments that depend on the shape of the selected ancestor. -/
def DirectSelectorFactorLiftSeedsAt (H J jStar stride : ℕ) :
    (d : ℕ) → Data (DirectStageFactorSize d) → Prop
  | 0, y => y.regs (directStageRootLiftBank 31) = lagrangeWidth jStar
  | d + 1, y =>
    y.regs (directStageNonrootLiftBank d 0) = nonrootSliceBase H stride (d + 2) 10 ∧
    y.regs (directStageNonrootLiftBank d 1) = lagrangeWidth (J - (d + 1) * jStar) ∧
    y.regs (directStageNonrootLiftBank d 2) = (depirLevelBounds J jStar (d + 1)).alphabetLog ∧
    y.regs (directStageNonrootLiftBank d 6) = lagrangeWidth jStar

private def stageLiftSeedSourceNumbers : Fin 4 → ℕ := ![252, 235, 256, 254]
private def stageLiftSeedTargetNumbers : Fin 4 → ℕ := ![347, 122, 123, 127]

private theorem stage_lift_seed_source_val (d : ℕ) (i : Fin 4) :
    (stageLiftSeedSources d i).val = stageLiftSeedSourceNumbers i := by
  fin_cases i <;> rfl

private theorem stage_lift_seed_target_val (d : ℕ) (i : Fin 4) :
    (stageLiftSeedTargets d i).val = stageLiftSeedTargetNumbers i := by
  fin_cases i
  · change (stageFactor (d + 1) (directStageFactorOracleBank (d + 1) 6)).val = _
    rw [stage_factor_reg_value, direct_stage_factor_oracle_bank_val]
    rfl
  all_goals rfl

/-- Install the completion layout while preserving all heap words. -/
theorem direct_selector_factor_lift_prepare_execBounded {W L H J jStar count d stride : ℕ}
    {x : Data (CanonicalNonrootRegisters d)}
    (hLayout : DirectSelectorRetainedLayoutAt H J jStar count d stride (x.comap (componentBank d))) :
    ∃ y, ExecBounded W L (directSelectorFactorLiftPrepareCode d) x y (directSelectorFactorLiftPrepareTime d) ∧
      DirectSelectorFactorLiftSeedsAt H J jStar stride d (y.comap (stageFactor d)) ∧ y.mem = x.mem := by
  cases d with
  | zero =>
    let y := x.set (stageFactor 0 (directStageRootLiftBank 31)) (x.regs (componentBank 0 25))
    have hy : ExecBounded (B := Basis.standard) W L (directSelectorFactorLiftPrepareCode 0) x y 1 :=
      ExecBounded.copy
    refine ⟨y, hy, ?_, rfl⟩
    change y.regs (stageFactor 0 (directStageRootLiftBank 31)) = lagrangeWidth jStar
    exact (Data.set_regs_self ..).trans hLayout.cutoff_width
  | succ d =>
    have hInj : (stageLiftSeedTargets d).Injective := by
      have h : ∀ i k, stageLiftSeedTargetNumbers i = stageLiftSeedTargetNumbers k → i = k := by decide
      intro i k he
      exact h i k ((stage_lift_seed_target_val d i).symm.trans
        ((congrArg Fin.val he).trans (stage_lift_seed_target_val d k)))
    have hSep : ∀ i k, stageLiftSeedSources d i ≠ stageLiftSeedTargets d k := by
      have h : ∀ i k, stageLiftSeedSourceNumbers i ≠ stageLiftSeedTargetNumbers k := by decide
      intro i k he
      have hv := congrArg Fin.val he
      rw [stage_lift_seed_source_val, stage_lift_seed_target_val] at hv
      exact h i k hv
    obtain ⟨y, hy, hyMem, hyRegs, _⟩ := copyBank_execBounded (B := Basis.standard)
      (stageLiftSeedSources d) (stageLiftSeedTargets d) (stageSharedScratch (d + 1))
      hInj hSep W L x
    exact ⟨y, hy, ⟨(hyRegs 0).trans hLayout.record_buffer, (hyRegs 1).trans hLayout.parent_width,
      (hyRegs 2).trans hLayout.parent_bits, (hyRegs 3).trans hLayout.cutoff_width⟩, hyMem⟩

private theorem direct_selector_factor_operand_preserves (d : ℕ)
    (i : Fin (CanonicalNonrootRegisters d))
    (ht : stageSharedScratch d ≠ i) (hk : ∀ k, stageFactor d (stageFactorOperandTargets d k) ≠ i) :
    (directSelectorFactorOperandCode d).Preserves i :=
  copyBank_preserves_register _ _ _ _ ht hk

private theorem direct_selector_factor_shared_preserves (d : ℕ)
    (i : Fin (CanonicalNonrootRegisters d)) (ht : stageSharedScratch d ≠ i)
    (hs : ∀ q ∈ stageSharedReads d, q.dest ≠ i)
    (hw : ∀ h : d = 0, stageFactor 0 (directStageRootLiftBank 32) ≠ h ▸ i) :
    (directSelectorFactorSharedPrepareCode d).Preserves i := by
  cases d with
  | zero =>
    exact ⟨stage_read_list_preserves _ _ _ ht hs, by
      simpa [Code.Preserves, Op.dest, Op.width] using hw rfl⟩
  | succ d => exact stage_read_list_preserves _ _ _ ht hs

private theorem stage_factor_generator_value (d : ℕ) (i : Fin 64) :
    (stageFactorGenerator d i).val = 150 + i.val :=
  direct_stage_factor_unit_bank_val d _

private theorem direct_selector_factor_header_preserves (jStar d : ℕ)
    (i : Fin (CanonicalNonrootRegisters d)) (ht : stageSharedScratch d ≠ i)
    (hg0 : stageFactor d (stageFactorGenerator d 0) ≠ i)
    (hg1 : stageFactor d (stageFactorGenerator d 1) ≠ i)
    (hh : ∀ k, stageFactor d (directSelectorFactorParentGlobal d k) ≠ i) :
    (directSelectorFactorHeaderCode jStar d).Preserves i := by
  refine ⟨?_, ?_, ?_, copyBank_preserves_register _ _ _ _ ht hh⟩
  · simpa [Code.Preserves, Op.dest] using hg0
  · simpa [Code.Preserves, Op.dest] using hg1
  · simpa [Code.Preserves, Op.dest_bin] using hg1

private theorem direct_selector_factor_lift_preserves (d : ℕ)
    (i : Fin (CanonicalNonrootRegisters d)) (ht : stageSharedScratch d ≠ i)
    (hRoot : ∀ h : d = 0, stageFactor 0 (directStageRootLiftBank 31) ≠ h ▸ i)
    (hSmall : ∀ k, stageLiftSeedTargetNumbers k ≠ i.val) :
    (directSelectorFactorLiftPrepareCode d).Preserves i := by
  cases d with
  | zero => simpa [directSelectorFactorLiftPrepareCode, Code.Preserves, Op.dest] using hRoot rfl
  | succ d =>
    apply copyBank_preserves_register _ _ _ _ ht
    intro k he
    exact hSmall k ((stage_lift_seed_target_val d k).symm.trans (congrArg Fin.val he))

private def stageTermFullSources (d : ℕ) : Fin 4 → Fin (CanonicalNonrootRegisters d) :=
  ![stageHeader d 3, stageHeader d 4, (stageBanks d).product 56, componentBank d 12]

/-- Install the retained factor inputs and persistent term state. -/
noncomputable def directSelectorFactorStaticPrepareCode (jStar count d : ℕ) :
    Code Basis.standard (CanonicalNonrootRegisters d) :=
  .seq (directSelectorRetainedLayoutCode jStar count d) <|
  .seq (directSelectorFactorScalarPrepareCode jStar d) <|
  .seq (directSelectorFactorOperandCode d) <|
  .seq (directSelectorFactorLiftPrepareCode d) <|
  .seq (directSelectorFactorSharedPrepareCode d) <|
  .seq (directSelectorFactorHeaderCode jStar d)
    (directSelectorFactorTermPrepareCode jStar (stageTermFullSources d))

/-- Install the outer array selector and the selected factor's persistent state. -/
noncomputable def directSelectorFullStagePrepareCode (jStar count d : ℕ) :
    Code Basis.standard (CanonicalNonrootRegisters d) :=
  .seq (directSelectorStagePreludeCode jStar d) (directSelectorFactorStaticPrepareCode jStar count d)

def directSelectorFullStagePrepareTime (J jStar d : ℕ) : ℕ :=
  directSelectorStagePreludeTime J jStar d + 84 + 17 + 15 + directSelectorFactorLiftPrepareTime d +
    directSelectorFactorSharedPrepareTime d + 11 +
    directSelectorFactorTermPrepareTime jStar (J - (d + 1) * jStar)

private theorem stage_preparation_register_range (d : ℕ) (i : Fin (CanonicalNonrootRegisters d))
    (hi : 54 ≤ i.val) (hk : i.val < 95) :
    stageSharedScratch d ≠ i ∧ stageScalarTarget d ≠ i ∧
      (∀ k, stageFactor d k ≠ i) ∧ (∀ k, stageLiftSeedTargetNumbers k ≠ i.val) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro he
    have hv : 40 = i.val := congrArg Fin.val he
    omega
  · intro he
    have hv : 168 = i.val := congrArg Fin.val he
    omega
  · intro k he
    have hv := congrArg Fin.val he
    rw [stage_factor_reg_value] at hv
    omega
  · intro k he
    have h : 95 ≤ stageLiftSeedTargetNumbers k := by fin_cases k <;> decide
    omega

/-- The factor preparation suffix leaves the initialized outer banks and caller's inputs intact. -/
theorem direct_selector_stage_factor_suffix_preserves (jStar count d : ℕ)
    (i : Fin (CanonicalNonrootRegisters d)) (hi : 54 ≤ i.val) (hk : i.val < 95) :
    (directSelectorFactorStaticPrepareCode jStar count d).Preserves i := by
  obtain ⟨ht, hs, hFactor, hLift⟩ := stage_preparation_register_range d i hi hk
  refine ⟨direct_selector_retained_layout_preserves _ _ _ _ (by omega),
    direct_selector_factor_scalar_prepare_preserves _ _ _ (.inr (by omega)) hs,
    direct_selector_factor_operand_preserves _ _ ht (fun k => hFactor _),
    direct_selector_factor_lift_preserves _ _ ht ?_ hLift,
    direct_selector_factor_shared_preserves _ _ ht ?_ ?_,
    direct_selector_factor_header_preserves _ _ _ ht (hFactor _) (hFactor _) (fun k => hFactor _),
    direct_selector_factor_term_prepare_preserves _ _ (by omega) hk⟩
  · intro hd
    cases d with
    | zero => exact hFactor _
    | succ d => omega
  · intro q hq hEq
    have hr := stage_shared_destination_range d q hq
    have hv := congrArg Fin.val hEq
    omega
  · intro hd
    cases d with
    | zero => exact hFactor _
    | succ d => omega

/-- The concrete successor preparation preserves its input header. -/
theorem direct_selector_full_stage_prepare_preserves_global (jStar count d : ℕ) (i : Fin 7) :
    (directSelectorFullStagePrepareCode jStar count d).Preserves (stageHeader d i) := by
  have h : (stageHeader d i).val = 76 + i.val := rfl
  have := i.isLt
  exact ⟨direct_selector_stage_prelude_preserves_global jStar d i,
    direct_selector_stage_factor_suffix_preserves jStar count d (stageHeader d i) (by omega) (by omega)⟩

/-- The concrete successor preparation preserves its incoming record pointer. -/
theorem direct_selector_full_stage_prepare_preserves_record (jStar count d : ℕ) :
    (directSelectorFullStagePrepareCode jStar count d).Preserves (decodingWeightProviderRegs (d + 1)).record := by
  have h : (decodingWeightProviderRegs (d + 1)).record.val = 64 := rfl
  exact ⟨stage_prelude_preserves_record jStar d 0,
    direct_selector_stage_factor_suffix_preserves jStar count d (decodingWeightProviderRegs (d + 1)).record
      (by omega) (by omega)⟩

private def stageLayoutRegs : List (Fin 144) :=
  [104, 108, 109, 107, 11, 12, 13, 6, 7, 8, 25, 27, 29, 30, 131, 23, 24]

private theorem DirectSelectorRetainedLayoutAt.frame {H J jStar count d stride : ℕ}
    {x y : Data (CanonicalNonrootRegisters d)}
    (h : DirectSelectorRetainedLayoutAt H J jStar count d stride (x.comap (componentBank d)))
    (hf : ∀ i ∈ stageLayoutRegs, y.regs (componentBank d i) = x.regs (componentBank d i)) :
    DirectSelectorRetainedLayoutAt H J jStar count d stride (y.comap (componentBank d)) :=
  ⟨(hf 104 (by decide)).trans h.component, (hf 108 (by decide)).trans h.ancestry,
    (hf 109 (by decide)).trans h.header, (hf 107 (by decide)).trans h.geometry,
    (hf 11 (by decide)).trans h.preorder, (hf 12 (by decide)).trans h.depth, (hf 13 (by decide)).trans h.modulus_base,
    (hf 6 (by decide)).trans h.parent_width, (hf 7 (by decide)).trans h.parent_cap,
    (hf 8 (by decide)).trans h.terminal_count, (hf 25 (by decide)).trans h.cutoff_width,
    (hf 27 (by decide)).trans h.parent_bits, (hf 29 (by decide)).trans h.cutoff_arity,
    (hf 30 (by decide)).trans h.zero, (hf 131 (by decide)).trans h.one,
    (hf 23 (by decide)).trans h.record_buffer, (hf 24 (by decide)).trans h.masks_buffer⟩

set_option maxRecDepth 4096 in
private theorem stage_operand_preserves_layout (d : ℕ) (i : Fin 144) (hi : i ∈ stageLayoutRegs) :
    (directSelectorFactorOperandCode d).Preserves (componentBank d i) := by
  refine direct_selector_factor_operand_preserves d _ ?_ ?_
  · intro he
    have hv : 40 = (componentBank d i).val := congrArg Fin.val he
    rw [componentBank_val] at hv
    omega
  · intro k he
    have hv := congrArg Fin.val he
    rw [stage_factor_reg_value, stage_factor_operand_target_val, componentBank_val] at hv
    have h : ∀ k (i : Fin 144), i ∈ stageLayoutRegs →
        83 + (12 + stageFactorOperandTargetValues k) ≠ 229 + i.val := by
      intro k
      fin_cases k <;> decide
    exact h k i hi hv

set_option maxRecDepth 4096 in
private theorem stage_lift_preserves_layout (d : ℕ) (i : Fin 144) (hi : i ∈ stageLayoutRegs) :
    (directSelectorFactorLiftPrepareCode d).Preserves (componentBank d i) := by
  refine direct_selector_factor_lift_preserves d _ ?_ ?_ ?_
  · intro he
    have hv : 40 = (componentBank d i).val := congrArg Fin.val he
    rw [componentBank_val] at hv
    omega
  · rintro rfl he
    have hv : 162 = (componentBank 0 i).val := congrArg Fin.val he
    rw [componentBank_val] at hv
    omega
  · have h : ∀ k (i : Fin 144), i ∈ stageLayoutRegs → stageLiftSeedTargetNumbers k ≠ 229 + i.val := by
      intro k
      fin_cases k <;> decide
    intro k
    rw [componentBank_val]
    exact h k i hi

private theorem stage_shared_preserves_layout (d : ℕ) (i : Fin 144) :
    (directSelectorFactorSharedPrepareCode d).Preserves (componentBank d i) := by
  refine direct_selector_factor_shared_preserves d _ ?_ ?_ ?_
  · intro he
    have hv : 40 = (componentBank d i).val := congrArg Fin.val he
    rw [componentBank_val] at hv
    omega
  · intro q hq he
    have hv := congrArg Fin.val he
    rw [componentBank_val] at hv
    have h := (stage_shared_destination_range d q hq).2
    omega
  · rintro rfl he
    have hv : 153 = (componentBank 0 i).val := congrArg Fin.val he
    rw [componentBank_val] at hv
    omega

private theorem stage_header_preserves_depth (jStar d : ℕ) :
    (directSelectorFactorHeaderCode jStar d).Preserves (componentBank d 12) := by
  refine direct_selector_factor_header_preserves jStar d _ ?_ ?_ ?_ ?_
  · intro he
    exact (by decide : 40 ≠ 241) (congrArg Fin.val he)
  · intro he
    exact (by decide : 245 ≠ 241) (congrArg Fin.val he)
  · intro he
    exact (by decide : 246 ≠ 241) (congrArg Fin.val he)
  · intro k he
    have hv := congrArg Fin.val he
    rw [stage_factor_reg_value, direct_selector_factor_parent_global_val, componentBank_val] at hv
    change _ = 229 + 12 at hv
    omega

private theorem stage_shared_destination_values (d : ℕ) (q : StageRead (CanonicalNonrootRegisters d))
    (hq : q ∈ stageSharedReads d) : q.dest.val ∈ ([156, 157, 158, 159, 124, 125] : List ℕ) := by
  cases d with
  | zero =>
    simp only [stageSharedReads, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide
  | succ d =>
    simp only [stageSharedReads, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact (show 124 ∈ ([156, 157, 158, 159, 124, 125] : List ℕ) by decide)
    · exact (show 125 ∈ ([156, 157, 158, 159, 124, 125] : List ℕ) by decide)

private theorem stage_factor_term_preserves_fixed (jStar d : ℕ) (i : Fin (DirectStageFactorSize d))
    (hi : i.val < 277 + recursiveSelectorRegisters 7 d)
    (ho : i.val ∉ ([156, 157, 158, 216, 81] : List ℕ)) :
    (directSelectorFactorTermPrepareCode jStar (stageTermFullSources d)).Preserves (stageFactor d i) := by
  have hv := stage_factor_reg_value d i
  refine factor_term_prepare_preserves _ _ (by omega) ?_ ?_
  · intro k he
    have hh := congrArg Fin.val he
    rw [stage_factor_reg_value, stage_factor_reg_value] at hh
    have := factor_term_inputs_above d k
    omega
  · intro k he
    have hh := congrArg Fin.val he
    rw [stage_factor_reg_value, stage_factor_reg_value, factor_term_output_val] at hh
    have hMem : factorTermOutputNumbers k ∈ ([156, 157, 158, 216, 81] : List ℕ) := by fin_cases k <;> decide
    have heq : factorTermOutputNumbers k = i.val := by omega
    exact ho (heq ▸ hMem)

private theorem stage_factor_header_preserves_fixed (jStar d : ℕ) (i : Fin (DirectStageFactorSize d))
    (hi : i.val < 277) (h0 : i.val ≠ 150) (h1 : i.val ≠ 151) :
    (directSelectorFactorHeaderCode jStar d).Preserves (stageFactor d i) := by
  refine direct_selector_factor_header_preserves jStar d _ ?_ ?_ ?_ ?_
  · intro he
    have hv : 40 = (stageFactor d i).val := congrArg Fin.val he
    rw [stage_factor_reg_value] at hv
    omega
  · intro he
    have hv := congrArg Fin.val he
    rw [stage_factor_reg_value, stage_factor_reg_value, stage_factor_generator_value] at hv
    change 83 + (12 + (150 + 0)) = _ at hv
    omega
  · intro he
    have hv := congrArg Fin.val he
    rw [stage_factor_reg_value, stage_factor_reg_value, stage_factor_generator_value] at hv
    change 83 + (12 + (150 + 1)) = _ at hv
    omega
  · intro k he
    have hv := congrArg Fin.val he
    rw [stage_factor_reg_value, stage_factor_reg_value, direct_selector_factor_parent_global_val] at hv
    omega

private theorem stage_factor_shared_preserves_fixed (d : ℕ) (i : Fin (DirectStageFactorSize d))
    (hi : i.val ∉ ([61, 62, 63, 64, 29, 30, 58] : List ℕ)) :
    (directSelectorFactorSharedPrepareCode d).Preserves (stageFactor d i) := by
  refine direct_selector_factor_shared_preserves d _ ?_ ?_ ?_
  · intro he
    have hv : 40 = (stageFactor d i).val := congrArg Fin.val he
    rw [stage_factor_reg_value] at hv
    omega
  · intro q hq he
    have hv := congrArg Fin.val he
    rw [stage_factor_reg_value] at hv
    have hqv := stage_shared_destination_values d q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqv hi
    omega
  · rintro rfl he
    have hv : 153 = (stageFactor 0 i).val := congrArg Fin.val he
    rw [stage_factor_reg_value] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    omega

private theorem stage_factor_lift_preserves_fixed (d : ℕ) (i : Fin (DirectStageFactorSize d))
    (hi : i.val ∉ ([67, 252, 27, 28, 32] : List ℕ)) :
    (directSelectorFactorLiftPrepareCode d).Preserves (stageFactor d i) := by
  refine direct_selector_factor_lift_preserves d _ ?_ ?_ ?_
  · intro he
    have hv : 40 = (stageFactor d i).val := congrArg Fin.val he
    rw [stage_factor_reg_value] at hv
    omega
  · rintro rfl he
    have hv : 162 = (stageFactor 0 i).val := congrArg Fin.val he
    rw [stage_factor_reg_value] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    omega
  · intro k he
    rw [stage_factor_reg_value] at he
    have h : stageLiftSeedTargetNumbers k ∈ ([347, 122, 123, 127] : List ℕ) := by fin_cases k <;> decide
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi h
    omega

/-- Fitted retained geometry and the stack and term arena for the full successor setup. -/
structure DirectSelectorFullStageBounds (W L J jStar count d H stride : ℕ) : Prop
    extends DirectSelectorStagePreludeBounds W L J jStar d H stride where
  count_bound : d < count
  root_stage : d = 0 → 3 ≤ J
  retained_fit : Fits W (prepComponentWorkspaceEnd H J jStar count)
  retained_bound : prepComponentWorkspaceEnd H J jStar count ≤ L
  scalar_fit : Fits W (selectorScalarAddress H stride J jStar d 0)
  word_pos : 0 < W
  modulus_fit : Fits W (stageModulus jStar)
  degree_fit : Fits W (stageFieldDegree jStar)
  depth_fit : Fits W (J - (d + 1) * jStar + (2 * jStar + 1))
  stack_room : canonicalSelectorStackWords jStar (J - (d + 1) * jStar) ≤ stride
  term_rank_fit : Fits W ((canonicalSelectorTermWorkspace H stride (d + 1)).rankBase +
    selectorProductRankBound (targetLength J jStar (d + 1)) (2 ^ jStar) (2 ^ jStar))

/-- Exact persistent inputs of a selected factor after preparing the successor. -/
structure DirectSelectorFactorStaticAt (W H J jStar count d stride termSource : ℕ)
    (memory : ℕ → ℕ) (x : Data (DirectStageFactorSize d)) : Prop where
  input : DirectStageFactorInputs d (J - d * jStar) jStar (prepComponentGeometryBase H J jStar count d)
    (canonicalSelectorSlice H stride (d + 1) 11) (selectorScalarAddress H stride J jStar d 0) x
  operands : DirectSelectorFactorOperandsAt H J jStar count d stride x
  lift : DirectSelectorFactorLiftSeedsAt H J jStar stride d x
  shared : DirectSelectorFactorSharedAt W H J jStar count memory d x
  term : DirectSelectorFactorTermsAt W H stride d jStar (targetLength J jStar (d + 1))
    (J - (d + 1) * jStar) termSource x
  bottom : x.regs (stageFactorGenerator d 0) = jStar
  top : x.regs (stageFactorGenerator d 1) = J - d * jStar
  header : ∀ i, x.regs (directSelectorFactorParentGlobal d i) =
    canonicalSelectorHeaderWords J jStar H stride H (H + stride) i

private theorem stage_term_sources_separate (d : ℕ) (i k : Fin 4) :
    stageTermFullSources d i ≠ factorTermScratch d (factorTermSeedRegs k) := by
  have h : 54 ≤ (stageTermFullSources d i).val := by
    fin_cases i
    · exact (show 54 ≤ 79 by decide)
    · exact (show 54 ≤ 80 by decide)
    · exact (show 54 ≤ 56 by decide)
    · exact (show 54 ≤ 241 by decide)
  intro he
  have hv := congrArg Fin.val he
  rw [factor_term_scratch_value] at hv
  have := (factorTermSeedRegs k).isLt
  omega

private theorem stage_full_installed_range (d : ℕ) (i : Fin 17) :
    54 ≤ (stageInstallTarget d i).val ∧ (stageInstallTarget d i).val < 95 := by
  rw [stage_install_value]
  fin_cases i <;> decide

private theorem stage_factor_scalar_operand_ne (d : ℕ) (i : Fin 14) :
    stageFactor d (stageFactorOperandTargets d i) ≠ stageScalarTarget d := by
  have h : ∀ i, stageFactorOperandTargetValues i ≠ 73 := by decide
  intro he
  have hv := congrArg Fin.val he
  change (stageFactor d (stageFactorOperandTargets d i)).val =
    (stageFactor d (directStageFactorScalarBase d)).val at hv
  rw [stage_factor_reg_value, stage_factor_reg_value, stage_factor_operand_target_val] at hv
  have hv' : 83 + (12 + stageFactorOperandTargetValues i) = 83 + (12 + 73) := hv
  exact h i (by omega)

private theorem stage_factor_shared_frame {W H J jStar count d : ℕ}
    {memory : ℕ → ℕ} {x y : Data (DirectStageFactorSize d)}
    (h : DirectSelectorFactorSharedAt W H J jStar count memory d x)
    (hf : ∀ i, i.val ∈ ([61, 62, 63, 64, 58, 29, 30] : List ℕ) → y.regs i = x.regs i) :
    DirectSelectorFactorSharedAt W H J jStar count memory d y := by
  cases d with
  | zero =>
    exact ⟨(hf (directStageRootLiftBank 35) (by decide)).trans h.1,
      (hf (directStageRootLiftBank 36) (by decide)).trans h.2.1,
      (hf (directStageRootLiftBank 37) (by decide)).trans h.2.2.1,
      (hf (directStageRootLiftBank 38) (by decide)).trans h.2.2.2.1,
      (hf (directStageRootLiftBank 32) (by decide)).trans h.2.2.2.2⟩
  | succ d =>
    exact ⟨(hf (directStageNonrootLiftBank d 3) (show 29 ∈ _ by decide)).trans h.1,
      (hf (directStageNonrootLiftBank d 4) (show 30 ∈ _ by decide)).trans h.2⟩

private theorem stage_factor_lift_frame {H J jStar stride d : ℕ} {x y : Data (DirectStageFactorSize d)}
    (h : DirectSelectorFactorLiftSeedsAt H J jStar stride d x)
    (hf : ∀ i, i.val ∈ ([67, 252, 27, 28, 32] : List ℕ) → y.regs i = x.regs i) :
    DirectSelectorFactorLiftSeedsAt H J jStar stride d y := by
  cases d with
  | zero => exact (hf (directStageRootLiftBank 31) (by decide)).trans h
  | succ d =>
    have hBase : (directStageNonrootLiftBank d 0).val = 252 :=
      direct_stage_factor_oracle_bank_val (d + 1) 6
    exact ⟨(hf (directStageNonrootLiftBank d 0) (hBase.symm ▸ (by decide : 252 ∈ ([67, 252, 27, 28, 32] : List ℕ)))).trans h.1,
      (hf (directStageNonrootLiftBank d 1) (show 27 ∈ _ by decide)).trans h.2.1,
      (hf (directStageNonrootLiftBank d 2) (show 28 ∈ _ by decide)).trans h.2.2.1,
      (hf (directStageNonrootLiftBank d 6) (show 32 ∈ _ by decide)).trans h.2.2.2⟩

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
/-- Run the complete native successor prelude, keeping the array inputs and the outer product banks.
All initialization stores are confined to the selected factor's stack and identity. -/
theorem direct_selector_full_stage_prepare_execBounded
    {Y : Type} [DecidableEq Y] {W L H J jStar count d stride : ℕ}
    (coord : Y ≃ Fin (targetLength J jStar (d + 1)))
    {x : Data (CanonicalNonrootRegisters d)}
    (hb : DirectSelectorFullStageBounds W L J jStar count d H stride)
    (hx : ∀ i, x.regs (stageHeader d i) = canonicalSelectorHeaderWords J jStar H stride H (H + stride) i) :
    let ws := canonicalSelectorTermWorkspace H stride (d + 1)
    let source := selectorLinearTermCallBase jStar (canonicalSelectorFactorRegions H stride (d + 1)).rows ws coord
    ∃ y, ExecBounded W L (directSelectorFullStagePrepareCode jStar count d) x y
      (directSelectorFullStagePrepareTime J jStar d) ∧
      FrameWords x y (canonicalSelectorProviderBase H stride) (canonicalSelectorProviderSpan stride (d + 1)) ∧
      (∀ i, y.regs (stageInstallTarget d i) = stageInstallValues J jStar d H stride i) ∧
      DirectSelectorFactorStaticAt W H J jStar count d stride source x.mem (y.comap (stageFactor d)) := by
  intro ws source
  let N := targetLength J jStar (d + 1)
  let depth := J - (d + 1) * jStar
  let outer := canonicalSelectorProviderBase H stride
  let span := canonicalSelectorProviderSpan stride (d + 1)
  have hDepth : J - d * jStar - jStar = depth := by
    change _ = J - (d + 1) * jStar
    rw [Nat.succ_mul, Nat.sub_sub]
  have hSlice (i : Fin 20) (hi : i.val < 19) {words : ℕ} (hw : words ≤ stride) :
      canonicalSelectorSlice H stride (d + 1) i + words ≤ outer + span :=
    stage_region_bound H stride d i hi hw
  have hInside (i : Fin 20) : outer ≤ canonicalSelectorSlice H stride (d + 1) i :=
    Nat.add_le_add_left (Nat.mul_le_mul_right stride (by unfold answerProviderSlice; omega)) H
  have hScratch := hb.fits.of_le (by simpa only [Nat.add_zero, canonicalSelectorSlice, nonrootSliceBase] using
    (hSlice 18 (by decide) (Nat.zero_le stride)))
  have hSquare : Fits W ((J + 1) ^ 2) := (hb.caps 0 (Nat.zero_le _)).of_le
    (Nat.le_mul_of_pos_left _ (by omega))
  have hJ : Fits W J := hb.power.of_le ((Nat.le_succ _).trans Nat.lt_two_pow_self.le)
  have hIndex : Fits W (answerProviderSlice (d + 1) 9) := hb.fits.of_le <| by
    have hk := Nat.le_mul_of_pos_right (answerProviderSlice (d + 1) 9) hb.room.identity
    exact hk.trans ((Nat.le_add_left ..).trans (by
      simpa only [Nat.add_zero, canonicalSelectorSlice, outer, span] using hSlice 9 (by decide) (Nat.zero_le stride)))
  have hIdentity : ws.one < L := by
    exact (show canonicalSelectorSlice H stride (d + 1) 6 + 1 ≤ L from
      (hSlice 6 (by decide) hb.room.identity).trans hb.bound)
  have hKeepOuter (i : Fin (CanonicalNonrootRegisters d)) (hi : 54 ≤ i.val) (hk : i.val < 95) :=
    direct_selector_stage_factor_suffix_preserves jStar count d i hi hk
  obtain ⟨a, ha, haInstalled, haMem⟩ := stage_prelude_exec hb.toDirectSelectorStagePreludeBounds hx
  have haHeader (i : Fin 7) := (ha.regs_eq (direct_selector_stage_prelude_preserves_global jStar d i)).trans (hx i)
  obtain ⟨b, hbExec, hbLayout, hbMem, _⟩ := direct_selector_retained_layout_execBounded (L := L)
    haHeader hb.stage hb.count_bound hb.room.identity hb.retained_fit hb.power hSquare
    (hb.digit.of_le Nat.lt_two_pow_self.le) hScratch
  have hbHeader (i : Fin 7) : b.regs (stageHeader d i) =
      canonicalSelectorHeaderWords J jStar H stride H (H + stride) i := by
    have hi : (stageHeader d i).val = 76 + i.val := rfl
    have := i.isLt
    exact (hbExec.regs_eq (hKeepOuter (stageHeader d i) (by omega) (by omega)).1).trans (haHeader i)
  have hCut : jStar ≤ J := by have h := hb.stage; rw [Nat.succ_mul] at h; omega
  obtain ⟨c, hc, hcScalar, hcMem⟩ := direct_selector_factor_scalar_prepare_execBounded (L := L)
    hbHeader hbLayout.zero hCut hb.power hb.scalar_fit
  have hcLayout := hbLayout.frame fun i _ =>
    hc.regs_eq (direct_selector_factor_scalar_prepare_preserves jStar d (componentBank d i)
      (Or.inr (by rw [componentBank_val]; omega)) (by
        intro he
        have hv : 168 = (componentBank d i).val := congrArg Fin.val he
        rw [componentBank_val] at hv
        omega))
  have hcHeader (i : Fin 7) : c.regs (stageHeader d i) =
      canonicalSelectorHeaderWords J jStar H stride H (H + stride) i := by
    have hi : (stageHeader d i).val = 76 + i.val := rfl
    have := i.isLt
    exact (hc.regs_eq (hKeepOuter (stageHeader d i) (by omega) (by omega)).2.1).trans (hbHeader i)
  have hcStride : c.regs (stageInstallTarget d 6) = stageInstallValues J jStar d H stride 6 := by
    obtain ⟨hl, hu⟩ := stage_full_installed_range d 6
    exact ((hbExec.seq hc).regs_eq ⟨(hKeepOuter _ hl hu).1, (hKeepOuter _ hl hu).2.1⟩).trans
      (haInstalled 6)
  obtain ⟨e, he, heOperands, heMem, heKeep⟩ := direct_selector_factor_operand_execBounded
    (W := W) (L := L) hcLayout hcHeader hcStride
  have heLayout := hcLayout.frame fun i hi => he.regs_eq (stage_operand_preserves_layout d i hi)
  obtain ⟨f, hf, hfLift, hfMem⟩ := direct_selector_factor_lift_prepare_execBounded (W := W) (L := L) heLayout
  have hfLayout := heLayout.frame fun i hi => hf.regs_eq (stage_lift_preserves_layout d i hi)
  obtain ⟨g, hg, hgShared, hgMem⟩ := direct_selector_factor_shared_prepare_execBounded hfLayout
    hb.count_bound hb.root_stage hb.retained_fit hb.retained_bound
  have hgLayout := hfLayout.frame fun i _ => hg.regs_eq (stage_shared_preserves_layout d i)
  have hgHeader (i : Fin 7) : g.regs (stageHeader d i) =
      canonicalSelectorHeaderWords J jStar H stride H (H + stride) i := by
    have hi : (stageHeader d i).val = 76 + i.val := rfl
    have := i.isLt
    have hk := (hKeepOuter (stageHeader d i) (by omega) (by omega)).2.2
    exact ((he.seq (hf.seq hg)).regs_eq ⟨hk.1, hk.2.1, hk.2.2.1⟩).trans (hcHeader i)
  obtain ⟨v, hv, hvCutoff, hvTop, hvHeader, hvMem⟩ :=
    direct_selector_factor_header_execBounded (L := L) hgHeader hb.stage hJ
  have hvN : v.regs ((stageBanks d).product 56) = N := by
    let i := (stageBanks d).product 56
    have hk := hKeepOuter i (by change 54 ≤ 56; decide) (by change 56 < 95; decide)
    exact ((hbExec.seq (hc.seq (he.seq (hf.seq (hg.seq hv))))).regs_eq
      ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2.1⟩).trans (haInstalled 10)
  have hvSrc (i : Fin 4) : v.regs (stageTermFullSources d i) = (![H, stride, N, depth] : Fin 4 → ℕ) i := by
    have hvHeaderI (i : Fin 7) : v.regs (stageHeader d i) =
        canonicalSelectorHeaderWords J jStar H stride H (H + stride) i := by
      have hi : (stageHeader d i).val = 76 + i.val := rfl
      have := i.isLt
      exact (hv.regs_eq (hKeepOuter (stageHeader d i) (by omega) (by omega)).2.2.2.2.2.1).trans (hgHeader i)
    fin_cases i
    · exact hvHeaderI 3
    · exact hvHeaderI 4
    · exact hvN
    · exact (hv.regs_eq (stage_header_preserves_depth jStar d)).trans (hgLayout.depth.trans hDepth)
  obtain ⟨y, hy, hyTerm, hyMem⟩ := direct_selector_factor_term_prepare_execBounded coord
    (stageTermFullSources d) hvSrc (stage_term_sources_separate d) hIndex hb.modulus_fit hb.degree_fit
    hb.word_pos hb.depth_fit hb.stack_room hb.term_rank_fit hIdentity
  have hFinal := hbExec.seq (hc.seq (he.seq (hf.seq (hg.seq (hv.seq hy)))))
  have hPreviousMemory := hvMem.trans (hgMem.trans (hfMem.trans (heMem.trans (hcMem.trans (hbMem.trans haMem)))))
  have hTermKeep (i : Fin (DirectStageFactorSize d)) (hi : i.val < 277 + recursiveSelectorRegisters 7 d)
      (ho : i.val ∉ ([156, 157, 158, 216, 81] : List ℕ)) :
      (y.comap (stageFactor d)).regs i = (v.comap (stageFactor d)).regs i :=
    hy.regs_eq (stage_factor_term_preserves_fixed jStar d i hi ho)
  have hAfterShared (i : Fin (DirectStageFactorSize d)) (hi : i.val < 277)
      (h0 : i.val ≠ 150) (h1 : i.val ≠ 151) (ho : i.val ∉ ([156, 157, 158, 216, 81] : List ℕ)) :
      (y.comap (stageFactor d)).regs i = (g.comap (stageFactor d)).regs i :=
    (hTermKeep i (hi.trans_le (Nat.le_add_right ..)) ho).trans
      (hv.regs_eq (stage_factor_header_preserves_fixed jStar d i hi h0 h1))
  have hAfterLift (i : Fin (DirectStageFactorSize d)) (hi : i.val < 277)
      (h0 : i.val ≠ 150) (h1 : i.val ≠ 151) (ho : i.val ∉ ([156, 157, 158, 216, 81] : List ℕ))
      (hs : i.val ∉ ([61, 62, 63, 64, 29, 30, 58] : List ℕ)) :
      (y.comap (stageFactor d)).regs i = (f.comap (stageFactor d)).regs i :=
    (hAfterShared i hi h0 h1 ho).trans (hg.regs_eq (stage_factor_shared_preserves_fixed d i hs))
  have hAfterOperand (i : Fin (DirectStageFactorSize d)) (hi : i.val < 277)
      (h0 : i.val ≠ 150) (h1 : i.val ≠ 151) (ho : i.val ∉ ([156, 157, 158, 216, 81] : List ℕ))
      (hs : i.val ∉ ([61, 62, 63, 64, 29, 30, 58] : List ℕ))
      (hl : i.val ∉ ([67, 252, 27, 28, 32] : List ℕ)) :
      (y.comap (stageFactor d)).regs i = (e.comap (stageFactor d)).regs i :=
    (hAfterLift i hi h0 h1 ho hs).trans (hf.regs_eq (stage_factor_lift_preserves_fixed d i hl))
  have hyOperands : DirectSelectorFactorOperandsAt H J jStar count d stride (y.comap (stageFactor d)) := by
    refine ⟨fun i => ?_⟩
    apply Eq.trans (hAfterOperand (stageFactorOperandTargets d i) ?_ ?_ ?_ ?_ ?_ ?_) (heOperands.installed i)
    all_goals rw [stage_factor_operand_target_val]; fin_cases i <;> decide
  have hyScalar : (y.comap (stageFactor d)).regs (directStageFactorScalarBase d) =
      selectorScalarAddress H stride J jStar d 0 := by
    exact (hAfterOperand (directStageFactorScalarBase d) (by change 73 < 277; decide)
      (by change 73 ≠ 150; decide) (by change 73 ≠ 151; decide)
      (by change 73 ∉ _; decide) (by change 73 ∉ _; decide) (by change 73 ∉ _; decide)).trans
      ((heKeep _ (stage_factor_scalar_operand_ne d)).trans hcScalar)
  have hyShared : DirectSelectorFactorSharedAt W H J jStar count x.mem d (y.comap (stageFactor d)) := by
    have hgInput : f.mem = x.mem :=
      hfMem.trans (heMem.trans (hcMem.trans (hbMem.trans haMem)))
    rw [hgInput] at hgShared
    refine stage_factor_shared_frame hgShared (fun i hi => ?_)
    apply hAfterShared i <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢ <;> omega
  have hyLift : DirectSelectorFactorLiftSeedsAt H J jStar stride d (y.comap (stageFactor d)) := by
    refine stage_factor_lift_frame hfLift (fun i hi => ?_)
    apply hAfterLift i <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢ <;> omega
  have hyHeader (i : Fin 7) : (y.comap (stageFactor d)).regs (directSelectorFactorParentGlobal d i) =
      canonicalSelectorHeaderWords J jStar H stride H (H + stride) i := by
    refine (hTermKeep _ ?_ ?_).trans (hvHeader i)
    · rw [direct_selector_factor_parent_global_val]
      have := ((recursiveSelectorProviderSlots 7 d).global i).isLt
      omega
    · rw [direct_selector_factor_parent_global_val]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
  have hyBottom := (hTermKeep (stageFactorGenerator d 0)
    (by rw [stage_factor_generator_value]; change 150 < _; omega)
    (by rw [stage_factor_generator_value]; change 150 ∉ _; decide)).trans hvCutoff
  have hyTop := (hTermKeep (stageFactorGenerator d 1)
    (by rw [stage_factor_generator_value]; change 151 < _; omega)
    (by rw [stage_factor_generator_value]; change 151 ∉ _; decide)).trans hvTop
  refine ⟨y, (ha.seq hFinal).mono ?_, ?_, ?_,
    ⟨hyOperands.factor_inputs hyScalar, hyOperands, hyLift, hyShared, hyTerm, hyBottom, hyTop, hyHeader⟩⟩
  · simp only [directSelectorFullStagePrepareTime, depth]
    omega
  · intro k hk
    have hOne : k ≠ ws.one := by
      intro he
      have hl : outer ≤ ws.one := hInside 6
      have hu : ws.one + 1 ≤ outer + span := hSlice 6 (by decide) hb.room.identity
      rcases hk with hk | hk <;> omega
    have hStack : OutsideWords (canonicalSelectorSlice H stride (d + 1) 3)
        (canonicalSelectorStackWords jStar depth) k :=
      hk.imp (fun h => h.trans_le (hInside 3)) (fun h => (hSlice 3 (by decide) hb.stack_room).trans h)
    exact (hyMem k hOne hStack).trans (congrFun hPreviousMemory k)
  · intro i
    obtain ⟨hl, hu⟩ := stage_full_installed_range d i
    exact (hFinal.regs_eq (hKeepOuter (stageInstallTarget d i) hl hu)).trans (haInstalled i)

/-- The concrete successor preparation preserves the incoming selector mask. -/
theorem direct_selector_full_stage_prepare_preserves_mask (jStar count d : ℕ) :
    (directSelectorFullStagePrepareCode jStar count d).Preserves (decodingWeightProviderRegs (d + 1)).mask := by
  have h : (decodingWeightProviderRegs (d + 1)).mask.val = 65 := rfl
  exact ⟨stage_prelude_preserves_record jStar d 1,
    direct_selector_stage_factor_suffix_preserves jStar count d (decodingWeightProviderRegs (d + 1)).mask
      (by omega) (by omega)⟩

set_option maxHeartbeats 950000 in
/-- The complete native prelude supplies the exact successor setup once the selected-factor
execution and its two persistent-state frames are provided. -/
theorem direct_selector_full_stage_setup
    {Y : Type} [DecidableEq Y] {n W L H J jStar j count d stride rowTime : ℕ}
    (u : TaskAt n J jStar (d + 1) j) [DecidableEq u.Alphabet] (κ : u.I)
    (coord : Y ≃ Fin (targetLength J jStar (d + 1))) (memory : ℕ → ℕ)
    (stages : DirectSelectorStages) (factorReady : Data (DirectStageFactorSize d) → Prop)
    (hb : DirectSelectorFullStageBounds W L J jStar count d H stride)
    (hCode : stages.prepare d = directSelectorFullStagePrepareCode jStar count d) :
    let r := canonicalNonrootRegions H stride (d + 1)
    let e := selectorDegree jStar (d + 1)
    let N := targetLength J jStar (d + 1)
    let limit := lagrangeQueryCap j
    let cap := e * limit
    let factor := stages.factor d (stages.code d)
    let ws := canonicalSelectorTermWorkspace H stride (d + 1)
    let source := selectorLinearTermCallBase jStar (canonicalSelectorFactorRegions H stride (d + 1)).rows ws coord
    (∀ (x : Data (CanonicalNonrootRegisters d)) y,
      DirectSelectorReady (d + 1) J jStar H stride memory x →
      (∀ a < canonicalSelectorProviderBase H stride, y.mem a = x.mem a) →
      DirectSelectorFactorStaticAt W H J jStar count d stride source x.mem y → factorReady y) →
    (∀ active ≤ limit, SelectedFactorRowCall W L rowTime active r.factors factor (stageBanks d).factor.slots
      (fun a => (u.letterCoord a).val) (fun i a =>
        (uniformPaddedSelectorFactor u.task u.arity_le u.diamond κ u.targetCoord 0 e jStar i a).coefficients) factorReady) →
    (∀ active ≤ limit, ∀ x y : Data (DirectStageFactorSize d), factorReady x → y.regs = x.regs →
      FrameWords x y r.factors.source (2 * active) → factorReady y) →
    (∀ active ≤ limit, ∀ x y : Data (DirectStageFactorSize d), factorReady x → y.regs = x.regs →
      r.ProductFrame N cap active limit x y → factorReady y) →
    DirectSelectorStageSetup (W := W) (L := L) (H := H) (stride := stride)
      (prepTime := directSelectorFullStagePrepareTime J jStar d) (rowTime := rowTime) stages u κ memory := by
  intro r e N limit cap factor ws source hReady hCall hPairs hProduct
  refine ⟨factorReady, ?_, hCall, hPairs, hProduct⟩
  intro x a ha z hx hz
  let regs := decodingWeightProviderRegs (d + 1)
  let active := (selectorPairsOfRecord z a).length
  obtain ⟨y, hy, hyFrame, hyInstalled, hyStatic⟩ :=
    direct_selector_full_stage_prepare_execBounded coord hb hx.registers
  obtain ⟨hRecord, hMask, hMaskFit, hSeparate⟩ := hz
  have hActive : active = a.card := selector_pairs_card u.letterCoord z a
  have hWidth : active ≤ lagrangeWidth j := hActive.trans_le (by simpa using card_le_univ a)
  have hLimit : active ≤ lagrangeQueryCap j := hActive.trans_le (mem_filter.mp ha).2
  have hRecordEnd := stage_region_bound H stride d 12 (by decide) hb.room.pairs
  rw [← u.stage_eq] at hRecordEnd
  have hPairStart : canonicalSelectorProviderBase H stride ≤ r.factors.source :=
    Nat.add_le_add_left (Nat.mul_le_mul_right stride (by unfold answerProviderSlice; omega)) H
  have hPairSeparate : DisjointWords r.factors.source (2 * lagrangeWidth j)
      (x.regs regs.record) (lagrangeWidth j) :=
    hSeparate.imp (fun h => hRecordEnd.trans h) (fun h => h.trans hPairStart)
  have hyCode : ExecBounded W L (stages.banks d).prepare x y (directSelectorFullStagePrepareTime J jStar d) := by
    change ExecBounded W L (stages.prepare d) x y _
    rwa [hCode]
  refine ⟨y, hyCode, hyFrame, ?_, ?_, ?_, hReady x _ hx (fun a ha => hyFrame a (.inl ha)) hyStatic⟩
  · refine ⟨hy.regs_eq (direct_selector_full_stage_prepare_preserves_record jStar count d),
      (hy.regs_eq (direct_selector_full_stage_prepare_preserves_mask jStar count d)).trans hMask,
      (hyInstalled 0).trans (congrArg lagrangeWidth u.stage_eq).symm, hyInstalled 1, hyInstalled 2,
      hMaskFit, ?_, hRecord.2.1, hRecord.2.2.1, hb.fits.of_le hRecordEnd, hRecordEnd.trans hb.bound,
      hPairSeparate, ?_⟩
    · simpa only [nonroot_alphabet_log, alphabetBits] using hb.digit
    · intro i hi
      exact (hyFrame _ (outside_words_of_disjoint hSeparate hi)).trans (hRecord.array_digit hi)
  · exact stage_rows_input hb.toDirectSelectorStagePreludeBounds hyInstalled
      (u.stage_eq ▸ hWidth) (u.stage_eq ▸ hLimit)
  · simpa only [u.stage_eq, queryCap, active, DirectSelectorStages.banks] using (stage_product_input (active := active) hyInstalled)

/-- The initialized dimensions of the selected-factor writer. -/
theorem DirectSelectorFactorOperandsAt.writer_args {H J jStar count d stride : ℕ}
    {x : Data (DirectStageFactorSize d)} (h : DirectSelectorFactorOperandsAt H J jStar count d stride x) :
    let b := (stageBanks d).factor
    x.regs b.arity = truncationBlocks (J - d * jStar) jStar ∧
      x.regs b.len = maskLength (targetLength J jStar (d + 1)) (selectorDegree jStar (d + 1)) ∧
      x.regs b.diamond = 0 ∧ x.regs (b.writer 18) = stageModulus jStar ∧
      x.regs (b.writer 19) = stageFieldDegree jStar :=
  ⟨h.installed 5, h.installed 6, h.installed 7, h.installed 8, h.installed 9⟩

/-- The direct parent oracle receives the width and cap of the associated predecessor. -/
theorem DirectSelectorFactorOperandsAt.parent_args {H J jStar count d stride : ℕ}
    {x : Data (DirectStageFactorSize d)} (h : DirectSelectorFactorOperandsAt H J jStar count d stride x) :
    x.regs (directStageFactorOracleBank d (directSelectorParentWidth (recursiveSelectorRegisters 7 d))) =
      lagrangeWidth (J - d * jStar) ∧
    x.regs (directStageFactorOracleBank d (directSelectorParentCap (recursiveSelectorRegisters 7 d))) =
      lagrangeQueryCap (J - d * jStar) :=
  ⟨h.installed 12, h.installed 13⟩

/-- The generated entry uses the retained preorder and the direct generator's fitted slices. -/
theorem DirectSelectorFactorStaticAt.generator {W H J jStar count d stride termSource : ℕ}
    {memory : ℕ → ℕ} {x : Data (DirectStageFactorSize d)}
    (h : DirectSelectorFactorStaticAt W H J jStar count d stride termSource memory x) :
    let j := J - d * jStar
    let ws := directSelectorUnitWorkspace j jStar (canonicalSelectorSlice H stride (d + 1) 0)
      (canonicalSelectorSlice H stride (d + 1) 1) (canonicalSelectorSlice H stride (d + 1) 2) stride
    DirectTreeEntryInput j jStar (x.regs (stageFactorGenerator d 2)) (x.regs (stageFactorGenerator d 3))
      (prepComponentCandidateBase H J jStar count d + 1) (H + stride) ws (x.comap (stageFactorGenerator d)) :=
  ⟨h.bottom, h.top, rfl, rfl, h.operands.installed 10, h.operands.installed 11,
    h.term.descriptors, h.term.frames, h.term.stream⟩

/-- The embedded predecessor has the forwarded header and retained prefix. -/
theorem DirectSelectorFactorStaticAt.parent_header {W H J jStar count d stride termSource : ℕ}
    {memory : ℕ → ℕ} {x : Data (DirectStageFactorSize d)}
    (h : DirectSelectorFactorStaticAt W H J jStar count d stride termSource memory x)
    (hBefore : ∀ a < canonicalSelectorProviderBase H stride, x.mem a = memory a) :
    DirectSelectorReady d J jStar H stride memory
      ((x.comap (directStageFactorOracleBank d)).comap (directSelectorParentBank (recursiveSelectorRegisters 7 d))) :=
  ⟨h.header, hBefore⟩

/-- The initialized input words and identity form the term-call contract once the selected
terminal's mask row and direct unit state have been installed. -/
theorem DirectSelectorFactorStaticAt.matching_term {W H J jStar count d stride termSource : ℕ}
    {memory : ℕ → ℕ} {x : Data (DirectStageFactorSize d)}
    (h : DirectSelectorFactorStaticAt W H J jStar count d stride termSource memory x)
    (answer : Finset (Fin (lagrangeWidth jStar)))
    (unitReady : Data (directStageFactorUnitRegs d) → Prop)
    (hMasks : Block.HoldsList (canonicalSelectorSlice H stride (d + 1) 11)
      (terminalTermMaskWords jStar answer) x.mem)
    (hUnit : unitReady (x.comap (directStageFactorUnitBank d))) :
    DirectMatchingTermReady (directStageFactorMatchingBanks d) H stride (d + 1) jStar
      (targetLength J jStar (d + 1)) (canonicalSelectorSlice H stride (d + 1) 11) answer unitReady x :=
  ⟨h.term.inputs, h.input.masks, h.input.stride, hMasks, h.term.identity, hUnit⟩

/-- Readiness of the genuine factor before each call from the selected row loop. -/
structure DirectSelectorStageFactorReady (W H J jStar count d stride termSource : ℕ)
    (memory : ℕ → ℕ) (x : Data (DirectStageFactorSize d)) : Prop where
  static : DirectSelectorFactorStaticAt W H J jStar count d stride termSource memory x
  retained : ∀ a < canonicalSelectorProviderBase H stride, x.mem a = memory a

private theorem stage_factor_shared_change_reference {W H J jStar count d : ℕ}
    {memory reference : ℕ → ℕ} {x : Data (DirectStageFactorSize d)}
    (h : DirectSelectorFactorSharedAt W H J jStar count memory d x)
    (hd : d < count) (hJ : d = 0 → 3 ≤ J)
    (hMem : ∀ a < prepComponentWorkspaceEnd H J jStar count, memory a = reference a) :
    DirectSelectorFactorSharedAt W H J jStar count reference d x := by
  let M := prepComponentModuliBase H J jStar count
  have hBounds := canonical_nonroot_layout_bound (H := H) (J := J) (jStar := jStar) hd
  have hComponent : H + 6 * d + 5 < M := by
    unfold M prepComponentModuliBase prepComponentCandidateBase prepComponentPathBase
    omega
  have hHeader : prepComponentHeaderBase H count + 5 * d + 1 < M := by
    unfold M prepComponentModuliBase prepComponentCandidateBase prepComponentPathBase prepComponentHeaderBase
    omega
  cases d with
  | zero =>
    have hm : prepComponentPathStride J jStar ≤ count * prepComponentPathStride J jStar :=
      Nat.le_mul_of_pos_left _ hd
    have hAncestry : directRootMaskBase H J jStar count + 4 < M := by
      have hj := hJ rfl
      unfold M directRootMaskBase prepComponentModuliBase prepComponentAncestryBase prepComponentGeometryBase
        prepComponentStackBase prepComponentCandidateBase
      unfold prepComponentPathStride at hm ⊢
      simp only [Nat.zero_mul, Nat.add_zero]
      omega
    have hHeader' : prepComponentHeaderBase H count + 1 < M := by simpa using hHeader
    have hFrame (a : ℕ) (ha : a ≤ directRootMaskBase H J jStar count + 4) :=
      hMem a ((ha.trans_lt hAncestry).trans_le hBounds.1)
    exact ⟨h.1.trans (hMem _ (hHeader'.trans_le hBounds.1)), h.2.1.trans (hFrame _ (by omega)),
      h.2.2.1.trans (hFrame _ (by omega)), h.2.2.2.1.trans (hFrame _ (by omega)), h.2.2.2.2⟩
  | succ d =>
    exact ⟨h.1.trans (hMem _ (hHeader.trans_le hBounds.1)), h.2.trans (hMem _ (hComponent.trans_le hBounds.1))⟩

/-- The assembled static state refers to the immutable component prefix. -/
theorem DirectSelectorFactorStaticAt.ready {W H J jStar count d stride termSource : ℕ}
    {memory reference : ℕ → ℕ} {x : Data (DirectStageFactorSize d)}
    (h : DirectSelectorFactorStaticAt W H J jStar count d stride termSource memory x)
    (hd : d < count) (hJ : d = 0 → 3 ≤ J)
    (hBefore : ∀ a < prepComponentWorkspaceEnd H J jStar count, memory a = reference a)
    (hRetained : ∀ a < canonicalSelectorProviderBase H stride, x.mem a = reference a) :
    DirectSelectorStageFactorReady W H J jStar count d stride termSource reference x :=
  ⟨⟨h.input, h.operands, h.lift, stage_factor_shared_change_reference h.shared hd hJ hBefore,
    h.term, h.bottom, h.top, h.header⟩, hRetained⟩

private theorem stage_slice_before_pairs (H stride d : ℕ) (i : Fin 20) (hi : i.val < 12)
    {words : ℕ} (hw : words ≤ stride) :
    canonicalSelectorSlice H stride (d + 1) i + words ≤
      (canonicalNonrootRegions H stride (d + 1)).factors.source :=
  nonroot_slice_end_le (i := i) (k := 12) hi hw

/-- Factor registers read before they are assigned by the next selected row call. -/
def DirectSelectorFactorPersistentReg (d : ℕ) (i : Fin (DirectStageFactorSize d)) : Prop :=
  i.val ∈ ([3, 4, 5, 6, 13, 15, 16, 20, 73, 81, 96, 97, 150, 151, 154, 155, 156, 157, 158, 216, 250, 251] : List ℕ) ∨
    i.val ∈ (match d with | 0 => [58, 61, 62, 63, 64, 67] | _ + 1 => [27, 28, 29, 30, 32, 252]) ∨
    (∃ k, directSelectorFactorTermInput d k = i) ∨ (∃ k, directSelectorFactorParentGlobal d k = i)

/-- Recover factor readiness after a row execution from its persistent registers and words. -/
theorem DirectSelectorStageFactorReady.frame {W H J jStar count d stride termSource : ℕ}
    {memory : ℕ → ℕ} {x y : Data (DirectStageFactorSize d)}
    (h : DirectSelectorStageFactorReady W H J jStar count d stride termSource memory x)
    (hReg : ∀ i, DirectSelectorFactorPersistentReg d i → y.regs i = x.regs i)
    (hMem : ∀ a < canonicalSelectorProviderBase H stride, y.mem a = x.mem a)
    (hIdentity : y.mem (canonicalSelectorTermWorkspace H stride (d + 1)).one = stageWord jStar 1)
    (hStack : ∀ k < canonicalSelectorStackWords jStar (J - (d + 1) * jStar),
      Fits W (y.mem (canonicalSelectorSlice H stride (d + 1) 3 + k))) :
    DirectSelectorStageFactorReady W H J jStar count d stride termSource memory y := by
  have hFixed : DirectSelectorFactorOperandsAt H J jStar count d stride y := by
    refine ⟨fun i => (hReg _ (.inl ?_)).trans (h.static.operands.installed i)⟩
    rw [stage_factor_operand_target_val]
    fin_cases i <;> decide
  have hScalar := (hReg (directStageFactorScalarBase d) (.inl (by change 73 ∈ _; decide))).trans h.static.input.scalar
  have hOutputs (i : Fin 5) : DirectSelectorFactorPersistentReg d (factorTermOutputs d i) := by
    apply Or.inl
    rw [factor_term_output_val]
    fin_cases i <;> decide
  have hTerm : DirectSelectorFactorTermsAt W H stride d jStar (targetLength J jStar (d + 1))
      (J - (d + 1) * jStar) termSource y :=
    ⟨fun i => (hReg _ (.inr (.inr (.inl ⟨i, rfl⟩)))).trans (h.static.term.inputs i),
      (hReg _ (hOutputs 0)).trans h.static.term.descriptors, (hReg _ (hOutputs 1)).trans h.static.term.frames,
      (hReg _ (hOutputs 2)).trans h.static.term.stream, (hReg _ (hOutputs 3)).trans h.static.term.stack,
      (hReg _ (hOutputs 4)).trans h.static.term.writer_source, hIdentity, hStack⟩
  have hLift : DirectSelectorFactorLiftSeedsAt H J jStar stride d y := by
    cases d with
    | zero =>
      exact (hReg (directStageRootLiftBank 31) (.inr (.inl (by decide)))).trans h.static.lift
    | succ d =>
      have hBase : (directStageNonrootLiftBank d 0).val = 252 := direct_stage_factor_oracle_bank_val (d + 1) 6
      exact ⟨(hReg _ (.inr (.inl (by rw [hBase]; change 252 ∈ ([27, 28, 29, 30, 32, 252] : List ℕ); decide)))).trans h.static.lift.1,
        (hReg (directStageNonrootLiftBank d 1) (.inr (.inl (by change 27 ∈ ([27, 28, 29, 30, 32, 252] : List ℕ); decide)))).trans h.static.lift.2.1,
        (hReg (directStageNonrootLiftBank d 2) (.inr (.inl (by change 28 ∈ ([27, 28, 29, 30, 32, 252] : List ℕ); decide)))).trans h.static.lift.2.2.1,
        (hReg (directStageNonrootLiftBank d 6) (.inr (.inl (by change 32 ∈ ([27, 28, 29, 30, 32, 252] : List ℕ); decide)))).trans h.static.lift.2.2.2⟩
  have hShared : DirectSelectorFactorSharedAt W H J jStar count memory d y := by
    cases d with
    | zero =>
      exact ⟨(hReg (directStageRootLiftBank 35) (.inr (.inl (by decide)))).trans h.static.shared.1,
        (hReg (directStageRootLiftBank 36) (.inr (.inl (by decide)))).trans h.static.shared.2.1,
        (hReg (directStageRootLiftBank 37) (.inr (.inl (by decide)))).trans h.static.shared.2.2.1,
        (hReg (directStageRootLiftBank 38) (.inr (.inl (by decide)))).trans h.static.shared.2.2.2.1,
        (hReg (directStageRootLiftBank 32) (.inr (.inl (by decide)))).trans h.static.shared.2.2.2.2⟩
    | succ d =>
      exact ⟨(hReg (directStageNonrootLiftBank d 3) (.inr (.inl (by change 29 ∈ ([27, 28, 29, 30, 32, 252] : List ℕ); decide)))).trans h.static.shared.1,
        (hReg (directStageNonrootLiftBank d 4) (.inr (.inl (by change 30 ∈ ([27, 28, 29, 30, 32, 252] : List ℕ); decide)))).trans h.static.shared.2⟩
  have hBottom := (hReg (stageFactorGenerator d 0) (.inl (by
    rw [stage_factor_generator_value]; change 150 ∈ _; decide))).trans h.static.bottom
  have hTop := (hReg (stageFactorGenerator d 1) (.inl (by
    rw [stage_factor_generator_value]; change 151 ∈ _; decide))).trans h.static.top
  exact ⟨⟨hFixed.factor_inputs hScalar, hFixed, hLift, hShared, hTerm, hBottom, hTop,
    fun i => (hReg _ (.inr (.inr (.inr ⟨i, rfl⟩)))).trans (h.static.header i)⟩,
    fun a ha => (hMem a ha).trans (h.retained a ha)⟩

private theorem stage_factor_ready_frame {W H J jStar count d stride termSource : ℕ}
    {memory : ℕ → ℕ} {x y : Data (DirectStageFactorSize d)}
    (h : DirectSelectorStageFactorReady W H J jStar count d stride termSource memory x)
    (hReg : ∀ i, 3 ≤ i.val → (i.val ≤ 6 ∨ 13 ≤ i.val) → y.regs i = x.regs i)
    (hMem : ∀ a < (canonicalNonrootRegions H stride (d + 1)).factors.source, y.mem a = x.mem a)
    (hPos : 1 ≤ stride) (hStack : canonicalSelectorStackWords jStar (J - (d + 1) * jStar) ≤ stride) :
    DirectSelectorStageFactorReady W H J jStar count d stride termSource memory y := by
  have hId : (canonicalSelectorTermWorkspace H stride (d + 1)).one <
      (canonicalNonrootRegions H stride (d + 1)).factors.source :=
    stage_slice_before_pairs H stride d 6 (by decide) hPos
  have hStackEnd := stage_slice_before_pairs H stride d 3 (by decide) hStack
  have hBase : canonicalSelectorProviderBase H stride ≤ (canonicalNonrootRegions H stride (d + 1)).factors.source :=
    Nat.add_le_add_left (Nat.mul_le_mul_right stride (by unfold answerProviderSlice; omega)) H
  refine h.frame (fun i hi => ?_) (fun a ha => hMem a (ha.trans_le hBase)) (hMem _ hId |>.trans h.static.term.identity)
    (fun k hk => (hMem _ ((Nat.add_lt_add_left hk _).trans_le hStackEnd)).symm ▸ h.static.term.stack_fit k hk)
  rcases hi with hi | hi | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · apply hReg i <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
  · apply hReg i <;> cases d <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
  · have := factor_term_inputs_above d k
    exact hReg _ (by omega) (.inr (by omega))
  · have := direct_selector_factor_parent_global_val d k
    exact hReg _ (by omega) (.inr (by omega))

private theorem stage_factor_lift_retains_of_range (d : ℕ) (i : Fin (DirectStageFactorSize d))
    (h : i.val < 26 ∨ (68 ≤ i.val ∧ i.val ≠ 252 ∧ i.val ≠ 253)) : DirectStageFactorLiftRetains d i := by
  apply Or.inl
  cases d with
  | zero =>
    intro k he
    have hv := congrArg Fin.val he
    unfold directStageRootLiftBank at hv
    split at hv
    · rw [direct_stage_factor_oracle_bank_val] at hv
      change 246 + 6 = i.val at hv
      omega
    · split at hv
      · rw [direct_stage_factor_oracle_bank_val] at hv
        change 246 + 7 = i.val at hv
        omega
      · split at hv
        · change 67 = i.val at hv
          omega
        · change 26 + k.val = i.val at hv
          have := k.isLt
          omega
  | succ d =>
    intro k he
    have hv := congrArg Fin.val he
    unfold directStageNonrootLiftBank at hv
    split at hv
    · rw [direct_stage_factor_oracle_bank_val] at hv
      change 246 + 6 = i.val at hv
      omega
    · change 26 + k.val = i.val at hv
      have := k.isLt
      omega

private theorem stage_factor_lift_retains_persistent (d : ℕ) (i : Fin (DirectStageFactorSize d))
    (hi : DirectSelectorFactorPersistentReg d i) : DirectStageFactorLiftRetains d i := by
  have hOutside := stage_factor_lift_retains_of_range d i
  rcases hi with hi | hi | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · apply hOutside
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    omega
  · cases d with
    | zero =>
      change i.val ∈ ([58, 61, 62, 63, 64, 67] : List ℕ) at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      have hRoot (k : Fin 40) (hk : 25 ≤ k.val) (hLast : k.val < 39) (hMask : k ≠ 33)
          (hv : i.val = (directStageRootLiftBank k).val) : DirectStageFactorLiftRetains 0 i :=
        (Fin.ext hv : i = directStageRootLiftBank k).symm ▸ DirectStageFactorLiftRetains.root k hk hLast hMask
      rcases hi with hi | hi | hi | hi | hi | hi
      · exact hRoot 32 (by decide) (by decide) (by decide) hi
      · exact hRoot 35 (by decide) (by decide) (by decide) hi
      · exact hRoot 36 (by decide) (by decide) (by decide) hi
      · exact hRoot 37 (by decide) (by decide) (by decide) hi
      · exact hRoot 38 (by decide) (by decide) (by decide) hi
      · exact hRoot 31 (by decide) (by decide) (by decide) hi
    | succ d =>
      change i.val ∈ ([27, 28, 29, 30, 32, 252] : List ℕ) at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      have hDesc (k : Fin 20) (hk : k.val < 9) (hMask : k ≠ 7)
          (hv : i.val = (directStageNonrootLiftBank d k).val) : DirectStageFactorLiftRetains (d + 1) i :=
        (Fin.ext hv : i = directStageNonrootLiftBank d k).symm ▸ DirectStageFactorLiftRetains.descendant d k hk hMask
      rcases hi with hi | hi | hi | hi | hi | hi
      · exact hDesc 1 (by decide) (by decide) hi
      · exact hDesc 2 (by decide) (by decide) hi
      · exact hDesc 3 (by decide) (by decide) hi
      · exact hDesc 4 (by decide) (by decide) hi
      · exact hDesc 6 (by decide) (by decide) hi
      · exact hDesc 0 (by decide) (by decide) (hi.trans (direct_stage_factor_oracle_bank_val (d + 1) 6).symm)
  · exact hOutside (.inr (by have := factor_term_inputs_above d k; omega))
  · exact hOutside (.inr (by rw [direct_selector_factor_parent_global_val]; omega))

private theorem stage_factor_persistent_away_from_setup (d : ℕ) (i : Fin (DirectStageFactorSize d))
    (hi : DirectSelectorFactorPersistentReg d i) (hi20 : i.val ≠ 20) :
    i.val ∉ ([14, 84, 80, 60, 34, 152, 17, 18, 56, 31, 19, 20, 21, 22, 23, 24, 25, 104, 74, 90] : List ℕ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rcases hi with hi | hi | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    omega
  · cases d <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
  · have := factor_term_inputs_above d k
    omega
  · rw [direct_selector_factor_parent_global_val]
    omega

theorem DirectStageFactorSetupAt.persistent_regs
    {W L H J jStar j count d stride termSource geom dense out len scalar : ℕ}
    {labels : TruncationLabels j jStar} {η : Fin labels.count} {ν : Fin (truncationBlocks j jStar)}
    {memory : ℕ → ℕ} {x b : Data (DirectStageFactorSize d)}
    (hb : DirectStageFactorSetupAt η ν W L geom (canonicalSelectorSlice H stride (d + 1) 11) dense out len scalar x b)
    (h : DirectSelectorStageFactorReady W H J jStar count d stride termSource memory x)
    (i : Fin (DirectStageFactorSize d)) (hi : DirectSelectorFactorPersistentReg d i) : b.regs i = x.regs i := by
  by_cases hi20 : i.val = 20
  · have he : i = (directStageFactorMatchingBanks d).masks := Fin.ext hi20
    subst i
    exact hb.mask_base.trans h.static.input.masks.symm
  · have hn := stage_factor_persistent_away_from_setup d i hi hi20
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    apply hb.registers
    · intro k he
      have hv := congrArg Fin.val he
      fin_cases k
      · change 14 = i.val at hv
        omega
      · change 84 = i.val at hv
        omega
      · change 80 = i.val at hv
        omega
      · cases d with
        | zero => change 60 = i.val at hv; omega
        | succ d => change 34 = i.val at hv; omega
      · rw [directStageFactorArgTargets] at hv
        change (directStageFactorUnitBank d (directSelectorUnitGeneratorBank _ 2)).val = i.val at hv
        rw [direct_stage_factor_unit_bank_val] at hv
        change 150 + 2 = i.val at hv
        omega
    · intro he
      have hv : i.val = 17 := congrArg Fin.val he
      omega
    · intro he
      have hv : i.val = 18 := congrArg Fin.val he
      omega
    · intro he
      have hv := congrArg Fin.val he
      cases d with
      | zero => change i.val = 56 at hv; omega
      | succ d => change i.val = 31 at hv; omega
    · intro k he
      have hv : 19 + k.val = i.val := congrArg Fin.val he
      have := k.isLt
      omega
    · intro he
      have hv : i.val = 104 := congrArg Fin.val he
      omega
    · intro he
      have hv : i.val = 74 := congrArg Fin.val he
      omega
    · intro he
      have hv : i.val = 90 := congrArg Fin.val he
      omega

/-- Prepare the selected terminal's geometry while retaining the next factor's static state. -/
theorem DirectStageFactorSetupAt.stage_ready
    {W L H J jStar j count d stride termSource geom dense out len scalar : ℕ}
    {labels : TruncationLabels j jStar} {η : Fin labels.count} {ν : Fin (truncationBlocks j jStar)}
    {memory : ℕ → ℕ} {x b : Data (DirectStageFactorSize d)}
    (hb : DirectStageFactorSetupAt η ν W L geom (canonicalSelectorSlice H stride (d + 1) 11) dense out len scalar x b)
    (h : DirectSelectorStageFactorReady W H J jStar count d stride termSource memory x)
    (hPos : 1 ≤ stride) (hStack : canonicalSelectorStackWords jStar (J - (d + 1) * jStar) ≤ stride) :
    DirectSelectorStageFactorReady W H J jStar count d stride termSource memory b := by
  have hSlice (i : Fin 20) (hi : i.val < 11) {words : ℕ} (hw : words ≤ stride) :
      canonicalSelectorSlice H stride (d + 1) i + words ≤ canonicalSelectorSlice H stride (d + 1) 11 :=
    nonroot_slice_end_le (i := i) (k := 11) hi hw
  have hId := hSlice 6 (by decide) hPos
  have hStackEnd := hSlice 3 (by decide) hStack
  refine h.frame (hb.persistent_regs h) (fun t ht => hb.frame t (.inl (ht.trans_le
    (canonical_selector_slice_ge_outer H stride _ 11)))) ((hb.frame _ (.inl hId)).trans h.static.term.identity) ?_
  exact fun k hk => (hb.frame _ (.inl ((Nat.add_lt_add_left hk _).trans_le hStackEnd))).symm ▸ h.static.term.stack_fit k hk

/-- Parsing and lifting a selected row preserves every input used by the next factor call. -/
theorem DirectStageFactorCompletedAt.stage_ready
    {W L H J jStar j count d stride termSource geom dense out len scalar : ℕ}
    {labels : TruncationLabels j jStar} {η : Fin labels.count} {ν : Fin (truncationBlocks j jStar)}
    {memory : ℕ → ℕ} {x a : Data (DirectStageFactorSize d)}
    (ha : DirectStageFactorCompletedAt η ν W L geom (canonicalSelectorSlice H stride (d + 1) 11)
      (canonicalSelectorSlice H stride (d + 1) 10) dense out len scalar x a)
    (h : DirectSelectorStageFactorReady W H J jStar count d stride termSource memory x)
    (hPos : 1 ≤ stride) (hStack : canonicalSelectorStackWords jStar (J - (d + 1) * jStar) ≤ stride) :
    DirectSelectorStageFactorReady W H J jStar count d stride termSource memory a := by
  obtain ⟨b, hb, hRecordFrame, hLift⟩ := ha
  have hSlice (i : Fin 20) (hi : i.val < 10) {words : ℕ} (hw : words ≤ stride) :
      canonicalSelectorSlice H stride (d + 1) i + words ≤ canonicalSelectorSlice H stride (d + 1) 10 :=
    nonroot_slice_end_le (i := i) (k := 10) hi hw
  have hMask : canonicalSelectorSlice H stride (d + 1) 10 ≤ canonicalSelectorSlice H stride (d + 1) 11 := by
    change nonrootSliceBase H stride (d + 1) 10 ≤ nonrootSliceBase H stride (d + 1) 11
    simpa only [Nat.add_zero] using (nonroot_slice_end_le (base := H) (level := d + 1)
      (i := 10) (k := 11) (by decide) (Nat.zero_le stride))
  have hMem (t : ℕ) (ht : t < canonicalSelectorSlice H stride (d + 1) 10) : a.mem t = x.mem t :=
    (hRecordFrame t (.inl ht)).trans (hb.frame t (.inl (ht.trans_le hMask)))
  have hId := hSlice 6 (by decide) hPos
  have hStackEnd := hSlice 3 (by decide) hStack
  refine h.frame (fun i hi => ?_) (fun t ht => hMem t (ht.trans_le (canonical_selector_slice_ge_outer H stride _ 10)))
    ((hMem _ hId).trans h.static.term.identity)
    (fun k hk => (hMem _ ((Nat.add_lt_add_left hk _).trans_le hStackEnd)).symm ▸ h.static.term.stack_fit k hk)
  exact (hLift i (stage_factor_lift_retains_persistent d i hi)).trans (hb.persistent_regs h i hi)

/-- The selected terminal ordinal survives completion and normalization of the writer flag. -/
theorem DirectStageFactorCompletedAt.ordinal
    {W L jStar j d geom maskBase recordBase dense out len scalar flag : ℕ}
    {labels : TruncationLabels j jStar} {η : Fin labels.count} {ν : Fin (truncationBlocks j jStar)}
    {x a : Data (DirectStageFactorSize d)}
    (ha : DirectStageFactorCompletedAt η ν W L geom maskBase recordBase dense out len scalar x a) :
    ((a.set ((stageBanks d).factor.writer 27) flag).comap (directStageFactorUnitBank d)).regs
      (directSelectorUnitGeneratorBank (directStageFactorOracleRegs d) 2) = ν.val := by
  obtain ⟨b, hb, _, hLift⟩ := ha
  have hv : (stageFactorGenerator d 2).val = 152 := stage_factor_generator_value d 2
  change (a.set ((stageBanks d).factor.writer 27) flag).regs (stageFactorGenerator d 2) = ν.val
  refine (Data.set_regs_of_ne ?_ _).trans ((hLift _ (stage_factor_lift_retains_of_range d _ ?_)).trans hb.unit_ordinal)
  · intro he
    have he' : (stageFactorGenerator d 2).val = 105 := congrArg Fin.val he
    omega
  · rw [hv]
    decide

private theorem stage_factor_set_writer_flag_persistent {d flag : ℕ} {x : Data (DirectStageFactorSize d)}
    (i : Fin (DirectStageFactorSize d)) (hi : DirectSelectorFactorPersistentReg d i) :
    (x.set ((stageBanks d).factor.writer 27) flag).regs i = x.regs i := by
  apply Data.set_regs_of_ne
  intro he
  have hv : i.val = 105 := congrArg Fin.val he
  rcases hi with hi | hi | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    omega
  · cases d <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
  · have := factor_term_inputs_above d k
    omega
  · rw [direct_selector_factor_parent_global_val] at hv
    omega

/-- Normalizing the writer's flag leaves the next factor inputs available. -/
theorem DirectSelectorStageFactorReady.set_writer_flag
    {W H J jStar count d stride termSource flag : ℕ} {memory : ℕ → ℕ} {x : Data (DirectStageFactorSize d)}
    (h : DirectSelectorStageFactorReady W H J jStar count d stride termSource memory x) :
    DirectSelectorStageFactorReady W H J jStar count d stride termSource memory
      (x.set ((stageBanks d).factor.writer 27) flag) :=
  h.frame stage_factor_set_writer_flag_persistent (fun _ _ => rfl) h.static.term.identity h.static.term.stack_fit

/-- The normalized completion retains all registers needed by the next selected factor. -/
theorem DirectStageFactorCompletedAt.normalized_persistent_regs
    {W L H J jStar j count d stride termSource geom dense out len scalar flag : ℕ}
    {labels : TruncationLabels j jStar} {η : Fin labels.count} {ν : Fin (truncationBlocks j jStar)}
    {memory : ℕ → ℕ} {x a : Data (DirectStageFactorSize d)}
    (ha : DirectStageFactorCompletedAt η ν W L geom (canonicalSelectorSlice H stride (d + 1) 11)
      (canonicalSelectorSlice H stride (d + 1) 10) dense out len scalar x a)
    (h : DirectSelectorStageFactorReady W H J jStar count d stride termSource memory x)
    (i : Fin (DirectStageFactorSize d)) (hi : DirectSelectorFactorPersistentReg d i) :
    (a.set ((stageBanks d).factor.writer 27) flag).regs i = x.regs i := by
  obtain ⟨b, hb, _, hLift⟩ := ha
  exact (stage_factor_set_writer_flag_persistent i hi).trans
    ((hLift i (stage_factor_lift_retains_persistent d i hi)).trans (hb.persistent_regs h i hi))

/-- The runtime owners of the factor's persistent registers. -/
inductive DirectSelectorFactorPersistentClass (d : ℕ) : Fin (DirectStageFactorSize d) → Prop where
  | fixed (i : Fin (DirectStageFactorSize d))
      (term : ∀ k, (directStageFactorMatchingBanks d).term k ≠ i)
      (writer : ∀ k, (stageBanks d).factor.writer k ≠ i) : DirectSelectorFactorPersistentClass d i
  | writer (i : Fin 56) (hi : SelectorWriterRegister i) :
      DirectSelectorFactorPersistentClass d ((stageBanks d).factor.writer i)
  | termInput (i : Fin 10) : DirectSelectorFactorPersistentClass d (directSelectorFactorTermInput d i)
  | generator (i : Fin 64) (hi : i.val < 9) (hOrdinal : i ≠ 2) (hMask : i ≠ 3) :
      DirectSelectorFactorPersistentClass d
        (directStageFactorUnitBank d (directSelectorUnitGeneratorBank (directStageFactorOracleRegs d) i))
  | stack : DirectSelectorFactorPersistentClass d
      (directStageFactorUnitBank d (directSelectorUnitInterpreterBank (directStageFactorOracleRegs d) EntryRegs.stackBase))
  | parentWidth : DirectSelectorFactorPersistentClass d (directStageFactorOracleBank d 4)
  | parentCap : DirectSelectorFactorPersistentClass d (directStageFactorOracleBank d 5)
  | parentRecord (hd : 0 < d) : DirectSelectorFactorPersistentClass d (directStageFactorOracleBank d 6)
  | parentHeader (i : Fin 7) : DirectSelectorFactorPersistentClass d (directSelectorFactorParentGlobal d i)

/-- The genuine factor's fixed inputs belong to disjoint writer, matching-term, and unit banks. -/
theorem DirectSelectorFactorPersistentReg.classify {d : ℕ} {i : Fin (DirectStageFactorSize d)}
    (hi : DirectSelectorFactorPersistentReg d i) : DirectSelectorFactorPersistentClass d i := by
  have hFixed (h : i.val < 34 ∨ (58 ≤ i.val ∧ i.val < 78)) : DirectSelectorFactorPersistentClass d i := by
    refine .fixed i ?_ ?_
    · intro k he
      have hv := congrArg Fin.val he
      change (directStageFactorTermBank d k).val = i.val at hv
      unfold directStageFactorTermBank at hv
      dsimp only at hv
      split at hv
      · omega
      · split at hv <;> omega
    · intro k he
      have hv : 78 + k.val = i.val := congrArg Fin.val he
      omega
  have hWriter (k : Fin 56) (hk : SelectorWriterRegister k) (h : i.val = 78 + k.val) :
      DirectSelectorFactorPersistentClass d i :=
    (Fin.ext h : i = (stageBanks d).factor.writer k).symm ▸ .writer k hk
  have hGen (k : Fin 64) (hk : k.val < 9) (hOrdinal : k ≠ 2) (hMask : k ≠ 3) (h : i.val = 150 + k.val) :
      DirectSelectorFactorPersistentClass d i :=
    (Fin.ext (h.trans (stage_factor_generator_value d k).symm) : i = stageFactorGenerator d k).symm ▸
      .generator k hk hOrdinal hMask
  rcases hi with hi | hi | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    by_cases hLow : i.val < 34 ∨ (58 ≤ i.val ∧ i.val < 78)
    · exact hFixed hLow
    have h : i.val = 81 ∨ i.val = 96 ∨ i.val = 97 ∨ i.val = 150 ∨ i.val = 151 ∨ i.val = 154 ∨ i.val = 155 ∨
        i.val = 156 ∨ i.val = 157 ∨ i.val = 158 ∨ i.val = 216 ∨ i.val = 250 ∨ i.val = 251 := by omega
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact hWriter 3 (by decide) h
    · exact hWriter 18 (by decide) h
    · exact hWriter 19 (by decide) h
    · exact hGen 0 (by decide) (by decide) (by decide) h
    · exact hGen 1 (by decide) (by decide) (by decide) h
    · exact hGen 4 (by decide) (by decide) (by decide) h
    · exact hGen 5 (by decide) (by decide) (by decide) h
    · exact hGen 6 (by decide) (by decide) (by decide) h
    · exact hGen 7 (by decide) (by decide) (by decide) h
    · exact hGen 8 (by decide) (by decide) (by decide) h
    · have hv := factor_term_output_val d 3
      change (factorTermOutputs d 3).val = 216 at hv
      exact (Fin.ext (h.trans hv.symm) : i = factorTermOutputs d 3).symm ▸ DirectSelectorFactorPersistentClass.stack
    · exact (Fin.ext (h.trans (direct_stage_factor_oracle_bank_val d 4).symm) :
        i = directStageFactorOracleBank d 4).symm ▸ DirectSelectorFactorPersistentClass.parentWidth
    · exact (Fin.ext (h.trans (direct_stage_factor_oracle_bank_val d 5).symm) :
        i = directStageFactorOracleBank d 5).symm ▸ DirectSelectorFactorPersistentClass.parentCap
  · cases d with
    | zero =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      exact hFixed (by omega)
    | succ d =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      by_cases he : i.val = 252
      · exact (Fin.ext (he.trans (direct_stage_factor_oracle_bank_val (d + 1) 6).symm) :
          i = directStageFactorOracleBank (d + 1) 6).symm ▸ DirectSelectorFactorPersistentClass.parentRecord (Nat.succ_pos _)
      · exact hFixed (by omega)
  · exact .termInput k
  · exact .parentHeader k

private theorem stage_factor_writer_persistent {d : ℕ} {i : Fin 56}
    (hi : DirectSelectorFactorPersistentReg d ((stageBanks d).factor.writer i)) : SelectorWriterRegister i := by
  have hSize := i.isLt
  have hv : ((stageBanks d).factor.writer i).val = 78 + i.val := rfl
  rcases hi with hi | hi | ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hv] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    have h : i.val = 3 ∨ i.val = 18 ∨ i.val = 19 := by omega
    rcases h with h | h | h
    · exact (Fin.ext h : i = 3).symm ▸ (by decide : SelectorWriterRegister 3)
    · exact (Fin.ext h : i = 18).symm ▸ (by decide : SelectorWriterRegister 18)
    · exact (Fin.ext h : i = 19).symm ▸ (by decide : SelectorWriterRegister 19)
  · rw [hv] at hi
    cases d <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
  · have hWord := congrArg Fin.val hk
    have := factor_term_inputs_above d k
    rw [hv] at hWord
    omega
  · have hWord := congrArg Fin.val hk
    rw [direct_selector_factor_parent_global_val, hv] at hWord
    omega

/-- A row writer which changes only its own bank and output keeps the next factor prepared. -/
theorem DirectSelectorStageFactorReady.frame_writer
    {W H J jStar count d stride termSource row C : ℕ} {memory : ℕ → ℕ} {x y : Data (DirectStageFactorSize d)}
    (h : DirectSelectorStageFactorReady W H J jStar count d stride termSource memory x)
    (hRow : (canonicalNonrootRegions H stride (d + 1)).factors.rows ≤ row)
    (hMem : FrameWords x y row C)
    (hReg : ∀ k, (∀ i, (stageBanks d).factor.writer i ≠ k) → y.regs k = x.regs k)
    (hWriter : ∀ i, SelectorWriterRegister i → y.regs ((stageBanks d).factor.writer i) = x.regs ((stageBanks d).factor.writer i))
    (hPos : 1 ≤ stride) (hStack : canonicalSelectorStackWords jStar (J - (d + 1) * jStar) ≤ stride) :
    DirectSelectorStageFactorReady W H J jStar count d stride termSource memory y := by
  classical
  have hSlice (i : Fin 20) (hi : i.val < 13) {words : ℕ} (hw : words ≤ stride) :
      canonicalSelectorSlice H stride (d + 1) i + words ≤ (canonicalNonrootRegions H stride (d + 1)).factors.rows :=
    nonroot_slice_end_le (i := i) (k := 13) hi hw
  have hId := hSlice 6 (by decide) hPos
  have hStackEnd := hSlice 3 (by decide) hStack
  refine h.frame (fun i hi => ?_) (fun t ht => hMem t (.inl (ht.trans_le
    ((canonical_selector_slice_ge_outer H stride _ 13).trans hRow))))
    ((hMem _ (.inl (hId.trans hRow))).trans h.static.term.identity)
    (fun k hk => (hMem _ (.inl ((Nat.add_lt_add_left hk _).trans_le (hStackEnd.trans hRow)))).symm ▸ h.static.term.stack_fit k hk)
  by_cases hBank : ∃ k, (stageBanks d).factor.writer k = i
  · obtain ⟨k, rfl⟩ := hBank
    exact hWriter k (stage_factor_writer_persistent hi)
  · exact hReg i (fun k hk => hBank ⟨k, hk⟩)

private theorem stage_factor_set_inputs_regs (d : ℕ) (x : Data (DirectStageFactorSize d))
    (p letter row : ℕ) (i : Fin (DirectStageFactorSize d)) (hi : 3 ≤ i.val) :
    ((stageBanks d).factor.slots.setInputs x p letter row).regs i = x.regs i := by
  unfold SelectedFactorRowSlots.setInputs
  refine (Data.set_regs_of_ne ?_ _).trans ((Data.set_regs_of_ne ?_ _).trans (Data.set_regs_of_ne ?_ _))
  · intro he
    have hv : i.val = 1 := congrArg Fin.val he
    omega
  · intro he
    have hv : i.val = 0 := congrArg Fin.val he
    omega
  · intro he
    have hv : i.val = 2 := congrArg Fin.val he
    omega

/-- Set the selected position, letter, and destination while retaining the stage's factor state. -/
theorem DirectSelectorStageFactorReady.set_inputs {W H J jStar count d stride termSource p letter row : ℕ}
    {memory : ℕ → ℕ} {x : Data (DirectStageFactorSize d)}
    (h : DirectSelectorStageFactorReady W H J jStar count d stride termSource memory x)
    (hPos : 1 ≤ stride) (hStack : canonicalSelectorStackWords jStar (J - (d + 1) * jStar) ≤ stride) :
    DirectSelectorStageFactorReady W H J jStar count d stride termSource memory
      ((stageBanks d).factor.slots.setInputs x p letter row) :=
  stage_factor_ready_frame h (fun i hi _ => stage_factor_set_inputs_regs d x p letter row i hi)
    (fun _ _ => rfl) hPos hStack

/-- The row loop sees its three selected arguments and the installed arity, length, and padding word. -/
theorem DirectSelectorStageFactorReady.row_args {W H J jStar count d stride termSource p letter row : ℕ}
    {memory : ℕ → ℕ} {x : Data (DirectStageFactorSize d)}
    (h : DirectSelectorStageFactorReady W H J jStar count d stride termSource memory x) :
    let b := (stageBanks d).factor
    let a := b.slots.setInputs x p letter row
    a.regs b.slots.position = p ∧ a.regs b.slots.letter = letter ∧ a.regs b.slots.row = row ∧
      a.regs b.arity = truncationBlocks (J - d * jStar) jStar ∧
      a.regs b.len = maskLength (targetLength J jStar (d + 1)) (selectorDegree jStar (d + 1)) ∧ a.regs b.diamond = 0 := by
  intro b a
  obtain ⟨hArity, hLen, hDiamond, _, _⟩ := h.static.operands.writer_args
  refine ⟨?_, Data.set_regs_self .., ?_,
    (stage_factor_set_inputs_regs d x p letter row b.arity (by change 3 ≤ 4; decide)).trans hArity,
    (stage_factor_set_inputs_regs d x p letter row b.len (by change 3 ≤ 5; decide)).trans hLen,
    (stage_factor_set_inputs_regs d x p letter row b.diamond (by change 3 ≤ 6; decide)).trans hDiamond⟩
  · exact (Data.set_regs_of_ne (Fin.ne_of_val_ne (by change 0 ≠ 1; decide)) _).trans (Data.set_regs_self ..)
  · exact (Data.set_regs_of_ne (Fin.ne_of_val_ne (by change 2 ≠ 1; decide)) _).trans
      ((Data.set_regs_of_ne (Fin.ne_of_val_ne (by change 2 ≠ 0; decide)) _).trans (Data.set_regs_self ..))

/-- Padding a selected row leaves the factor ready for the next selection. -/
theorem DirectSelectorStageFactorReady.frame_padding
    {W H J jStar count d stride termSource p letter row C : ℕ}
    {memory : ℕ → ℕ} {x y : Data (DirectStageFactorSize d)}
    (h : DirectSelectorStageFactorReady W H J jStar count d stride termSource memory x)
    (hRow : (canonicalNonrootRegions H stride (d + 1)).factors.rows ≤ row)
    (hMem : FrameWords x y row C)
    (hRegs : ∀ k, (∀ i, (stageBanks d).factor.padding i ≠ k) →
      y.regs k = ((stageBanks d).factor.slots.setInputs x p letter row).regs k)
    (hPos : 1 ≤ stride) (hStack : canonicalSelectorStackWords jStar (J - (d + 1) * jStar) ≤ stride) :
    DirectSelectorStageFactorReady W H J jStar count d stride termSource memory y := by
  apply stage_factor_ready_frame h _ _ hPos hStack
  · intro i hi hi'
    refine (hRegs i ?_).trans (stage_factor_set_inputs_regs d x p letter row i hi)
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
  · intro a ha
    have hLater := nonroot_slice_end_le (base := H) (level := d + 1) (i := 12) (k := 13) (by decide)
      (Nat.zero_le stride)
    rw [Nat.add_zero] at hLater
    exact hMem a (.inl (ha.trans_le (hLater.trans hRow)))

/-- The completed row's descriptor is stored after the factor's persistent memory. -/
theorem DirectSelectorStageFactorReady.frame_descriptors
    {W H J jStar count d stride termSource active : ℕ}
    {memory : ℕ → ℕ} {x y : Data (DirectStageFactorSize d)}
    (h : DirectSelectorStageFactorReady W H J jStar count d stride termSource memory x)
    (hReg : y.regs = x.regs)
    (hFrame : FrameWords x y (canonicalNonrootRegions H stride (d + 1)).factors.descriptors (2 * active))
    (hPos : 1 ≤ stride) (hStack : canonicalSelectorStackWords jStar (J - (d + 1) * jStar) ≤ stride) :
    DirectSelectorStageFactorReady W H J jStar count d stride termSource memory y := by
  have hLater := nonroot_slice_end_le (base := H) (level := d + 1) (i := 12) (k := 14) (by decide)
    (Nat.zero_le stride)
  rw [Nat.add_zero] at hLater
  exact stage_factor_ready_frame h (fun i _ _ => congrFun hReg i) (fun a ha => hFrame a (.inl (ha.trans_le hLater)))
    hPos hStack

/-- Pair emission leaves the complete factor preparation available. -/
theorem DirectSelectorStageFactorReady.frame_pairs {W H J jStar count d stride termSource active : ℕ}
    {memory : ℕ → ℕ} {x y : Data (DirectStageFactorSize d)}
    (h : DirectSelectorStageFactorReady W H J jStar count d stride termSource memory x)
    (hReg : y.regs = x.regs)
    (hFrame : FrameWords x y (canonicalNonrootRegions H stride (d + 1)).factors.source (2 * active))
    (hPos : 1 ≤ stride) (hStack : canonicalSelectorStackWords jStar (J - (d + 1) * jStar) ≤ stride) :
    DirectSelectorStageFactorReady W H J jStar count d stride termSource memory y :=
  stage_factor_ready_frame h (fun i _ _ => congrFun hReg i) (fun a ha => hFrame a (.inl ha)) hPos hStack

/-- The final selected-row product uses later slices and preserves the prepared factor state. -/
theorem DirectSelectorStageFactorReady.frame_product
    {W H J jStar count d stride termSource N cap active limit : ℕ}
    {memory : ℕ → ℕ} {x y : Data (DirectStageFactorSize d)}
    (h : DirectSelectorStageFactorReady W H J jStar count d stride termSource memory x)
    (hReg : y.regs = x.regs)
    (hFrame : (canonicalNonrootRegions H stride (d + 1)).ProductFrame N cap active limit x y)
    (hPos : 1 ≤ stride) (hStack : canonicalSelectorStackWords jStar (J - (d + 1) * jStar) ≤ stride) :
    DirectSelectorStageFactorReady W H J jStar count d stride termSource memory y := by
  have hLater (i : Fin 20) (hi : 12 ≤ i.val) :
      (canonicalNonrootRegions H stride (d + 1)).factors.source ≤ nonrootSliceBase H stride (d + 1) i := by
    apply Nat.add_le_add_left
    exact Nat.mul_le_mul_right _ (by unfold answerProviderSlice; omega)
  apply stage_factor_ready_frame h (fun i _ _ => congrFun hReg i) _ hPos hStack
  intro a ha
  exact hFrame a (.inl (ha.trans_le ((hLater 14 (by decide)).trans (Nat.le_add_right ..))))
    (.inl (ha.trans_le (hLater 15 (by decide)))) (.inl (ha.trans_le (hLater 16 (by decide))))
    (.inl (ha.trans_le (hLater 17 (by decide)))) (.inl (ha.trans_le (hLater 18 (by decide))))

/-- Assemble the concrete successor setup from its selected-factor row execution. -/
theorem direct_selector_full_stage_setup_ready
    {Y : Type} [DecidableEq Y] {n W L H J jStar j count d stride rowTime : ℕ}
    (u : TaskAt n J jStar (d + 1) j) [DecidableEq u.Alphabet] (κ : u.I)
    (coord : Y ≃ Fin (targetLength J jStar (d + 1))) (memory : ℕ → ℕ)
    (stages : DirectSelectorStages)
    (hb : DirectSelectorFullStageBounds W L J jStar count d H stride)
    (hCode : stages.prepare d = directSelectorFullStagePrepareCode jStar count d)
    (hRetained : prepComponentWorkspaceEnd H J jStar count ≤ canonicalSelectorProviderBase H stride) :
    let r := canonicalNonrootRegions H stride (d + 1)
    let e := selectorDegree jStar (d + 1)
    let ws := canonicalSelectorTermWorkspace H stride (d + 1)
    let source := selectorLinearTermCallBase jStar (canonicalSelectorFactorRegions H stride (d + 1)).rows ws coord
    let ready := DirectSelectorStageFactorReady W H J jStar count d stride source memory
    (∀ active ≤ lagrangeQueryCap j, SelectedFactorRowCall W L rowTime active r.factors
      (stages.factor d (stages.code d)) (stageBanks d).factor.slots
      (fun a => (u.letterCoord a).val) (fun i a =>
        (uniformPaddedSelectorFactor u.task u.arity_le u.diamond κ u.targetCoord 0 e jStar i a).coefficients) ready) →
    DirectSelectorStageSetup (W := W) (L := L) (H := H) (stride := stride)
      (prepTime := directSelectorFullStagePrepareTime J jStar d) (rowTime := rowTime) stages u κ memory := by
  intro r e ws source ready hCall
  refine direct_selector_full_stage_setup u κ coord memory stages ready hb hCode ?_ hCall ?_ ?_
  · intro x y hx hy hStatic
    exact hStatic.ready hb.count_bound hb.root_stage (fun a ha => hx.memory_eq a (ha.trans_le hRetained))
      (fun a ha => (hy a ha).trans (hx.memory_eq a ha))
  · intro active hActive x y hx hReg hFrame
    exact hx.frame_pairs hReg hFrame hb.room.identity hb.stack_room
  · intro active hActive x y hx hReg hFrame
    exact hx.frame_product hReg hFrame hb.room.identity hb.stack_room

end DesignPIR.Lib.RTreeTime
