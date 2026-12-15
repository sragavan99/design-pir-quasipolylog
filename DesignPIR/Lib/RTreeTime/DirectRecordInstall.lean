import DesignPIR.Lib.RTreeTime.DirectRecordCanonicalRows

/-! Install the descriptor and buffer layout in the reserved direct-leaf scratch slice. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM RamKit SummariesAlt TreeBuild TreeMain TreeServers

/-- The descriptor table and both buffers fit into any slice large enough for the
earlier component geometry workspace. -/
theorem direct_record_install_slice_end {H J jStar count span : ℕ}
    (hComp : prepComponentWorkspaceEnd H J jStar count ≤ H + span) :
    directRecordWorkspaceEnd (H + 9 * span) J count ≤ H + 10 * span := by
  have hStride : prepComponentGeometryWords J ≤ prepComponentPathStride J jStar := by
    unfold prepComponentPathStride
    omega
  have hCount := Nat.mul_le_mul_left count hStride
  have hExtra : 2 * prepComponentGeometryWords J ≤ terminalArithmeticCapacity J := by
    unfold prepComponentGeometryWords terminalArithmeticCapacity
    rw [pow_succ]
    have hp := Nat.mul_le_mul_right (2 ^ J) (show 4 ≤ 4 * (J + 1) by omega)
    omega
  unfold prepComponentWorkspaceEnd prepComponentScalarBase prepComponentModuliBase
    prepComponentCandidateBase prepComponentPathBase at hComp
  unfold directRecordWorkspaceEnd directRecordSharedBase
  simp only [Nat.add_mul]
  omega

/-- The reserved descriptor slice ends inside the direct callback's scratch frontier. -/
theorem direct_record_install_slice_within (H n maxDepth : ℕ) :
    H + 10 * (n / answerScratchSliceCount maxDepth) ≤ H + n := by
  apply Nat.add_le_add_left
  have hCount : 10 ≤ answerScratchSliceCount maxDepth := by unfold answerScratchSliceCount; omega
  exact (Nat.mul_le_mul_right _ hCount).trans (answer_scratch_slices_words_le ..)

private def directRecordInstallBaseCode {r : ℕ} (banks : LeafPreparationBanks r) : Code Basis.standard r :=
  let pointer := leafPreparationDecoderBank banks 124
  let scratch := leafPreparationHeaderBank banks 3
  let span := leafPreparationHeaderBank banks 4
  ram[pointer ← #9; pointer ← pointer * span; pointer ← scratch + pointer]

/-- Use scratch slice nine for the descriptor table and record buffers.
The pointers appear in decoder registers 124, 122, and 123. -/
def directRecordInstallCode {r : ℕ} (banks : LeafPreparationBanks r)
    (jStar count : ℕ) : Code Basis.standard r :=
  .seq (directRecordInstallBaseCode banks)
    ((directRecordDescriptorTableCode jStar count).rename (leafPreparationDecoderBank banks))

private theorem directRecordInstallBaseCode_execBounded {r W L J jStar H span : ℕ} {x : Data r}
    (banks : LeafPreparationBanks r)
    (hHeader : LeafPreparationHeaderAt (leafPreparationHeaderBank banks) J jStar H span x)
    (hFit : Fits W L) (hEnd : H + 10 * span ≤ L) (hSpanPos : 0 < span) :
    ∃ y, ExecBounded W L (directRecordInstallBaseCode banks) x y 3 ∧
      y.regs (leafPreparationDecoderBank banks 124) = H + 9 * span ∧ y.mem = x.mem ∧
      ∀ k, k ≠ leafPreparationDecoderBank banks 124 → y.regs k = x.regs k := by
  have hSpace : Fits W (H + 9 * span) := hFit.of_le (by omega)
  have h9 := hFit.of_le (show 9 ≤ L from by omega)
  have hSpanFit := hSpace.of_le (show 9 * span ≤ H + 9 * span from Nat.le_add_left ..)
  have hScratch : leafPreparationHeaderBank banks 3 ≠ leafPreparationDecoderBank banks 124 := by
    intro he
    have he' := banks.workInjective he
    exact (by decide : (147 : Fin 166) ≠ 124) he'
  have hSpan : leafPreparationHeaderBank banks 4 ≠ leafPreparationDecoderBank banks 124 := by
    intro he
    have he' := banks.workInjective he
    exact (by decide : (148 : Fin 166) ≠ 124) he'
  obtain ⟨y, hy, hDst, hMem⟩ :
      ∃ y, Exec W (directRecordInstallBaseCode banks) x y 3 ∧
        y.regs (leafPreparationDecoderBank banks 124) = H + 9 * span ∧ y.mem = x.mem := by
    unfold directRecordInstallBaseCode
    wram_exec [h9, hSpace, hSpanFit, hScratch, hSpan, hHeader.scratchBase, hHeader.sliceWidth]
    exact ⟨Data.set_regs_self .., rfl⟩
  refine ⟨y, ExecBounded.of_execWithin_regOnly ?_ hy.within, hDst, hMem, ?_⟩
  · unfold directRecordInstallBaseCode
    trivial
  · intro k hk
    apply hy.regs_eq
    have hNe : some (leafPreparationDecoderBank banks 124) ≠ some k := by
      intro he
      exact hk (Option.some.inj he).symm
    exact ⟨hNe, hNe, hNe⟩

/-- The installed table, its scratch addresses, and the untouched enclosing fold state. -/
structure DirectRecordInstallResult {r : ℕ} (banks : LeafPreparationBanks r)
    (H J jStar count span : ℕ) (x y : Data r) : Prop where
  table : DirectRecordDescriptorTableAt H J jStar count (H + 9 * span)
    (x.comap (leafPreparationDecoderBank banks)) (y.comap (leafPreparationDecoderBank banks))
  before : prepComponentModuliBase H J jStar count ≤ H + 9 * span
  validity : y.regs (leafPreparationValidityReg banks) = x.regs (leafPreparationValidityReg banks)
  fold : ∀ k, y.regs (banks.fold k) = x.regs (banks.fold k)
  component : y.regs banks.component = x.regs banks.component
  outside : ∀ k, (∀ i, leafPreparationDecoderBank banks i ≠ k) → y.regs k = x.regs k

/-- Materialize the canonical descriptor table in its dedicated scratch slice.
The fold bank and component validity flag stay available to the occupied continuation. -/
theorem direct_record_install_execBounded {r W L H J jStar level slot span : ℕ}
    (banks : LeafPreparationBanks r) {x : Data r} {steps : List ForwardRecordStep}
    (hLayout : PrepComponentLayoutRegisters H J jStar (level + 1) slot
      (x.comap (leafPreparationDecoderBank banks)))
    (hHeader : LeafPreparationHeaderAt (leafPreparationHeaderBank banks) J jStar H span x)
    (hSources : DirectCanonicalRecordSources W H J jStar (level + 1) (H + 9 * span) steps x.mem)
    (hJ : 3 ≤ J) (hj : jStar ≤ J) (hFit : Fits W L)
    (hComp : prepComponentWorkspaceEnd H J jStar (level + 1) ≤ H + span)
    (hEnd : H + 10 * span ≤ L) :
    ∃ y, ExecBounded W L (directRecordInstallCode banks jStar (level + 1)) x y
        (3 + directRecordDescriptorTableTime J (level + 1)) ∧
      DirectRecordInstallResult banks H J jStar (level + 1) span x y := by
  let decoder := leafPreparationDecoderBank banks
  have hDecoder : decoder.Injective := banks.workInjective.comp (Fin.castAdd_injective 144 22)
  have hSpanPos : 0 < span := by
    have hLower : H ≤ prepComponentModuliBase H J jStar (level + 1) := by
      unfold prepComponentModuliBase prepComponentCandidateBase prepComponentPathBase
      omega
    unfold prepComponentWorkspaceEnd prepComponentScalarBase at hComp
    omega
  obtain ⟨a, ha, hBase, haMem, haFrame⟩ :=
    directRecordInstallBaseCode_execBounded banks hHeader hFit hEnd hSpanPos
  have haHi (k : Fin 144) (hk : 128 ≤ k.val) : (a.comap decoder).regs k = (x.comap decoder).regs k := by
    apply haFrame
    intro he
    have hk' := congrArg Fin.val (hDecoder he)
    omega
  have hl := hLayout
  have haLayout : PrepComponentLayoutRegisters H J jStar (level + 1) slot (a.comap decoder) :=
    ⟨(haHi _ (by decide)).trans hl.base, (haHi _ (by decide)).trans hl.stage,
      (haHi _ (by decide)).trans hl.index, (haHi _ (by decide)).trans hl.one,
      (haHi _ (by decide)).trans hl.preorderWords, (haHi _ (by decide)).trans hl.stackWords,
      (haHi _ (by decide)).trans hl.geometryWords, (haHi _ (by decide)).trans hl.stride,
      (haHi _ (by decide)).trans hl.pathBase, (haHi _ (by decide)).trans hl.headerBase,
      (haHi _ (by decide)).trans hl.descriptorBase, (haHi _ (by decide)).trans hl.moduliBase,
      (haHi _ (by decide)).trans hl.scalarBase⟩
  have hSources' : DirectCanonicalRecordSources W H J jStar (level + 1) (H + 9 * span) steps
      (a.comap decoder).mem := haMem.symm ▸ hSources
  have hBefore : prepComponentModuliBase H J jStar (level + 1) ≤ H + 9 * span := by
    have hFirst : prepComponentModuliBase H J jStar (level + 1) ≤
        prepComponentWorkspaceEnd H J jStar (level + 1) := by
      unfold prepComponentWorkspaceEnd prepComponentScalarBase
      omega
    exact (hFirst.trans hComp).trans (by omega)
  have hSpace := (direct_record_install_slice_end hComp).trans hEnd
  have hNative := direct_canonical_record_table_execBounded haLayout hBase hJ hj hSources' hBefore hFit hSpace
  have hNativeValid :
      ∃ y, ExecBounded W L (directRecordDescriptorTableCode jStar (level + 1))
          (a.comap decoder) y (directRecordDescriptorTableTime J (level + 1)) ∧
        DirectRecordDescriptorTableAt H J jStar (level + 1) (H + 9 * span) (a.comap decoder) y ∧
        y.regs 94 = (a.comap decoder).regs 94 := by
    obtain ⟨y, hy, hTable⟩ := hNative
    exact ⟨y, hy, hTable, hy.regs_eq (direct_record_descriptor_table_preserves_validity ..)⟩
  obtain ⟨y, hy, ⟨hTable, hyValid⟩, hyFrame⟩ := TreeMain.execBounded_rename_post hDecoder hNativeValid
  have hOutside (k : Fin r) (hk : ∀ i, decoder i ≠ k) : y.regs k = x.regs k :=
    (hyFrame k hk).trans (haFrame k (hk 124).symm)
  have hTable' : DirectRecordDescriptorTableAt H J jStar (level + 1) (H + 9 * span)
      (x.comap decoder) (y.comap decoder) := by
    refine ⟨?_, hTable.baseAddress, hTable.bufferA, hTable.bufferB, ?_, ?_⟩
    · intro row hr
      simpa only [Data.comap_mem, haMem] using hTable.descriptors row hr
    · intro p hp
      exact (hTable.memory p hp).trans (congrFun haMem p)
    · intro k hk
      exact (hTable.registers k hk).trans (haHi k hk)
  refine ⟨y, ha.seq hy, ⟨hTable', hBefore, ?_, ?_, ?_, hOutside⟩⟩
  · exact hyValid.trans (haFrame _ (fun he => (by decide : (94 : Fin 144) ≠ 124) (hDecoder he)))
  · intro k
    exact hOutside _ (fun i => (banks.foldSeparate k (Fin.castAdd 22 i)).symm)
  · exact hOutside _ (fun i => (banks.componentSeparate (Fin.castAdd 22 i)).symm)

/-- The descriptor installation cost fits the common direct leaf stage allowance. -/
theorem direct_record_install_time_le {J count level : ℕ} (hJ : 1 ≤ J) (hCount : count ≤ J) :
    ((3 + directRecordDescriptorTableTime J count : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (10 * (J : ℝ) ^ (2 * level + 3)) := by
  have hScale : 1 ≤ 2 ^ J := Nat.one_le_two_pow
  have hFactor : 73 + 7 * prepComponentGeometryWords J ≤ 2 ^ 7 * 2 ^ J := by
    unfold prepComponentGeometryWords
    rw [pow_succ]
    omega
  have hTerm : count * (73 + 7 * prepComponentGeometryWords J) ≤ 2 ^ (7 + 2 * J) := by
    calc
      _ ≤ 2 ^ J * (2 ^ 7 * 2 ^ J) := Nat.mul_le_mul (hCount.trans Nat.lt_two_pow_self.le) hFactor
      _ = _ := by rw [← pow_add, ← pow_add]; congr 1; omega
  have hConst : 10 ≤ 2 ^ (7 + 2 * J) :=
    (by decide : 10 ≤ 2 ^ 7).trans (Nat.pow_le_pow_right two_pos (by omega))
  have hBound : 3 + directRecordDescriptorTableTime J count ≤ 2 ^ (8 + 2 * J) := by
    unfold directRecordDescriptorTableTime
    rw [← Nat.add_assoc, show 8 + 2 * J = (7 + 2 * J) + 1 by omega, pow_succ, Nat.mul_two]
    exact Nat.add_le_add hConst hTerm
  have hJR : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hPower : (J : ℝ) ≤ (J : ℝ) ^ (2 * level + 3) := by
    simpa only [pow_one] using pow_le_pow_right₀ hJR (show 1 ≤ 2 * level + 3 by omega)
  calc
    _ ≤ ((2 ^ (8 + 2 * J) : ℕ) : ℝ) := by exact_mod_cast hBound
    _ = (2 : ℝ) ^ ((8 + 2 * J : ℕ) : ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le one_le_two
      push_cast
      linarith

end DesignPIR.Lib.RTreeTime
