import DesignPIR.Lib.RTreeTime.DirectLeafWeights
import DesignPIR.Lib.RTreeTime.DirectNonrootCompletion

/-! Mount the retained component's record and answer mask for the weight sweep. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM Finset RamKit RAddr Summaries SummariesAlt
  Tables TreeBuild TreeClient TreeMain TreeServers TwoServers

open private direct_nonroot_completion_numeric_execBounded sharedRecordValue
  from DesignPIR.Lib.RTreeTime.DirectNonrootCompletion
open private trace_answer_mask_word from DesignPIR.Lib.TreeServers.CanonicalDecodingWeightStages

set_option autoImplicit false

private abbrev stageDataBank : Fin 21 → Fin 40 := Fin.castAdd 19
private abbrev stageCompletionBank : Fin 20 → Fin 21 := Fin.castAdd 1
private abbrev stageDimensionsBank (i : Fin 16) : Fin 40 := (i.natAdd 21).castAdd 3
private theorem stageDimensionsBank_injective : stageDimensionsBank.Injective :=
  (Fin.castAdd_injective 37 3).comp (Fin.natAdd_injective 16 21)

private def stageInstallInputSources {r : ℕ} (b : DirectLeafWeightBanks r)
    (decoder : Fin 144 → Fin r) : ℕ → Fin 6 → Fin r
  | 0 => ![b.header 0, decoder 137, decoder 132, decoder 133, decoder 134, decoder 131]
  | _ + 1 => ![b.header 0, b.header 3, b.header 4, decoder 136, decoder 137, decoder 138]

private def stageInstallInputTargets : Fin 6 → Fin 40 :=
  ![stageDimensionsBank 0, 0, 1, 2, 3, 4]

/-- Native destinations for the split root, and for the record pointer and mask at a
positive stage. The last destination supplies the sweep's row length. -/
def directLeafWeightStageTargets {r : ℕ} (b : DirectLeafWeightBanks r) : (depth : ℕ) →
    Fin (if depth = 0 then 5 else 3) → Fin r
  | 0 => ![b.provider 0 (recursiveSelectorRootBank 7 56),
      b.provider 0 (recursiveSelectorRootBank 7 52),
      b.provider 0 (recursiveSelectorRootBank 7 57),
      b.provider 0 (recursiveSelectorRootBank 7 53), b.length 0]
  | d + 1 => ![b.provider (d + 1) (decodingWeightProviderRegs (d + 1)).record,
      b.provider (d + 1) (decodingWeightProviderRegs (d + 1)).mask, b.length (d + 1)]

private def stageInstallOutputSources : (depth : ℕ) → Fin (if depth = 0 then 5 else 3) → Fin 40
  | 0 => ![2, 3, 0, 1, stageDimensionsBank 4]
  | _ + 1 => ![0, 20, stageDimensionsBank 4]

private def stageInstallLoad (dst base : Fin 21) (offset : ℕ) : Code Basis.standard 21 :=
  .seq (.op (.const 19 offset)) <|
  .seq (.op (.bin .add 19 base 19)) (.op (.load dst 19))

private def stageInstallLoadFour (dst base : Fin 4 → Fin 21)
    (offset : Fin 4 → ℕ) : Code Basis.standard 21 :=
  .seq (stageInstallLoad (dst 0) (base 0) (offset 0)) <|
  .seq (stageInstallLoad (dst 1) (base 1) (offset 1)) <|
  .seq (stageInstallLoad (dst 2) (base 2) (offset 2))
    (stageInstallLoad (dst 3) (base 3) (offset 3))

private def stageRootWords : Fin 4 → Fin 21 := ![0, 1, 2, 3]
private def stageNonrootWords : Fin 4 → Fin 21 := ![3, 4, 1, 2]
private def stageNonrootBases : Fin 4 → Fin 21 := ![6, 5, 6, 5]
private def stageNonrootOffsets : Fin 4 → ℕ := ![1, 5, 2, 1]

private def stageRootAddresses : Code Basis.standard 21 :=
  .seq (.op (.bin .add 4 0 1)) <|
  .seq (.op (.bin .add 4 4 2)) <|
  .seq (.op (.bin .add 4 4 3)) <|
  .seq (.op (.const 19 1)) (.op (.bin .add 4 4 19))

private def stageRootInstall : Code Basis.standard 21 :=
  .seq stageRootAddresses (stageInstallLoadFour stageRootWords (fun _ => 4) (fun i => 1 + i.val))

private def stageNonrootAddresses (depth : ℕ) : Code Basis.standard 21 :=
  .seq (.op (.const 20 depth)) <|
  .seq (.op (.bin .mul 20 20 2)) <|
  .seq (.op (.bin .add 20 3 20)) <|
  .seq (.op (.const 19 5)) <|
  .seq (.op (.bin .add 20 20 19)) <|
  .seq (.op (.const 5 (6 * depth))) <|
  .seq (.op (.bin .add 5 0 5)) <|
  .seq (.op (.const 6 (5 * depth))) <|
  .seq (.op (.bin .add 6 4 6)) <|
  .seq (.op (.const 19 12)) <|
  .seq (.op (.bin .mul 1 19 1)) (.op (.bin .add 0 0 1))

private def stageNonrootClear : Code Basis.standard 21 :=
  .seq (.op (.const 5 0)) <|
  .seq (.op (.const 6 0)) <|
  .seq (.op (.const 7 0)) (.op (.const 8 0))

private def stageNonrootRead : Code Basis.standard 21 :=
  .seq (stageInstallLoadFour stageNonrootWords stageNonrootBases stageNonrootOffsets) <|
  .seq (.op (.load 20 20)) stageNonrootClear

private def stageWeightInstall : ℕ → Code Basis.standard 21
  | 0 => stageRootInstall
  | d + 1 => .seq (stageNonrootAddresses (d + 1)) <|
      .seq stageNonrootRead (directNonrootCompletionCode.rename stageCompletionBank)

/-- Read the retained ancestor inputs and marshal the native selector registers. -/
def directLeafWeightStageInstallCode {r : ℕ} (b : DirectLeafWeightBanks r)
    (work : Fin 40 → Fin r) (decoder : Fin 144 → Fin r) (jStar depth : ℕ) : Code Basis.standard r :=
  .seq (copyBank (stageInstallInputSources b decoder depth) (work ∘ stageInstallInputTargets) (b.header 0)) <|
  .seq ((canonicalRowDimensionsCode jStar depth).rename (work ∘ stageDimensionsBank)) <|
  .seq ((stageWeightInstall depth).rename (work ∘ stageDataBank))
    (copyBank (work ∘ stageInstallOutputSources depth) (directLeafWeightStageTargets b depth) (b.header 0))

/-- The local setup allowance includes the runtime dimensions and descendant record scan. -/
def directLeafWeightStageInstallTime (J jStar depth : ℕ) : ℕ :=
  40 + canonicalRowDimensionsTime J jStar depth +
    if depth = 0 then 0 else directNonrootCompletionTime (lagrangeWidth (J - depth * jStar)) 0

/-- The private work registers and native destinations preserve the caller's stage state. -/
structure DirectLeafWeightInstallPlacement {r : ℕ} (b : DirectLeafWeightBanks r)
    (work : Fin 40 → Fin r) (decoder : Fin 144 → Fin r) (depth : ℕ) (keep : Fin r → Prop) : Prop where
  work_injective : work.Injective
  targets : (directLeafWeightStageTargets b depth).Injective
  work_decoder : ∀ i k, work i ≠ decoder k
  work_header : ∀ i k, work i ≠ b.header k
  work_loop : ∀ i k, work i ≠ b.loop k
  work_targets : ∀ i k, work i ≠ directLeafWeightStageTargets b depth k
  work_keep : ∀ i, ¬keep (work i)
  targets_loop : ∀ i k, directLeafWeightStageTargets b depth i ≠ b.loop k
  targets_keep : ∀ i, ¬keep (directLeafWeightStageTargets b depth i)
  native_global : ∀ i : Fin (if depth = 0 then 5 else 3), i.val + 1 < (if depth = 0 then 5 else 3) →
    ∀ k, b.provider depth ((recursiveSelectorProviderSlots 7 depth).global k) ≠
      directLeafWeightStageTargets b depth i

private theorem stage_install_load_exec {W L offset : ℕ} {dst base : Fin 21} {x : Data 21}
    (hBase : base ≠ 19) (hFit : Fits W (x.regs base + offset)) (hBound : x.regs base + offset < L) :
    ∃ y, ExecBounded W L (stageInstallLoad dst base offset) x y 3 ∧
      y.regs dst = x.mem (x.regs base + offset) ∧ y.mem = x.mem := by
  let a := x.set 19 offset
  let c := a.set 19 (x.regs base + offset)
  let y := c.set dst (x.mem (x.regs base + offset))
  have ha : ExecBounded (B := Basis.standard) W L (.op (.const 19 offset)) x a 1 :=
    ExecBounded.const (hFit.of_le (Nat.le_add_left _ _))
  have haBase : a.regs base = x.regs base := Data.set_regs_of_ne hBase _
  have haOff : a.regs 19 = offset := Data.set_regs_self ..
  have hc : ExecBounded (B := Basis.standard) W L (.op (.bin .add 19 base 19)) a c 1 := by
    simpa only [BinOp.eval, haBase, haOff] using
      (ExecBounded.bin (L := L) (x := a) (d := 19) (i := base) (j := 19) (f := .add)
        (show Fits W (BinOp.add.eval (a.regs base) (a.regs 19)) by
          simpa only [BinOp.eval, haBase, haOff] using hFit))
  have hcAddr : c.regs 19 = x.regs base + offset := Data.set_regs_self ..
  have hy : ExecBounded (B := Basis.standard) W L (.op (.load dst 19)) c y 1 := by
    simpa only [hcAddr, show c.mem = x.mem from rfl] using
      (ExecBounded.load (B := Basis.standard) (w := W) (x := c) (d := dst) (a := 19)
        (hcAddr.symm ▸ hBound))
  exact ⟨y, ha.seq (hc.seq hy), Data.set_regs_self .., rfl⟩

private theorem stage_install_load_preserves {dst base k : Fin 21} (offset : ℕ)
    (hScratch : k ≠ 19) (hDst : k ≠ dst) : (stageInstallLoad dst base offset).Preserves k := by
  simp [stageInstallLoad, Code.Preserves, Op.bin, Op.dest, hScratch.symm, hDst.symm]

private theorem stage_install_load_four_exec {W L : ℕ} {dst base : Fin 4 → Fin 21}
    {offset : Fin 4 → ℕ} {x : Data 21} (hDst : dst.Injective) (hBase : ∀ i, base i ≠ 19)
    (hDstBase : ∀ i k, base i ≠ dst k) (hScratch : ∀ i, dst i ≠ 19)
    (hFit : Fits W L) (hBound : ∀ i, x.regs (base i) + offset i < L) :
    ∃ y, ExecBounded W L (stageInstallLoadFour dst base offset) x y 12 ∧
      (∀ i, y.regs (dst i) = x.mem (x.regs (base i) + offset i)) ∧
      y.mem = x.mem := by
  have load {z : Data 21} (i : Fin 4) (hz : z.regs (base i) = x.regs (base i)) :=
    stage_install_load_exec (W := W) (L := L) (offset := offset i) (dst := dst i) (hBase i)
      (hFit.of_le (by rw [hz]; exact (hBound i).le)) (hz.symm ▸ hBound i)
  obtain ⟨a, ha, haVal, haMem⟩ := load 0 rfl
  have haBase (i : Fin 4) := ha.regs_eq (stage_install_load_preserves _ (hBase i) (hDstBase i 0))
  obtain ⟨c, hc, hcVal, hcMem⟩ := load 1 (haBase 1)
  have hcBase (i : Fin 4) := (hc.regs_eq (stage_install_load_preserves _ (hBase i) (hDstBase i 1))).trans (haBase i)
  obtain ⟨d, hd, hdVal, hdMem⟩ := load 2 (hcBase 2)
  have hdBase (i : Fin 4) := (hd.regs_eq (stage_install_load_preserves _ (hBase i) (hDstBase i 2))).trans (hcBase i)
  obtain ⟨y, hy, hyVal, hyMem⟩ := load 3 (hdBase 3)
  have preserve (i k : Fin 4) (hne : i ≠ k) :
      (stageInstallLoad (dst k) (base k) (offset k)).Preserves (dst i) :=
    stage_install_load_preserves _ (hScratch i) (hDst.ne hne)
  refine ⟨y, ha.seq (hc.seq (hd.seq hy)), ?_, hyMem.trans (hdMem.trans (hcMem.trans haMem))⟩
  intro i
  fin_cases i
  · change y.regs (dst 0) = x.mem (x.regs (base 0) + offset 0)
    rw [hy.regs_eq (preserve 0 3 (by decide)), hd.regs_eq (preserve 0 2 (by decide)),
      hc.regs_eq (preserve 0 1 (by decide)), haVal]
  · change y.regs (dst 1) = x.mem (x.regs (base 1) + offset 1)
    rw [hy.regs_eq (preserve 1 3 (by decide)), hd.regs_eq (preserve 1 2 (by decide)), hcVal, haBase, haMem]
  · change y.regs (dst 2) = x.mem (x.regs (base 2) + offset 2)
    rw [hy.regs_eq (preserve 2 3 (by decide)), hdVal, hcBase, hcMem, haMem]
  · change y.regs (dst 3) = x.mem (x.regs (base 3) + offset 3)
    rw [hyVal, hdBase, hdMem, hcMem, haMem]

private theorem stage_root_install_exec {W L path pre stack geom : ℕ} {x : Data 21}
    (hPath : x.regs 0 = path) (hPre : x.regs 1 = pre) (hStack : x.regs 2 = stack)
    (hGeom : x.regs 3 = geom) (hFit : Fits W L) (hBound : path + pre + stack + geom + 5 < L) :
    ∃ y, ExecBounded W L stageRootInstall x y 17 ∧
      (∀ i, y.regs (stageRootWords i) = x.mem (path + pre + stack + geom + 1 + (1 + i.val))) ∧
      y.mem = x.mem := by
  have h1 := hFit.of_le (show 1 ≤ L by omega)
  have hA := hFit.of_le (show path + pre ≤ L by omega)
  have hB := hFit.of_le (show path + pre + stack ≤ L by omega)
  have hC := hFit.of_le (show path + pre + stack + geom ≤ L by omega)
  have hE := hFit.of_le (show path + pre + stack + geom + 1 ≤ L by omega)
  obtain ⟨a, ha, haBase, haMem⟩ : ∃ a, Exec W stageRootAddresses x a 5 ∧
      a.regs 4 = path + pre + stack + geom + 1 ∧ a.mem = x.mem := by
    unfold stageRootAddresses
    wram_exec [hPath, hPre, hStack, hGeom, h1, hA, hB, hC, hE]
    exact ⟨Data.set_regs_self .., rfl⟩
  obtain ⟨y, hy, hyWords, hyMem⟩ :=
    stage_install_load_four_exec (dst := stageRootWords) (base := fun _ => 4) (offset := fun i => 1 + i.val)
      (by decide) (by decide) (by decide) (by decide) hFit (fun i => by rw [haBase]; have := i.isLt; omega)
  refine ⟨y, (ExecBounded.of_execWithin_regOnly ?_ ha.within).seq hy, ?_, hyMem.trans haMem⟩
  · unfold stageRootAddresses
    repeat' constructor
  · intro i
    rw [hyWords, haBase, haMem]

private theorem stage_nonroot_addresses_exec {W L H span path stride header depth : ℕ} {x : Data 21}
    (hH : x.regs 0 = H) (hSpan : x.regs 1 = span) (hStride : x.regs 2 = stride)
    (hPath : x.regs 3 = path) (hHeader : x.regs 4 = header)
    (hFit : Fits W L) (hDepth : depth ≤ L) (hPre : decodingWeightStagePreorderAddress path stride depth < L)
    (hComponent : H + 6 * depth + 5 < L) (hHeaderBound : header + 5 * depth + 2 < L) (hWork : H + 12 * span ≤ L) (hSpanPos : 0 < span) :
    ∃ y, ExecBounded W L (stageNonrootAddresses depth) x y 12 ∧
      y.regs 0 = H + 12 * span ∧ y.regs 5 = H + 6 * depth ∧ y.regs 6 = header + 5 * depth ∧
      y.regs 20 = decodingWeightStagePreorderAddress path stride depth ∧ y.mem = x.mem := by
  unfold decodingWeightStagePreorderAddress at hPre
  have hD := hFit.of_le hDepth
  have h12 := hFit.of_le (show 12 ≤ L by omega)
  have h5 := hFit.of_le (show 5 ≤ L by omega)
  have hA := hFit.of_le (show depth * stride ≤ L by omega)
  have hB := hFit.of_le (show path + depth * stride ≤ L by omega)
  have hC := hFit.of_le hPre.le
  have hE := hFit.of_le (show 6 * depth ≤ L by omega)
  have hF := hFit.of_le (show H + 6 * depth ≤ L by omega)
  have hHeaderOffset := hFit.of_le (show 5 * depth ≤ L by omega)
  have hHeaderBase := hFit.of_le (show header + 5 * depth ≤ L by omega)
  have hG := hFit.of_le (show 12 * span ≤ L by omega)
  have hI := hFit.of_le hWork
  obtain ⟨y, hy, hPost⟩ : ∃ y, Exec W (stageNonrootAddresses depth) x y 12 ∧
      y.regs 0 = H + 12 * span ∧ y.regs 5 = H + 6 * depth ∧ y.regs 6 = header + 5 * depth ∧
      y.regs 20 = decodingWeightStagePreorderAddress path stride depth ∧ y.mem = x.mem := by
    unfold stageNonrootAddresses
    wram_exec [hH, hSpan, hStride, hPath, hHeader, hD, h12, h5, hA, hB, hC, hE, hF, hHeaderOffset, hHeaderBase, hG, hI]
    wram_simp [hH, hSpan, hStride, hPath, hHeader, decodingWeightStagePreorderAddress]
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by unfold stageNonrootAddresses; repeat' constructor)
    hy.within, hPost⟩

/-- The retained preorder, raw component word and geometry header at a descendant stage. -/
structure DirectLeafWeightDescendantWords (path stride component header depth width m mask shared compact : ℕ)
    (mem : ℕ → ℕ) : Prop where
  answer : mem (decodingWeightStagePreorderAddress path stride depth) = mask
  shared : mem (header + 5 * depth + 1) = shared
  compact : mem (component + 6 * depth + 5) = compact
  widthWord : mem (header + 5 * depth + 2) = width
  bitsWord : mem (component + 6 * depth + 1) = m

private theorem stage_nonroot_read_exec {W L base path stride component header depth width m mask shared compact : ℕ}
    {x : Data 21} (hBase : x.regs 0 = base) (hPre : x.regs 20 = decodingWeightStagePreorderAddress path stride depth)
    (hComponent : x.regs 5 = component + 6 * depth) (hHeader : x.regs 6 = header + 5 * depth)
    (hSource : DirectLeafWeightDescendantWords path stride component header depth width m mask shared compact x.mem)
    (hPreBound : decodingWeightStagePreorderAddress path stride depth < L)
    (hComponentBound : component + 6 * depth + 5 < L) (hHeaderBound : header + 5 * depth + 2 < L)
    (hFit : Fits W L) :
    ∃ y, ExecBounded W L stageNonrootRead x y 17 ∧
      y.regs 0 = base ∧ y.regs 1 = width ∧ y.regs 2 = m ∧ y.regs 3 = shared ∧
      y.regs 4 = compact ∧ (∀ i : Fin 4, y.regs ((i.natAdd 5).castAdd 12) = 0) ∧
      y.regs 20 = mask ∧ y.mem = x.mem := by
  obtain ⟨a, ha, haWords, haMem⟩ :=
    stage_install_load_four_exec (dst := stageNonrootWords) (base := stageNonrootBases)
      (offset := stageNonrootOffsets) (by decide) (by decide) (by decide) (by decide) hFit
      (by
        intro i
        fin_cases i
        · change x.regs 6 + 1 < L
          omega
        · exact hComponent ▸ hComponentBound
        · exact hHeader ▸ hHeaderBound
        · change x.regs 5 + 1 < L
          omega)
  have haPre := (ha.regs_eq (reg := 20) (by decide)).trans hPre
  let c := a.set 20 (a.mem (a.regs 20))
  have hc : ExecBounded (B := Basis.standard) W L (.op (.load 20 20)) a c 1 :=
    ExecBounded.load (haPre.symm ▸ hPreBound)
  have hcMask : c.regs 20 = mask := by
    dsimp only [c]
    rw [Data.set_regs_self, haPre, haMem]
    exact hSource.answer
  obtain ⟨y, hy, hyZero, hyMem⟩ : ∃ y, Exec W stageNonrootClear c y 4 ∧
      (∀ i : Fin 4, y.regs ((i.natAdd 5).castAdd 12) = 0) ∧ y.mem = c.mem := by
    unfold stageNonrootClear
    wram_exec [fits_zero W]
    refine ⟨?_, rfl⟩
    intro i
    fin_cases i <;> wram_simp
  have hy' : ExecBounded W L stageNonrootClear c y 4 :=
    ExecBounded.of_execWithin_regOnly (by unfold stageNonrootClear; repeat' constructor) hy.within
  have hRun := ha.seq (hc.seq hy')
  have carry (i : Fin 4) :
      y.regs (stageNonrootWords i) = x.mem (x.regs (stageNonrootBases i) + stageNonrootOffsets i) :=
    ((hc.seq hy').regs_eq (reg := stageNonrootWords i) (by fin_cases i <;> decide)).trans (haWords i)
  have hvShared : y.regs 3 = shared := (carry 0).trans (by
    change x.mem (x.regs 6 + 1) = _
    rw [hHeader]
    exact hSource.shared)
  have hvCompact : y.regs 4 = compact := (carry 1).trans (by
    change x.mem (x.regs 5 + 5) = _
    rw [hComponent]
    exact hSource.compact)
  have hvWidth : y.regs 1 = width := (carry 2).trans (by
    change x.mem (x.regs 6 + 2) = _
    rw [hHeader]
    exact hSource.widthWord)
  have hvBits : y.regs 2 = m := (carry 3).trans (by
    change x.mem (x.regs 5 + 1) = _
    rw [hComponent]
    exact hSource.bitsWord)
  exact ⟨y, hRun, (hRun.regs_eq (reg := 0) (by decide)).trans hBase, hvWidth, hvBits, hvShared, hvCompact,
    hyZero, (hy'.regs_eq (reg := 20) (by decide)).trans hcMask, hyMem.trans haMem⟩

private theorem stage_nonroot_install_exec {Alphabet : Type} {W L H span path stride header depth width m mask : ℕ}
    (letter : Alphabet ≃ Fin (2 ^ m)) (shared : Finset (Fin width)) (letters : shared → Alphabet)
    {x : Data 21} (hH : x.regs 0 = H) (hSpan : x.regs 1 = span) (hStride : x.regs 2 = stride)
    (hPath : x.regs 3 = path) (hHeader : x.regs 4 = header)
    (hSource : DirectLeafWeightDescendantWords path stride H header (depth + 1) width m mask
      (recordPositionMask shared) (packedSharedCode letter shared letters).val x.mem)
    (hFit : Fits W L) (hDepth : depth + 1 ≤ L)
    (hPre : decodingWeightStagePreorderAddress path stride (depth + 1) < L)
    (hComponent : H + 6 * (depth + 1) + 5 < L) (hHeaderBound : header + 5 * (depth + 1) + 2 < L) (hWork : H + 12 * span + width ≤ L)
    (hSpanPos : 0 < span) (hShared : Fits W (recordPositionMask shared))
    (hCompact : Fits W (packedSharedCode letter shared letters).val) (hPower : Fits W (2 ^ m)) :
    ∃ y, ExecBounded W L (stageWeightInstall (depth + 1)) x y
        (29 + directNonrootCompletionTime width 0) ∧
      y.regs 0 = H + 12 * span ∧ y.regs 20 = mask ∧
      (∀ i : Fin width, y.mem (H + 12 * span + i.val) = (letter (sharedCompletionRecord letter shared letters i)).val) ∧
      FrameWords x y (H + 12 * span) width := by
  let base := H + 12 * span
  obtain ⟨a, ha, haBase, haComponent, haHeader, haPre, haMem⟩ :=
    stage_nonroot_addresses_exec hH hSpan hStride hPath hHeader hFit hDepth hPre hComponent hHeaderBound
      (Nat.le_add_right .. |>.trans hWork) hSpanPos
  obtain ⟨c, hc, hcBase, hcWidth, hcBits, hcShared, hcCompact, hcZeros, hcMask, hcMem⟩ :=
    stage_nonroot_read_exec haBase haPre haComponent haHeader (haMem.symm ▸ hSource) hPre hComponent hHeaderBound hFit
  let φ : Fin 0 ↪ Fin width := ⟨Fin.elim0, fun {a} => a.elim0⟩
  have hReady : DirectNonrootCompletionAt W L base width m (recordPositionMask shared)
      (packedSharedCode letter shared letters).val 0 0 0 0 φ (c.comap stageCompletionBank) :=
    ⟨hcBase, hcWidth, hcBits, hcShared, hcCompact, hcZeros 0, hcZeros 1, hcZeros 2, hcZeros 3,
      hShared, hCompact, fits_zero _, fits_zero _, hPower, hFit.of_le hWork, fits_zero _, hWork,
      Nat.zero_le _, Or.inr (Nat.zero_le _), fun i => i.elim0⟩
  obtain ⟨y, hy, ⟨hyBase, hyArray, hyFrame⟩, hyKeep⟩ := execBounded_rename_post
    (x := c) (Fin.castAdd_injective 20 1) (Q := fun y => y.regs 0 = base ∧
      (∀ i : Fin width, y.mem (base + i.val) = (letter (sharedCompletionRecord letter shared letters i)).val) ∧
      FrameWords (c.comap stageCompletionBank) y base width) (by
        obtain ⟨y, hy, hyPost⟩ := direct_nonroot_completion_numeric_execBounded hReady
        rcases hyPost with ⟨⟨hyInputs, _, _, _, _⟩, _, _, _, _, hyUntouched, hyFrame⟩
        refine ⟨y, hy, (hyInputs 0 (by decide)).trans hcBase, ?_, hyFrame⟩
        intro i
        rw [hyUntouched i (fun j => j.elim0), sharedRecordValue, sharedCompletionRecord]
        by_cases hi : i ∈ shared
        · rw [(record_position_mask_testBit shared i).mpr hi, ite_eq_left rfl, dite_eq_left hi,
            shared_rank_position_mask shared (⟨i, hi⟩ : shared), packedSharedCode, record_digit_code]
          simp
        · have hBit : (recordPositionMask shared).testBit i.val = false :=
            Bool.eq_false_iff.mpr (hi ∘ (record_position_mask_testBit shared i).mp)
          simp [hBit, hi])
  exact ⟨y, (ha.seq (hc.seq hy)).mono (by omega), hyBase, (hyKeep _ (by decide)).trans hcMask, hyArray,
    fun addr ha => (hyFrame addr ha).trans (congrFun (hcMem.trans haMem) addr)⟩

open Classical in
private noncomputable def stageWeightMask {n J jStar depth : ℕ} {cfg : Configuration jStar}
    (e : DecodingWeightStageEntry n J jStar depth cfg) : ℕ :=
  recordPositionMask (answerTableInQuery (tabulationCoordinate (cfg.stage e.j e.cutoff).valid.labels_valid e.pair)).1.val

private noncomputable def stageWeightRecordCode {n J jStar depth : ℕ} {cfg : Configuration jStar}
    (e : DecodingWeightStageEntry n J jStar depth cfg) : ℕ :=
  (recordCode e.task.letterCoord (directLeafWeightRecord e)).val

/-- The retained root supplies the split answer mask and zero-completed record. -/
structure DirectLeafWeightRootSource {n J jStar depth : ℕ} {cfg : Configuration jStar}
    (W H count : ℕ) (e : DecodingWeightStageEntry n J jStar depth cfg) (mem : ℕ → ℕ) : Prop where
  mask_low : mem (directRootMaskBase H J jStar count + 1) = stageWeightMask e % 2 ^ W
  mask_high : mem (directRootMaskBase H J jStar count + 2) = stageWeightMask e / 2 ^ W
  record_low : mem (directRootMaskBase H J jStar count + 3) = stageWeightRecordCode e % 2 ^ W
  record_high : mem (directRootMaskBase H J jStar count + 4) = stageWeightRecordCode e / 2 ^ W

/-- The narrower descendant provides a word-sized shared mask and compact assignment. -/
abbrev DirectLeafWeightNonrootSource {n J jStar depth : ℕ} {cfg : Configuration jStar}
    (H count : ℕ) (e : DecodingWeightStageEntry n J jStar depth cfg) (mem : ℕ → ℕ) : Prop :=
  let label := (cfg.stage e.j e.cutoff).labels.path e.pair.1
  DirectLeafWeightDescendantWords (prepComponentPathBase H count) (prepComponentPathStride J jStar)
    H (prepComponentHeaderBase H count) depth (lagrangeWidth e.j) (depirLevelBounds J jStar depth).alphabetLog
    (stageWeightMask e) (recordPositionMask label.sharedPositions)
    (packedSharedCode e.task.letterCoord label.sharedPositions e.pair.2).val mem

private noncomputable def stageInstallExpected {n J jStar depth : ℕ} {cfg : Configuration jStar}
    (W H span : ℕ) (e : DecodingWeightStageEntry n J jStar depth cfg) :
    Fin (if depth = 0 then 5 else 3) → ℕ :=
  match depth, e with
  | 0, e => ![stageWeightRecordCode e % 2 ^ W, stageWeightRecordCode e / 2 ^ W,
      stageWeightMask e % 2 ^ W, stageWeightMask e / 2 ^ W, targetLength J jStar 1]
  | d + 1, e => ![H + 12 * span, stageWeightMask e, targetLength J jStar (d + 2)]

private def stageInstallInputs (H J jStar count span : ℕ) : ℕ → Fin 6 → ℕ
  | 0 => ![J, prepComponentPathBase H count, prepComponentPreorderWords J jStar,
      prepComponentStackWords J jStar, prepComponentGeometryWords J, 1]
  | _ + 1 => ![J, H, span, prepComponentPathStride J jStar, prepComponentPathBase H count,
      prepComponentHeaderBase H count]

private theorem stage_install_data_outside_dimensions {r : ℕ} (work : Fin 40 → Fin r)
    (hw : work.Injective) (i : Fin 21) (k : Fin 16) :
    work (stageDimensionsBank k) ≠ work (stageDataBank i) := by
  intro he
  have hv := congrArg Fin.val (hw he)
  change 21 + k.val = i.val at hv
  omega

private theorem stage_install_data_registers {r : ℕ} (work : Fin 40 → Fin r)
    (hw : work.Injective) (k : Fin 21) :
    work (stageDataBank k) ≠ work (stageDimensionsBank 4) :=
  (stage_install_data_outside_dimensions work hw k 4).symm

private theorem stage_root_source_frame {n J jStar depth W H count : ℕ} {cfg : Configuration jStar}
    {e : DecodingWeightStageEntry n J jStar depth cfg} {mem mem' : ℕ → ℕ}
    (h : DirectLeafWeightRootSource W H count e mem)
    (hFrame : ∀ p < directRootMaskBase H J jStar count + 5, mem' p = mem p) :
    DirectLeafWeightRootSource W H count e mem' :=
  ⟨(hFrame _ (by omega)).trans h.mask_low, (hFrame _ (by omega)).trans h.mask_high,
    (hFrame _ (by omega)).trans h.record_low, (hFrame _ (by omega)).trans h.record_high⟩

private theorem stage_mask_lt {n J jStar depth : ℕ} {cfg : Configuration jStar}
    (e : DecodingWeightStageEntry n J jStar depth cfg) : stageWeightMask e < 2 ^ lagrangeWidth e.j :=
  word_of_bits_lt _

private theorem stage_high_fits {W width value : ℕ} (h : value < 2 ^ width) (hWidth : width ≤ 2 * W) :
    Fits W (value / 2 ^ W) := by
  change value / 2 ^ W < 2 ^ W
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos W)).2
  rw [← pow_add, ← two_mul]
  exact h.trans_le (Nat.pow_le_pow_right two_pos hWidth)

/-- Address and word admissions for reading the retained component and expanding a
descendant record in the setup window. -/
structure DirectLeafWeightInstallAdmission {n J jStar depth : ℕ} {cfg : Configuration jStar}
    (W L H count span : ℕ) (e : DecodingWeightStageEntry n J jStar depth cfg) : Prop where
  fit : Fits W L
  frontier : H + 16 * span ≤ L
  span_pos : 0 < span
  root_source : depth = 0 → directRootMaskBase H J jStar count + 5 ≤ directLeafWeightRadixBase H span
  preorder_source : 0 < depth →
    decodingWeightStagePreorderAddress (prepComponentPathBase H count) (prepComponentPathStride J jStar) depth <
      directLeafWeightRadixBase H span
  component_source : 0 < depth → H + 6 * depth + 5 < directLeafWeightRadixBase H span
  header_source : 0 < depth →
    prepComponentHeaderBase H count + 5 * depth + 2 < directLeafWeightRadixBase H span
  width_room : lagrangeWidth e.j ≤ 4 * span
  root_width : depth = 0 → lagrangeWidth e.j ≤ 2 * W
  descendant_width : 0 < depth → lagrangeWidth e.j ≤ W
  compact_fit : 0 < depth →
    Fits W (packedSharedCode e.task.letterCoord ((cfg.stage e.j e.cutoff).labels.path e.pair.1).sharedPositions e.pair.2).val
  power_fit : 0 < depth → Fits W (2 ^ (depirLevelBounds J jStar depth).alphabetLog)
  dimensions : ∀ i ≤ depth, MessageDimensionsFit W J jStar i

private theorem stage_install_sources_eq {r H J jStar count slot span depth : ℕ}
    {b : DirectLeafWeightBanks r} {decoder : Fin 144 → Fin r} {x : Data r}
    (hLayout : PrepComponentLayoutRegisters H J jStar count slot (x.comap decoder))
    (hHeader : LeafPreparationHeaderAt b.header J jStar H span x) :
    ∀ i, x.regs (stageInstallInputSources b decoder depth i) = stageInstallInputs H J jStar count span depth i := by
  cases depth with
  | zero =>
    intro i
    fin_cases i
    · exact hHeader.initialStage
    · exact hLayout.pathBase
    · exact hLayout.preorderWords
    · exact hLayout.stackWords
    · exact hLayout.geometryWords
    · exact hLayout.one
  | succ d =>
    intro i
    fin_cases i
    · exact hHeader.initialStage
    · exact hHeader.scratchBase
    · exact hHeader.sliceWidth
    · exact hLayout.stride
    · exact hLayout.pathBase
    · exact hLayout.headerBase

private theorem stage_install_input_outside_work {r depth : ℕ} {b : DirectLeafWeightBanks r}
    {work : Fin 40 → Fin r} {decoder : Fin 144 → Fin r} {keep : Fin r → Prop}
    (place : DirectLeafWeightInstallPlacement b work decoder depth keep) :
    ∀ i j, stageInstallInputSources b decoder depth i ≠ work j := by
  cases depth with
  | zero =>
    intro i j
    fin_cases i <;> first | exact (place.work_header _ _).symm | exact (place.work_decoder _ _).symm
  | succ d =>
    intro i j
    fin_cases i <;> first | exact (place.work_header _ _).symm | exact (place.work_decoder _ _).symm

private lemma stage_install_input_targets_injective : stageInstallInputTargets.Injective := by decide

private def stageInstallDataTime (J jStar depth : ℕ) : ℕ :=
  if depth = 0 then 17 else 29 + directNonrootCompletionTime (lagrangeWidth (J - depth * jStar)) 0

set_option maxHeartbeats 1800000 in
private theorem stage_install_data_exec {n J jStar depth H count span W L : ℕ} {cfg : Configuration jStar}
    (e : DecodingWeightStageEntry n J jStar depth cfg) {x : Data 21} {memory : ℕ → ℕ}
    (hArgs : ∀ i : Fin 5, x.regs (i.castAdd 16) = stageInstallInputs H J jStar count span depth i.succ)
    (hMem : ∀ addr < directLeafWeightRadixBase H span, x.mem addr = memory addr)
    (hRoot : depth = 0 → DirectLeafWeightRootSource W H count e memory)
    (hNonroot : 0 < depth → DirectLeafWeightNonrootSource H count e memory)
    (adm : DirectLeafWeightInstallAdmission W L H count span e) :
    ∃ y, ExecBounded W L (stageWeightInstall depth) x y (stageInstallDataTime J jStar depth) ∧
      (∀ i : Fin (if depth = 0 then 5 else 3), i.val + 1 < (if depth = 0 then 5 else 3) →
        y.regs (Fin.ofNat 21 (stageInstallOutputSources depth i).val) = stageInstallExpected W H span e i) ∧
      FrameWords x y (H + 12 * span) (4 * span) ∧
      (0 < depth → ∀ i : Fin (lagrangeWidth e.j),
        y.mem (H + 12 * span + i.val) = (e.task.letterCoord (directLeafWeightRecord e i)).val) := by
  have hPrefixL : directLeafWeightRadixBase H span < L := by
    unfold directLeafWeightRadixBase
    have := adm.frontier
    have := adm.span_pos
    omega
  cases depth with
  | zero =>
    let path := prepComponentPathBase H count
    let pre := prepComponentPreorderWords J jStar
    let stack := prepComponentStackWords J jStar
    let geom := prepComponentGeometryWords J
    have hBase : path + pre + stack + geom + 1 = directRootMaskBase H J jStar count := by
      simp only [path, pre, stack, geom, directRootMaskBase, prepComponentAncestryBase,
        prepComponentGeometryBase, prepComponentStackBase, prepComponentCandidateBase,
        Nat.zero_mul, Nat.add_zero]
      omega
    have hEnd := adm.root_source rfl
    have hBound : path + pre + stack + geom + 5 < L := by omega
    have hyInputs (i : Fin 4) := hArgs (i.castAdd 1)
    obtain ⟨y, hy, hyOut, hyMem⟩ := stage_root_install_exec (path := path) (pre := pre)
      (stack := stack) (geom := geom) (hyInputs 0) (hyInputs 1) (hyInputs 2) (hyInputs 3)
      adm.fit hBound
    have hs := stage_root_source_frame (hRoot rfl) (fun p hp => hMem p (hp.trans_le hEnd))
    have hw (i : Fin 4) : y.regs (stageRootWords i) = x.mem (directRootMaskBase H J jStar count + (1 + i.val)) := by
      rw [hyOut, hBase]
    refine ⟨y, hy, ?_, fun addr _ => congrFun hyMem addr, fun h => (Nat.lt_irrefl 0 h).elim⟩
    intro i hi
    fin_cases i
    · exact (hw 2).trans hs.record_low
    · exact (hw 3).trans hs.record_high
    · exact (hw 0).trans hs.mask_low
    · exact (hw 1).trans hs.mask_high
    · exact (by contradiction : False).elim
  | succ d =>
    let label := (cfg.stage e.j e.cutoff).labels.path e.pair.1
    have hp := adm.preorder_source (Nat.succ_pos d)
    have hc := adm.component_source (Nat.succ_pos d)
    have hh := adm.header_source (Nat.succ_pos d)
    have hs := hNonroot (Nat.succ_pos d)
    have hSource : DirectLeafWeightNonrootSource H count e x.mem := by
      refine ⟨(hMem _ hp).trans hs.answer, (hMem _ (by omega)).trans hs.shared,
        (hMem _ hc).trans hs.compact, (hMem _ hh).trans hs.widthWord, (hMem _ (by omega)).trans hs.bitsWord⟩
    have hWidth : lagrangeWidth e.j ≤ W := adm.descendant_width (Nat.succ_pos d)
    have hShared : Fits W (recordPositionMask label.sharedPositions) :=
      (word_of_bits_lt _).trans_le (Nat.pow_le_pow_right two_pos hWidth)
    have hEnd : H + 12 * span + lagrangeWidth e.j ≤ H + 16 * span := by
      have := adm.width_room
      omega
    have hDepth : d + 1 ≤ L := by omega
    obtain ⟨y, hy, hyBase, hyMask, hyRecord, hyFrame⟩ :=
      stage_nonroot_install_exec e.task.letterCoord label.sharedPositions e.pair.2
        (hArgs 0) (hArgs 1) (hArgs 2) (hArgs 3) (hArgs 4) hSource adm.fit hDepth
        (hp.trans hPrefixL) (hc.trans hPrefixL) (hh.trans hPrefixL) (hEnd.trans adm.frontier) adm.span_pos hShared
        (adm.compact_fit (Nat.succ_pos d)) (adm.power_fit (Nat.succ_pos d))
    have hTime : lagrangeWidth e.j = lagrangeWidth (J - (d + 1) * jStar) :=
      congrArg lagrangeWidth e.task.stage_eq
    refine ⟨y, hy.mono ?_, ?_, ?_, fun _ => hyRecord⟩
    · simp [stageInstallDataTime, hTime]
    · intro i hi
      fin_cases i
      · exact hyBase
      · exact hyMask
      · exact (by contradiction : False).elim
    · intro addr hOutside
      apply hyFrame addr
      rcases hOutside with h | h
      · exact Or.inl h
      · exact Or.inr (hEnd.trans (by omega))

private theorem stage_install_output_slot {depth : ℕ} (i : Fin (if depth = 0 then 5 else 3))
    (hi : i.val + 1 < (if depth = 0 then 5 else 3)) :
    stageDataBank (Fin.ofNat 21 (stageInstallOutputSources depth i).val) = stageInstallOutputSources depth i := by
  cases depth <;> fin_cases i <;> first | rfl | contradiction

set_option maxHeartbeats 2500000 in
open Classical in
/-- Mount a retained ancestor after the digit sweep has updated its own scratch.
The native provider inputs survive the common seven-word header copy. -/
theorem direct_leaf_weight_stage_install
    {r n J jStar depth W L H span count slot : ℕ} {cfg : Configuration jStar}
    (b : DirectLeafWeightBanks r) (work : Fin 40 → Fin r) (decoder : Fin 144 → Fin r)
    (e : DecodingWeightStageEntry n J jStar depth cfg) (keep : Fin r → Prop) (reference : Data r)
    (place : DirectLeafWeightInstallPlacement b work decoder depth keep)
    (hDecoderKeep : ∀ i, keep (decoder i)) (hHeaderKeep : ∀ i, keep (b.header i))
    (hLayout : PrepComponentLayoutRegisters H J jStar count slot (reference.comap decoder))
    (hHeader : LeafPreparationHeaderAt b.header J jStar H span reference)
    (hRoot : depth = 0 → DirectLeafWeightRootSource W H count e reference.mem)
    (hNonroot : 0 < depth → DirectLeafWeightNonrootSource H count e reference.mem)
    (adm : DirectLeafWeightInstallAdmission W L H count span e) :
    DirectLeafWeightStageInstall (W := W) (L := L) (T := directLeafWeightStageInstallTime J jStar depth)
      (H := H) (span := span) b e (DirectSelectorArguments e.task W L H span)
      (directLeafWeightStageInstallCode b work decoder jStar depth) keep reference := by
  intro x hMem hKeep
  have hSrc := stage_install_sources_eq (depth := depth) hLayout hHeader
  have hSrcKeep (i : Fin 6) : keep (stageInstallInputSources b decoder depth i) := by
    cases depth <;> fin_cases i <;> first | exact hDecoderKeep _ | exact hHeaderKeep _
  obtain ⟨a, ha, haMem, haRegs, haKeep⟩ := copyBank_execBounded (B := Basis.standard)
    (stageInstallInputSources b decoder depth) (work ∘ stageInstallInputTargets) (b.header 0)
    (place.work_injective.comp stage_install_input_targets_injective)
    (fun i k => stage_install_input_outside_work place i (stageInstallInputTargets k)) W L x
  have haInputs (i : Fin 6) :
      a.regs (work (stageInstallInputTargets i)) = stageInstallInputs H J jStar count span depth i :=
    (haRegs i).trans ((hKeep _ (hSrcKeep i)).trans (hSrc i))
  have hStage : depth * jStar ≤ J := by
    have := e.cutoff
    have := e.task.stage_eq
    omega
  have haStage : (a.comap (work ∘ stageDimensionsBank)).regs 0 = J := by
    cases depth <;> exact haInputs 0
  obtain ⟨z, hz, ⟨_, _, _, _, hzLength, _, hzMem⟩, hzKeep⟩ := execBounded_rename_post
    (x := a) (place.work_injective.comp stageDimensionsBank_injective)
    (canonical_row_dimensions_execBounded (L := L) hStage haStage
      (fun i hi => (adm.dimensions i hi).caps) (fun i hi => (adm.dimensions i hi).query))
  have hzLength' : z.regs (work (stageDimensionsBank 4)) = targetLength J jStar (depth + 1) := by
    rw [targetLength]
    exact hzLength
  have hzInput (i : Fin 5) :
      (z.comap (work ∘ stageDataBank)).regs (i.castAdd 16) =
        stageInstallInputs H J jStar count span depth i.succ := by
    have hi : stageInstallInputTargets i.succ = stageDataBank (i.castAdd 16) := by
      fin_cases i <;> rfl
    exact (hzKeep _ (fun k => stage_install_data_outside_dimensions work place.work_injective _ k)).trans
      (hi ▸ haInputs i.succ)
  have hzMem' : z.mem = x.mem := hzMem.trans haMem
  obtain ⟨c, hc, ⟨hcOut, hcFrame, hcArray⟩, hcKeep⟩ := execBounded_rename_post (x := z)
    (place.work_injective.comp (Fin.castAdd_injective 21 19))
    (stage_install_data_exec e hzInput (fun addr h => (congrFun hzMem' addr).trans (hMem addr h))
      hRoot hNonroot adm)
  have hcLength : c.regs (work (stageDimensionsBank 4)) = targetLength J jStar (depth + 1) :=
    (hcKeep _ (stage_install_data_registers work place.work_injective)).trans hzLength'
  obtain ⟨v, hv, hvMem, hvOut, hvKeep⟩ := copyBank_execBounded (B := Basis.standard)
    (work ∘ stageInstallOutputSources depth) (directLeafWeightStageTargets b depth) (b.header 0)
    place.targets (fun i k => place.work_targets (stageInstallOutputSources depth i) k) W L c
  have hOutside (i : Fin r) (hWork : ∀ j, work j ≠ i)
      (hTarget : ∀ j, directLeafWeightStageTargets b depth j ≠ i) : v.regs i = x.regs i :=
    (hvKeep i hTarget).trans ((hcKeep i (fun k => hWork (stageDataBank k))).trans
      ((hzKeep i (fun k => hWork (stageDimensionsBank k))).trans
        (haKeep i (fun k => hWork (stageInstallInputTargets k)))))
  have hOut (i : Fin (if depth = 0 then 5 else 3)) :
      v.regs (directLeafWeightStageTargets b depth i) = stageInstallExpected W H span e i := by
    rw [hvOut i]
    by_cases hi : i.val + 1 < (if depth = 0 then 5 else 3)
    · rw [Function.comp_apply, ← stage_install_output_slot i hi]
      exact hcOut i hi
    · cases depth with
      | zero => fin_cases i <;> first | exact hcLength | exact (hi (by decide)).elim
      | succ d =>
        fin_cases i
        · exact (hi (by change 1 < 3; decide)).elim
        · exact (hi (by change 2 < 3; decide)).elim
        · exact hcLength
  have hLen : v.regs (b.length depth) = targetLength J jStar (depth + 1) := by
    cases depth with
    | zero => exact hOut 4
    | succ d => exact hOut 2
  refine ⟨v, (ha.seq (hz.seq (hc.seq hv))).mono ?_, ?_, ?_, ?_, hLen, ?_⟩
  · cases depth <;> simp [directLeafWeightStageInstallTime, stageInstallDataTime] <;> omega
  · intro addr h
    exact (congrFun hvMem addr).trans ((hcFrame addr h).trans (congrFun hzMem' addr))
  · intro k
    exact hOutside _ (fun i => place.work_loop i k) (fun i => place.targets_loop i k)
  · intro i hi
    exact hOutside _ (fun k h => place.work_keep k (h ▸ hi)) (fun k h => place.targets_keep k (h ▸ hi))
  · intro y hyMem _ hyRegs
    have hNative (i : Fin (if depth = 0 then 5 else 3))
        (hi : i.val + 1 < (if depth = 0 then 5 else 3)) :
        y.regs (directLeafWeightStageTargets b depth i) = stageInstallExpected W H span e i :=
      (hyRegs _ (place.native_global i hi)).trans (hOut i)
    cases depth with
    | zero =>
      have hrLow := hNative 0 (by decide)
      have hrHigh := hNative 1 (by decide)
      have hmLow := hNative 2 (by decide)
      have hmHigh := hNative 3 (by decide)
      have hr : stageWeightRecordCode e < 2 ^ lagrangeWidth e.j := by
        have h := (recordCode e.task.letterCoord (directLeafWeightRecord e)).isLt
        change stageWeightRecordCode e < 2 ^ (1 * lagrangeWidth e.j) at h
        simpa only [Nat.one_mul] using h
      have hw := adm.root_width rfl
      change (twoWordValue W (y.regs (b.provider 0 (recursiveSelectorRootBank 7 56)))
        (y.regs (b.provider 0 (recursiveSelectorRootBank 7 52))) = stageWeightRecordCode e ∧
        Fits W (y.regs (b.provider 0 (recursiveSelectorRootBank 7 56))) ∧
        Fits W (y.regs (b.provider 0 (recursiveSelectorRootBank 7 52)))) ∧
        twoWordValue W (y.regs (b.provider 0 (recursiveSelectorRootBank 7 57)))
          (y.regs (b.provider 0 (recursiveSelectorRootBank 7 53))) = stageWeightMask e ∧
        Fits W (y.regs (b.provider 0 (recursiveSelectorRootBank 7 57))) ∧
        Fits W (y.regs (b.provider 0 (recursiveSelectorRootBank 7 53)))
      change y.regs (b.provider 0 (recursiveSelectorRootBank 7 56)) = stageWeightRecordCode e % 2 ^ W at hrLow
      change y.regs (b.provider 0 (recursiveSelectorRootBank 7 52)) = stageWeightRecordCode e / 2 ^ W at hrHigh
      change y.regs (b.provider 0 (recursiveSelectorRootBank 7 57)) = stageWeightMask e % 2 ^ W at hmLow
      change y.regs (b.provider 0 (recursiveSelectorRootBank 7 53)) = stageWeightMask e / 2 ^ W at hmHigh
      simp only [hrLow, hrHigh, hmLow, hmHigh, twoWordValue_split]
      exact ⟨⟨True.intro, Nat.mod_lt _ (Nat.two_pow_pos W), stage_high_fits hr hw⟩, True.intro,
        Nat.mod_lt _ (Nat.two_pow_pos W), stage_high_fits (stage_mask_lt e) hw⟩
    | succ d =>
      let base := H + 12 * span
      let regs := decodingWeightProviderRegs (d + 1)
      have hb : y.regs (b.provider (d + 1) regs.record) = base := hNative 0 (by change 1 < 3; decide)
      have hm : y.regs (b.provider (d + 1) regs.mask) = stageWeightMask e := hNative 1 (by change 2 < 3; decide)
      have hEnd : base + lagrangeWidth e.j ≤ H + 16 * span := by
        have := adm.width_room
        unfold base
        omega
      have hMaskFit : Fits W (stageWeightMask e) :=
        (stage_mask_lt e).trans_le (Nat.pow_le_pow_right two_pos (adm.descendant_width (Nat.succ_pos d)))
      refine ⟨⟨rfl, ?_, ?_, ?_⟩, hm, hMaskFit, ?_⟩
      · rw [Data.comap_regs, hb]
        exact adm.fit.of_le (hEnd.trans adm.frontier)
      · rw [Data.comap_regs, hb]
        exact hEnd.trans adm.frontier
      · intro i
        change y.mem (y.regs (b.provider (d + 1) regs.record) + i.val) = _
        rw [hb, hyMem, hvMem]
        exact hcArray (Nat.succ_pos d) i
      · right
        rw [Data.comap_regs, hb]
        exact hEnd

private theorem stage_binary_completion {Alphabet : Type} {width : ℕ}
    (letter : Alphabet ≃ Fin (2 ^ 1)) (shared : Finset (Fin width)) (letters : shared → Alphabet) :
    expandedSharedWord (recordPositionMask shared) (packedSharedCode letter shared letters).val width =
      (recordCode letter (sharedCompletionRecord letter shared letters)).val := by
  let z := sharedCompletionRecord letter shared letters
  let code := (recordCode letter z).val
  have hMaskBound : recordPositionMask shared < 2 ^ width := word_of_bits_lt _
  have hCodeBound : code < 2 ^ width := by
    simpa only [Nat.one_mul] using (recordCode letter z).isLt
  have hExpanded : code &&& recordPositionMask shared =
      expandedSharedWord (recordPositionMask shared) (packedSharedCode letter shared letters).val width :=
    (record_mask_eq_expanded_iff_binary hMaskBound).mpr
      ((record_shared_matches_code_iff letter shared letters z).mpr
        (shared_completion_record_shared letter shared letters))
  rw [← hExpanded]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  change (code.testBit i && (recordPositionMask shared).testBit i) = code.testBit i
  by_cases hi : i < width
  · let p : Fin width := ⟨i, hi⟩
    by_cases hp : p ∈ shared
    · have hh := (record_position_mask_testBit shared p).mpr hp
      change (code.testBit p.val && (recordPositionMask shared).testBit p.val) = code.testBit p.val
      rw [hh, Bool.and_true]
    · have hd := record_digit_code letter z p
      have hb : wordBit code i = 0 := by
        simpa [recordDigit, wordBit, z, sharedCompletionRecord, hp, p] using hd
      have hn : code.testBit i = false := by rw [test_bit_eq_decide_word_bit, hb]; decide
      simp [hn]
  · have hn := Nat.testBit_lt_two_pow (hCodeBound.trans_le (Nat.pow_le_pow_right two_pos (by omega : width ≤ i)))
    simp [hn]

open Classical in
/-- The retained split root words encode the record and mask for the actual root pick. -/
theorem direct_leaf_weight_root_source_of_retained
    {r W n J jStar H level slot span : ℕ} {decoder : Fin 144 → Fin r} {header : Fin 7 → Fin r}
    {origin x : Data r} (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation)
    (hStar : 1 ≤ jStar)
    (e : DecodingWeightStageEntry n J jStar 0 (configuration tower trunc hStar))
    (hPrepared : DirectLeafPreparedComponent decoder header W H J jStar level slot span trunc hStar origin x)
    (hv : x.regs (decoder 94) = 1)
    (hDigit : ((configuration tower trunc hStar).pairCoord e.cutoff e.task.letterCoord e.pair).val =
      componentPairDigit J jStar (level + 1) slot ⟨0, Nat.succ_pos _⟩) :
    DirectLeafWeightRootSource W H (level + 1) e x.mem := by
  let stage := certifiedStage trunc hStar e.cutoff
  let path := decodedPathOfTrace (e.j - jStar) (stage.trace.label e.pair.1).val
  let compact := componentPairDigit J jStar (level + 1) slot ⟨0, Nat.succ_pos _⟩ % componentSharedRadix J jStar 0
  let shared := ((configuration tower trunc hStar).stage e.j e.cutoff).labels.path e.pair.1 |>.sharedPositions
  have hRoot := (hPrepared.ancestors.root (Nat.succ_pos _) hv).occupied e.task tower e.cutoff e.pair hDigit
  change DirectRootGeometryAt W H J jStar (level + 1) compact path x.mem at hRoot
  have hGeometry := decodedPathOfLabel_geometry stage.trace stage.trace_valid e.pair.1
  have hMask : path.answerMask = stageWeightMask e :=
    hGeometry.1.trans (finset_position_mask_eq_record_position_mask _)
  have hShared : path.sharedMask = recordPositionMask shared :=
    hGeometry.2.1.trans (finset_position_mask_eq_record_position_mask _)
  have hCompact := (canonicalComponentPair_split e.task tower trunc hStar e.cutoff e.pair).2
  rw [hDigit, shared_word_code_eq_digits, TwoBuild.listCode_binaryDigits_of_lt
    (packedSharedCode e.task.letterCoord shared e.pair.2).isLt] at hCompact
  have hTop : e.j = J := by simpa only [Nat.zero_mul, Nat.sub_zero] using e.task.stage_eq
  have hRecord : expandedSharedWord path.sharedMask compact (lagrangeWidth J) = stageWeightRecordCode e := by
    rw [hShared, show compact = (packedSharedCode e.task.letterCoord shared e.pair.2).val from hCompact, congrArg lagrangeWidth hTop.symm]
    exact stage_binary_completion e.task.letterCoord shared e.pair.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hRoot.masks.get 1 (by change 1 < 5; decide)).trans (congrArg (· % 2 ^ W) hMask)
  · exact (hRoot.masks.get 2 (by change 2 < 5; decide)).trans (congrArg (· / 2 ^ W) hMask)
  · exact (hRoot.masks.get 3 (by change 3 < 5; decide)).trans (congrArg (· % 2 ^ W) hRecord)
  · exact (hRoot.masks.get 4 (by change 4 < 5; decide)).trans (congrArg (· / 2 ^ W) hRecord)

open Classical in
/-- The occupied descendant's retained row supplies both masks and its compact letters. -/
theorem direct_leaf_weight_nonroot_source_of_retained
    {r W n J jStar H level slot span depth : ℕ} {decoder : Fin 144 → Fin r} {header : Fin 7 → Fin r}
    {origin x : Data r} (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation)
    (hStar : 1 ≤ jStar)
    (e : DecodingWeightStageEntry n J jStar depth (configuration tower trunc hStar))
    (hd : 0 < depth) (hDepth : depth < level + 1)
    (hPrepared : DirectLeafPreparedComponent decoder header W H J jStar level slot span trunc hStar origin x)
    (hv : x.regs (decoder 94) = 1)
    (hDigit : ((configuration tower trunc hStar).pairCoord e.cutoff e.task.letterCoord e.pair).val =
      componentPairDigit J jStar (level + 1) slot ⟨depth, hDepth⟩) :
    DirectLeafWeightNonrootSource H (level + 1) e x.mem := by
  let i : Fin (level + 1) := ⟨depth, hDepth⟩
  let stage := certifiedStage trunc hStar e.cutoff
  let path := decodedPathOfTrace (e.j - jStar) (stage.trace.label e.pair.1).val
  let shared := ((configuration tower trunc hStar).stage e.j e.cutoff).labels.path e.pair.1 |>.sharedPositions
  obtain ⟨hPre, _, hHeader⟩ := (hPrepared.ancestors.rows i hd hDepth hv).occupied e.task tower e.cutoff e.pair hDigit
  have hGeometry := decodedPathOfLabel_geometry stage.trace stage.trace_valid e.pair.1
  have hMask : path.answerMask = stageWeightMask e :=
    hGeometry.1.trans (finset_position_mask_eq_record_position_mask _)
  have hShared : path.sharedMask = recordPositionMask shared :=
    hGeometry.2.1.trans (finset_position_mask_eq_record_position_mask _)
  have hAnswer := trace_answer_mask_word (stage.trace.label e.pair.1).val (Nat.sub_pos_of_lt e.cutoff) hPre
  have hAddr : decodingWeightStagePreorderAddress (prepComponentPathBase H (level + 1))
      (prepComponentPathStride J jStar) depth = prepComponentCandidateBase H J jStar (level + 1) i.val + 1 + 4 := by
    simp [decodingWeightStagePreorderAddress, prepComponentCandidateBase, i, Nat.add_assoc]
  have hCompact := (canonicalComponentPair_split e.task tower trunc hStar e.cutoff e.pair).2
  rw [hDigit, shared_word_code_eq_digits, TwoBuild.listCode_binaryDigits_of_lt
    (packedSharedCode e.task.letterCoord shared e.pair.2).isLt] at hCompact
  refine ⟨hAddr ▸ hAnswer.trans hMask, ?_, (hPrepared.ancestors.component i 5).trans hCompact, ?_, ?_⟩
  · exact (hHeader.get 1 (by change 1 < 5; decide)).trans hShared
  · exact (hHeader.get 2 (by change 2 < 5; decide)).trans
      (congrArg lagrangeWidth (Nat.add_sub_of_le e.cutoff.le))
  · exact (hPrepared.ancestors.component i 1).trans (alphabet_bits_eq ..).symm

/-- The prepared component and the stage's dimension admission suffice to run
the concrete weight argument installer. -/
theorem direct_leaf_weight_stage_install_of_prepared
    {r W L n J jStar H level slot span depth : ℕ} {decoder : Fin 144 → Fin r} {origin reference : Data r}
    (b : DirectLeafWeightBanks r) (work : Fin 40 → Fin r) (keep : Fin r → Prop)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (e : DecodingWeightStageEntry n J jStar depth (configuration tower trunc hStar))
    (hDepth : depth < level + 1)
    (place : DirectLeafWeightInstallPlacement b work decoder depth keep)
    (hDecoderKeep : ∀ i, keep (decoder i)) (hHeaderKeep : ∀ i, keep (b.header i))
    (hPrepared : DirectLeafPreparedComponent decoder b.header W H J jStar level slot span trunc hStar origin reference)
    (hv : reference.regs (decoder 94) = 1)
    (hDigit : ((configuration tower trunc hStar).pairCoord e.cutoff e.task.letterCoord e.pair).val =
      componentPairDigit J jStar (level + 1) slot ⟨depth, hDepth⟩)
    (hFit : Fits W L) (hFrontier : H + 16 * span ≤ L)
    (hWork : prepComponentWorkspaceEnd H J jStar (level + 1) ≤ H + span)
    (hJ : 3 ≤ J) (hRootWidth : lagrangeWidth J ≤ 2 * W) (hChildWidth : lagrangeWidth (J - 1) ≤ W)
    (hComp : Fits W (2 ^ componentBits J jStar (level + 1)))
    (hDims : ∀ i ≤ depth, MessageDimensionsFit W J jStar i) :
    DirectLeafWeightStageInstall (W := W) (L := L) (T := directLeafWeightStageInstallTime J jStar depth)
      (H := H) (span := span) b e (DirectSelectorArguments e.task W L H span)
      (directLeafWeightStageInstallCode b work decoder jStar depth) keep reference := by
  have hRoot (hz : depth = 0) : DirectLeafWeightRootSource W H (level + 1) e reference.mem := by
    subst depth
    exact direct_leaf_weight_root_source_of_retained tower trunc hStar e hPrepared hv hDigit
  have hNonroot (hd : 0 < depth) : DirectLeafWeightNonrootSource H (level + 1) e reference.mem :=
    direct_leaf_weight_nonroot_source_of_retained tower trunc hStar e hd hDepth hPrepared hv hDigit
  refine direct_leaf_weight_stage_install b work decoder e keep reference place hDecoderKeep hHeaderKeep
    hPrepared.ancestors.layout hPrepared.headerAt hRoot hNonroot ?_
  let i : Fin (level + 1) := ⟨depth, hDepth⟩
  let stride := prepComponentPathStride J jStar
  let path := prepComponentPathBase H (level + 1)
  let moduli := prepComponentModuliBase H J jStar (level + 1)
  have hModuli : moduli ≤ H + span := by
    unfold prepComponentWorkspaceEnd prepComponentScalarBase at hWork
    unfold moduli
    omega
  have hModuliEq : moduli = path + (level + 1) * stride := rfl
  have hPath : path ≤ H + span := (Nat.le_add_right ..).trans (hModuliEq ▸ hModuli)
  have hStride : prepComponentGeometryWords J ≤ stride := by
    unfold stride prepComponentPathStride
    omega
  have hSpan : prepComponentGeometryWords J ≤ span := by
    have hs : stride ≤ (level + 1) * stride := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hp : H ≤ path := Nat.le_add_right ..
    omega
  have hWidth : lagrangeWidth e.j ≤ prepComponentGeometryWords J := by
    unfold lagrangeWidth prepComponentGeometryWords
    have hTop := e.task.stage_eq.le.trans (Nat.sub_le ..)
    exact (Nat.sub_le ..).trans (Nat.pow_le_pow_right two_pos (by omega))
  have hSpanPos : 0 < span := (Nat.two_pow_pos _).trans_le hSpan
  have hPrefix : H + span < directLeafWeightRadixBase H span := by
    unfold directLeafWeightRadixBase
    omega
  have hPair : Fits W (componentPairRadix J jStar depth) :=
    (component_pair_radix_le J jStar _ i).trans_lt hComp
  refine ⟨hFit, hFrontier, hSpanPos, ?_, ?_, ?_, ?_, (hWidth.trans hSpan).trans (by omega),
    ?_, ?_, ?_, ?_, hDims⟩
  · intro _
    have hFirst : prepComponentCandidateBase H J jStar (level + 1) 1 ≤ moduli :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_pos _)) _
    exact (directComponentRootMasks_le_next hJ).trans (hFirst.trans (hModuli.trans hPrefix.le))
  · intro _
    have hs : 5 < stride := by
      unfold stride prepComponentPathStride prepComponentStackWords
      have hp : 0 < truncationBlocks J jStar := Nat.two_pow_pos _
      have hSix : 6 ≤ 6 * truncationBlocks J jStar := Nat.le_mul_of_pos_right _ hp
      omega
    have hm := Nat.mul_le_mul_right stride hDepth
    rw [Nat.succ_mul] at hm
    change path + depth * stride + 5 < directLeafWeightRadixBase H span
    omega
  · intro _
    unfold path prepComponentPathBase at hPath
    omega
  · intro _
    unfold path prepComponentPathBase at hPath
    unfold prepComponentHeaderBase
    omega
  · intro hz
    have hj : e.j = J := by rw [e.task.stage_eq, hz, Nat.zero_mul, Nat.sub_zero]
    rw [hj]
    exact hRootWidth
  · intro hd
    have hProd : 1 ≤ depth * jStar := Nat.mul_pos hd hStar
    have hj : e.j ≤ J - 1 := by
      rw [e.task.stage_eq]
      omega
    exact (Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right hj 1)) 1).trans hChildWidth
  · intro _
    have hc := (canonicalComponentPair_split e.task tower trunc hStar e.cutoff e.pair).2
    rw [hDigit, shared_word_code_eq_digits, TwoBuild.listCode_binaryDigits_of_lt
      (packedSharedCode e.task.letterCoord _ e.pair.2).isLt] at hc
    rw [← hc]
    exact hPair.of_le ((Nat.mod_le ..).trans (component_pair_digit_lt J jStar _ slot i).le)
  · intro _
    unfold componentPairRadix at hPair
    rw [alphabet_bits_eq]
    have hBits : alphabetBits jStar depth ≤ pairBits jStar depth :=
      (Nat.le_mul_of_pos_left _ (by omega : 0 < 2 * jStar + 3)).trans (Nat.le_add_left ..)
    have hBlock : 0 < truncationBlocks (J - depth * jStar) jStar := Nat.two_pow_pos _
    exact hPair.of_le (Nat.pow_le_pow_right two_pos (hBits.trans (Nat.le_mul_of_pos_right _ hBlock)))

open private directCanonicalLeafWeightBanks_provider from DesignPIR.Lib.RTreeTime.DirectLeafWeights

private def canonicalStageInstallValues (start : ℕ) : (depth : ℕ) →
    Fin (if depth = 0 then 5 else 3) → ℕ
  | 0 => ![start + 56, start + 52, start + 57, start + 53, 544]
  | _ + 1 => ![start + 64, start + 65, 544]

/-- The fixed preparation register schedule accommodates the stage installer. -/
theorem direct_canonical_leaf_weight_install_placement {maxDepth depth : ℕ} (hDepth : depth ≤ maxDepth)
    (keep : Fin (canonicalLeafCallbackRegisters maxDepth) → Prop)
    (hKeep : ∀ k, keep k → k.val < 460 ∨
      (552 ≤ k.val ∧ k.val < 552 + (leafPackedOracleRegisters maxDepth + 180))) :
    DirectLeafWeightInstallPlacement (directCanonicalLeafWeightBanks maxDepth)
      (directCanonicalLeafWeightWorkBank maxDepth)
      (leafPreparationDecoderBank (canonicalLeafPreparationBanks maxDepth)) depth
      (directLeafWeightSweepKeep (directCanonicalLeafWeightBanks maxDepth) keep) := by
  let b := directCanonicalLeafWeightBanks maxDepth
  let work := directCanonicalLeafWeightWorkBank maxDepth
  let dec := leafPreparationDecoderBank (canonicalLeafPreparationBanks maxDepth)
  let start := 552 + (leafPackedOracleRegisters maxDepth + 180)
  let p := direct_canonical_leaf_weight_stage_placement hDepth keep hKeep
  have hProvider (i : Fin (recursiveSelectorRegisters 7 depth)) : (b.provider depth i).val = start + i.val := by
    rw [directCanonicalLeafWeightBanks_provider hDepth]
    rfl
  have hWork (i : Fin 40) : (work i).val = 501 + i.val := rfl
  have hDecoder (i : Fin 144) : (dec i).val = 65 + i.val := rfl
  have hHeader (i : Fin 7) : (b.header i).val = 209 + i.val := by
    change 65 + (144 + i.val) = _
    omega
  have hLoop (i : Fin 11) : (b.loop i).val = 483 + i.val := rfl
  have hTargets (i : Fin (if depth = 0 then 5 else 3)) :
      (directLeafWeightStageTargets b depth i).val = canonicalStageInstallValues start depth i := by
    cases depth with
    | zero =>
      fin_cases i
      · exact hProvider (recursiveSelectorRootBank 7 56)
      · exact hProvider (recursiveSelectorRootBank 7 52)
      · exact hProvider (recursiveSelectorRootBank 7 57)
      · exact hProvider (recursiveSelectorRootBank 7 53)
      · rfl
    | succ d =>
      fin_cases i
      · exact hProvider (decodingWeightProviderRegs (d + 1)).record
      · exact hProvider (decodingWeightProviderRegs (d + 1)).mask
      · rfl
  have hTargetRange (i : Fin (if depth = 0 then 5 else 3)) :
      (directLeafWeightStageTargets b depth i).val = 544 ∨ start ≤ (directLeafWeightStageTargets b depth i).val := by
    rw [hTargets]
    cases depth <;> fin_cases i <;> first | exact Or.inl rfl | exact Or.inr (Nat.le_add_right ..)
  have hBound : 552 ≤ start := Nat.le_add_right ..
  have hPreserved (q : Fin (canonicalLeafCallbackRegisters maxDepth)) (hLow : 501 ≤ q.val)
      (hHigh : q.val < 552 ∨ start ≤ q.val) : ¬directLeafWeightSweepKeep b keep q := by
    rintro (hq | he)
    · have h := hKeep q hq
      change _ ∨ 552 ≤ q.val ∧ q.val < start at h
      omega
    · have hv : q.val = 479 := congrArg Fin.val he
      omega
  refine ⟨(canonical_leaf_weight_setup_bank_injective maxDepth).comp (Fin.castAdd_injective 40 4),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i k he
    have hv := (hTargets i).symm.trans ((congrArg Fin.val he).trans (hTargets k))
    cases depth <;> fin_cases i <;> fin_cases k
    all_goals first | rfl | (exfalso; dsimp [canonicalStageInstallValues] at hv; omega)
  · intro i k he
    have hv := (hWork i).symm.trans ((congrArg Fin.val he).trans (hDecoder k))
    omega
  · intro i k he
    have hv := (hWork i).symm.trans ((congrArg Fin.val he).trans (hHeader k))
    omega
  · intro i k he
    have hv := (hWork i).symm.trans ((congrArg Fin.val he).trans (hLoop k))
    omega
  · intro i k he
    have hv : 501 + i.val = (directLeafWeightStageTargets b depth k).val :=
      (hWork i).symm.trans (congrArg Fin.val he)
    rcases hTargetRange k with h | h <;> omega
  · intro i
    apply hPreserved _ (by rw [hWork]; omega)
    exact Or.inl (by rw [hWork]; omega)
  · intro i k he
    have hv : (directLeafWeightStageTargets b depth i).val = 483 + k.val :=
      (congrArg Fin.val he).trans (hLoop k)
    rcases hTargetRange i with h | h <;> omega
  · intro i
    change ¬directLeafWeightSweepKeep b keep (directLeafWeightStageTargets b depth i)
    have hi := hTargetRange i
    exact hPreserved (directLeafWeightStageTargets b depth i) (by omega) (by omega)
  · intro i hi k
    cases depth with
    | zero =>
      fin_cases i
      · exact p.provider.ne (recursive_selector_root_global_disjoint 7 k 56)
      · exact p.provider.ne (recursive_selector_root_global_disjoint 7 k 52)
      · exact p.provider.ne (recursive_selector_root_global_disjoint 7 k 57)
      · exact p.provider.ne (recursive_selector_root_global_disjoint 7 k 53)
      · exact (not_lt_of_ge (by decide) hi).elim
    | succ d =>
      fin_cases i
      · exact p.provider.ne ((recursiveSelectorProviderSlots 7 (d + 1)).global_ne_record k)
      · exact p.provider.ne ((recursiveSelectorProviderSlots 7 (d + 1)).global_ne_mask k)
      · have h : ¬(3 < (3 : ℕ)) := Nat.lt_irrefl 3
        exact (h hi).elim

/-- Bound the installer by the canonical stage dimension allowance and a linear
scan at the largest stage width. -/
theorem direct_leaf_weight_stage_install_time_le {J jStar depth : ℕ} (hStage : depth * jStar < J) :
    directLeafWeightStageInstallTime J jStar depth ≤
      serverDimensionTime J jStar depth + 12 * lagrangeWidth J + 53 := by
  have hDim := canonical_row_dimensions_time_le hStage
  have hWidth : lagrangeWidth (J - depth * jStar) ≤ lagrangeWidth J :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right (Nat.sub_le ..) 1)) 1
  cases depth <;> simp [directLeafWeightStageInstallTime, directNonrootCompletionTime] <;> omega

end DesignPIR.Lib.RTreeTime
