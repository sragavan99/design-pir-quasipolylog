import DesignPIR.Lib.RTreeTime.DirectFinalGeneratorSetup
import DesignPIR.Lib.RTreeTime.DirectFinalOracleSetup
import DesignPIR.Lib.RTreeTime.DirectFinalSummaryPlacement
import DesignPIR.Lib.RTreeTime.DirectNonrootSummaryInit
import DesignPIR.Lib.RTreeTime.DirectRootSummaryInit

/-! Mount the coordinate, entry generator, oracle, and output registers for the direct summary loop. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit Summaries SummariesAlt TreeBuild TreeMain TreeServers TwoServers
open private LeafPreparationHeaderAt.frame from DesignPIR.Lib.TreeServers.LeafPreparationPrefix

set_option autoImplicit false

/-- Number of registers in the final entry oracle at depth (d). -/
abbrev directFinalSummaryOracleRegisters (d : ℕ) := recursiveSelectorRegisters 7 d + 29

/-- Mount a coordinate callback inside the summary loop. -/
abbrev directFinalSummaryCallbackBank {r d : ℕ}
    (native : Fin (directFinalSummaryOracleRegisters d + 194) → Fin r) :=
  native ∘ summaryWordsBank (directFinalSummaryOracleRegisters d + 184)

/-- Mount the direct entry generator, interpreter, and oracle inside the coordinate callback. -/
abbrev directFinalSummaryEntryBank {r d : ℕ}
    (native : Fin (directFinalSummaryOracleRegisters d + 194) → Fin r) :=
  directFinalSummaryCallbackBank native ∘ finalTerminalEntryBank (directFinalSummaryOracleRegisters d + 14)

/-- Mount the final coefficient oracle in the interpreter. -/
abbrev directFinalSummaryOracleBank {r d : ℕ}
    (native : Fin (directFinalSummaryOracleRegisters d + 194) → Fin r) :=
  directFinalSummaryEntryBank native ∘ directSelectorUnitOracleBank (directFinalSummaryOracleRegisters d)

/-- Mount the entry generator next to the interpreter. -/
abbrev directFinalSummaryGeneratorBank {r d : ℕ}
    (native : Fin (directFinalSummaryOracleRegisters d + 194) → Fin r) :=
  directFinalSummaryEntryBank native ∘ directSelectorUnitGeneratorBank (directFinalSummaryOracleRegisters d)

/-- The interpreter's stack pointer in the complete summary loop. -/
abbrev directFinalSummaryStackReg {r d : ℕ}
    (native : Fin (directFinalSummaryOracleRegisters d + 194) → Fin r) :=
  directFinalSummaryEntryBank native
    (directSelectorUnitInterpreterBank (directFinalSummaryOracleRegisters d) EntryRegs.stackBase)

/-- Mount the root or nonroot coordinate routine beside the entry evaluator. -/
abbrev directFinalSummaryPrepareBank {r d : ℕ}
    (native : Fin (directFinalSummaryOracleRegisters d + 194) → Fin r) :=
  directFinalSummaryCallbackBank native ∘ finalTerminalPrepareBank (directFinalSummaryOracleRegisters d + 14)

/-- The summary loop's four input registers. -/
abbrev directFinalSummaryOutputBank {r d : ℕ}
    (native : Fin (directFinalSummaryOracleRegisters d + 194) → Fin r) : Fin 4 → Fin r :=
  native ∘ Fin.castLE (by omega)

/-- An injective loop bank gives an injective coordinate bank. -/
theorem direct_final_summary_prepare_bank_injective {r d : ℕ}
    {native : Fin (directFinalSummaryOracleRegisters d + 194) → Fin r}
    (hNative : native.Injective) : (directFinalSummaryPrepareBank native).Injective := by
  apply hNative.comp
  apply (summary_words_bank_injective _).comp
  intro i k h
  apply Fin.ext
  have hv := congrArg Fin.val h
  change (directFinalSummaryOracleRegisters d + 96) + i.val =
    (directFinalSummaryOracleRegisters d + 96) + k.val at hv
  omega

/-- The generator initializer uses eight disjoint loop registers and reads five
distinct registers in the prepared component. -/
theorem direct_final_summary_generator_bank_injective {r d : ℕ}
    {native : Fin (directFinalSummaryOracleRegisters d + 194) → Fin r}
    {header : Fin 7 → Fin r} {decoder : Fin 144 → Fin r}
    (hNative : native.Injective) (hHeader : header.Injective)
    (hHeaderSep : ∀ i k, header i ≠ native k) (hDecoderSep : ∀ k, decoder 105 ≠ native k)
    (hCandidate : ∀ i, header i ≠ decoder 105) :
    (directFinalGeneratorSetupBank header decoder
      (directFinalSummaryGeneratorBank native) (directFinalSummaryStackReg native)).Injective := by
  let gen := directFinalSummaryGeneratorBank native
  let stack := directFinalSummaryStackReg native
  let target := directFinalGeneratorSetupTargets gen stack
  let source : Fin 5 → Fin r := ![header 0, header 3, header 4, header 6, decoder 105]
  let pos : Fin 8 → Fin (directFinalSummaryOracleRegisters d + 194) := ![10, 11, 14, 15, 16, 17, 18, 76]
  have hTarget (i : Fin 8) : target i = native (pos i) := by fin_cases i <;> rfl
  have hPos : pos.Injective := by
    have hVals : (![10, 11, 14, 15, 16, 17, 18, 76] : Fin 8 → ℕ).Injective := by decide
    intro a b h
    have hv (i : Fin 8) : (pos i).val = (![10, 11, 14, 15, 16, 17, 18, 76] : Fin 8 → ℕ) i := by
      fin_cases i <;> rfl
    apply hVals
    rw [← hv, ← hv, h]
  have hSource : source.Injective := by
    intro a b h
    fin_cases a <;> fin_cases b <;> first
    | rfl
    | exact ((hCandidate _) h).elim
    | exact ((hCandidate _) h.symm).elim
    | exact ((by decide : _ ≠ _) (hHeader h)).elim
  have hSep (a : Fin 5) (b : Fin 8) : source a ≠ target b := by
    rw [hTarget]
    fin_cases a <;> first | exact hHeaderSep _ _ | exact hDecoderSep _
  intro a b
  change Fin.addCases (motive := fun _ => Fin r) target source a = Fin.addCases (motive := fun _ => Fin r) target source b → a = b
  refine Fin.addCases (m := 8) (n := 5) (motive := fun a =>
    Fin.addCases (motive := fun _ => Fin r) target source a = Fin.addCases (motive := fun _ => Fin r) target source b → a = b) (fun i => ?_) (fun i => ?_) a <;>
    refine Fin.addCases (m := 8) (n := 5) (motive := fun b =>
      Fin.addCases (motive := fun _ => Fin r) target source _ = Fin.addCases (motive := fun _ => Fin r) target source b → _ = b) (fun k => ?_) (fun k => ?_) b
  · simp only [Fin.addCases_left]
    rw [hTarget, hTarget]
    exact fun h => congrArg (Fin.castAdd 5) (hPos (hNative h))
  · simp only [Fin.addCases_left, Fin.addCases_right]
    exact fun h => (hSep _ _ h.symm).elim
  · simp only [Fin.addCases_left, Fin.addCases_right]
    exact fun h => (hSep _ _ h).elim
  · simp only [Fin.addCases_right]
    exact fun h => congrArg (Fin.natAdd 8) (hSource h)

/-- Initialize coordinate state, the coefficient oracle, the entry generator and the loop output. -/
noncomputable def directFinalSummaryInitCode {r d : ℕ}
    (native : Fin (directFinalSummaryOracleRegisters d + 194) → Fin r)
    (header : Fin 7 → Fin r) (decoder : Fin 144 → Fin r) (fold : Fin 64 → Fin r)
    (jStar : ℕ) (coordinate : Code Basis.standard r) : Code Basis.standard r :=
  .seq coordinate <| .seq
    (directFinalOracleSetupCode d (directFinalSummaryOracleBank native) header fold jStar) <| .seq
    (directFinalGeneratorSetupCode header decoder (directFinalSummaryGeneratorBank native)
      (directFinalSummaryStackReg native) jStar d)
    (directFinalSummaryPlacementCode header (directFinalSummaryOutputBank native) jStar d)

/-- Setup preserves the prepared coordinate state and freezes the oracle, generator,
interpreter stack, and the output dimensions in their loop registers. -/
structure DirectFinalSummaryInitAt {r d W J jStar H stride : ℕ}
    (native : Fin (directFinalSummaryOracleRegisters d + 194) → Fin r)
    (query : Bits (targetLength J jStar (d + 1))) (coordinateReady : Data 87 → Prop)
    (x y : Data r) : Prop where
  coordinate : coordinateReady (y.comap (directFinalSummaryPrepareBank native))
  selector : DirectSelectorReady d J jStar H stride x.mem
    (y.comap (directFinalSummaryOracleBank native ∘ directFinalProviderBank _))
  width : (y.comap (directFinalSummaryOracleBank native)).regs (directFinalProviderRegs d).width =
    lagrangeWidth (J - d * jStar)
  cap : (y.comap (directFinalSummaryOracleBank native)).regs (directFinalProviderRegs d).cap =
    lagrangeQueryCap (J - d * jStar)
  query : DirectFinalQueryReady W (directFinalProviderRegs d) query
    (y.comap (directFinalSummaryOracleBank native))
  generator : DirectTreeEntryInput (J - d * jStar) jStar
    (x.regs (directFinalSummaryGeneratorBank native 2)) (x.regs (directFinalSummaryGeneratorBank native 3))
    (leafTerminalSummaryWorkspace H J jStar d stride).preorder
    (leafTerminalSummaryWorkspace H J jStar d stride).moduli
    (directFinalGeneratorWorkspace H J jStar d stride) (y.comap (directFinalSummaryGeneratorBank native))
  stack : y.regs (directFinalSummaryStackReg native) = (leafTerminalSummaryWorkspace H J jStar d stride).stack
  base : y.regs (directFinalSummaryOutputBank native 0) = H + 8 * stride
  terminals : y.regs (directFinalSummaryOutputBank native 1) = truncationBlocks (J - d * jStar) jStar
  coordinates : y.regs (directFinalSummaryOutputBank native 2) = leafTerminalCoordinateCount jStar (alphabetBits jStar d)
  degree : y.regs (directFinalSummaryOutputBank native 3) = stageFieldDegree jStar
  mem : y.mem = x.mem
  registers : ∀ k, (∀ i, native i ≠ k) → y.regs k = x.regs k

private theorem comap_eq_of_frame {r s : ℕ} {x y : Data r} (bank : Fin s → Fin r)
    (hMem : y.mem = x.mem) (hRegs : ∀ k, y.regs (bank k) = x.regs (bank k)) :
    y.comap bank = x.comap bank := by
  apply Data.ext
  · exact funext hRegs
  · exact hMem

set_option maxHeartbeats 1000000 in
/-- The four setup stages share the immutable prepared component and packed query.
Their disjoint register banks allow each stage's postcondition to survive the remaining setup. -/
theorem direct_final_summary_init_execBounded
    {r W L J jStar H d stride time : ℕ}
    (native : Fin (directFinalSummaryOracleRegisters d + 194) → Fin r)
    (header : Fin 7 → Fin r) (decoder : Fin 144 → Fin r) (fold : Fin 64 → Fin r)
    (hNative : native.Injective)
    (hHeaderSep : ∀ i k, header i ≠ native k) (hDecoderSep : ∀ i k, decoder i ≠ native k)
    (hFoldSep : ∀ i k, fold i ≠ native k)
    (hGeneratorBank : (directFinalGeneratorSetupBank header decoder
      (directFinalSummaryGeneratorBank native) (directFinalSummaryStackReg native)).Injective)
    (query : Bits (targetLength J jStar (d + 1))) {x : Data r}
    (coordinate : Code Basis.standard r) (coordinateReady : Data 87 → Prop)
    (hCoordinate : ∃ y, ExecBounded W L coordinate x y time ∧
      coordinateReady (y.comap (directFinalSummaryPrepareBank native)) ∧ y.mem = x.mem ∧
      (∀ k, (∀ i, directFinalSummaryPrepareBank native i ≠ k) → y.regs k = x.regs k))
    (hHeader : LeafPreparationHeaderAt header J jStar H stride x)
    (hModulus : x.regs (header 1) = stageModulus jStar)
    (hRow : PrepComponentRowRegisters H J jStar (d + 1) d (x.comap decoder))
    (hQueryBase : x.regs (fold 27) = 3) (hQueryLength : x.regs (fold 11) = targetLength J jStar (d + 1))
    (hPacked : Block.HoldsList 3 (pack W query) x.mem)
    (hStage : (d + 1) * jStar ≤ J)
    (hJ : Fits W J) (hPower : Fits W (2 ^ (J + 1))) (hSquare : Fits W (4 * (J + 1) ^ 2 + 32))
    (hPreorder : Fits W (prepComponentCandidateBase H J jStar (d + 1) d + 1))
    (hStackEnd : Fits W (H + 13 * stride)) (hSpan : 0 < stride)
    (hCount : Fits W (truncationBlocks (J - d * jStar) jStar))
    (hCoordinates : Fits W (leafTerminalCoordinateCount jStar (alphabetBits jStar d))) :
    ∃ y, ExecBounded W L (directFinalSummaryInitCode native header decoder fold jStar coordinate) x y (time + 43) ∧
      DirectFinalSummaryInitAt (W := W) (H := H) (stride := stride) native query coordinateReady x y := by
  let s := directFinalSummaryOracleRegisters d
  let bank := directFinalSummaryCallbackBank native
  let entry := directFinalSummaryEntryBank native
  let oracle := directFinalSummaryOracleBank native
  let gen := directFinalSummaryGeneratorBank native
  let stack := directFinalSummaryStackReg native
  let prep := directFinalSummaryPrepareBank native
  let out := directFinalSummaryOutputBank native
  have hBanks : bank.Injective := hNative.comp (summary_words_bank_injective (s + 184))
  have hEntry : entry.Injective := hBanks.comp (Fin.castAdd_injective _ _)
  have hInterp : (directSelectorUnitInterpreterBank s).Injective := by
    intro i k h
    exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))
  have hOracle : oracle.Injective := hEntry.comp (hInterp.comp (entry_oracle_bank_injective s))
  have hGen : gen.Injective := hEntry.comp (Fin.castLE_injective _)
  have hOut : out.Injective := hNative.comp (Fin.castLE_injective _)
  have hStack (i : Fin 64) : stack ≠ gen i := by
    intro h
    have hv := congrArg Fin.val (hEntry h)
    change 2 + 64 = i.val at hv
    have := i.isLt
    omega
  have hPrepEntry (i : Fin 87) (k : Fin (s + 96)) : prep i ≠ entry k := by
    intro h
    have hv := congrArg Fin.val (hBanks h)
    change (s + 96) + i.val = k.val at hv
    have := k.isLt
    omega
  have hOutBank (i : Fin 4) (k : Fin (s + 184)) : out i ≠ bank k := by
    intro h
    have hv := congrArg Fin.val (hNative h)
    change i.val = k.val + 10 at hv
    have := i.isLt
    omega
  have hTarget (i : Fin 8) : ∃ k, directFinalGeneratorSetupTargets gen stack i = entry k := by
    fin_cases i <;> exact ⟨_, rfl⟩
  have hGenOracle (i : Fin 8) (k : Fin s) : directFinalGeneratorSetupTargets gen stack i ≠ oracle k := by
    have hd (j : Fin 64) : gen j ≠ oracle k := by
      intro h
      have hv := congrArg Fin.val (hEntry h)
      change j.val = (32 + k.val) + 64 at hv
      have := j.isLt
      omega
    have hs : stack ≠ oracle k := by
      intro h
      have hv := congrArg Fin.val (hEntry h)
      change 2 + 64 = (32 + k.val) + 64 at hv
      omega
    fin_cases i <;> first | exact hd _ | exact hs
  obtain ⟨a, ha, haReady, haMem, haKeep⟩ := hCoordinate
  have haHead (i : Fin 7) : a.regs (header i) = x.regs (header i) :=
    haKeep _ (fun k => (hHeaderSep i _).symm)
  have haFold (i : Fin 64) : a.regs (fold i) = x.regs (fold i) :=
    haKeep _ (fun k => (hFoldSep i _).symm)
  have haDecoder (i : Fin 144) : a.regs (decoder i) = x.regs (decoder i) :=
    haKeep _ (fun k => (hDecoderSep i _).symm)
  have haGen (i : Fin 64) : a.regs (gen i) = x.regs (gen i) :=
    haKeep _ (fun k => hPrepEntry k _)
  have haHeader := LeafPreparationHeaderAt.frame hHeader (fun i _ => haHead i)
  obtain ⟨b, hb, hbSelector, hbWidth, hbCap, hbQuery, hbMem, hbKeep⟩ :=
    direct_final_oracle_setup_execBounded (W := W) (L := L) oracle header fold hOracle
      (fun i k => hHeaderSep i _) (fun i k => hFoldSep i _) query haHeader
      ((haHead 1).trans hModulus) ((haFold 27).trans hQueryBase) ((haFold 11).trans hQueryLength)
      (haMem.symm ▸ hPacked) ((Nat.mul_le_mul_right _ (Nat.le_succ d)).trans hStage) hPower hSquare
  have hbHead (i : Fin 7) : b.regs (header i) = a.regs (header i) :=
    hbKeep _ (fun k => (hHeaderSep i _).symm)
  have hbDecoder (i : Fin 144) : b.regs (decoder i) = x.regs (decoder i) :=
    (hbKeep _ (fun k => (hDecoderSep i _).symm)).trans (haDecoder i)
  have hbGen (i : Fin 64) : b.regs (gen i) = x.regs (gen i) := by
    apply Eq.trans (hbKeep _ ?_) (haGen i)
    intro k h
    have hv := congrArg Fin.val (hEntry h)
    change (32 + k.val) + 64 = i.val at hv
    have := i.isLt
    omega
  have hbHeader := LeafPreparationHeaderAt.frame haHeader (fun i _ => hbHead i)
  have hbToX := hbMem.trans haMem
  have hbRow : PrepComponentRowRegisters H J jStar (d + 1) d (b.comap decoder) :=
    (comap_eq_of_frame decoder hbToX hbDecoder).symm ▸ hRow
  obtain ⟨c, hc, hcGen, hcStack, hcMem, hcKeep⟩ :=
    direct_final_generator_setup_execBounded header decoder gen stack hGeneratorBank hGen hStack
      hbHeader hbRow hStage hJ hPreorder hStackEnd hSpan
  have hcHead (i : Fin 7) : c.regs (header i) = b.regs (header i) := by
    apply hcKeep
    intro k
    obtain ⟨j, hj⟩ := hTarget k
    rw [hj]
    exact (hHeaderSep i _).symm
  have hcHeader := LeafPreparationHeaderAt.frame hbHeader (fun i _ => hcHead i)
  obtain ⟨y, hy, hyBase, hyCount, hyCoords, hyDegree, hyMem, hyKeep⟩ :=
    direct_final_summary_placement_execBounded (W := W) (L := L) header out hOut
      (fun i k => hHeaderSep i _) hcHeader hStage hJ (hStackEnd.of_le (by omega)) hCount hCoordinates
  have hyBank (i : Fin (s + 184)) : y.regs (bank i) = c.regs (bank i) :=
    hyKeep _ (fun k => hOutBank k i)
  have hyOracle (i : Fin s) : y.regs (oracle i) = b.regs (oracle i) :=
    (hyBank _).trans (hcKeep _ (fun k => hGenOracle k i))
  have hyPrep (i : Fin 87) : y.regs (prep i) = a.regs (prep i) := by
    refine (hyBank _).trans ((hcKeep _ ?_).trans (hbKeep _ (fun k => (hPrepEntry i _).symm)))
    intro k
    obtain ⟨j, hj⟩ := hTarget k
    rw [hj]
    exact (hPrepEntry i j).symm
  have hyOracleEq := comap_eq_of_frame oracle (hyMem.trans hcMem) hyOracle
  have hyProviderEq := comap_eq_of_frame (oracle ∘ directFinalProviderBank (recursiveSelectorRegisters 7 d))
    (hyMem.trans hcMem) (fun i => hyOracle _)
  have hyGenEq := comap_eq_of_frame gen hyMem (fun i => hyBank _)
  have hyPrepEq := comap_eq_of_frame prep ((hyMem.trans hcMem).trans hbMem) hyPrep
  refine ⟨y, ha.seq (hb.seq (hc.seq hy)), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hyBase, hyCount,
    hyCoords, hyDegree, (hyMem.trans hcMem).trans hbToX, ?_⟩⟩
  · exact hyPrepEq.symm ▸ haReady
  · rw [← haMem, hyProviderEq]
    exact hbSelector
  · rw [hyOracleEq]
    exact hbWidth
  · rw [hyOracleEq]
    exact hbCap
  · rw [hyOracleEq]
    exact hbQuery
  · rw [hyGenEq, ← hbGen 2, ← hbGen 3]
    exact hcGen
  · exact (hyBank _).trans hcStack
  · intro k hk
    refine (hyKeep _ (fun i => hk _)).trans ((hcKeep _ ?_).trans
      ((hbKeep _ (fun i => hk _)).trans (haKeep _ (fun i => hk _))))
    intro i
    obtain ⟨j, hj⟩ := hTarget i
    rw [hj]
    exact hk _

end DesignPIR.Lib.RTreeTime
