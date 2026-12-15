import DesignPIR.Lib.RTreeTime.DirectFinalProvider
import DesignPIR.Lib.RTreeTime.DirectFinalQuerySetup

/-! Initialize the final TREE oracle from the prepared selector header and packed input. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit Summaries SummariesAlt TreeBuild TreeMain TreeServers

set_option autoImplicit false

private def directFinalOracleNumbersCode (jStar level : ℕ) : Code Basis.standard 5 :=
  .seq (.op (.const 0 (level * jStar))) <|
  .seq (.op (.bin .sub 0 4 0)) <|
  .seq (.op (.const 1 1)) <|
  .seq (.op (.bin .add 2 0 1)) <|
  .seq (.op (.bin .shiftLeft 2 1 2)) <|
  .seq (.op (.bin .sub 2 2 1)) <|
  .seq (.op (.bin .sub 3 0 1)) <|
  .seq (.op (.bin .mul 3 0 3)) <|
  .seq (.op (.const 0 2)) <|
  .seq (.op (.bin .div 3 3 0)) (.op (.bin .add 3 1 3))

private theorem direct_final_oracle_numbers_execBounded {W L J jStar level : ℕ} {x : Data 5}
    (hJ : x.regs 4 = J) (hStage : level * jStar ≤ J)
    (hPower : Fits W (2 ^ (J + 1))) (hSquare : Fits W (4 * (J + 1) ^ 2 + 32)) :
    ∃ y, ExecBounded W L (directFinalOracleNumbersCode jStar level) x y 11 ∧
      y.regs 2 = lagrangeWidth (J - level * jStar) ∧
      y.regs 3 = lagrangeQueryCap (J - level * jStar) ∧ y.mem = x.mem := by
  let j := J - level * jStar
  have hj : j ≤ J := Nat.sub_le ..
  have hLinear (k : ℕ) (hk : k ≤ J + 1) : Fits W k :=
    hPower.of_le (hk.trans Nat.lt_two_pow_self.le)
  have hShift : Fits W (2 ^ (j + 1)) :=
    hPower.of_le (Nat.pow_le_pow_right two_pos (Nat.succ_le_succ hj))
  have hWidth : Fits W (lagrangeWidth j) := hShift.of_le (Nat.sub_le ..)
  have hMul : j * (j - 1) ≤ (J + 1) ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) ((Nat.sub_le ..).trans (by omega))
  have hDiv : j * (j - 1) / 2 ≤ j * (j - 1) := Nat.div_le_self ..
  have hMulFit : Fits W (j * (j - 1)) := hSquare.of_le (hMul.trans (by omega))
  have hDivFit : Fits W (j * (j - 1) / 2) := hMulFit.of_le hDiv
  have hCapFit : Fits W (1 + j * (j - 1) / 2) :=
    hSquare.of_le ((Nat.add_le_add_left (hDiv.trans hMul) 1).trans (by omega))
  obtain ⟨y, hy, hPost⟩ : ∃ y, Exec W (directFinalOracleNumbersCode jStar level) x y 11 ∧
      y.regs 2 = lagrangeWidth j ∧ y.regs 3 = lagrangeQueryCap j ∧ y.mem = x.mem := by
    unfold directFinalOracleNumbersCode
    wram_exec (disch := first | assumption | apply hLinear; omega | apply hSquare.of_le; omega)
      [hJ, Nat.shiftLeft_eq, Nat.one_mul, j, lagrangeWidth]
    wram_simp [lagrangeWidth, lagrangeQueryCap, Nat.choose_two_right, j]
  have hReg : IsRegOnlyCode (directFinalOracleNumbersCode 0 0) := by decide
  exact ⟨y, ExecBounded.of_execWithin_regOnly hReg hy.within, hPost⟩

private abbrev directFinalOracleSize (d : ℕ) := recursiveSelectorRegisters 7 d + 29

private def directFinalOracleNumberSlots (d : ℕ) : Fin 4 → Fin (directFinalOracleSize d) :=
  let regs := directFinalProviderRegs d
  ![regs.guardBank 0, regs.guardBank 1, regs.width, regs.cap]

private def directFinalOracleNumbersBank {r d : ℕ} (oracle : Fin (directFinalOracleSize d) → Fin r)
    (header : Fin 7 → Fin r) : Fin 5 → Fin r :=
  fun i => Fin.addCases (m := 4) (n := 1) (motive := fun _ => Fin r)
    (oracle ∘ directFinalOracleNumberSlots d) (fun _ => header 0) i

private theorem direct_final_oracle_number_slots_val (d : ℕ) (i : Fin 4) :
    (directFinalOracleNumberSlots d i).val = recursiveSelectorRegisters 7 d +
      (![6, 7, 2, 3] : Fin 4 → ℕ) i := by
  fin_cases i <;> rfl

private theorem direct_final_oracle_numbers_bank_injective {r d : ℕ}
    {oracle : Fin (directFinalOracleSize d) → Fin r} {header : Fin 7 → Fin r}
    (hOracle : oracle.Injective) (hHeader : ∀ i k, header i ≠ oracle k) :
    (directFinalOracleNumbersBank oracle header).Injective := by
  intro a b
  refine Fin.addCases (m := 4) (n := 1)
    (motive := fun a => directFinalOracleNumbersBank oracle header a =
      directFinalOracleNumbersBank oracle header b → a = b) (fun i => ?_) (fun i => ?_) a <;>
    refine Fin.addCases (m := 4) (n := 1)
      (motive := fun b => directFinalOracleNumbersBank oracle header _ =
        directFinalOracleNumbersBank oracle header b → _ = b) (fun k => ?_) (fun k => ?_) b
  · simp only [directFinalOracleNumbersBank, Fin.addCases_left, Function.comp_apply]
    intro h
    have hVal := congrArg Fin.val (hOracle h)
    rw [direct_final_oracle_number_slots_val, direct_final_oracle_number_slots_val] at hVal
    have hOffsets : Function.Injective (![6, 7, 2, 3] : Fin 4 → ℕ) := by decide
    exact congrArg (Fin.castAdd 1) (hOffsets (Nat.add_left_cancel hVal))
  · simp only [directFinalOracleNumbersBank, Fin.addCases_left, Fin.addCases_right, Function.comp_apply]
    exact fun h => (hHeader _ _ h.symm).elim
  · simp only [directFinalOracleNumbersBank, Fin.addCases_left, Fin.addCases_right, Function.comp_apply]
    exact fun h => (hHeader _ _ h).elim
  · intro _
    exact congrArg (Fin.natAdd 4) (Subsingleton.elim i k)

private def directFinalOracleSources {r : ℕ} (header : Fin 7 → Fin r) (fold : Fin 64 → Fin r) :
    Fin 9 → Fin r :=
  fun i => Fin.addCases (m := 7) (n := 2) (motive := fun _ => Fin r) header ![fold 27, fold 11] i

private def directFinalOracleTargets (d : ℕ) : Fin 9 → Fin (directFinalOracleSize d) :=
  let native := recursiveSelectorProviderSlots 7 d
  let regs := directFinalProviderRegs d
  fun i => Fin.addCases (m := 7) (n := 2) (motive := fun _ => Fin (directFinalOracleSize d))
    (directFinalProviderBank _ ∘ native.global) ![regs.query, regs.length] i

private theorem direct_final_oracle_targets_injective (d : ℕ) :
    (directFinalOracleTargets d).Injective := by
  let p := recursiveSelectorRegisters 7 d
  let global := (recursiveSelectorProviderSlots 7 d).global
  have hGlobal := (recursiveSelectorProviderSlots 7 d).global_injective
  have hHigh (i : Fin 2) : (directFinalOracleTargets d (i.natAdd 7)).val = p + 4 + i.val := by
    fin_cases i <;> rfl
  intro a b
  refine Fin.addCases (m := 7) (n := 2)
    (motive := fun a => directFinalOracleTargets d a = directFinalOracleTargets d b → a = b)
    (fun i => ?_) (fun i => ?_) a <;>
    refine Fin.addCases (m := 7) (n := 2)
      (motive := fun b => directFinalOracleTargets d _ = directFinalOracleTargets d b → _ = b)
      (fun k => ?_) (fun k => ?_) b
  · intro h
    have hg : directFinalProviderBank p (global i) = directFinalProviderBank p (global k) := by
      simpa only [directFinalOracleTargets, Fin.addCases_left, Function.comp_apply] using h
    exact congrArg (Fin.castAdd 2) (hGlobal ((Fin.castAdd_injective p 29) hg))
  · intro h
    have hVal := congrArg Fin.val h
    rw [hHigh] at hVal
    simp only [directFinalOracleTargets, Fin.addCases_left, Function.comp_apply] at hVal
    change (global i).val = _ at hVal
    have := (global i).isLt
    omega
  · intro h
    have hVal := congrArg Fin.val h
    rw [hHigh] at hVal
    simp only [directFinalOracleTargets, Fin.addCases_left, Function.comp_apply] at hVal
    change _ = (global k).val at hVal
    have := (global k).isLt
    omega
  · intro h
    have hVal := congrArg Fin.val h
    rw [hHigh, hHigh] at hVal
    exact congrArg (Fin.natAdd 7) (Fin.ext (Nat.add_left_cancel hVal))

private theorem direct_final_oracle_targets_ne_numbers (d : ℕ) (i : Fin 9) (k : Fin 4) :
    directFinalOracleTargets d i ≠ directFinalOracleNumberSlots d k := by
  let p := recursiveSelectorRegisters 7 d
  intro h
  have hVal := congrArg Fin.val h
  rw [direct_final_oracle_number_slots_val] at hVal
  refine Fin.addCases (m := 7) (n := 2) (motive := fun i => (directFinalOracleTargets d i).val =
    p + (![6, 7, 2, 3] : Fin 4 → ℕ) k → False) (fun l => ?_) (fun l => ?_) i hVal
  · intro h
    simp only [directFinalOracleTargets, Fin.addCases_left, Function.comp_apply] at h
    change ((recursiveSelectorProviderSlots 7 d).global l).val = _ at h
    have := ((recursiveSelectorProviderSlots 7 d).global l).isLt
    omega
  · intro h
    have hExtra : (directFinalOracleTargets d (l.natAdd 7)).val = p + 4 + l.val := by
      fin_cases l <;> rfl
    rw [hExtra] at h
    have hSlot : (![6, 7, 2, 3] : Fin 4 → ℕ) k < 4 ∨ 6 ≤ (![6, 7, 2, 3] : Fin 4 → ℕ) k := by
      fin_cases k <;> decide
    have := l.isLt
    omega

/-- Bind the oracle to the prepared leaf and original input. The width and cap calculation
uses the oracle's guard scratch. The header and fold registers are read in place. -/
def directFinalOracleSetupCode {r : ℕ} (d : ℕ) (oracle : Fin (directFinalOracleSize d) → Fin r)
    (header : Fin 7 → Fin r) (fold : Fin 64 → Fin r) (jStar : ℕ) : Code Basis.standard r :=
  .seq ((directFinalOracleNumbersCode jStar d).rename (directFinalOracleNumbersBank oracle header))
    (copyBank (directFinalOracleSources header fold) (oracle ∘ directFinalOracleTargets d) (header 0))

/-- Install the seven-word selector header and the packed-query metadata, and derive the
dictionary width and cap at the current stage. Memory and registers outside the oracle are framed. -/
theorem direct_final_oracle_setup_execBounded {r W L J jStar d H stride : ℕ}
    (oracle : Fin (directFinalOracleSize d) → Fin r) (header : Fin 7 → Fin r) (fold : Fin 64 → Fin r)
    (hOracle : oracle.Injective) (hSeparateHeader : ∀ i k, header i ≠ oracle k)
    (hSeparateFold : ∀ i k, fold i ≠ oracle k)
    (query : Bits (targetLength J jStar (d + 1))) {x : Data r}
    (hHeader : LeafPreparationHeaderAt header J jStar H stride x)
    (hModulus : x.regs (header 1) = stageModulus jStar)
    (hQuery : x.regs (fold 27) = 3) (hLength : x.regs (fold 11) = targetLength J jStar (d + 1))
    (hPacked : Block.HoldsList 3 (pack W query) x.mem)
    (hStage : d * jStar ≤ J)
    (hPower : Fits W (2 ^ (J + 1))) (hSquare : Fits W (4 * (J + 1) ^ 2 + 32)) :
    let regs := directFinalProviderRegs d
    ∃ y, ExecBounded W L (directFinalOracleSetupCode d oracle header fold jStar) x y 21 ∧
      DirectSelectorReady d J jStar H stride x.mem (y.comap (oracle ∘ directFinalProviderBank _)) ∧
      (y.comap oracle).regs regs.width = lagrangeWidth (J - d * jStar) ∧
      (y.comap oracle).regs regs.cap = lagrangeQueryCap (J - d * jStar) ∧
      DirectFinalQueryReady W regs query (y.comap oracle) ∧
      y.mem = x.mem ∧ (∀ i, (∀ k, oracle k ≠ i) → y.regs i = x.regs i) := by
  dsimp only
  let bank := directFinalOracleNumbersBank oracle header
  have hIn : (x.comap bank).regs 4 = J := hHeader.initialStage
  obtain ⟨a, ha, ⟨haWidth, haCap, haMem⟩, _⟩ := execBounded_rename_post (L := L)
    (x := x) (direct_final_oracle_numbers_bank_injective hOracle hSeparateHeader)
    (direct_final_oracle_numbers_execBounded (x := x.comap bank) hIn hStage hPower hSquare)
  have haKeep (i : Fin r) (hi : ∀ k, oracle k ≠ i) : a.regs i = x.regs i := by
    apply ha.regs_eq
    apply Code.preserves_rename_of_forall
    intro k hk
    have h4 : k = 4 := by
      fin_cases k <;> first | rfl | exact (hi _ hk).elim
    subst k
    exact (show (directFinalOracleNumbersCode 0 0).Preserves 4 by decide)
  have hCopySeparate (i k : Fin 9) : directFinalOracleSources header fold i ≠
      oracle (directFinalOracleTargets d k) := by
    refine Fin.addCases (m := 7) (n := 2) (motive := fun i => directFinalOracleSources header fold i ≠
      oracle (directFinalOracleTargets d k)) (fun a => ?_) (fun b => ?_) i
    · simpa only [directFinalOracleSources, Fin.addCases_left] using hSeparateHeader a (directFinalOracleTargets d k)
    · fin_cases b
      · exact hSeparateFold 27 _
      · exact hSeparateFold 11 _
  obtain ⟨y, hy, hyMem, hyCopies, hyKeep⟩ := copyBank_execBounded (B := Basis.standard)
    (directFinalOracleSources header fold) (oracle ∘ directFinalOracleTargets d) (header 0)
    (hOracle.comp (direct_final_oracle_targets_injective d)) hCopySeparate W L a
  have hMem : y.mem = x.mem := hyMem.trans haMem
  have hWords (i : Fin 7) : x.regs (header i) = canonicalSelectorHeaderWords J jStar H stride H (H + stride) i := by
    fin_cases i
    · exact hHeader.initialStage
    · exact hModulus
    · exact hHeader.degree
    · exact hHeader.scratchBase
    · exact hHeader.sliceWidth
    · exact hHeader.componentBase
    · exact hHeader.stageModuliBase
  refine ⟨y, ha.seq hy, ⟨?_, fun addr _ => congrFun hMem addr⟩, ?_, ?_,
    ⟨?_, ?_, ?_⟩, hMem, ?_⟩
  · intro i
    have hCopy : y.regs (oracle (directFinalProviderBank _ ((recursiveSelectorProviderSlots 7 d).global i))) =
        a.regs (header i) := by
      simpa only [Function.comp_apply, directFinalOracleTargets, directFinalOracleSources, Fin.addCases_left]
        using hyCopies (i.castAdd 2)
    exact hCopy.trans ((haKeep _ (fun k => (hSeparateHeader i k).symm)).trans (hWords i))
  · exact (hyKeep _ (fun k => hOracle.ne (direct_final_oracle_targets_ne_numbers d k 2))).trans haWidth
  · exact (hyKeep _ (fun k => hOracle.ne (direct_final_oracle_targets_ne_numbers d k 3))).trans haCap
  · exact (hyCopies (Fin.natAdd 7 (0 : Fin 2))).trans
      ((haKeep _ (fun k => (hSeparateFold 27 k).symm)).trans hQuery)
  · exact (hyCopies (Fin.natAdd 7 (1 : Fin 2))).trans
      ((haKeep _ (fun k => (hSeparateFold 11 k).symm)).trans hLength)
  · exact hMem.symm ▸ hPacked
  · intro i hi
    exact (hyKeep i (fun k => hi _)).trans (haKeep i hi)

end DesignPIR.Lib.RTreeTime
