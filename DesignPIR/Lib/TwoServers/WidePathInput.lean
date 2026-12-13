import DesignPIR.Lib.TwoServers.PackedPairInput
import DesignPIR.Lib.Summaries.ReadPath
import DesignPIR.Lib.SummariesAlt.EmitPathGeometry
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! # Set up the shared path decoder inside the wider server bank -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM Summaries

/-- The verified two-server code retains its low 64 slots. The largest reused
decoder bank takes slots 64 through 158. -/
def twoServerBank : Fin 64 → Fin 160 := Fin.castLE (by decide)

theorem twoServerBank_inj : Function.Injective twoServerBank := by
  intro i j h
  exact Fin.ext (congrArg (fun k : Fin 160 => k.val) h)

def twoPathBank : Fin 95 → Fin 160 :=
  fun i => ⟨64 + i.val, by have := i.isLt; omega⟩

theorem twoPathBank_inj : Function.Injective twoPathBank := by
  intro i j h
  apply Fin.ext
  have e := congrArg Fin.val h
  change 64 + i.val = 64 + j.val at e
  omega

/-- Keep the candidate packed word below the preorder workspace. -/
def twoPathRoot (H : ℕ) : ℕ := H + 1

/-- A uniform upper bound at the top-stage node width encloses the preorder workspace. -/
def twoPathStack (H J jStar : ℕ) : ℕ :=
  twoPathRoot H + (9 + 5 * J) * truncationBlocks J jStar

def twoPathEnd (H J jStar : ℕ) : ℕ :=
  twoPathStack H J jStar + 3 * pathDecodeTaskCount (J - jStar)

theorem twoPathRoot_workspace_le_stack {H J jStar : ℕ} (hj : jStar ≤ J) :
    twoPathRoot H + nodeWorkspaceWords jStar (J - jStar) ≤ twoPathStack H J jStar := by
  unfold twoPathStack
  apply Nat.add_le_add_left
  rcases eq_or_lt_of_le hj with he | he
  · subst J
    simp [nodeWorkspaceWords]
  · exact (nodeWorkspaceWords_le jStar (J - jStar)).trans (by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (by omega))

/-- Fill the six parser inputs. Candidate, workspace and pending-node stack do
not overlap. Registers below 64 retain the outer callback metadata. -/
def twoPathArgsCode (jStar : ℕ) : Code Basis.standard 160 :=
  .seq (.op (.const 151 jStar)) <|
  .seq (.op (Op.bin .sub 152 11 151)) <|
  .seq (.op (.copy 153 20)) <|
  .seq (.op (.const 154 0)) <|
  .seq (.op (Op.bin .add 155 20 5)) <|
  .seq (.op (.const 64 5)) <|
  .seq (.op (Op.bin .mul 64 64 11)) <|
  .seq (.op (.const 65 9)) <|
  .seq (.op (Op.bin .add 64 65 64)) <|
  .seq (.op (Op.bin .mul 64 64 14)) (.op (Op.bin .add 150 155 64))

set_option maxHeartbeats 650000 in
theorem twoPathArgsCode_exec {W H J jStar : ℕ} {x : Data 160}
    (hj : jStar ≤ J) (hEnd : Fits W (twoPathEnd H J jStar))
    (hH : x.regs 20 = H) (hJ : x.regs 11 = J)
    (hOne : x.regs 5 = 1) (hD : x.regs 14 = truncationBlocks J jStar) :
    ∃ y, Exec W (twoPathArgsCode jStar) x y 11 ∧
      y.regs (twoPathBank 86) = twoPathStack H J jStar ∧
      y.regs (twoPathBank 87) = jStar ∧ y.regs (twoPathBank 88) = J - jStar ∧
      y.regs (twoPathBank 89) = H ∧ y.regs (twoPathBank 90) = 0 ∧
      y.regs (twoPathBank 91) = twoPathRoot H ∧
      y.mem = x.mem ∧ ∀ r : Fin 160, r.val < 64 → y.regs r = x.regs r := by
  let d := truncationBlocks J jStar
  have hd : 0 < d := Nat.two_pow_pos _
  have hU : (9 + 5 * J) * d ≤ twoPathEnd H J jStar := by
    unfold twoPathEnd twoPathStack
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hc : 9 + 5 * J ≤ (9 + 5 * J) * d := Nat.le_mul_of_pos_right _ hd
  have hCoeff := hEnd.of_le (hc.trans hU)
  have hJfit := hCoeff.of_le (show J ≤ 9 + 5 * J by omega)
  have hjfit := hJfit.of_le hj
  have hdFit := hJfit.of_le (Nat.sub_le J jStar)
  have hzero : Fits W 0 := Nat.two_pow_pos _
  have h5 := hCoeff.of_le (show 5 ≤ 9 + 5 * J by omega)
  have h9 := hCoeff.of_le (show 9 ≤ 9 + 5 * J by omega)
  have hm := hCoeff.of_le (Nat.le_add_left (5 * J) 9)
  have hr : Fits W (H + 1) := hEnd.of_le <| (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hs : Fits W (H + 1 + (9 + 5 * J) * d) := hEnd.of_le (Nat.le_add_right _ _)
  have hProd : Fits W ((9 + 5 * J) * truncationBlocks J jStar) := hEnd.of_le hU
  unfold twoPathArgsCode
  wram_exec [hH, hJ, hOne, hD, hj, hjfit, hdFit, hzero, h5, h9, hm, hCoeff, hProd, hr, hs]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro r h
  have hn (i : Fin 160) (hi : 64 ≤ i.val) : r ≠ i := by rintro rfl; omega
  simp [hn 64 (by decide), hn 65 (by decide), hn 150 (by decide), hn 151 (by decide),
    hn 152 (by decide), hn 153 (by decide), hn 154 (by decide), hn 155 (by decide)]

/-- The packed source is precisely one logical path word. All reads of its fields
remain below the parser's separate workspace and stack. -/
theorem twoPathInput_of_args {W L H J jStar word : ℕ} {x : Data 160}
    (hj : jStar ≤ J) (hfield : 2 * J + 2 < W) (hposition : lagrangeWidth J < W)
    (hFit : Fits W (twoPathEnd H J jStar)) (hL : twoPathEnd H J jStar ≤ L)
    (hpath : pathCodeLength J jStar ≤ W) (hpathFit : Fits W (pathCodeLength J jStar))
    (hword : Fits W word) (hmem : x.mem H = word)
    (h86 : x.regs (twoPathBank 86) = twoPathStack H J jStar)
    (h87 : x.regs (twoPathBank 87) = jStar) (h88 : x.regs (twoPathBank 88) = J - jStar)
    (h89 : x.regs (twoPathBank 89) = H) (h90 : x.regs (twoPathBank 90) = 0)
    (h91 : x.regs (twoPathBank 91) = twoPathRoot H) :
    ReadPathInput W L jStar (J - jStar) (x.comap twoPathBank) := by
  have hW : 0 < W := by omega
  have hRoot : twoPathRoot H + nodeWorkspaceWords jStar (J - jStar) ≤ twoPathStack H J jStar :=
    twoPathRoot_workspace_le_stack hj
  have hStack : twoPathStack H J jStar ≤ twoPathEnd H J jStar := Nat.le_add_right _ _
  have hWorkFit : Fits W (twoPathRoot H + nodeWorkspaceWords jStar (J - jStar)) :=
    hFit.of_le (hRoot.trans hStack)
  have hH : H < twoPathRoot H := Nat.lt_succ_self _
  have hHm : H ≤ twoPathEnd H J jStar :=
    hH.le.trans ((Nat.le_add_right _ _).trans (hRoot.trans hStack))
  have hHlt : H < L := (hH.trans_le ((Nat.le_add_right _ _).trans (hRoot.trans hStack))).trans_le hL
  have hShift (i : ℕ) (hi : i < traceCodeLength jStar (J - jStar)) :
      x.regs (twoPathBank 89) + (x.regs (twoPathBank 90) + i) / W = H := by
    rw [h89, h90, zero_add, Nat.div_eq_of_lt (hi.trans_le hpath), Nat.add_zero]
  refine ⟨h87, h88, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [Nat.add_sub_of_le hj]
  · rwa [Nat.add_sub_of_le hj]
  · change Fits W (x.regs (twoPathBank 90) + traceCodeLength jStar (J - jStar))
    simpa only [h90, zero_add, pathCodeLength] using hpathFit
  · change Fits W (x.regs (twoPathBank 91) + nodeWorkspaceWords jStar (J - jStar))
    rwa [h91]
  · change Fits W (x.regs (twoPathBank 86) + 3 * pathDecodeTaskCount (J - jStar))
    rwa [h86]
  · change x.regs (twoPathBank 91) + nodeWorkspaceWords jStar (J - jStar) ≤ L
    rw [h91]
    exact hRoot.trans (hStack.trans hL)
  · change x.regs (twoPathBank 86) + 3 * pathDecodeTaskCount (J - jStar) ≤ L
    rwa [h86]
  · left
    change x.regs (twoPathBank 91) + nodeWorkspaceWords jStar (J - jStar) ≤ x.regs (twoPathBank 86)
    rwa [h91, h86]
  · intro i hi
    let addr := x.regs (twoPathBank 89) + (x.regs (twoPathBank 90) + i) / W
    change Fits W addr ∧ Fits W (x.mem addr) ∧ addr < L
    dsimp only [addr]
    rw [hShift i hi]
    exact ⟨hFit.of_le hHm, (show Fits W (x.mem H) by rwa [hmem]), hHlt⟩
  · intro i hi
    left
    change x.regs (twoPathBank 89) + (x.regs (twoPathBank 90) + i) / W < x.regs (twoPathBank 91)
    rwa [hShift i hi, h91]
  · intro i hi
    left
    change x.regs (twoPathBank 89) + (x.regs (twoPathBank 90) + i) / W < x.regs (twoPathBank 86)
    rw [hShift i hi, h86]
    exact hH.trans_le ((Nat.le_add_right _ _).trans hRoot)

end DesignPIR.Lib.TwoServers
