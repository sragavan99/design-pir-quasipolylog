import DesignPIR.Lib.TwoClient.TableLengths
import DesignPIR.Lib.TwoBuild.Client
import DesignPIR.Lib.RamKit.Word
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! The seed, query and answer lengths depend on the initial tower stage alone. -/

namespace DesignPIR.Lib.TwoClient

open Cslib.WordRAM DesignPIR.WordRAM

/-- The length of a query and of the seed at a given stage. -/
def queryLength (j : ℕ) : ℕ := tableLength (lagrangeWidth j) (lagrangeQueryCap j)

/-- The length of either answer at a given stage. -/
def answerLength (j : ℕ) : ℕ := tableLength (lagrangeWidth j) j

theorem query_length_eq_card (j : ℕ) :
    queryLength j = Fintype.card (TwoBuild.QueryCoord j) :=
  (card_table_coordinate _ _).symm

theorem answer_length_eq_card (j : ℕ) :
    answerLength j = Fintype.card (TwoBuild.AnswerCoord j) :=
  (card_table_coordinate _ _).symm

/-- The client output sizes do not involve the truncation stage. -/
theorem client_lengths_direct (n : ℕ) :
    clientLengths (TwoBuild.directScheme n) =
      [queryLength (firstTreeStage n), queryLength (firstTreeStage n),
       queryLength (firstTreeStage n), answerLength (firstTreeStage n),
       answerLength (firstTreeStage n)] := by
  rw [query_length_eq_card, answer_length_eq_card]
  rfl

private def stageBank : Fin 8 → Fin 16 := Fin.castLE (by decide)
private def queryBank : Fin 8 → Fin 16 := ![2, 8, 10, 3, 4, 5, 6, 7]
private def answerBank : Fin 8 → Fin 16 := ![2, 8, 11, 3, 4, 5, 6, 7]

private theorem stage_bank_injective : Function.Injective stageBank :=
  Fin.castLE_injective _

private theorem query_bank_injective : Function.Injective queryBank := by decide
private theorem answer_bank_injective : Function.Injective answerBank := by decide

private def queryCapCode : Code Basis.standard 16 :=
  .seq (.op (.const 9 1)) <|
  .seq (.op (.bin .sub 8 1 9)) <|
  .seq (.op (.bin .mul 8 1 8)) <|
  .seq (.op (.const 9 2)) <|
  .seq (.op (.bin .div 8 8 9)) <|
  .seq (.op (.const 9 1)) (.op (.bin .add 8 8 9))

private theorem query_cap_le (j : ℕ) : lagrangeQueryCap j ≤ j * j + 2 := by
  rw [lagrangeQueryCap, Nat.choose_two_right]
  have h := (Nat.div_le_self (j * (j - 1)) 2).trans
    (Nat.mul_le_mul_left j (Nat.sub_le j 1))
  omega

private theorem query_cap_code_exec {W j : ℕ} (x : Data 16) (hj : x.regs 1 = j)
    (hf : Fits W (j * j + 2)) :
    ∃ y, Exec W queryCapCode x y 7 ∧ y.regs 8 = lagrangeQueryCap j ∧
      y.mem = x.mem ∧ y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧ y.regs 2 = x.regs 2 := by
  have hf1 : Fits W 1 := (show 1 ≤ j * j + 2 by omega).trans_lt hf
  have hf2 : Fits W 2 := (show 2 ≤ j * j + 2 by omega).trans_lt hf
  have hsub : Fits W (j - 1) := by
    cases j with
    | zero => exact (show 0 ≤ 2 by decide).trans_lt hf2
    | succ j =>
      apply Nat.lt_of_le_of_lt _ hf
      rw [Nat.succ_sub_one, Nat.succ_mul]
      omega
  have hmul : Fits W (j * (j - 1)) :=
    ((Nat.mul_le_mul_left j (Nat.sub_le j 1)).trans (Nat.le_add_right _ _)).trans_lt hf
  have hdiv : Fits W (j * (j - 1) / 2) := (Nat.div_le_self _ _).trans_lt hmul
  have hcap : Fits W (j * (j - 1) / 2 + 1) := by
    rw [add_comm, ← Nat.choose_two_right]
    exact (query_cap_le j).trans_lt hf
  unfold queryCapCode
  wram_exec [hf1, hf2, hsub, hmul, hdiv, hcap, hj]
  wram_simp [hj, lagrangeQueryCap, Nat.choose_two_right, add_comm]

/-- The two capped dictionary counts from the database length in register 0. Registers 1
and 2 return the initial stage and its width. Registers 10 and 11 return query and answer
lengths. The routine performs no memory writes. -/
def clientSizesCode : Code Basis.standard 16 :=
  .seq (stageCode.rename stageBank) <|
  .seq queryCapCode <|
  .seq (tableLengthCode.rename queryBank) <|
  .seq (.op (.copy 8 1)) (tableLengthCode.rename answerBank)

/-- The common word bound for the stage search and all intermediate length products. -/
def clientSizesWordBound (n : ℕ) : ℕ :=
  let j := firstTreeStage n
  max (2 * n) (max (j * j + 2) (2 * (lagrangeWidth j + 1) * (queryLength j + answerLength j)))

/-- The exact allowance used for each invocation of the size computation. -/
def clientSizesSteps (n : ℕ) : ℕ :=
  stageSteps n + 9 * (lagrangeQueryCap (firstTreeStage n) + firstTreeStage n) + 24

theorem client_sizes_code_exec {W n : ℕ} (x : Data 16) (hn : 2 ≤ n) (hinput : x.regs 0 = n)
    (hfit : Fits W (clientSizesWordBound n)) :
    ∃ y, ExecWithin W clientSizesCode x y (clientSizesSteps n) ∧ y.mem = x.mem ∧
      y.regs 0 = n ∧ y.regs 1 = firstTreeStage n ∧ y.regs 2 = lagrangeWidth (firstTreeStage n) ∧
      y.regs 10 = queryLength (firstTreeStage n) ∧ y.regs 11 = answerLength (firstTreeStage n) := by
  let j := firstTreeStage n
  let w := lagrangeWidth j
  let k := lagrangeQueryCap j
  have hfstage : Fits W (2 * n) := (le_max_left _ _).trans_lt hfit
  have hfcap : Fits W (j * j + 2) :=
    ((le_max_left _ _).trans (le_max_right (2 * n) _)).trans_lt hfit
  have hfboth : Fits W (2 * (w + 1) * (queryLength j + answerLength j)) :=
    ((le_max_right _ _).trans (le_max_right (2 * n) _)).trans_lt hfit
  have hfk : Fits W k := (query_cap_le j).trans_lt hfcap
  have hfj : Fits W j := by
    have hle : ∀ a : ℕ, a ≤ a * a + 2
      | 0 => by decide
      | a + 1 => by rw [Nat.succ_mul]; omega
    exact (hle j).trans_lt hfcap
  have hfQ : Fits W (2 * (w + 1) * tableLength w k) := by
    exact (Nat.mul_le_mul_left _ (Nat.le_add_right (queryLength j) (answerLength j))).trans_lt hfboth
  have hfA : Fits W (2 * (w + 1) * tableLength w j) := by
    exact (Nat.mul_le_mul_left _ (Nat.le_add_left (answerLength j) (queryLength j))).trans_lt hfboth
  have h1run := stage_code_exec (x.comap stageBank) hn hinput hfstage
  obtain ⟨x1, h1, ⟨hm1, h01, hj1, hw1⟩, _⟩ := ExecWithin.rename_post stage_bank_injective h1run
  change x1.regs 0 = n at h01
  change x1.regs 1 = j at hj1
  change x1.regs 2 = w at hw1
  obtain ⟨x2, h2, hk2, hm2, h02, hj2, hw2⟩ := query_cap_code_exec x1 hj1 hfcap
  have h3run := table_length_code_exec (x2.comap queryBank) (hw2.trans hw1) hk2 hfk hfQ
  obtain ⟨x3, h3, ⟨hm3, hw3, _, hQ3⟩, hframe3⟩ := ExecWithin.rename_post query_bank_injective h3run
  change x3.regs 2 = w at hw3
  change x3.regs 10 = queryLength j at hQ3
  have h03 : x3.regs 0 = n := (hframe3 0 (by decide)).trans (h02.trans h01)
  have hj3 : x3.regs 1 = j := (hframe3 1 (by decide)).trans (hj2.trans hj1)
  let x4 := x3.set 8 (x3.regs 1)
  have h4 : Exec (B := Basis.standard) W (.op (.copy 8 1)) x3 x4 1 := Exec.copy
  have hw4 : (x4.comap answerBank).regs 0 = w := by
    change x4.regs 2 = w
    simp [x4, Data.set, hw3]
  have hj4 : (x4.comap answerBank).regs 1 = j := by
    change x4.regs 8 = j
    simp [x4, Data.set, hj3]
  have h5run := table_length_code_exec (x4.comap answerBank) hw4 hj4 hfj hfA
  obtain ⟨x5, h5, ⟨hm5, hw5, _, hA5⟩, hframe5⟩ := ExecWithin.rename_post answer_bank_injective h5run
  change x5.regs 2 = w at hw5
  change x5.regs 11 = answerLength j at hA5
  refine ⟨x5, ?_, ?_, ?_, ?_, hw5, ?_, hA5⟩
  · exact (h1.seq (h2.within.seq (h3.seq (h4.within.seq h5)))).mono
      (by simp only [clientSizesSteps, j]; omega)
  · exact hm5.trans (hm3.trans (hm2.trans hm1))
  · rw [hframe5 0 (by decide)]
    simp [x4, Data.set, h03]
  · rw [hframe5 1 (by decide)]
    simp [x4, Data.set, hj3, j]
  · rw [hframe5 10 (by decide)]
    simp [x4, Data.set, hQ3, j]

end DesignPIR.Lib.TwoClient
