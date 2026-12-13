import DesignPIR.Lib.TreeServers.AnswerLeaf
import DesignPIR.Lib.TreeServers.PrepAssembly
import DesignPIR.Lib.TwoServers.Addresses

/-! Dispatch the verified leaf answer loop for both frozen server input layouts. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM TreeBuild RamKit TwoServers

/-- Select the leaf-specific answer loop using the server index from the input. -/
def answerTreeCode {t jStar r : ℕ} (bank : Fin 64 → Fin r) (mode : ServerSetupMode)
    (emit : Fin (t + 1) → Code Basis.standard r) : Code Basis.standard r :=
  dispatchLeafFromInitCode (bank 0) (bank 1) fun b =>
    answerLeafCodeInBank bank mode jStar (serverLeafLevel t b) (emit b)

/-- Time for dispatch and the selected leaf loop, including the final halt. -/
def answerTreeTime (n jStar t : ℕ) (b : Fin (t + 1)) (T : ℕ) : ℕ :=
  3 * b.val + 6 + answerLeafTime n jStar (serverLeafLevel t b) T + 1

/-- The packed query and server payload after the two frozen input header words. -/
def answerTreeInputTail {n s : ℕ} (mode : ServerSetupMode) (P : PreprocessedPIRScheme n s)
    (b : Fin s) (W : ℕ) (a : Bits n × Bits (P.qlen b)) : List ℕ :=
  pack W a.2 ++ match mode with
    | .online => pack W (P.prep b a.1)
    | .direct | .prep => pack W a.1

/-- Requirements on a single packed leaf emitter. It must preserve the fold state and the
original input at every scalar call. The sum equation fixes the answer semantics; the caller
can use the stored-read or the direct-probe decomposition of the same leaf answer. -/
structure AnswerTreeCall {r : ℕ} (bank : Fin 64 → Fin r) (mode : ServerSetupMode) (W L n jStar level T b : ℕ)
    (input output : List ℕ)
    (value : ℕ → Contribution (answerLeafLength n jStar level))
    (emit : Code Basis.standard r) : Prop where
  width : 0 < W
  stage : (level + 1) * jStar ≤ firstTreeStage n
  level_fits : ∀ i ≤ level, LevelFits W (firstTreeStage n) jStar i
  database_fit : Fits W (2 * n)
  server_fit : Fits W (max 2 b)
  input_fits : InputFits W (n :: b :: input)
  input_end : (n :: b :: input).length + 1 = answerLeafHeader mode W n jStar level
  count_fit : Fits W (answerLeafComponents n jStar level * answerLeafLength n jStar level)
  answer_fit : Fits W (answerLeafHeader mode W n jStar level + 1 +
    packedWordCount W (answerLeafLength n jStar level))
  answer_below : answerLeafHeader mode W n jStar level + 1 +
    packedWordCount W (answerLeafLength n jStar level) ≤ L
  callback : AnswerLeafCallbackInBank bank mode W L n jStar level T (n :: b :: input) value emit
  answer_eq : pack W (contributionPrefix value
      (answerLeafComponents n jStar level * answerLeafLength n jStar level)) = output

/-- A fitted callback yields the exact packed list and certifies every input, scratch and
output address touched by the compiled leaf program. -/
theorem answer_tree_code_exec {W L n jStar t T r : ℕ} (bank : Fin 64 → Fin r)
    (hbank : bank.Injective) (mode : ServerSetupMode)
    (emit : Fin (t + 1) → Code Basis.standard r) (b : Fin (t + 1))
    (input output : List ℕ) (hn : 2 ≤ n)
    (value : ℕ → Contribution (answerLeafLength n jStar (serverLeafLevel t b)))
    (call : AnswerTreeCall bank mode W L n jStar (serverLeafLevel t b) T b.val input output value (emit b)) :
    ∃ steps, ExecutesList W ((answerTreeCode (jStar := jStar) bank mode emit).program (bank answerLeafOutputReg))
        (.init (n :: b.val :: input)) output steps ∧
      steps ≤ answerTreeTime n jStar t b T ∧
      AddressesBelow W ((answerTreeCode (jStar := jStar) bank mode emit).program (bank answerLeafOutputReg))
        (n :: b.val :: input) L := by
  let level := serverLeafLevel t b
  let leaf := fun i => answerLeafCodeInBank bank mode jStar (serverLeafLevel t i) (emit i)
  let Q (y : Data r) := outputList y.mem (y.regs (bank answerLeafOutputReg)) = output ∧
    Fits W (y.regs (bank answerLeafOutputReg) + output.length)
  have hL : 2 < L := by
    have h := call.answer_below
    unfold answerLeafHeader serverPayloadEnd at h
    have hbase : 3 ≤ serverPayloadBase mode W (targetLength (firstTreeStage n) jStar (serverLeafLevel t b + 1)) := by
      cases mode <;> simp [serverPayloadBase]
    omega
  have hleaf : ∃ y, ExecBounded W L (leaf b) (.init (n :: b.val :: input)) y
      (answerLeafTime n jStar level T) ∧ Q y := by
    obtain ⟨y, he, houtput, hoFit⟩ := answer_leaf_in_bank_execBounded bank hbank mode
      (n :: b.val :: input) value (emit b) call.width hn call.database_fit call.stage call.level_fits
      rfl call.input_end call.count_fit call.answer_fit call.answer_below call.callback
    refine ⟨y, he, houtput.trans call.answer_eq, ?_⟩
    rw [← call.answer_eq, length_pack call.width]
    exact hoFit
  obtain ⟨y, ⟨steps, hsteps, he⟩, houtput, hfit⟩ :=
    dispatch_leaf_from_init_execBounded (bank 0) (bank 1) (fun h => (by decide : (0 : Fin 64) ≠ 1) (hbank h)) leaf b input call.server_fit hL Q hleaf
  have hrun := he.toExec.executesList (bank answerLeafOutputReg) (by rwa [houtput])
  rw [houtput] at hrun
  exact ⟨steps + 1, hrun, by simpa [answerTreeTime, level] using Nat.add_le_add_right hsteps 1,
    TwoServers.addressesBelow_of_execBoundedExact he (bank answerLeafOutputReg)⟩

/-- The level-dependent online allowance from the frozen label. -/
noncomputable def onlineTreeAllowance (C : ℝ) (n jStar level : ℕ) : ℕ :=
  ⌊((depirLevelBounds (firstTreeStage n) jStar (level + 1)).componentCount : ℝ) *
    (2 : ℝ) ^ (C * (firstTreeStage n : ℝ) ^ (2 * level + 3))⌋₊

/-- The exact packed online callbacks, uniform in database length and frozen query. -/
def OnlineCallbacksFor {t jStar : ℕ} (cfg : Configuration jStar) (ht : 2 ≤ t) : Prop :=
  ∃ (C : ℝ) (k n₀ r : ℕ) (bank : Fin 64 → Fin r) (emit : Fin (t + 1) → Code Basis.standard r),
    bank.Injective ∧
    ∀ n ≥ n₀, ∀ (hn : 2 ≤ n) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
      (b : Fin (t + 1)) (W : ℕ), logWidth k n ≤ W →
      let P := scheme cfg n t hn ht hJ
      let level := serverLeafLevel t b
      ∀ a : Bits n × Bits (P.qlen b), ∃ L T value,
        answerTreeTime n jStar t b T ≤ onlineTreeAllowance C n jStar level ∧
        AnswerTreeCall bank .online W L n jStar level T b.val (answerTreeInputTail .online P b W a)
          (pack W (P.answer b (P.prep b a.1) a.2)) value (emit b)

/-- The exact packed direct callbacks with a linear memory frontier. -/
def DirectCallbacksFor (ε : ℝ) {t jStar : ℕ} (cfg : Configuration jStar) (ht : 2 ≤ t) : Prop :=
  ∃ (K : ℝ) (frontier k n₀ r : ℕ) (bank : Fin 64 → Fin r) (emit : Fin (t + 1) → Code Basis.standard r),
    bank.Injective ∧
    ∀ n ≥ n₀, ∀ (hn : 2 ≤ n) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
      (b : Fin (t + 1)) (W : ℕ), logWidth k n ≤ W →
      let P := scheme cfg n t hn ht hJ
      let level := serverLeafLevel t b
      ∀ a : Bits n × Bits (P.qlen b), ∃ T value,
        answerTreeTime n jStar t b T ≤ ⌊K * (n : ℝ) ^ (1 + ε)⌋₊ ∧
        AnswerTreeCall bank .direct W (frontier * n) n jStar level T b.val (answerTreeInputTail .direct P b W a)
          (pack W (P.answer b (P.prep b a.1) a.2)) value (emit b)

theorem online_for_of_callbacks {t jStar : ℕ} (cfg : Configuration jStar) (ht : 2 ≤ t)
    (callbacks : OnlineCallbacksFor cfg ht) : OnlineFor cfg ht := by
  obtain ⟨C, k, n₀, r, bank, emit, hbank, hcall⟩ := callbacks
  refine ⟨C, r, (answerTreeCode (jStar := jStar) bank .online emit).program (bank answerLeafOutputReg), k, n₀, ?_⟩
  intro n hn hn₂ hJ
  dsimp only
  intro b ℓ hd
  have heq : ℓ.val = serverLeafLevel t b := by simp [serverLeafLevel, hd]
  intro W hW
  refine ⟨?_, ?_⟩
  · intro a
    obtain ⟨_, _, _, _, h⟩ := hcall n hn hn₂ hJ b W hW a
    exact h.input_fits
  · intro a w hw _
    subst w
    obtain ⟨_, _, value, htime, h⟩ := hcall n hn hn₂ hJ b W hW a
    obtain ⟨steps, he, hs, _⟩ := answer_tree_code_exec bank hbank .online emit b _ _ hn₂ value h
    exact ⟨steps, he, hs.trans (heq.symm ▸ htime)⟩

theorem direct_for_of_callbacks {ε : ℝ} {t jStar : ℕ} (cfg : Configuration jStar) (ht : 2 ≤ t)
    (callbacks : DirectCallbacksFor ε cfg ht) : DirectFor ε cfg ht := by
  obtain ⟨K, frontier, k, n₀, r, bank, emit, hbank, hcall⟩ := callbacks
  refine ⟨K, frontier, r, (answerTreeCode (jStar := jStar) bank .direct emit).program (bank answerLeafOutputReg), k, n₀, ?_⟩
  intro n hn hn₂ hJ
  change ServerFromDBWithin _ _ _ _ ⌊(frontier : ℝ) * (n : ℝ)⌋₊
  rw [← Nat.cast_mul, Nat.floor_natCast]
  intro b
  constructor
  · intro W hW
    refine ⟨?_, ?_⟩
    · intro a
      obtain ⟨_, _, _, h⟩ := hcall n hn hn₂ hJ b W hW a
      exact h.input_fits
    · intro a w hw _
      subst w
      obtain ⟨_, value, htime, h⟩ := hcall n hn hn₂ hJ b W hW a
      obtain ⟨steps, he, hs, _⟩ := answer_tree_code_exec bank hbank .direct emit b _ _ hn₂ value h
      exact ⟨steps, he, hs.trans htime⟩
  · intro a W hW _
    obtain ⟨_, value, _, h⟩ := hcall n hn hn₂ hJ b W hW a
    obtain ⟨_, _, _, ha⟩ := answer_tree_code_exec bank hbank .direct emit b _ _ hn₂ value h
    exact ha

end DesignPIR.Lib.TreeServers
