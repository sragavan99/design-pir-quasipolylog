import DesignPIR.Lib.RAddr.RootWorkspace
import DesignPIR.Lib.RTwoTime.DirectTerminalWeights
import DesignPIR.Lib.TwoServers.WideTerminalWeights

/-! Generate the terminal weights from the preorder workspace with a split root. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit RAddr Summaries SummariesAlt TwoServers

open private terminalArraySeed terminalArrayCommit terminalArrayInit terminalArrayBank_inj
  terminalArraySeed_exec terminalArrayCommit_exec terminalArraySeed_preservesAux
  terminalArrayCommit_preservesAux terminalArrayCommit_preservesInputs
  terminalArraySeed_preservesInputs terminalArrayAux_input terminalReady_of_parts
  terminalArrayCommit_execBounded from DesignPIR.Lib.TwoServers.TerminalWeightArray

open private weightBank weightBank_inj weightModBank weightModBank_inj
  wideTerminalSetup wideTerminalSetup_exec weightScratchBase weightScratchCoefficients
  weightScratchOutput wideTerminalEndCode wideTerminalEndCode_exec
  from DesignPIR.Lib.TwoServers.WideTerminalWeights

/-- Bounded evaluation of one selected terminal from a validated two-word root. -/
def DirectTerminalEvaluatorReady (W L : ℕ) (code : Code Basis.standard 64)
    (budget : ℕ → ℕ → ℕ) : Prop :=
  ∀ {jStar : ℕ} (depth : ℕ) {stages : TruncationStages jStar depth},
    TruncationStages.Valid depth stages →
    TruncationStages.UsesNodes canonicalNodeChoice depth stages →
    ∀ (trace : TruncationTrace jStar depth stages) (ν : Fin (2 ^ depth))
      (ζ : StageField (jStar + depth)) (x : Data 64),
      x.regs 1 = nodeWorkspaceWords jStar depth → x.regs 2 = depth →
      x.regs 3 = ν.val → x.regs 4 = stageWord (jStar + depth) ζ →
      Fits W (x.regs 0 + nodeWorkspaceWords jStar depth + rootMaskSuffixSize jStar depth) →
      Fits W (2 ^ depth) →
      x.regs 0 + nodeWorkspaceWords jStar depth + rootMaskSuffixSize jStar depth ≤ L →
      x.regs 14 + stageFieldDegree (jStar + depth) < L →
      x.regs 17 + (x.regs 19 + 1) ≤ L →
      Block.HoldsList (x.regs 0) (wideRootWorkspaceWords W (decodedPathOfTrace depth trace)) x.mem →
      TerminalArithmeticReady (2 * W) (jStar + depth) (x.regs 0)
        (nodeWorkspaceWords jStar depth + rootMaskSuffixSize jStar depth) (x.comap terminalAuxBank) →
      stageFieldDegree (jStar + depth) < W →
      Fits W (x.regs 14 + stageFieldDegree (jStar + depth)) →
      Fits W (x.regs 17 + (x.regs 19 + 1)) →
      lagrangeWidth (jStar + (depth - 1)) ≤ W →
      ∃ y, ExecBounded W L code x y (budget jStar depth) ∧
        y.regs 4 = stageWord jStar (terminalWeightFormula depth trace ν ζ) ∧ TerminalScratchFrame x y

/-- The concrete terminal functional evaluates the selected path from the split root. -/
theorem directTerminalEvaluatorReady (W L : ℕ) :
    DirectTerminalEvaluatorReady W L directDecodedTerminalFunctionalCode
      directDecodedTerminalFunctionalBudget :=
  @directDecodedTerminalFunctionalCode_execBounded W L

private def directTerminalArrayBody (evalCode : Code Basis.standard 64) : Code Basis.standard 72 :=
  .seq terminalArraySeed <|
  .seq (evalCode.rename terminalArrayBank) terminalArrayCommit

/-- Write one terminal functional value per terminal, in path order. -/
def directTerminalWeightArrayCode (evalCode : Code Basis.standard 64) : Code Basis.standard 72 :=
  .seq terminalArrayInit (.loop (.lt 69 67) (directTerminalArrayBody evalCode))

/-- Time for all evaluations, including the array loop. -/
def directTerminalWeightArrayBudget (evalBudget : ℕ → ℕ → ℕ) (jStar depth : ℕ) : ℕ :=
  2 ^ depth * (evalBudget jStar depth + 10) + 4

set_option maxHeartbeats 850000 in
/-- Each stored word represents the corresponding frozen terminal functional.
The routine reuses the same arithmetic scratch and preserves memory outside that
scratch and the output row. -/
theorem directTerminalWeightArrayCode_execBounded_frame {W L jStar depth root out : ℕ}
    {stages : TruncationStages jStar depth} {x : Data 72}
    {evalCode : Code Basis.standard 64} {evalBudget : ℕ → ℕ → ℕ}
    (hEvalCode : DirectTerminalEvaluatorReady W L evalCode evalBudget)
    (hstages : TruncationStages.Valid depth stages)
    (hnodes : TruncationStages.UsesNodes canonicalNodeChoice depth stages)
    (trace : TruncationTrace jStar depth stages)
    (hW : 0 < W) (hx64 : x.regs 64 = root) (hx65 : x.regs 65 = nodeWorkspaceWords jStar depth)
    (hx66 : x.regs 66 = depth) (hx67 : x.regs 67 = 2 ^ depth) (hx68 : x.regs 68 = out)
    (hfit : Fits W (out + 2 ^ depth))
    (hRoot : root + nodeWorkspaceWords jStar depth + rootMaskSuffixSize jStar depth ≤ out)
    (hMod : x.regs 14 + stageFieldDegree (jStar + depth) < out) (hTemp : out + 2 ^ depth ≤ x.regs 15)
    (hOut : out + 2 ^ depth ≤ L) (hScratch : x.regs 17 + (x.regs 19 + 1) ≤ L)
    (hWords : Block.HoldsList root (wideRootWorkspaceWords W (decodedPathOfTrace depth trace)) x.mem)
    (hLen : (wideRootWorkspaceWords W (decodedPathOfTrace depth trace)).length =
      nodeWorkspaceWords jStar depth + rootMaskSuffixSize jStar depth)
    (hReady : TerminalArithmeticReady (2 * W) (jStar + depth) root
      (nodeWorkspaceWords jStar depth + rootMaskSuffixSize jStar depth)
      ((x.comap terminalArrayBank).comap terminalAuxBank))
    (hDegree : stageFieldDegree (jStar + depth) < W)
    (hScratchFit : Fits W (x.regs 17 + (x.regs 19 + 1)))
    (hChild : lagrangeWidth (jStar + (depth - 1)) ≤ W) :
    ∃ y, ExecBounded W L (directTerminalWeightArrayCode evalCode) x y (directTerminalWeightArrayBudget evalBudget jStar depth) ∧
      (∀ i : Fin (2 ^ depth), y.mem (out + i.val) = stageWord jStar (terminalWeightFormula depth trace i 1)) ∧
      (∀ a < out, y.mem a = x.mem a) ∧
      ∀ a, (a < out ∨ out + 2 ^ depth ≤ a) →
        (a < x.regs 15 ∨ x.regs 17 + (x.regs 19 + 1) ≤ a) → y.mem a = x.mem a := by
  let d := 2 ^ depth
  let steps := evalBudget jStar depth
  let span := nodeWorkspaceWords jStar depth + rootMaskSuffixSize jStar depth
  let value (i : Fin d) := stageWord jStar (terminalWeightFormula depth trace i 1)
  let aux (a : Data 72) := (a.comap terminalArrayBank).comap terminalAuxBank
  let P (j : ℕ) (a : Data 72) :=
    (∀ r : Fin 72, 64 ≤ r.val → r.val ≤ 68 → a.regs r = x.regs r) ∧
    a.regs 70 = 1 ∧ a.regs 14 = x.regs 14 ∧ a.regs 15 = x.regs 15 ∧
    (a.regs 17 + (a.regs 19 + 1) = x.regs 17 + (x.regs 19 + 1)) ∧
    TerminalArithmeticReady (2 * W) (jStar + depth) root span (aux a) ∧
    (∀ i : Fin d, i.val < j → a.mem (out + i.val) = value i) ∧
    (∀ p < out, a.mem p = x.mem p) ∧
    ∀ p, (p < out ∨ out + d ≤ p) →
      (p < x.regs 15 ∨ x.regs 17 + (x.regs 19 + 1) ≤ p) → a.mem p = x.mem p
  have hCount := hfit.of_le (Nat.le_add_left d out)
  have hRootFit := hfit.of_le (hRoot.trans (Nat.le_add_right out d))
  have hbody (a : Data 72) (ha : P (a.regs 69) a) (hi : a.regs 69 < d) :
      ∃ y, ExecBounded W L (directTerminalArrayBody evalCode) a y (steps + 8) ∧
        P (a.regs 69 + 1) y ∧ y.regs 69 = a.regs 69 + 1 := by
    obtain ⟨haRegs, haOne, ha14, ha15, haScratch, haReady, haWeights, haPrefix, haFrame⟩ := ha
    let i : Fin d := ⟨a.regs 69, hi⟩
    obtain ⟨s, hs, hsMem, hs0, hs1, hs2, hs3, hs4⟩ := terminalArraySeed_exec (x := a) hW
    have hsReady : TerminalArithmeticReady (2 * W) (jStar + depth) root span (aux s) :=
      terminalReady_of_parts haReady (fun r _ => hs.regs_eq (terminalArraySeed_preservesAux r))
        (fun _ _ _ => congrFun hsMem _)
    have hsWords : Block.HoldsList root (wideRootWorkspaceWords W (decodedPathOfTrace depth trace)) s.mem :=
      hWords.frame fun p _ hp => by
        rw [hLen] at hp
        rw [hsMem, haPrefix p (by omega)]
    have hRead : s.regs 0 + nodeWorkspaceWords jStar depth + rootMaskSuffixSize jStar depth ≤ L := by
      rw [hs0, haRegs 64 (by decide) (by decide), hx64]
      exact hRoot.trans ((Nat.le_add_right out d).trans hOut)
    have hModL : s.regs 14 + stageFieldDegree (jStar + depth) < L := by
      rw [hs.regs_eq (show terminalArraySeed.Preserves 14 by decide), ha14]
      exact hMod.trans_le ((Nat.le_add_right out d).trans hOut)
    have hScratchL : s.regs 17 + (s.regs 19 + 1) ≤ L := by
      rw [hs.regs_eq (show terminalArraySeed.Preserves 17 by decide),
        hs.regs_eq (show terminalArraySeed.Preserves 19 by decide)]
      rw [haScratch]
      exact hScratch
    have hEval := hEvalCode depth hstages hnodes trace i (1 : StageField (jStar + depth))
      (s.comap terminalArrayBank)
      (hs1.trans ((haRegs 65 (by decide) (by decide)).trans hx65))
      (hs2.trans ((haRegs 66 (by decide) (by decide)).trans hx66)) hs3
      (hs4.trans (stage_word_one _).symm)
      (by
        change Fits W (s.regs 0 + nodeWorkspaceWords jStar depth + rootMaskSuffixSize jStar depth)
        rw [hs0, haRegs 64 (by decide) (by decide), hx64]
        exact hRootFit)
      hCount hRead hModL hScratchL (by rw [show (s.comap terminalArrayBank).regs 0 = root from
        hs0.trans ((haRegs 64 (by decide) (by decide)).trans hx64)]; exact hsWords)
      (by
        rw [show (s.comap terminalArrayBank).regs 0 = root from hs0.trans ((haRegs 64 (by decide) (by decide)).trans hx64)]
        exact hsReady) hDegree
      (by
        change Fits W (s.regs 14 + stageFieldDegree (jStar + depth))
        rw [hs.regs_eq (show terminalArraySeed.Preserves 14 by decide), ha14]
        exact hfit.of_le (hMod.le.trans (Nat.le_add_right _ _)))
      (by
        change Fits W (s.regs 17 + (s.regs 19 + 1))
        rw [hs.regs_eq (show terminalArraySeed.Preserves 17 by decide),
          hs.regs_eq (show terminalArraySeed.Preserves 19 by decide), haScratch]
        exact hScratchFit) hChild
    obtain ⟨t, ht, ⟨ht4, htFrame⟩, htRegs⟩ := TreeMain.execBounded_rename_post terminalArrayBank_inj (Q := fun u =>
      u.regs 4 = value i ∧ TerminalScratchFrame (s.comap terminalArrayBank) u) (by
      obtain ⟨u, hu, hu4, hf⟩ := hEval
      exact ⟨u, hu, hu4, hf⟩)
    have htKeep (r : Fin 72) (hr : 64 ≤ r.val) : t.regs r = a.regs r :=
      (htRegs r (fun j hj => by have := j.isLt; have := congrArg Fin.val hj; simp [terminalArrayBank] at *; omega)).trans
        (hs.regs_eq (terminalArraySeed_preservesInputs r hr))
    have hs14 : s.regs 14 = a.regs 14 := hs.regs_eq (by decide)
    have hs15 : s.regs 15 = a.regs 15 := hs.regs_eq (by decide)
    have htMemory (p : ℕ) (hp : p < x.regs 15 ∨ x.regs 17 + (x.regs 19 + 1) ≤ p) :
        t.mem p = a.mem p := by
      refine (htFrame.memory p ?_).trans (congrFun hsMem p)
      change p < s.regs 15 ∨ s.regs 17 + (s.regs 19 + 1) ≤ p
      rw [hs15, ha15, hs.regs_eq (show terminalArraySeed.Preserves 17 by decide),
        hs.regs_eq (show terminalArraySeed.Preserves 19 by decide), haScratch]
      exact hp
    have htPrefix (p : ℕ) (hp : p < out + d) : t.mem p = a.mem p :=
      htMemory p (Or.inl (hp.trans_le hTemp))
    have htOut : t.regs 68 = out := (htKeep 68 (by decide)).trans ((haRegs 68 (by decide) (by decide)).trans hx68)
    have htIndex : t.regs 69 = i.val := htKeep 69 (by decide)
    have hAddr : Fits W (t.regs 68 + t.regs 69) := by
      rw [htOut, htIndex]
      exact hfit.of_le (Nat.add_le_add_left i.isLt.le out)
    have hNext : Fits W (t.regs 69 + 1) := htIndex.symm ▸ (hCount.of_le (Nat.succ_le_of_lt i.isLt))
    obtain ⟨y, he, hyIndex, hyMem⟩ := terminalArrayCommit_exec hAddr hNext
      ((htKeep 70 (by decide)).trans haOne)
    rw [htIndex] at hyIndex
    rw [htOut, htIndex] at hyMem
    have hBefore (p : ℕ) (hp : p < out) : y.mem p = a.mem p := by
      have hn : p ≠ out + i.val := by omega
      rw [hyMem, Function.update_of_ne hn, htPrefix _ (hp.trans_le (Nat.le_add_right _ _))]
    have hArg (r : Fin 50) (hr : r.val < 4 ∨ r = 5) : (aux y).regs r = (aux a).regs r := by
      have heq := htFrame.registers (terminalAuxBank r) (terminalArrayAux_input r hr)
      exact (he.regs_eq (terminalArrayCommit_preservesAux r)).trans
        (heq.trans (hs.regs_eq (terminalArraySeed_preservesAux r)))
    have hsOnly : IsRegOnlyCode terminalArraySeed := by
      simp [terminalArraySeed, IsRegOnlyCode, IsRegOnlyOp]
    -- The commit is an address calculation, one store below the output limit, and the increment.
    have htAddr : t.regs 68 + t.regs 69 < L := by
      rw [htOut, htIndex]
      exact (Nat.add_lt_add_left i.isLt out).trans_le hOut
    have heB := terminalArrayCommit_execBounded hAddr hNext
      ((htKeep 70 (by decide)).trans haOne) htAddr he
    refine ⟨y, ((ExecBounded.of_execWithin_regOnly hsOnly hs.within).seq (ht.seq heB)).mono (by omega),
      ?_, hyIndex⟩
    refine ⟨?_, (he.regs_eq (by decide)).trans ((htKeep 70 (by decide)).trans haOne),
      (hArg 0 (by decide)).trans ha14, (hArg 1 (by decide)).trans ha15, ?_, ?_, ?_,
      (fun p hp => (hBefore p hp).trans (haPrefix p hp)), ?_⟩
    · intro r hr hr'
      exact (he.regs_eq (terminalArrayCommit_preservesInputs r hr hr')).trans ((htKeep r hr).trans (haRegs r hr hr'))
    · have hy17 : y.regs 17 = a.regs 17 := hArg 3 (by decide)
      have hy19 : y.regs 19 = a.regs 19 := hArg 5 (by decide)
      rwa [hy17, hy19]
    · apply terminalReady_of_parts haReady hArg
      intro m hm hm'
      apply hBefore
      change a.regs 14 + m < out
      rw [ha14]
      omega
    · intro j hj
      by_cases heq : j = i
      · subst j
        rw [hyMem, Function.update_self]
        exact ht4
      · have hne : j.val ≠ i.val := fun hh => heq (Fin.ext hh)
        rw [hyMem, Function.update_of_ne (by omega : out + j.val ≠ out + i.val),
          htPrefix _ (Nat.add_lt_add_left j.isLt _)]
        apply haWeights j
        change j.val ≠ a.regs 69 at hne
        omega
    · intro p hp hScratchFrame
      have hn : p ≠ out + i.val := by have := i.isLt; omega
      rw [hyMem, Function.update_of_ne hn, htMemory p hScratchFrame]
      exact haFrame p hp hScratchFrame
  let s := (x.set 69 0).set 70 1
  have hInit : ExecBounded W L terminalArrayInit x s 2 :=
    ExecBounded.const (Nat.two_pow_pos _) |>.seq (ExecBounded.const (fits_one hW.ne'))
  have hsAux : aux s = aux x := by
    unfold aux s
    rw [Data.comap_set_of_forall_ne _ _ _ (by decide : ∀ j, terminalArrayBank j ≠ 70),
      Data.comap_set_of_forall_ne _ _ _ (by decide : ∀ j, terminalArrayBank j ≠ 69)]
  have hs : P (s.regs 69) s := by
    refine ⟨?_, rfl, rfl, rfl, rfl, hsAux.symm ▸ hReady, fun i hi => False.elim (Nat.not_lt_zero _ hi),
      (fun _ _ => rfl), fun _ _ _ => rfl⟩
    intro r hr hr'
    have h69 : r ≠ 69 := by rintro rfl; omega
    have h70 : r ≠ 70 := by rintro rfl; omega
    simp [s, Data.set_regs, h69, h70]
  obtain ⟨y, hy, hY, _⟩ := TreeMain.execBounded_loop_count (N := d) (T := steps + 8) (index := 69) (limit := 67)
    (body := directTerminalArrayBody evalCode) P (fun _ hp => (hp.1 67 (by decide) (by decide)).trans hx67) hbody
    (x := s) (Nat.zero_le _) hs
  obtain ⟨_, _, _, _, _, _, hWeights, hPrefix, hFrame⟩ := hY
  refine ⟨y, (hInit.seq hy).mono ?_, fun i => hWeights i i.isLt, hPrefix, hFrame⟩
  change 2 + ((d - 0) * (steps + 8 + 2) + 2) ≤ d * (steps + 10) + 4
  rw [Nat.sub_zero, show steps + 8 + 2 = steps + 10 by omega]
  omega

/-- Shift the legacy geometry and terminal allocation above the high-word suffix. -/
def directTerminalShiftedHeader (H J jStar : ℕ) : ℕ :=
  H + rootMaskSuffixSize jStar (J - jStar)

/-- Set up the original modulus and terminal scratch layout above the shifted geometry. -/
def directTerminalWeightsCode (evalCode : Code Basis.standard 64) (jStar : ℕ) : Code Basis.standard 160 :=
  .seq (wideTerminalSetup jStar) <|
  .seq (modulusTableCode.rename weightModBank) ((directTerminalWeightArrayCode evalCode).rename weightBank)

/-- Time allowance for setup, modulus generation, and the weights. -/
def directTerminalWeightsSteps (evalBudget : ℕ → ℕ → ℕ) (J jStar : ℕ) : ℕ :=
  21 + modulusTableTime (stageFieldDegree J) + directTerminalWeightArrayBudget evalBudget jStar (J - jStar)

set_option maxHeartbeats 1700000 in
/-- Fill the fixed-stage weights using the accepted preorder workspace.
The geometry and server output sit below the newly allocated modulus and weight blocks. -/
theorem directTerminalWeightsCode_execBounded_of_evaluator {W L H J jStar : ℕ} {x : Data 160}
    {stages : TruncationStages jStar (J - jStar)}
    {evalCode : Code Basis.standard 64} {evalBudget : ℕ → ℕ → ℕ}
    (hEvalCode : DirectTerminalEvaluatorReady W L evalCode evalBudget)
    (hstages : TruncationStages.Valid (J - jStar) stages)
    (hnodes : TruncationStages.UsesNodes canonicalNodeChoice (J - jStar) stages)
    (trace : TruncationTrace jStar (J - jStar) stages)
    (hj : jStar ≤ J) (hWidth : lagrangeWidth J ≤ 2 * W)
    (hChild : lagrangeWidth (jStar + ((J - jStar) - 1)) ≤ W) (hDegree : stageFieldDegree J < W)
    (hEnd : Fits W (twoTerminalWeightsEnd (directTerminalShiftedHeader H J jStar) J jStar))
    (hLimit : twoTerminalWeightsEnd (directTerminalShiftedHeader H J jStar) J jStar ≤ L)
    (h5 : x.regs 5 = 1) (hJ : x.regs 11 = J) (hD : x.regs 14 = truncationBlocks J jStar)
    (h23 : x.regs 23 = twoPrepGeometryBase (directTerminalShiftedHeader H J jStar) J jStar)
    (h30 : x.regs 30 = twoPathRoot H)
    (h31 : x.regs 31 = nodeWorkspaceWords jStar (J - jStar))
    (hWords : Block.HoldsList (twoPathRoot H)
      (wideRootWorkspaceWords W (decodedPathOfTrace (J - jStar) trace)) x.mem)
    (hShape : GeometryWorkspace jStar (J - jStar) (decodedPathOfTrace (J - jStar) trace)) :
    ∃ y, ExecBounded W L (directTerminalWeightsCode evalCode jStar) x y (directTerminalWeightsSteps evalBudget J jStar) ∧
      y.regs 25 = twoTerminalWeightsBase (directTerminalShiftedHeader H J jStar) J jStar ∧
      (∀ i : Fin (truncationBlocks J jStar),
        y.mem (twoTerminalWeightsBase (directTerminalShiftedHeader H J jStar) J jStar + i.val) =
          stageWord jStar (terminalWeightFormula (J - jStar) trace i 1)) ∧
      (∀ a < twoTerminalModulusBase (directTerminalShiftedHeader H J jStar) J jStar, y.mem a = x.mem a) ∧
      ∀ r : Fin 160, r.val < 64 → r ≠ 25 → y.regs r = x.regs r := by
  let H' := directTerminalShiftedHeader H J jStar
  let d := J - jStar
  let m := twoTerminalModulusBase H' J jStar
  let out := twoTerminalWeightsBase H' J jStar
  let e := twoTerminalWeightsEnd H' J jStar
  let g := twoPrepGeometryBase H' J jStar
  let span := nodeWorkspaceWords jStar d + rootMaskSuffixSize jStar d
  let s := weightScratchBase H' J jStar
  let c := weightScratchCoefficients H' J jStar
  let p := weightScratchOutput H' J jStar
  let cap := terminalArithmeticCapacity J
  have hTop : jStar + d = J := Nat.add_sub_of_le hj
  have hSec : m + stageFieldDegree J < out := Nat.lt_succ_self _
  have hOutEnd : out + 2 ^ d ≤ e := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hOut : out ≤ e := (Nat.le_add_right _ _).trans hOutEnd
  have hModEnd : m + stageFieldDegree J < e := hSec.trans_le hOut
  have hSource : twoPathRoot H + span ≤ m := by
    have hs : twoPathRoot H + span = twoPathRoot H' + nodeWorkspaceWords jStar d := by
      dsimp [twoPathRoot, span, H', d, directTerminalShiftedHeader]
      omega
    have hG : twoPathRoot H' + nodeWorkspaceWords jStar d ≤ g :=
      (twoPathRoot_workspace_le_stack hj).trans (Nat.le_add_right _ _)
    rw [hs]
    exact hG.trans ((Nat.le_add_right g _).trans (Nat.le_add_right _ _))
  have hEndEq : p + (cap + 1) = e := by
    dsimp [p, s, c, cap, out, d, weightScratchOutput, weightScratchCoefficients, weightScratchBase, twoTerminalWeightsEnd, e]
    omega
  have hW : 0 < W := by omega
  obtain ⟨a, ha, ha78, ha136, ha83, ha79, ha80, ha81, ha128, ha129, ha130, ha131,
    ha132, ha25, haMem, haLow⟩ := wideTerminalSetup_exec hj hEnd h5 hJ hD h23
  obtain ⟨b, hb, ⟨hbMod, hbMem, hb78, _, _⟩, hbFrame⟩ :=
    TreeMain.execBounded_rename_post (x := a) weightModBank_inj
      (modulus_table_code_execBounded hDegree (hEnd.of_le hModEnd.le) (hModEnd.trans_le hLimit) ha78 ha136)
  change b.regs 78 = m at hb78
  have hbLow (r : Fin 160) (hr : r.val < 64) : b.regs r = a.regs r := by
    apply hbFrame
    intro i h
    have hBound : ∀ j : Fin 15, 64 ≤ (weightModBank j).val := by decide
    have hf := hBound i
    rw [h] at hf
    omega
  have hb25 : b.regs 25 = out := (hbLow 25 (by decide)).trans ha25
  have hb83 : b.regs 83 = cap := (hbFrame 83 (by decide)).trans ha83
  have hb79 : b.regs 79 = s := (hbFrame 79 (by decide)).trans ha79
  have hb80 : b.regs 80 = c := (hbFrame 80 (by decide)).trans ha80
  have hb81 : b.regs 81 = p := (hbFrame 81 (by decide)).trans ha81
  let v := b.comap weightBank
  have hReady : TerminalArithmeticReady (2 * W) (jStar + d) (twoPathRoot H) span ((v.comap terminalArrayBank).comap terminalAuxBank) := by
    rw [hTop]
    refine ⟨(by omega), hWidth, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change Fits (2 * W) (b.regs 78 + stageFieldDegree J)
      rw [hb78]
      exact (hEnd.of_le hModEnd.le).mono (by omega)
    · intro n hn hn'
      change b.mem (b.regs 78 + n) = _
      rw [hb78]
      exact hbMod n hn hn'
    · change b.regs 79 + b.regs 83 ≤ b.regs 80
      rw [hb79, hb83, hb80]
      exact le_rfl
    · change b.regs 80 + b.regs 83 + 1 ≤ b.regs 81
      rw [hb80, hb83, hb81]
      exact le_rfl
    · change Fits (2 * W) (b.regs 81 + (b.regs 83 + 1))
      rw [hb81, hb83, hEndEq]
      exact hEnd.mono (by omega)
    · left
      change b.regs 78 + stageFieldDegree J < b.regs 79
      rw [hb78, hb79]
      exact hSec.trans_le (Nat.le_add_right _ _)
    · left
      change twoPathRoot H + span ≤ b.regs 79
      rw [hb79]
      exact hSource.trans ((Nat.le_add_right _ _).trans (hSec.le.trans (Nat.le_add_right _ _)))
    · intro j hj'
      change childOtherCount j ≤ b.regs 83
      rw [hb83]
      exact childOtherCount_le_capacity hj'
    · intro j hj' ℓ hℓ
      change loweringNodeCount j ℓ - 1 ≤ b.regs 83
      rw [hb83]
      exact loweringOtherCount_le_capacity hj' hℓ
  have hbBefore (k : ℕ) (hk : k < m) : b.mem k = x.mem k := by
    have hMem := hbMem k (Or.inl (hk.trans (Nat.lt_succ_self m)))
    exact hMem.trans (congrFun haMem k)
  have hLen : (wideRootWorkspaceWords W (decodedPathOfTrace d trace)).length = span :=
    wideRootWorkspaceWords_length hShape
  have hWs : Block.HoldsList (twoPathRoot H)
      (wideRootWorkspaceWords W (decodedPathOfTrace d trace)) v.mem :=
    hWords.frame fun k _ hk => by
      rw [hLen] at hk
      exact hbBefore k (hk.trans_le hSource)
  have hScratch : v.regs 17 + (v.regs 19 + 1) ≤ L := by
    change b.regs 81 + (b.regs 83 + 1) ≤ L
    rw [hb81, hb83, hEndEq]
    exact hLimit
  obtain ⟨y, hy, ⟨hyWords, hyFrame, _⟩, hyRegs⟩ :=
    TreeMain.execBounded_rename_post (x := b) weightBank_inj
    (directTerminalWeightArrayCode_execBounded_frame hEvalCode hstages hnodes trace hW
      (show v.regs 64 = twoPathRoot H from (hbFrame 128 (by decide)).trans (ha128.trans h30))
      (show v.regs 65 = nodeWorkspaceWords jStar d from (hbFrame 129 (by decide)).trans (ha129.trans h31))
      (show v.regs 66 = d from (hbFrame 130 (by decide)).trans ha130)
      (show v.regs 67 = 2 ^ d from (hbFrame 131 (by decide)).trans ha131)
      (show v.regs 68 = out from (hbFrame 132 (by decide)).trans ha132)
      (hEnd.of_le hOutEnd) (by
        simpa only [span, Nat.add_assoc] using hSource.trans ((Nat.le_add_right _ _).trans hSec.le))
      (by change b.regs 78 + stageFieldDegree (jStar + d) < out; rwa [hb78, hTop])
      (show out + 2 ^ d ≤ b.regs 79 from hb79.symm ▸ le_rfl)
      (hOutEnd.trans hLimit) hScratch hWs hLen hReady
      (by rwa [hTop])
      (by
        change Fits W (b.regs 81 + (b.regs 83 + 1))
        rwa [hb81, hb83, hEndEq]) hChild)
  have hyLow (r : Fin 160) (hr : r.val < 64) : y.regs r = b.regs r :=
    hyRegs r (fun i h => by
      have he := congrArg (fun k : Fin 160 => k.val) h
      change 64 + i.val = r.val at he
      omega)
  refine ⟨y, ?_, (hyLow 25 (by decide)).trans hb25, hyWords, ?_, ?_⟩
  · have hOnly : IsRegOnlyCode (wideTerminalSetup jStar) := by
      simp [wideTerminalSetup, IsRegOnlyCode, IsRegOnlyOp, Op.bin]
    have hSetup : ExecBounded W L (wideTerminalSetup jStar) x a 21 :=
      ExecBounded.of_execWithin_regOnly hOnly ha.within
    apply (hSetup.seq (hb.seq hy)).mono
    unfold directTerminalWeightsSteps
    omega
  · intro k hk
    exact (hyFrame k (hk.trans_le ((Nat.le_add_right _ _).trans hSec.le))).trans (hbBefore k hk)
  · intro r hr h25
    exact (hyLow r hr).trans ((hbLow r hr).trans (haLow r hr h25))

/-- Return both the terminal weight base and the following summary base. -/
def directTerminalWeightsWithEndCode (evalCode : Code Basis.standard 64) (jStar : ℕ) :
    Code Basis.standard 160 :=
  .seq (directTerminalWeightsCode evalCode jStar) wideTerminalEndCode

/-- The end pointer takes ten additional register operations. -/
def directTerminalWeightsWithEndSteps (evalBudget : ℕ → ℕ → ℕ) (J jStar : ℕ) : ℕ :=
  directTerminalWeightsSteps evalBudget J jStar + 10

/-- The direct terminal phase takes at most twice the wide terminal allowance. -/
theorem directTerminalWeightsWithEndSteps_le (J jStar : ℕ) :
    directTerminalWeightsWithEndSteps directDecodedTerminalFunctionalBudget J jStar ≤
      2 * wideTerminalWeightsWithEndSteps J jStar := by
  let depth := J - jStar
  have hBudget :
      directDecodedTerminalFunctionalBudget jStar depth + 10 ≤
        2 * (decodedTerminalFunctionalBudget jStar depth + 10) := by
    have h := directDecodedTerminalFunctionalBudget_le jStar depth
    omega
  have hArray := Nat.mul_le_mul_left (2 ^ depth) hBudget
  rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ depth) 2, Nat.mul_assoc] at hArray
  unfold directTerminalWeightsWithEndSteps directTerminalWeightsSteps directTerminalWeightArrayBudget
    wideTerminalWeightsWithEndSteps wideTerminalWeightsSteps terminalWeightArrayBudget
  change 21 + modulusTableTime (stageFieldDegree J) +
      (2 ^ depth * (directDecodedTerminalFunctionalBudget jStar depth + 10) + 4) + 10 ≤
    2 * (21 + modulusTableTime (stageFieldDegree J) +
      (2 ^ depth * (decodedTerminalFunctionalBudget jStar depth + 10) + 4) + 10)
  omega

/-- Read all terminal weights and retain the summary base in register 29. The
canonical geometry and the packed output prefix remain available to the caller. -/
theorem directTerminalWeightsWithEndCode_execBounded_of_evaluator {W L H J jStar : ℕ} {x : Data 160}
    {stages : TruncationStages jStar (J - jStar)}
    {evalCode : Code Basis.standard 64} {evalBudget : ℕ → ℕ → ℕ}
    (hEvalCode : DirectTerminalEvaluatorReady W L evalCode evalBudget)
    (hstages : TruncationStages.Valid (J - jStar) stages)
    (hnodes : TruncationStages.UsesNodes canonicalNodeChoice (J - jStar) stages)
    (trace : TruncationTrace jStar (J - jStar) stages)
    (hj : jStar ≤ J) (hWidth : lagrangeWidth J ≤ 2 * W)
    (hChild : lagrangeWidth (jStar + ((J - jStar) - 1)) ≤ W) (hDegree : stageFieldDegree J < W)
    (hEnd : Fits W (twoTerminalWeightsEnd (directTerminalShiftedHeader H J jStar) J jStar))
    (hLimit : twoTerminalWeightsEnd (directTerminalShiftedHeader H J jStar) J jStar ≤ L)
    (h5 : x.regs 5 = 1) (hJ : x.regs 11 = J) (hD : x.regs 14 = truncationBlocks J jStar)
    (h23 : x.regs 23 = twoPrepGeometryBase (directTerminalShiftedHeader H J jStar) J jStar)
    (h30 : x.regs 30 = twoPathRoot H)
    (h31 : x.regs 31 = nodeWorkspaceWords jStar (J - jStar))
    (hWords : Block.HoldsList (twoPathRoot H)
      (wideRootWorkspaceWords W (decodedPathOfTrace (J - jStar) trace)) x.mem)
    (hShape : GeometryWorkspace jStar (J - jStar) (decodedPathOfTrace (J - jStar) trace)) :
    ∃ y, ExecBounded W L (directTerminalWeightsWithEndCode evalCode jStar) x y
      (directTerminalWeightsWithEndSteps evalBudget J jStar) ∧
      y.regs 25 = twoTerminalWeightsBase (directTerminalShiftedHeader H J jStar) J jStar ∧ y.regs 29 = twoTerminalWeightsEnd (directTerminalShiftedHeader H J jStar) J jStar ∧
      (∀ i : Fin (truncationBlocks J jStar),
        y.mem (twoTerminalWeightsBase (directTerminalShiftedHeader H J jStar) J jStar + i.val) =
          stageWord jStar (terminalWeightFormula (J - jStar) trace i 1)) ∧
      (∀ a < twoTerminalModulusBase (directTerminalShiftedHeader H J jStar) J jStar, y.mem a = x.mem a) ∧
      ∀ r : Fin 160, r.val < 64 → r ≠ 25 → r ≠ 29 → y.regs r = x.regs r := by
  obtain ⟨a, ha, ha25, haWeights, haMem, haRegs⟩ :=
    directTerminalWeightsCode_execBounded_of_evaluator hEvalCode hstages hnodes trace hj hWidth hChild hDegree
      hEnd hLimit
      h5 hJ hD h23 h30 h31 hWords hShape
  obtain ⟨y, hy, hy29, hyMem, hyRegs⟩ := wideTerminalEndCode_exec hEnd
    ((haRegs 5 (by decide) (by decide)).trans h5)
    ((haRegs 11 (by decide) (by decide)).trans hJ)
    ((haRegs 14 (by decide) (by decide)).trans hD) ha25
  have hyBound : ExecBounded W L wideTerminalEndCode a y 10 :=
    ExecBounded.of_execWithin_regOnly (by decide) hy.within
  exact ⟨y, ha.seq hyBound, (hyRegs 25 (by decide) (by decide)).trans ha25, hy29,
    fun i => (congrFun hyMem _).trans (haWeights i),
    fun p hp => (congrFun hyMem p).trans (haMem p hp),
    fun r hr h25 h29 => (hyRegs r hr h29).trans (haRegs r hr h25)⟩

end DesignPIR.Lib.RTwoTime
