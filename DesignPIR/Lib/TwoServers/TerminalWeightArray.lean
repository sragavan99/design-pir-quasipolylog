import DesignPIR.Lib.SummariesAlt.TerminalFunctional
import CslibFrontier.Computability.WordRAM.SymbolicExec
import DesignPIR.Lib.TreeMain.BoundedCalls

/-! # Materialize the terminal multiplier array with one arithmetic workspace -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM RamKit Summaries SummariesAlt

/-- The first 64 registers are the terminal functional bank. Registers 64–68
retain the decoded root, its length and depth, the terminal count, and the output base. -/
def terminalArrayBank : Fin 64 → Fin 72 := Fin.castAdd 8

private theorem terminalArrayBank_inj : Function.Injective terminalArrayBank := by decide

private def terminalArraySeed : Code Basis.standard 72 :=
  .seq (.op (.copy 0 64)) <|
  .seq (.op (.copy 1 65)) <|
  .seq (.op (.copy 2 66)) <|
  .seq (.op (.copy 3 69)) (.op (.const 4 1))

private def terminalArrayCommit : Code Basis.standard 72 :=
  .seq (.op (Op.bin .add 71 68 69)) <|
  .seq (.op (.store 71 4)) (.op (Op.bin .add 69 69 70))

private def terminalArrayBody : Code Basis.standard 72 :=
  .seq terminalArraySeed <|
  .seq (decodedTerminalFunctionalCode.rename terminalArrayBank) terminalArrayCommit

private def terminalArrayInit : Code Basis.standard 72 :=
  .seq (.op (.const 69 0)) (.op (.const 70 1))

/-- Evaluate the terminal functionals in path order and store one field word per terminal. -/
def terminalWeightArrayCode : Code Basis.standard 72 :=
  .seq terminalArrayInit (.loop (.lt 69 67) terminalArrayBody)

def terminalWeightArrayBudget (jStar depth : ℕ) : ℕ :=
  2 ^ depth * (decodedTerminalFunctionalBudget jStar depth + 10) + 4

private theorem terminalArraySeed_exec {W : ℕ} {x : Data 72} (hW : 0 < W) :
    ∃ y, Exec W terminalArraySeed x y 5 ∧ y.mem = x.mem ∧
      y.regs 0 = x.regs 64 ∧ y.regs 1 = x.regs 65 ∧ y.regs 2 = x.regs 66 ∧
      y.regs 3 = x.regs 69 ∧ y.regs 4 = 1 := by
  have h1 := fits_one hW.ne'
  unfold terminalArraySeed
  wram_exec [h1]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem terminalArrayCommit_exec {W : ℕ} {x : Data 72}
    (hAddr : Fits W (x.regs 68 + x.regs 69)) (hNext : Fits W (x.regs 69 + 1))
    (hOne : x.regs 70 = 1) :
    ∃ y, Exec W terminalArrayCommit x y 3 ∧ y.regs 69 = x.regs 69 + 1 ∧
      y.mem = Function.update x.mem (x.regs 68 + x.regs 69) (x.regs 4) := by
  unfold terminalArrayCommit
  wram_exec [hAddr, hNext, hOne]
  exact ⟨rfl, rfl⟩

private theorem terminalArraySeed_preservesAux :
    ∀ r : Fin 50, terminalArraySeed.Preserves (terminalArrayBank (terminalAuxBank r)) := by decide

private theorem terminalArrayCommit_preservesAux :
    ∀ r : Fin 50, terminalArrayCommit.Preserves (terminalArrayBank (terminalAuxBank r)) := by decide

private theorem terminalArrayCommit_preservesInputs :
    ∀ r : Fin 72, 64 ≤ r.val → r.val ≤ 68 → terminalArrayCommit.Preserves r := by decide

private theorem terminalArraySeed_preservesInputs :
    ∀ r : Fin 72, 64 ≤ r.val → terminalArraySeed.Preserves r := by decide

private theorem terminalArrayAux_input :
    ∀ r : Fin 50, r.val < 4 ∨ r = 5 → TerminalInputRegister (terminalAuxBank r) := by decide

private theorem terminalReady_of_parts {W top base span : ℕ} {a b : Data 50}
    (h : TerminalArithmeticReady W top base span a)
    (hr : ∀ r : Fin 50, r.val < 4 ∨ r = 5 → b.regs r = a.regs r)
    (hm : ∀ m, 0 < m → m ≤ stageFieldDegree top → b.mem (a.regs 0 + m) = a.mem (a.regs 0 + m)) :
    TerminalArithmeticReady W top base span b := by
  have he : terminalScratchEnd b = terminalScratchEnd a := by
    unfold terminalScratchEnd
    rw [hr 3 (by decide), hr 5 (by decide)]
  refine ⟨h.degree, h.width, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr 0 (by decide)]; exact h.modAddress
  · intro m hm0 hm1
    rw [hr 0 (by decide), hm m hm0 hm1]
    exact h.modWords m hm0 hm1
  · rw [hr 1 (by decide), hr 2 (by decide), hr 5 (by decide)]; exact h.nodeSpace
  · rw [hr 2 (by decide), hr 3 (by decide), hr 5 (by decide)]; exact h.weightSpace
  · rw [he]; exact h.writeAddress
  · rw [hr 0 (by decide), hr 1 (by decide), he]; exact h.modulusFrame
  · rw [hr 1 (by decide), he]; exact h.workspaceFrame
  · rw [hr 5 (by decide)]; exact h.children
  · rw [hr 5 (by decide)]; exact h.lowerings

private theorem terminalArrayCommit_execBounded {W L : ℕ} {x y : Data 72}
    (hAddr : Fits W (x.regs 68 + x.regs 69)) (hNext : Fits W (x.regs 69 + 1))
    (hOne : x.regs 70 = 1) (hL : x.regs 68 + x.regs 69 < L)
    (h : Exec W terminalArrayCommit x y 3) : ExecBounded W L terminalArrayCommit x y 3 := by
  let a := x.set 71 (x.regs 68 + x.regs 69)
  let b := a.write (a.regs 71) (a.regs 4)
  have ha : ExecBounded W L
      (.op (Op.bin .add 71 68 69) : Code Basis.standard 72) x a 1 := ExecBounded.bin hAddr
  have hb : ExecBounded W L (.op (.store 71 4) : Code Basis.standard 72) a b 1 :=
    ExecBounded.store hL
  have hb69 : b.regs 69 = x.regs 69 := by
    change (x.set 71 (x.regs 68 + x.regs 69)).regs 69 = x.regs 69
    exact Data.set_regs_of_ne (show (69 : Fin 72) ≠ 71 by decide) _
  have hb70 : b.regs 70 = x.regs 70 := by
    change (x.set 71 (x.regs 68 + x.regs 69)).regs 70 = x.regs 70
    exact Data.set_regs_of_ne (show (70 : Fin 72) ≠ 71 by decide) _
  have hf : Fits W (BinOp.add.eval (b.regs 69) (b.regs 70)) := by
    change Fits W (b.regs 69 + b.regs 70)
    rwa [hb69, hb70, hOne]
  have he : ExecBounded W L terminalArrayCommit x (b.set 69 (BinOp.add.eval (b.regs 69) (b.regs 70))) 3 :=
    ha.seq (hb.seq (ExecBounded.bin hf))
  obtain ⟨_, hm, hex⟩ := he
  have hy := (hex.toExec.unique h).1
  exact hy ▸ hex.within.mono hm

set_option maxHeartbeats 850000 in
/-- Each stored word represents the corresponding frozen terminal functional.
The routine reuses the same arithmetic scratch and preserves memory outside that
scratch and the output row. -/
theorem terminalWeightArrayCode_execBounded_frame {W L jStar depth root out : ℕ}
    {stages : TruncationStages jStar depth} {x : Data 72}
    (hstages : TruncationStages.Valid depth stages)
    (hnodes : TruncationStages.UsesNodes canonicalNodeChoice depth stages)
    (trace : TruncationTrace jStar depth stages)
    (hW : 0 < W) (hx64 : x.regs 64 = root) (hx65 : x.regs 65 = nodeWorkspaceWords jStar depth)
    (hx66 : x.regs 66 = depth) (hx67 : x.regs 67 = 2 ^ depth) (hx68 : x.regs 68 = out)
    (hfit : Fits W (out + 2 ^ depth)) (hRoot : root + nodeWorkspaceWords jStar depth ≤ out)
    (hMod : x.regs 14 + stageFieldDegree (jStar + depth) < out) (hTemp : out + 2 ^ depth ≤ x.regs 15)
    (hOut : out + 2 ^ depth ≤ L) (hScratch : x.regs 17 + (x.regs 19 + 1) ≤ L)
    (hWords : HasWorkspaceWords x.mem root (decodedPathOfTrace depth trace).workspaceWords)
    (hLen : (decodedPathOfTrace depth trace).workspaceWords.length = nodeWorkspaceWords jStar depth)
    (hReady : TerminalArithmeticReady W (jStar + depth) root (nodeWorkspaceWords jStar depth)
      ((x.comap terminalArrayBank).comap terminalAuxBank)) :
    ∃ y, ExecBounded W L terminalWeightArrayCode x y (terminalWeightArrayBudget jStar depth) ∧
      (∀ i : Fin (2 ^ depth), y.mem (out + i.val) = stageWord jStar (terminalWeightFormula depth trace i 1)) ∧
      (∀ a < out, y.mem a = x.mem a) ∧
      ∀ a, (a < out ∨ out + 2 ^ depth ≤ a) →
        (a < x.regs 15 ∨ x.regs 17 + (x.regs 19 + 1) ≤ a) → y.mem a = x.mem a := by
  let d := 2 ^ depth
  let steps := decodedTerminalFunctionalBudget jStar depth
  let span := nodeWorkspaceWords jStar depth
  let value (i : Fin d) := stageWord jStar (terminalWeightFormula depth trace i 1)
  let aux (a : Data 72) := (a.comap terminalArrayBank).comap terminalAuxBank
  let P (j : ℕ) (a : Data 72) :=
    (∀ r : Fin 72, 64 ≤ r.val → r.val ≤ 68 → a.regs r = x.regs r) ∧
    a.regs 70 = 1 ∧ a.regs 14 = x.regs 14 ∧ a.regs 15 = x.regs 15 ∧
    (a.regs 17 + (a.regs 19 + 1) = x.regs 17 + (x.regs 19 + 1)) ∧
    TerminalArithmeticReady W (jStar + depth) root span (aux a) ∧
    (∀ i : Fin d, i.val < j → a.mem (out + i.val) = value i) ∧
    (∀ p < out, a.mem p = x.mem p) ∧
    ∀ p, (p < out ∨ out + d ≤ p) →
      (p < x.regs 15 ∨ x.regs 17 + (x.regs 19 + 1) ≤ p) → a.mem p = x.mem p
  have hCount := hfit.of_le (Nat.le_add_left d out)
  have hRootFit := hfit.of_le (hRoot.trans (Nat.le_add_right out d))
  have hbody (a : Data 72) (ha : P (a.regs 69) a) (hi : a.regs 69 < d) :
      ∃ y, ExecBounded W L terminalArrayBody a y (steps + 8) ∧
        P (a.regs 69 + 1) y ∧ y.regs 69 = a.regs 69 + 1 := by
    obtain ⟨haRegs, haOne, ha14, ha15, haScratch, haReady, haWeights, haPrefix, haFrame⟩ := ha
    let i : Fin d := ⟨a.regs 69, hi⟩
    obtain ⟨s, hs, hsMem, hs0, hs1, hs2, hs3, hs4⟩ := terminalArraySeed_exec (x := a) hW
    have hsReady : TerminalArithmeticReady W (jStar + depth) root span (aux s) :=
      terminalReady_of_parts haReady (fun r _ => hs.regs_eq (terminalArraySeed_preservesAux r))
        (fun _ _ _ => congrFun hsMem _)
    have hsWords : HasWorkspaceWords s.mem root (decodedPathOfTrace depth trace).workspaceWords := by
      intro j hj
      have hlt : root + j < out := by rw [hLen] at hj; omega
      rw [hsMem, haPrefix _ hlt]
      exact hWords j hj
    have hRead : s.regs 0 + span ≤ L := by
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
    have hEval := decodedTerminalFunctionalCode_execBounded depth hstages hnodes trace i (1 : StageField (jStar + depth))
      (s.comap terminalArrayBank)
      (hs1.trans ((haRegs 65 (by decide) (by decide)).trans hx65))
      (hs2.trans ((haRegs 66 (by decide) (by decide)).trans hx66)) hs3
      (hs4.trans (stage_word_one _).symm)
      (by change Fits W (s.regs 0 + span); rw [hs0, haRegs 64 (by decide) (by decide), hx64]; exact hRootFit)
      hCount hRead hModL hScratchL (by rw [show (s.comap terminalArrayBank).regs 0 = root from
        hs0.trans ((haRegs 64 (by decide) (by decide)).trans hx64)]; exact hsWords)
      (by
        rw [show (s.comap terminalArrayBank).regs 0 = root from hs0.trans ((haRegs 64 (by decide) (by decide)).trans hx64),
          show (s.comap terminalArrayBank).regs 1 = span from hs1.trans ((haRegs 65 (by decide) (by decide)).trans hx65)]
        exact hsReady)
    obtain ⟨t, ht, ⟨ht4, htFrame⟩, htRegs⟩ := TreeMain.execBounded_rename_post terminalArrayBank_inj (Q := fun u =>
      u.regs 4 = value i ∧ TerminalScratchFrame (s.comap terminalArrayBank) u) (by
      obtain ⟨u, hu, hu4, hf, _⟩ := hEval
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
    (body := terminalArrayBody) P (fun _ hp => (hp.1 67 (by decide) (by decide)).trans hx67) hbody
    (x := s) (Nat.zero_le _) hs
  obtain ⟨_, _, _, _, _, _, hWeights, hPrefix, hFrame⟩ := hY
  refine ⟨y, (hInit.seq hy).mono ?_, fun i => hWeights i i.isLt, hPrefix, hFrame⟩
  change 2 + ((d - 0) * (steps + 8 + 2) + 2) ≤ d * (steps + 10) + 4
  rw [Nat.sub_zero, show steps + 8 + 2 = steps + 10 by omega]
  omega

/-- Bounded scalar generation with the original prefix frame. -/
theorem terminalWeightArrayCode_execBounded {W L jStar depth root out : ℕ}
    {stages : TruncationStages jStar depth} {x : Data 72}
    (hstages : TruncationStages.Valid depth stages)
    (hnodes : TruncationStages.UsesNodes canonicalNodeChoice depth stages)
    (trace : TruncationTrace jStar depth stages)
    (hW : 0 < W) (hx64 : x.regs 64 = root) (hx65 : x.regs 65 = nodeWorkspaceWords jStar depth)
    (hx66 : x.regs 66 = depth) (hx67 : x.regs 67 = 2 ^ depth) (hx68 : x.regs 68 = out)
    (hfit : Fits W (out + 2 ^ depth)) (hRoot : root + nodeWorkspaceWords jStar depth ≤ out)
    (hMod : x.regs 14 + stageFieldDegree (jStar + depth) < out) (hTemp : out + 2 ^ depth ≤ x.regs 15)
    (hOut : out + 2 ^ depth ≤ L) (hScratch : x.regs 17 + (x.regs 19 + 1) ≤ L)
    (hWords : HasWorkspaceWords x.mem root (decodedPathOfTrace depth trace).workspaceWords)
    (hLen : (decodedPathOfTrace depth trace).workspaceWords.length = nodeWorkspaceWords jStar depth)
    (hReady : TerminalArithmeticReady W (jStar + depth) root (nodeWorkspaceWords jStar depth)
      ((x.comap terminalArrayBank).comap terminalAuxBank)) :
    ∃ y, ExecBounded W L terminalWeightArrayCode x y (terminalWeightArrayBudget jStar depth) ∧
      (∀ i : Fin (2 ^ depth), y.mem (out + i.val) = stageWord jStar (terminalWeightFormula depth trace i 1)) ∧
      ∀ a < out, y.mem a = x.mem a := by
  obtain ⟨y, hy, hValues, hPrefix, _⟩ := terminalWeightArrayCode_execBounded_frame hstages hnodes trace
    hW hx64 hx65 hx66 hx67 hx68 hfit hRoot hMod hTemp hOut hScratch hWords hLen hReady
  exact ⟨y, hy, hValues, hPrefix⟩

theorem terminalWeightArrayCode_execWithin {W jStar depth root out : ℕ}
    {stages : TruncationStages jStar depth} {x : Data 72}
    (hstages : TruncationStages.Valid depth stages)
    (hnodes : TruncationStages.UsesNodes canonicalNodeChoice depth stages)
    (trace : TruncationTrace jStar depth stages)
    (hW : 0 < W) (hx64 : x.regs 64 = root) (hx65 : x.regs 65 = nodeWorkspaceWords jStar depth)
    (hx66 : x.regs 66 = depth) (hx67 : x.regs 67 = 2 ^ depth) (hx68 : x.regs 68 = out)
    (hfit : Fits W (out + 2 ^ depth)) (hRoot : root + nodeWorkspaceWords jStar depth ≤ out)
    (hMod : x.regs 14 + stageFieldDegree (jStar + depth) < out) (hTemp : out + 2 ^ depth ≤ x.regs 15)
    (hWords : HasWorkspaceWords x.mem root (decodedPathOfTrace depth trace).workspaceWords)
    (hLen : (decodedPathOfTrace depth trace).workspaceWords.length = nodeWorkspaceWords jStar depth)
    (hReady : TerminalArithmeticReady W (jStar + depth) root (nodeWorkspaceWords jStar depth)
      ((x.comap terminalArrayBank).comap terminalAuxBank)) :
    ∃ y, ExecWithin W terminalWeightArrayCode x y (terminalWeightArrayBudget jStar depth) ∧
      (∀ i : Fin (2 ^ depth), y.mem (out + i.val) = stageWord jStar (terminalWeightFormula depth trace i 1)) ∧
      ∀ a < out, y.mem a = x.mem a := by
  obtain ⟨y, hy, hWords, hf⟩ := terminalWeightArrayCode_execBounded hstages hnodes trace
    hW hx64 hx65 hx66 hx67 hx68 hfit hRoot hMod hTemp (le_max_left _ _) (le_max_right _ _) hWords hLen hReady
  exact ⟨y, hy.toExecWithin, hWords, hf⟩

end DesignPIR.Lib.TwoServers
