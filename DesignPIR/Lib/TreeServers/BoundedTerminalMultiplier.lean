import DesignPIR.Lib.TreeServers.PrepRegionSource

/-! Write the decoded stage's scalar row with an independently placed arithmetic workspace. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM RamKit Summaries SummariesAlt Tables TwoServers

/-- The three interpolation rows and their extra endpoint words. -/
def terminalMultiplierScratchWords (top : ℕ) : ℕ :=
  3 * terminalArithmeticCapacity top + 2

private abbrev terminalMultiplierRunBank : Fin 72 → Fin 89 := Fin.castAdd 17

private def terminalMultiplierArithmeticBank (i : Fin 74) : Fin 89 :=
  if i.val = 67 then 87 else if i.val = 68 then 88 else i.castAdd 15

private theorem terminalMultiplierArithmeticBank_val (i : Fin 74) :
    (terminalMultiplierArithmeticBank i).val = if i.val = 67 then 87 else if i.val = 68 then 88 else i.val := by
  by_cases h67 : i.val = 67 <;> by_cases h68 : i.val = 68 <;>
    simp [terminalMultiplierArithmeticBank, h67, h68]

private theorem terminalMultiplierArithmeticBank_inj : Function.Injective terminalMultiplierArithmeticBank := by
  intro i j h
  apply Fin.ext
  have hv := congrArg Fin.val h
  simp only [terminalMultiplierArithmeticBank_val] at hv
  split at hv <;> split at hv <;> (try split at hv) <;> (try split at hv) <;> omega

private theorem terminalMultiplierArithmeticBank_low {i : Fin 74} (hi : i.val < 67) :
    terminalMultiplierArithmeticBank i = i.castAdd 15 := by
  simp [terminalMultiplierArithmeticBank, show i.val ≠ 67 by omega, show i.val ≠ 68 by omega]

private theorem terminalMultiplierArithmeticBank_ne (i : Fin 74) {r : Fin 89}
    (hr : r = 67 ∨ r = 68) : terminalMultiplierArithmeticBank i ≠ r := by
  intro h
  have hv := congrArg Fin.val h
  rw [terminalMultiplierArithmeticBank_val] at hv
  rcases hr with rfl | rfl <;> split at hv <;> (try split at hv) <;> omega

private theorem terminalMultiplierArithmetic_comap (x : Data 89) :
    (x.comap terminalMultiplierArithmeticBank).comap (Fin.castAdd 10) =
      (x.comap terminalMultiplierRunBank).comap terminalArrayBank := by
  refine Data.ext ?_ rfl
  funext i
  change x.regs (terminalMultiplierArithmeticBank (i.castAdd 10)) =
    x.regs (terminalMultiplierRunBank (terminalArrayBank i))
  rw [terminalMultiplierArithmeticBank_low (i := i.castAdd 10) (i.isLt.trans (by decide))]
  rfl

/-- Read the retained degree-indexed modulus table through register 14 and the
preorder through registers 64–66. Registers 67 and 68 give the row count and base,
and register 69 supplies a disjoint arithmetic scratch base. -/
def boundedTerminalMultiplierCode (jStar : ℕ) : Code Basis.standard 89 :=
  .seq (.op (.const 87 0)) <|
    .seq (.op (.copy 88 69)) <|
    .seq ((prepTerminalArithmeticCode jStar).rename terminalMultiplierArithmeticBank)
      (terminalWeightArrayCode.rename terminalMultiplierRunBank)

set_option maxHeartbeats 1300000 in
theorem bounded_terminal_multiplier_code_execBounded {W L jStar depth root out scratch : ℕ}
    {stages : TruncationStages jStar depth} {x : Data 89}
    (hstages : TruncationStages.Valid depth stages)
    (hnodes : TruncationStages.UsesNodes canonicalNodeChoice depth stages)
    (trace : TruncationTrace jStar depth stages) (ht : TruncationTrace.Valid depth trace)
    (hW : 0 < W) (hDegree : stageFieldDegree (jStar + depth) < W)
    (hWidth : lagrangeWidth (jStar + depth) ≤ W)
    (hRoot : x.regs 64 = root) (hSpan : x.regs 65 = nodeWorkspaceWords jStar depth)
    (hDepth : x.regs 66 = depth) (hCount : x.regs 67 = 2 ^ depth) (hOut : x.regs 68 = out)
    (hScratch : x.regs 69 = scratch)
    (hModFit : Fits W (x.regs 14 + stageFieldDegree (jStar + depth)))
    (hModBefore : x.regs 14 + stageFieldDegree (jStar + depth) < out)
    (hMod : DegreeModuliAt (x.regs 14) (stageFieldDegree (jStar + depth)) x.mem)
    (hRootOut : root + nodeWorkspaceWords jStar depth ≤ out) (hOutScratch : out + 2 ^ depth ≤ scratch)
    (hFit : Fits W (scratch + terminalMultiplierScratchWords (jStar + depth)))
    (hBelow : scratch + terminalMultiplierScratchWords (jStar + depth) ≤ L)
    (hWords : Block.HoldsList root (decodedPathOfTrace depth trace).workspaceWords x.mem) :
    ∃ y, ExecBounded W L (boundedTerminalMultiplierCode jStar) x y (14 + terminalWeightArrayBudget jStar depth) ∧
      (∀ i : Fin (2 ^ depth), y.mem (out + i.val) = stageWord jStar (terminalWeightFormula depth trace i 1)) ∧
      ∀ addr, OutsideWords out (2 ^ depth) addr →
        OutsideWords scratch (terminalMultiplierScratchWords (jStar + depth)) addr → y.mem addr = x.mem addr := by
  let top := jStar + depth
  let span := nodeWorkspaceWords jStar depth
  let d := 2 ^ depth
  let a := x.set 87 0
  let b := a.set 88 (a.regs 69)
  have ha : ExecBounded W L (.op (.const 87 0) : Code Basis.standard 89) x a 1 :=
    ExecBounded.const (fits_zero W)
  have hb : ExecBounded W L (.op (.copy 88 69) : Code Basis.standard 89) a b 1 :=
    ExecBounded.copy
  have hbLow (i : Fin 89) (hi : i.val < 87) : b.regs i = x.regs i := by
    have h87 : i ≠ 87 := by rintro rfl; omega
    have h88 : i ≠ 88 := by rintro rfl; omega
    simp only [b, a, Data.set_regs_of_ne h87, Data.set_regs_of_ne h88]
  have hb66 : (b.comap terminalMultiplierArithmeticBank).regs 66 = depth :=
    (hbLow 66 (by decide)).trans hDepth
  have hb67 : (b.comap terminalMultiplierArithmeticBank).regs 67 = 0 := by
    change b.regs 87 = 0
    simp [b, a, Data.set]
  have hb68 : (b.comap terminalMultiplierArithmeticBank).regs 68 = scratch := by
    change b.regs 88 = scratch
    simp [b, a, Data.set, hScratch]
  have hArithFit : Fits W (scratch + 0 + 3 * terminalArithmeticCapacity top + 2) := by
    simpa only [terminalMultiplierScratchWords, Nat.add_zero, Nat.add_assoc] using hFit
  obtain ⟨c, hc, hcResult, hcRegs⟩ := ExecWithin.rename_post terminalMultiplierArithmeticBank_inj
    (prep_terminal_arithmetic_code_execWithin hW hb66 hb67 hb68 hArithFit)
  have hcBounded : ExecBounded W L ((prepTerminalArithmeticCode jStar).rename terminalMultiplierArithmeticBank) b c 12 := by
    refine ExecBounded.of_execWithin_regOnly ?_ hc
    simp [prepTerminalArithmeticCode, Code.rename, Op.rename, IsRegOnlyCode, IsRegOnlyOp, Op.bin]
  have hcKeep (i : Fin 74) (hi : i.val < 67)
      (h15 : i ≠ 15) (h16 : i ≠ 16) (h17 : i ≠ 17) (h19 : i ≠ 19) :
      c.regs (i.castAdd 15) = x.regs (i.castAdd 15) := by
    have he := hcResult.registers i h15 h16 h17 h19 (by rintro rfl; omega) (by rintro rfl; omega)
    change c.regs (terminalMultiplierArithmeticBank i) = b.regs (terminalMultiplierArithmeticBank i) at he
    rw [terminalMultiplierArithmeticBank_low hi] at he
    exact he.trans (hbLow _ (by change i.val < 87; omega))
  have hc14 : c.regs 14 = x.regs 14 := hcKeep 14 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hc64 : c.regs 64 = root :=
    (hcKeep 64 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hRoot
  have hc65 : c.regs 65 = span :=
    (hcKeep 65 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hSpan
  have hc66 : c.regs 66 = depth :=
    (hcKeep 66 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hDepth
  have hc67 : c.regs 67 = d :=
    (hcRegs 67 (fun i => terminalMultiplierArithmeticBank_ne i (Or.inl rfl))).trans
      ((hbLow 67 (by decide)).trans hCount)
  have hc68 : c.regs 68 = out :=
    (hcRegs 68 (fun i => terminalMultiplierArithmeticBank_ne i (Or.inr rfl))).trans
      ((hbLow 68 (by decide)).trans hOut)
  have hc15 : c.regs 15 = scratch := hcResult.nodes.trans (Nat.add_zero _)
  have hc17 : c.regs 17 =
      scratch + terminalArithmeticCapacity top + terminalArithmeticCapacity top + 1 := by
    have he := hcResult.bits
    change c.regs 17 = _ at he
    simpa only [Nat.add_zero] using he
  have hc19 : c.regs 19 = terminalArithmeticCapacity top := hcResult.capacity
  have hcEnd : c.regs 17 + (c.regs 19 + 1) = scratch + terminalMultiplierScratchWords top := by
    rw [hc17, hc19]
    unfold terminalMultiplierScratchWords
    omega
  have hcMem : c.mem = x.mem := hcResult.memory
  have hLen := (geometryWorkspace_decodedPathOfTrace hstages trace ht).length_words
  have hcWords : HasWorkspaceWords c.mem root (decodedPathOfTrace depth trace).workspaceWords := by
    intro i hi
    rw [hcMem]
    exact hWords.get i hi
  have hb14 : (b.comap terminalMultiplierArithmeticBank).regs 14 = x.regs 14 := hbLow 14 (by decide)
  have hModScratch : x.regs 14 + stageFieldDegree top < scratch :=
    hModBefore.trans_le ((Nat.le_add_right out d).trans hOutScratch)
  have hcReady := prep_terminal_arithmetic_ready hcResult hDegree hWidth
    (hb14.symm ▸ hModFit) (hb14.symm ▸ hMod) (hb14.symm ▸ hModScratch)
    (hRootOut.trans ((Nat.le_add_right out d).trans hOutScratch)) hArithFit
  rw [terminalMultiplierArithmetic_comap] at hcReady
  have hScratchBelow : scratch ≤ L :=
    (Nat.le_add_right _ _).trans hBelow
  obtain ⟨y, hy, ⟨hyWords, hyFrame⟩, _⟩ := TreeMain.execBounded_rename_post
    (x := c) (Fin.castAdd_injective 72 17) (Q := fun z =>
      (∀ i : Fin d, z.mem (out + i.val) = stageWord jStar (terminalWeightFormula depth trace i 1)) ∧
      ∀ addr, OutsideWords out d addr → OutsideWords scratch (terminalMultiplierScratchWords top) addr →
        z.mem addr = c.mem addr) (by
      obtain ⟨z, hz, hzWords, _, hzFrame⟩ := terminalWeightArrayCode_execBounded_frame
        (x := c.comap terminalMultiplierRunBank) hstages hnodes trace hW hc64 hc65 hc66 hc67 hc68
        (hFit.of_le (hOutScratch.trans (Nat.le_add_right _ _))) hRootOut
        (hc14.symm ▸ hModBefore) (hc15.symm ▸ hOutScratch) (hOutScratch.trans hScratchBelow)
        (hcEnd.symm ▸ hBelow) hcWords hLen hcReady
      refine ⟨z, hz, hzWords, ?_⟩
      intro addr hRow hWork
      apply hzFrame addr hRow
      change addr < c.regs 15 ∨ c.regs 17 + (c.regs 19 + 1) ≤ addr
      rw [hc15, hcEnd]
      exact hWork)
  refine ⟨y, (ha.seq (hb.seq (hcBounded.seq hy))).mono (by omega), hyWords, ?_⟩
  intro addr hRow hWork
  exact (hyFrame addr hRow hWork).trans (congrFun hcMem addr)

end DesignPIR.Lib.TreeServers
