import DesignPIR.Lib.TreeMain.BoundedCalls
import DesignPIR.Lib.RamKit.FieldOps
import DesignPIR.Lib.Summaries.FunctionalWeights
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop

/-! # In-place coefficient rows for products of linear factors -/

namespace DesignPIR.Lib.SummariesAlt

open Cslib.WordRAM RamKit Summaries

open DesignPIR.Lib.TreeMain

private theorem execBounded_loop_invariant {B : Basis} {r W L T : ℕ} {cond : Cond r}
    {body : Code B r} {x : Data r} (I : Data r → Prop) (μ : Data r → ℕ)
    (hbody : ∀ x, I x → cond.Holds x → ∃ y, ExecBounded W L body x y T ∧ I y ∧ μ y < μ x)
    (hx : I x) :
    ∃ y, ExecBounded W L (.loop cond body) x y (μ x * (T + 2) + 2) ∧ I y ∧ ¬cond.Holds y := by
  induction hm : μ x using Nat.strong_induction_on generalizing x with
  | _ m ih =>
    subst hm
    by_cases hc : cond.Holds x
    · obtain ⟨y, hy, hIy, hμ⟩ := hbody x hx hc
      obtain ⟨z, hz, hIz, hcz⟩ := ih (μ y) hμ hIy rfl
      refine ⟨z, (ExecBounded.loop_iter hc hy hz).mono ?_, hIz, hcz⟩
      have := Nat.mul_le_mul_right (T + 2) (Nat.succ_le_of_lt hμ)
      rw [Nat.succ_mul] at this
      omega
    · exact ⟨x, (ExecBounded.loop_exit hc).mono (by omega), hx, hc⟩


private def rowMulBank : Fin 9 → Fin 20 := ![12, 13, 3, 4, 14, 15, 16, 17, 18]

private theorem rowMulBank_injective : Function.Injective rowMulBank := by decide

private theorem rowMulBank_low : ∀ i : Fin 9,
    (rowMulBank i).val < 12 → rowMulBank i = 3 ∨ rowMulBank i = 4 := by decide

private def multiplyAtSetup (address : Fin 20) : Code Basis.standard 20 :=
  .seq (.op (.load 12 address)) (.op (.copy 13 9))

private def multiplyAtCode (address : Fin 20) : Code Basis.standard 20 :=
  .seq (multiplyAtSetup address) (fieldMulCode.rename rowMulBank)

private def updateHighSetup : Code Basis.standard 20 :=
  .op (Op.bin .add 10 2 8)

private def updateHighLower : Code Basis.standard 20 :=
  .seq (.op (Op.bin .sub 19 10 6)) (.op (.load 11 19))

private def storeAndStep (source : Fin 20) : Code Basis.standard 20 :=
  .seq (.op (.store 10 source)) (.op (Op.bin .sub 8 8 6))

private def updateHighCode : Code Basis.standard 20 :=
  .seq updateHighSetup <|
  .seq (multiplyAtCode 10) <|
  .seq updateHighLower <|
  .seq (.op (Op.bin .xor 14 11 14)) (storeAndStep 14)

private def updateZeroCode : Code Basis.standard 20 :=
  .seq (multiplyAtCode 2) (.op (.store 2 14))

/-- Multiply an existing coefficient row by one linear factor. Registers 1 and 2
give its maximum coefficient index and base address, registers 3 and 4 give the
monic stage modulus and degree, and registers 5, 6, and 9 hold zero, one, and the node. -/
def multiplyLagrangeRowCode : Code Basis.standard 20 :=
  .seq (.op (.copy 8 1)) <|
  .seq (.loop (.lt 5 8) updateHighCode) updateZeroCode

private def clearHighCode : Code Basis.standard 20 :=
  .seq (.op (Op.bin .add 10 2 8)) <|
  storeAndStep 5

private def initializeRowSetup : Code Basis.standard 20 :=
  .seq (.op (.const 5 0)) <|
  .seq (.op (.const 6 1)) <|
  .seq (.op (.const 7 0)) (.op (.copy 8 1))

private def initializeRowCode : Code Basis.standard 20 :=
  .seq initializeRowSetup (.seq (.loop (.lt 5 8) clearHighCode) (.op (.store 2 6)))

private def readNodeCode : Code Basis.standard 20 :=
  .seq (.op (Op.bin .add 10 0 7)) (.op (.load 9 10))

private def rowLoopBody : Code Basis.standard 20 :=
  .seq readNodeCode <|
  .seq multiplyLagrangeRowCode (.op (Op.bin .add 7 7 6))

/-- Compute the coefficient row of the product of the linear factors at the input
nodes. Registers 0 through 4 hold the node base address, node count, row base
address, monic stage modulus, and stage field degree. Each node and coefficient
occupies one word. The row has one more cell than the node list. -/
def lagrangeRowCode : Code Basis.standard 20 :=
  .seq initializeRowCode (.loop (.lt 7 1) rowLoopBody)

private theorem rowFieldMul_exec {j W : ℕ} (hW : stageFieldDegree j < W)
    (x : Data 20) (a b : StageField j) (ha : x.regs 12 = stageWord j a)
    (hb : x.regs 13 = stageWord j b)
    (hm : x.regs 3 = stageModulus j) (hd : x.regs 4 = stageFieldDegree j) :
    ∃ y, ExecWithin W (fieldMulCode.rename rowMulBank) x y (11 * stageFieldDegree j + 6) ∧
      y.regs 14 = stageWord j (a * b) ∧
      (∀ r : Fin 20, r.val < 12 → y.regs r = x.regs r) ∧ y.mem = x.mem := by
  obtain ⟨y, hy, hpost, hframe⟩ := ExecWithin.rename_post rowMulBank_injective
    (stage_word_mul_code_exec_within j (x := x.comap rowMulBank) hW a b ha hb hm hd)
  have hy14 : y.regs 14 = stageWord j (a * b) := hpost.1
  have hy3 : y.regs 3 = x.regs 3 := hpost.2.1.trans hm.symm
  have hy4 : y.regs 4 = x.regs 4 := hpost.2.2.1.trans hd.symm
  have hym : y.mem = x.mem := hpost.2.2.2
  refine ⟨y, hy, hy14, ?_, hym⟩
  intro r hr
  by_cases h3 : r = 3
  · simpa only [h3] using hy3
  by_cases h4 : r = 4
  · simpa only [h4] using hy4
  apply hframe r
  intro i he
  rcases rowMulBank_low i (he.symm ▸ hr) with h | h
  · exact h3 (he.symm.trans h)
  · exact h4 (he.symm.trans h)

private theorem multiplyAtCode_exec_bounded {j W L : ℕ} (hW : stageFieldDegree j < W)
    (x : Data 20) (address : Fin 20) (hbound : x.regs address < L) (a z : StageField j)
    (ha : x.mem (x.regs address) = stageWord j a) (hz : x.regs 9 = stageWord j z)
    (hmod : x.regs 3 = stageModulus j) (hdeg : x.regs 4 = stageFieldDegree j) :
    ∃ y, ExecBounded W L (multiplyAtCode address) x y (11 * stageFieldDegree j + 8) ∧
      y.regs 14 = stageWord j (a * z) ∧
      (∀ r : Fin 20, r.val < 12 → y.regs r = x.regs r) ∧ y.mem = x.mem := by
  let p := x.set 12 (stageWord j a)
  let q := p.set 13 (stageWord j z)
  have hsetup : ExecBounded W L (multiplyAtSetup address) x q 2 := by
    unfold multiplyAtSetup
    have hp := ExecBounded.load (B := Basis.standard) (w := W) (x := x) (d := 12) hbound
    rw [ha] at hp
    have hcopy : ExecBounded (B := Basis.standard) W L (.op (.copy 13 9)) p q 1 := by
      have h := ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := p) (d := 13) (s := 9)
      simpa only [q, p, Data.set_regs_of_ne (by decide : (9 : Fin 20) ≠ 12), hz] using h
    exact hp.seq hcopy
  obtain ⟨y, hy, hprod, hkeep, hmem⟩ := rowFieldMul_exec hW q a z
    (by simp [q, p, Data.set_regs]) (Data.set_regs_self _ _ _)
    (by simp [q, p, Data.set_regs, hmod]) (by simp [q, p, Data.set_regs, hdeg])
  refine ⟨y, (hsetup.seq (ExecBounded.of_execWithin_regOnly (by decide) hy)).mono (by omega), hprod, ?_, hmem⟩
  intro r hr
  rw [hkeep r hr]
  have h12 : r ≠ 12 := by
    intro he
    rw [he] at hr
    exact (by decide : ¬ 12 < 12) hr
  have h13 : r ≠ 13 := by
    intro he
    rw [he] at hr
    exact (by decide : ¬ 13 < 12) hr
  simp only [q, p, Data.set_regs_of_ne h12, Data.set_regs_of_ne h13]


/-- The high coefficients are the former lower coefficients minus the node times the
former coefficients. Characteristic two turns both operations into field-word XOR. -/
private noncomputable def timesLinear {j : ℕ} (z : StageField j) (row : ℕ → StageField j) :
    ℕ → StageField j
  | 0 => row 0 * z
  | i + 1 => row i + row (i + 1) * z

private def RowRegisterFrame (x y : Data 20) : Prop :=
  ∀ r : Fin 20, r.val < 10 → r ≠ 8 → y.regs r = x.regs r

private def RowMemoryFrame (base count : ℕ) (x y : Data 20) : Prop :=
  ∀ a, a < base ∨ base + count < a → y.mem a = x.mem a

private theorem storeAndStep_exec_bounded {W L : ℕ} (x : Data 20) (source : Fin 20)
    (hone : x.regs 6 = 1) (hcounter : Fits W (x.regs 8)) (hbound : x.regs 10 < L) :
    ∃ y, ExecBounded W L (storeAndStep source) x y 2 ∧
      y.regs 8 = x.regs 8 - 1 ∧ RowRegisterFrame x y ∧
      y.mem = Function.update x.mem (x.regs 10) (x.regs source) := by
  let y := (x.write (x.regs 10) (x.regs source)).set 8 (x.regs 8 - 1)
  have hf := hcounter.of_le (Nat.sub_le _ 1)
  have hex : ExecBounded W L (storeAndStep source) x y 2 := by
    unfold storeAndStep
    let p := x.write (x.regs 10) (x.regs source)
    have hstore := ExecBounded.store (B := Basis.standard) (w := W) (x := x) (s := source) hbound
    have hstep : ExecBounded W L (.op (.bin .sub 8 8 6)) p y 1 := by
      refine ExecBounded.of_execWithin_regOnly (by decide) ?_
      wram_exec [p, hone, hf]
    exact hstore.seq hstep
  refine ⟨y, hex, Data.set_regs_self _ _ _, ?_, rfl⟩
  intro r _ hr
  simpa only [y, Data.write_regs_apply] using
    (Data.set_regs_of_ne (x := x.write (x.regs 10) (x.regs source)) hr (x.regs 8 - 1))


private theorem updateHighCode_exec_bounded {j W L : ℕ} (hW : stageFieldDegree j < W)
    (x : Data 20) (z high low : StageField j)
    (hi : 0 < x.regs 8) (haddr : Fits W (x.regs 2 + x.regs 8)) (hbound : x.regs 2 + x.regs 8 < L)
    (hhigh : x.mem (x.regs 2 + x.regs 8) = stageWord j high)
    (hlow : x.mem (x.regs 2 + (x.regs 8 - 1)) = stageWord j low)
    (hz : x.regs 9 = stageWord j z) (hm : x.regs 3 = stageModulus j)
    (hd : x.regs 4 = stageFieldDegree j) (h1 : x.regs 6 = 1) :
    ∃ y, ExecBounded W L updateHighCode x y (11 * stageFieldDegree j + 14) ∧
      y.regs 8 = x.regs 8 - 1 ∧ RowRegisterFrame x y ∧
      y.mem = Function.update x.mem (x.regs 2 + x.regs 8) (stageWord j (low + high * z)) := by
  let u := x.set 10 (x.regs 2 + x.regs 8)
  have hpre : ExecBounded W L updateHighSetup x u 1 := by
    unfold updateHighSetup
    exact ExecBounded.bin haddr
  obtain ⟨v, hv, hvprod, hvregs, hvmem⟩ := multiplyAtCode_exec_bounded hW u 10 (by simpa [u, Data.set_regs] using hbound) high z
    (by simpa only [u, Data.set_regs_self, Data.set_mem_apply] using hhigh)
    (by simpa only [u, Data.set_regs_of_ne (by decide : (9 : Fin 20) ≠ 10)] using hz)
    (by simpa only [u, Data.set_regs_of_ne (by decide : (3 : Fin 20) ≠ 10)] using hm)
    (by simpa only [u, Data.set_regs_of_ne (by decide : (4 : Fin 20) ≠ 10)] using hd)
  have heq (r : Fin 20) (hr : r.val < 10) : v.regs r = x.regs r := by
    have hne : r ≠ 10 := by
      intro he
      rw [he] at hr
      exact (by decide : ¬ 10 < 10) hr
    exact (hvregs r (by omega)).trans (Data.set_regs_of_ne hne _)
  have hvaddr : v.regs 10 = x.regs 2 + x.regs 8 := (hvregs 10 (by decide)).trans (Data.set_regs_self _ _ _)
  have hvone : v.regs 6 = 1 := (heq 6 (by decide)).trans h1
  have hvlo : v.regs 10 - v.regs 6 = x.regs 2 + (x.regs 8 - 1) := by omega
  have hfitLow : Fits W (x.regs 2 + (x.regs 8 - 1)) := haddr.of_le (by omega)
  have hvload : v.mem (x.regs 2 + (x.regs 8 - 1)) = stageWord j low := by
    rw [hvmem, Data.set_mem_apply, hlow]
  let p := (v.set 19 (x.regs 2 + (x.regs 8 - 1))).set 11 (stageWord j low)
  have hp : ExecBounded W L updateHighLower v p 2 := by
    unfold updateHighLower
    let t := v.set 19 (x.regs 2 + (x.regs 8 - 1))
    have ht : ExecBounded W L (.op (.bin .sub 19 10 6)) v t 1 := by
      refine ExecBounded.of_execWithin_regOnly (by decide) ?_
      wram_exec [hvlo, hfitLow]
    have hload := ExecBounded.load (B := Basis.standard) (w := W) (L := L)
      (x := t) (a := 19) (d := 11) (by change x.regs 2 + (x.regs 8 - 1) < L; omega)
    simpa only [p, t, Data.set_regs_self, Data.set_mem_apply, hvload] using ht.seq hload
  have hx : Exec W (.op (Op.bin .xor 14 11 14)) p
      (p.set 14 (stageWord j (low + high * z))) 1 :=
    stage_add_exec j hW.le (Data.set_regs_self _ _ _)
      (by simpa [p, Data.set_regs] using hvprod)
  let q := p.set 14 (stageWord j (low + high * z))
  have hq6 : q.regs 6 = 1 := by simp [q, p, Data.set_regs, hvone]
  have hq8 : q.regs 8 = x.regs 8 := by simp [q, p, Data.set_regs, heq 8 (by decide)]
  have hqfit : Fits W (q.regs 8) := by rw [hq8]; exact haddr.of_le (by omega)
  obtain ⟨y, hy, hyidx, hyregs, hymem⟩ := storeAndStep_exec_bounded q 14 hq6 hqfit (by simpa [q, p, Data.set_regs, hvaddr] using hbound)
  refine ⟨y, (hpre.seq (hv.seq (hp.seq ((ExecBounded.of_execWithin_regOnly (by decide) hx.within).seq hy)))).mono (by omega),
    hyidx.trans (congrArg (fun i => i - 1) hq8), ?_, ?_⟩
  · intro r hr hr8
    rw [hyregs r hr hr8]
    have hne (s : Fin 20) (hs : 10 ≤ s.val) : r ≠ s := by
      intro h
      rw [h] at hr
      omega
    simp only [q, p, Data.set_regs_of_ne (hne 14 (by decide)), Data.set_regs_of_ne (hne 11 (by decide)),
      Data.set_regs_of_ne (hne 19 (by decide)), heq r hr]
  · simpa [q, p, u, Data.set_regs, hvaddr, hvmem] using hymem


private theorem updateZeroCode_exec_bounded {j W L : ℕ} (hW : stageFieldDegree j < W)
    (x : Data 20) (z constant : StageField j) (hbound : x.regs 2 < L)
    (hc : x.mem (x.regs 2) = stageWord j constant)
    (hz : x.regs 9 = stageWord j z) (hm : x.regs 3 = stageModulus j) (hd : x.regs 4 = stageFieldDegree j) :
    ∃ y, ExecBounded W L updateZeroCode x y (11 * stageFieldDegree j + 9) ∧
      RowRegisterFrame x y ∧
      y.mem = Function.update x.mem (x.regs 2) (stageWord j (constant * z)) := by
  obtain ⟨u, hu, hu14, hureg, hum⟩ := multiplyAtCode_exec_bounded hW x 2 hbound constant z hc hz hm hd
  let y := u.write (u.regs 2) (u.regs 14)
  have hy : ExecBounded (B := Basis.standard) W L (.op (.store 2 14)) u y 1 := ExecBounded.store (by rwa [hureg 2 (by decide)])
  refine ⟨y, (hu.seq hy).mono (by omega), ?_, ?_⟩
  · intro r hr _
    exact hureg r (by omega)
  · simp only [y, Data.write_mem, hum, hureg 2 (by decide), hu14]


private theorem timesLinear_of_pos {j : ℕ} (z : StageField j) (row : ℕ → StageField j)
    {i : ℕ} (hi : 0 < i) : timesLinear z row i = row (i - 1) + row i * z := by
  cases i with
  | zero => omega
  | succ => rfl

private theorem timesLinear_eq {j : ℕ} (z : StageField j) (row : ℕ → StageField j) :
    timesLinear z row = shiftSubtract z row := by
  funext i
  cases i with
  | zero => exact (CharTwo.neg_eq _).symm
  | succ => exact (CharTwo.sub_eq_add _ _).symm

/-- One multiplication by a linear factor takes a descending pass through the row
and one final update of the constant coefficient. It preserves memory outside the row,
as well as the supplied addresses, field parameters, node, and outer loop index. -/
theorem multiplyLagrangeRowCode_exec_bounded {j W L : ℕ} (hW : stageFieldDegree j < W)
    (x : Data 20) (z : StageField j) (row : ℕ → StageField j)
    (hz : x.regs 9 = stageWord j z) (hm : x.regs 3 = stageModulus j)
    (hd : x.regs 4 = stageFieldDegree j) (h0 : x.regs 5 = 0) (h1 : x.regs 6 = 1)
    (ha : Fits W (x.regs 2 + x.regs 1)) (hbound : x.regs 2 + x.regs 1 < L)
    (hrow : ∀ i ≤ x.regs 1, x.mem (x.regs 2 + i) = stageWord j (row i)) :
    ∃ y, ExecBounded W L multiplyLagrangeRowCode x y
      (x.regs 1 * (11 * stageFieldDegree j + 16) + 11 * stageFieldDegree j + 12) ∧
      (∀ i ≤ x.regs 1, y.mem (x.regs 2 + i) = stageWord j (shiftSubtract z row i)) ∧
      (∀ r : Fin 20, r.val < 10 → r ≠ 8 → y.regs r = x.regs r) ∧
      (∀ a, a < x.regs 2 ∨ x.regs 2 + x.regs 1 < a → y.mem a = x.mem a) := by
  let M := x.regs 1
  let base := x.regs 2
  let I (u : Data 20) := u.regs 8 ≤ M ∧ RowRegisterFrame x u ∧ RowMemoryFrame base M x u ∧
    ∀ i ≤ M, u.mem (base + i) = stageWord j (if i ≤ u.regs 8 then row i else timesLinear z row i)
  have body (a : Data 20) (hI : I a) (hcond : (Cond.lt 5 8).Holds a) :
      ∃ b, ExecBounded W L updateHighCode a b (11 * stageFieldDegree j + 14) ∧ I b ∧
        b.regs 8 < a.regs 8 := by
    obtain ⟨hle, hframe, hmframe, hmem⟩ := hI
    have hbase : a.regs 2 = base := hframe 2 (by decide) (by decide)
    have hpos : 0 < a.regs 8 := by
      simpa only [Cond.holds_lt, hframe 5 (by decide) (by decide), h0] using hcond
    have haddr : Fits W (a.regs 2 + a.regs 8) := by rw [hbase]; exact ha.of_le (by omega)
    have hcurr := hmem (a.regs 8) hle
    have hprev := hmem (a.regs 8 - 1) (by omega)
    simp only [ite_eq_left le_rfl, ite_eq_left (Nat.sub_le _ _), ← hbase] at hcurr hprev
    obtain ⟨b, hb, hbidx, hbframe, hbmem⟩ := updateHighCode_exec_bounded (L := L) hW a z
      (row (a.regs 8)) (row (a.regs 8 - 1)) hpos haddr (by rw [hbase]; dsimp [base, M] at *; omega) hcurr hprev
      ((hframe 9 (by decide) (by decide)).trans hz) ((hframe 3 (by decide) (by decide)).trans hm)
      ((hframe 4 (by decide) (by decide)).trans hd) ((hframe 6 (by decide) (by decide)).trans h1)
    refine ⟨b, hb, ⟨by omega, fun r hr hne => (hbframe r hr hne).trans (hframe r hr hne), ?_, ?_⟩,
      by omega⟩
    · intro i hi
      rw [hbmem, hbase, Function.update_of_ne (show i ≠ base + a.regs 8 by omega)]
      exact hmframe i hi
    · intro i hi
      rw [hbmem, hbase, hbidx]
      by_cases he : i = a.regs 8
      · subst i
        rw [Function.update_self, ite_eq_right (by omega), timesLinear_of_pos z row hpos]
      · rw [Function.update_of_ne (show base + i ≠ base + a.regs 8 by omega), hmem i hi]
        simp only [show (i ≤ a.regs 8 - 1) ↔ i ≤ a.regs 8 by omega]
  let p := x.set 8 M
  have hp : ExecBounded (B := Basis.standard) W L (.op (.copy 8 1)) x p 1 := ExecBounded.copy
  have hpidx : p.regs 8 = M := Data.set_regs_self _ _ _
  have hpI : I p := by
    refine ⟨hpidx.le, fun r _ hn => Data.set_regs_of_ne hn _, fun _ _ => rfl, ?_⟩
    intro i hi
    simp only [p, Data.set_mem_apply, hpidx, ite_eq_left hi]
    exact hrow i hi
  obtain ⟨q, hq, ⟨_, hqframe, hqmframe, hqmem⟩, hstop⟩ :=
    execBounded_loop_invariant (cond := .lt 5 8) I (fun a => a.regs 8) body hpI
  have hqidx : q.regs 8 = 0 := by
    simp only [Cond.holds_lt, hqframe 5 (by decide) (by decide), h0, not_lt, Nat.le_zero] at hstop
    exact hstop
  have hqbase := hqframe 2 (by decide) (by decide)
  have hqc : q.mem (q.regs 2) = stageWord j (row 0) := by
    simpa only [hqbase, base, Nat.add_zero, hqidx, zero_le, ite_true] using hqmem 0 (Nat.zero_le _)
  obtain ⟨y, hy, hyframe, hymem⟩ := updateZeroCode_exec_bounded (L := L) hW q z (row 0) (by rw [hqbase]; omega) hqc
    ((hqframe 9 (by decide) (by decide)).trans hz) ((hqframe 3 (by decide) (by decide)).trans hm)
    ((hqframe 4 (by decide) (by decide)).trans hd)
  refine ⟨y, (hp.seq (hq.seq hy)).mono ?_, ?_,
    fun r hr hn => (hyframe r hr hn).trans (hqframe r hr hn), ?_⟩
  · rw [hpidx]
    rw [show 11 * stageFieldDegree j + 14 + 2 = 11 * stageFieldDegree j + 16 by omega]
    exact le_of_eq (by dsimp only [M]; omega)
  · intro i hi
    rw [hymem, hqbase, ← timesLinear_eq z row]
    by_cases h : i = 0
    · subst i
      rw [Nat.add_zero, Function.update_self, timesLinear]
    · rw [Function.update_of_ne (show x.regs 2 + i ≠ base by dsimp [base]; omega)]
      simpa only [base, hqidx, ite_eq_right (show ¬ i ≤ 0 by omega)] using hqmem i hi
  · intro a h
    rw [hymem, hqbase, Function.update_of_ne (show a ≠ base by dsimp [M, base] at *; omega)]
    exact hqmframe a h

theorem multiplyLagrangeRowCode_exec {j W : ℕ} (hW : stageFieldDegree j < W)
    (x : Data 20) (z : StageField j) (row : ℕ → StageField j)
    (hz : x.regs 9 = stageWord j z) (hm : x.regs 3 = stageModulus j)
    (hd : x.regs 4 = stageFieldDegree j) (h0 : x.regs 5 = 0) (h1 : x.regs 6 = 1)
    (ha : Fits W (x.regs 2 + x.regs 1))
    (hrow : ∀ i ≤ x.regs 1, x.mem (x.regs 2 + i) = stageWord j (row i)) :
    ∃ y, ExecWithin W multiplyLagrangeRowCode x y
      (x.regs 1 * (11 * stageFieldDegree j + 16) + 11 * stageFieldDegree j + 12) ∧
      (∀ i ≤ x.regs 1, y.mem (x.regs 2 + i) = stageWord j (shiftSubtract z row i)) ∧
      (∀ r : Fin 20, r.val < 10 → r ≠ 8 → y.regs r = x.regs r) ∧
      (∀ a, a < x.regs 2 ∨ x.regs 2 + x.regs 1 < a → y.mem a = x.mem a) := by
  obtain ⟨y, hy, hpost⟩ := multiplyLagrangeRowCode_exec_bounded (L := 2 ^ W) hW x z row hz hm hd h0 h1 ha ha hrow
  exact ⟨y, hy.toExecWithin, hpost⟩


private theorem clearHighCode_exec_bounded {W L : ℕ} (x : Data 20) (h0 : x.regs 5 = 0) (h1 : x.regs 6 = 1)
    (haddr : Fits W (x.regs 2 + x.regs 8)) (hbound : x.regs 2 + x.regs 8 < L) :
    ∃ y, ExecBounded W L clearHighCode x y 3 ∧
      y.regs 8 = x.regs 8 - 1 ∧ RowRegisterFrame x y ∧
      y.mem = Function.update x.mem (x.regs 2 + x.regs 8) 0 := by
  let p := x.set 10 (x.regs 2 + x.regs 8)
  have hp : ExecBounded W L updateHighSetup x p 1 := ExecBounded.bin haddr
  have hframe : RowRegisterFrame x p := by
    intro r hr _
    have hne : r ≠ 10 := by
      intro he
      rw [he] at hr
      exact (by decide : ¬ 10 < 10) hr
    exact Data.set_regs_of_ne hne _
  have hp8 : p.regs 8 = x.regs 8 := Data.set_regs_of_ne (by decide) _
  obtain ⟨y, hy, hyidx, hyregs, hymem⟩ := storeAndStep_exec_bounded p 5
    ((hframe 6 (by decide) (by decide)).trans h1)
    (hp8 ▸ haddr.of_le (Nat.le_add_left (x.regs 8) (x.regs 2)))
    (by simpa [p, Data.set_regs] using hbound)
  refine ⟨y, hp.seq hy, hyidx.trans (congrArg (fun i => i - 1) hp8),
    fun r hr hn => (hyregs r hr hn).trans (hframe r hr hn), ?_⟩
  rw [hymem, hframe 5 (by decide) (by decide), h0]
  rfl


private theorem initializeRowCode_exec_bounded {j W L : ℕ} (hW : 0 < W) (x : Data 20)
    (haddr : Fits W (x.regs 2 + x.regs 1)) (hbound : x.regs 2 + x.regs 1 < L) :
    ∃ y, ExecBounded W L initializeRowCode x y (5 * x.regs 1 + 7) ∧
      (∀ i ≤ x.regs 1, y.mem (x.regs 2 + i) = stageWord j (nodalRow ([] : List (StageField j)) i)) ∧
      (∀ r : Fin 20, r.val < 5 → y.regs r = x.regs r) ∧
      y.regs 5 = 0 ∧ y.regs 6 = 1 ∧ y.regs 7 = 0 ∧
      RowMemoryFrame (x.regs 2) (x.regs 1) x y := by
  let M := x.regs 1
  let base := x.regs 2
  let p := (((x.set 5 0).set 6 1).set 7 0).set 8 M
  have h0 : Fits W 0 := Nat.two_pow_pos _
  have h1 : Fits W 1 := Nat.one_lt_two_pow hW.ne'
  have hp : ExecBounded W L initializeRowSetup x p 4 := by
    unfold initializeRowSetup
    refine ExecBounded.of_execWithin_regOnly (by decide) ?_
    wram_exec [h0, h1, M]
  have hp8 : p.regs 8 = M := Data.set_regs_self _ _ _
  have hp5 : p.regs 5 = 0 := by simp [p, Data.set_regs]
  have hp6 : p.regs 6 = 1 := by simp [p, Data.set_regs]
  have hp7 : p.regs 7 = 0 := by simp [p, Data.set_regs]
  have hpX (r : Fin 20) (hr : r.val < 5) : p.regs r = x.regs r := by
    have hn (s : Fin 20) (hs : 5 ≤ s.val) : r ≠ s :=
      fun h => (Nat.not_le_of_gt hr) (h.symm ▸ hs)
    simp only [p, Data.set_regs_of_ne (hn 8 (by decide)), Data.set_regs_of_ne (hn 7 (by decide)),
      Data.set_regs_of_ne (hn 6 (by decide)), Data.set_regs_of_ne (hn 5 (by decide))]
  let I (a : Data 20) := a.regs 8 ≤ M ∧ RowRegisterFrame p a ∧ RowMemoryFrame base M x a ∧
    ∀ i ≤ M, a.regs 8 < i → a.mem (base + i) = 0
  have hbody (a : Data 20) (ha : I a) (hc : (Cond.lt 5 8).Holds a) :
      ∃ b, ExecBounded W L clearHighCode a b 3 ∧ I b ∧ b.regs 8 < a.regs 8 := by
    obtain ⟨hi, hregs, hframe, hmem⟩ := ha
    have hz : a.regs 5 = 0 := (hregs 5 (by decide) (by decide)).trans hp5
    have hu : a.regs 6 = 1 := (hregs 6 (by decide) (by decide)).trans hp6
    have hbase : a.regs 2 = base := (hregs 2 (by decide) (by decide)).trans (hpX 2 (by decide))
    have hpos : 0 < a.regs 8 := by simpa only [Cond.holds_lt, hz] using hc
    have haddr' : Fits W (a.regs 2 + a.regs 8) := by rw [hbase]; exact haddr.of_le (by omega)
    obtain ⟨b, hb, hbi, hbreg, hbmem⟩ := clearHighCode_exec_bounded (L := L) a hz hu haddr' (by rw [hbase]; dsimp [base, M] at *; omega)
    refine ⟨b, hb, ⟨by omega, fun r hr hn => (hbreg r hr hn).trans (hregs r hr hn), ?_, ?_⟩, by omega⟩
    · intro a ha
      rw [hbmem, hbase, Function.update_of_ne (show a ≠ base + _ by omega)]
      exact hframe a ha
    · intro i hM hi'
      rw [hbmem, hbase]
      by_cases he : i = a.regs 8
      · simp only [he, Function.update_self]
      · rw [Function.update_of_ne (show base + i ≠ base + a.regs 8 by omega)]
        exact hmem i hM (by omega)
  have hpI : I p := ⟨hp8.le, fun _ _ _ => rfl, fun _ _ => rfl, fun i hi hp' => by omega⟩
  obtain ⟨q, hq, ⟨_, hqregs, hqframe, hqmem⟩, hstop⟩ :=
    execBounded_loop_invariant (cond := .lt 5 8) I (fun a => a.regs 8) hbody hpI
  have hqidx : q.regs 8 = 0 := by
    simpa only [Cond.holds_lt, hqregs 5 (by decide) (by decide), hp5, not_lt, Nat.le_zero] using hstop
  have hqbase : q.regs 2 = base := (hqregs 2 (by decide) (by decide)).trans (hpX 2 (by decide))
  have hqone : q.regs 6 = 1 := (hqregs 6 (by decide) (by decide)).trans hp6
  let y := q.write (q.regs 2) (q.regs 6)
  have hy : ExecBounded (B := Basis.standard) W L (.op (.store 2 6)) q y 1 := ExecBounded.store (by rw [hqbase]; dsimp [base, M] at *; omega)
  refine ⟨y, (hp.seq (hq.seq hy)).mono (by rw [hp8]; omega), ?_, ?_,
    (hqregs 5 (by decide) (by decide)).trans hp5, hqone,
    (hqregs 7 (by decide) (by decide)).trans hp7, ?_⟩
  · intro i hi
    change Function.update q.mem (q.regs 2) (q.regs 6) (base + i) = _
    rw [hqbase, hqone]
    by_cases he : i = 0
    · subst i
      simp only [nodalRow, List.foldl_nil, ite_true, stage_word_one, Nat.add_zero, Function.update_self]
    · rw [Function.update_of_ne (show base + i ≠ base by omega), hqmem i hi (by omega)]
      simp only [nodalRow, List.foldl_nil, ite_eq_right he, stage_word_zero]
  · intro r hr
    have hn : r ≠ 8 := by
      intro he
      rw [he] at hr
      exact (by decide : ¬ 8 < 5) hr
    exact (hqregs r (by omega) hn).trans (hpX r hr)
  · intro a ha
    change Function.update q.mem (q.regs 2) (q.regs 6) a = _
    rw [hqbase, Function.update_of_ne (show a ≠ base by omega)]
    exact hqframe a ha


/-- Instruction allowance for building the numerator coefficients at a given stage. -/
def lagrangeRowBudget (j M : ℕ) : ℕ :=
  M * (M * (11 * stageFieldDegree j + 16) + 11 * stageFieldDegree j + 17) + 5 * M + 9

/-- The numerator row requires quadratically many field operations and linear work per
field operation. The extra one in the row length covers the constant polynomial. -/
theorem lagrangeRowBudget_le (j M : ℕ) :
    lagrangeRowBudget j M ≤ 18 * (M + 1) ^ 2 * stageFieldDegree j := by
  let d := stageFieldDegree j
  have hd : 4 ≤ d := by unfold d stageFieldDegree; omega
  have h : (M + 1) ^ 2 * (11 * d + 25) =
      lagrangeRowBudget j M + (9 * M * M + M * (11 * d + 28) + 11 * d + 16) := by
    simp only [lagrangeRowBudget, ← show stageFieldDegree j = d from rfl]
    ring
  calc
    _ ≤ (M + 1) ^ 2 * (11 * d + 25) := by rw [h]; omega
    _ ≤ (M + 1) ^ 2 * (18 * d) := by
      have hsmall : 11 * d + 25 ≤ 18 * d := by omega
      exact Nat.mul_le_mul_left ((M + 1) ^ 2) hsmall
    _ = _ := by dsimp only [d]; ac_rfl

private theorem nodalRow_take_succ {j : ℕ} (xs : List (StageField j)) {i : ℕ} (hi : i < xs.length) :
    nodalRow (xs.take (i + 1)) = shiftSubtract xs[i] (nodalRow (xs.take i)) := by
  rw [List.take_succ_eq_append_getElem hi]
  simp only [nodalRow, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Execute numerator tabulation on a read-only list of field words. All addresses
depend on the logical number of nodes, and memory outside the output is unchanged. -/
theorem lagrangeRowCode_exec_bounded {j W L : ℕ} (hW : stageFieldDegree j < W)
    (x : Data 20) (others : List (StageField j)) (hcount : x.regs 1 = others.length)
    (hm : x.regs 3 = stageModulus j) (hd : x.regs 4 = stageFieldDegree j)
    (hpoint : Fits W (x.regs 0 + others.length))
    (hout : Fits W (x.regs 2 + others.length)) (hnodeBound : x.regs 0 + others.length ≤ L) (hrowBound : x.regs 2 + others.length < L)
    (hsep : x.regs 0 + others.length ≤ x.regs 2 ∨ x.regs 2 + others.length < x.regs 0)
    (hwords : ∀ i (hi : i < others.length), x.mem (x.regs 0 + i) = stageWord j others[i]) :
    ∃ y, ExecBounded W L lagrangeRowCode x y (lagrangeRowBudget j others.length) ∧
      (∀ i ≤ others.length, y.mem (x.regs 2 + i) = stageWord j (nodalRow others i)) ∧
      (∀ r : Fin 20, r.val < 5 → y.regs r = x.regs r) ∧
      (∀ a, a < x.regs 2 ∨ x.regs 2 + others.length < a → y.mem a = x.mem a) := by
  let M := others.length
  let budget := M * (11 * stageFieldDegree j + 16) + 11 * stageFieldDegree j + 12
  let P (i : ℕ) (y : Data 20) := (∀ r : Fin 20, r.val < 5 → y.regs r = x.regs r) ∧
    y.regs 5 = 0 ∧ y.regs 6 = 1 ∧ RowMemoryFrame (x.regs 2) M x y ∧
    ∀ k ≤ M, y.mem (x.regs 2 + k) = stageWord j (nodalRow (others.take i) k)
  have hbody (a : Data 20) (ha : P (a.regs 7) a) (hi : a.regs 7 < M) :
      ∃ b, ExecBounded W L rowLoopBody a b (budget + 3) ∧
        P (a.regs 7 + 1) b ∧ b.regs 7 = a.regs 7 + 1 := by
    obtain ⟨hregs, ha0, ha1, hframe, hrow⟩ := ha
    let i := a.regs 7
    let z := others[i]
    have hindex : a.regs 0 + i = x.regs 0 + i := by rw [hregs 0 (by decide)]
    have hread : Fits W (a.regs 0 + i) := by rw [hindex]; exact hpoint.of_le (by omega)
    have hval : a.mem (a.regs 0 + i) = stageWord j z := by
      rw [hindex, hframe (x.regs 0 + i) (by omega)]
      exact hwords i hi
    have haccess : a.regs 0 + i < L := by rw [hindex]; dsimp [i, M] at *; omega
    let p := (a.set 10 (a.regs 0 + i)).set 9 (stageWord j z)
    have hp : ExecBounded W L readNodeCode a p 2 := by
      let t := a.set 10 (a.regs 0 + i)
      have ht : ExecBounded W L (.op (.bin .add 10 0 7)) a t 1 := ExecBounded.bin hread
      have hl : ExecBounded (B := Basis.standard) W L (.op (.load 9 10)) t p 1 := by
        have h := ExecBounded.load (B := Basis.standard) (w := W) (L := L) (d := 9)
          (x := t) (a := 10) (show t.regs 10 < L from haccess)
        simpa only [t, p, Data.set_regs_self, Data.set_mem_apply, hval] using h
      exact ht.seq hl
    have hpKeep (r : Fin 20) (hr : r.val < 9) : p.regs r = a.regs r := by
      have hn (s : Fin 20) (hs : 9 ≤ s.val) : r ≠ s :=
        fun h => (Nat.not_le_of_gt hr) (h.symm ▸ hs)
      simp only [p, Data.set_regs_of_ne (hn 9 (by decide)), Data.set_regs_of_ne (hn 10 (by decide))]
    have hp9 : p.regs 9 = stageWord j z := Data.set_regs_self _ _ _
    have hp2 : p.regs 2 = x.regs 2 := (hpKeep 2 (by decide)).trans (hregs 2 (by decide))
    have hp1 : p.regs 1 = M := (hpKeep 1 (by decide)).trans ((hregs 1 (by decide)).trans hcount)
    obtain ⟨q, hq, hqrow, hqregs, hqframe⟩ :=
      multiplyLagrangeRowCode_exec_bounded hW p z (nodalRow (others.take i))
        hp9 ((hpKeep 3 (by decide)).trans ((hregs 3 (by decide)).trans hm))
        ((hpKeep 4 (by decide)).trans ((hregs 4 (by decide)).trans hd))
        ((hpKeep 5 (by decide)).trans ha0) ((hpKeep 6 (by decide)).trans ha1)
        (by rwa [hp2, hp1]) (by rwa [hp2, hp1]) (by simpa only [p, hp1, hp2, Data.set_mem_apply] using hrow)
    have hqkeep (r : Fin 20) (hr : r.val < 8) : q.regs r = a.regs r := by
      have hn : r ≠ 8 := by intro he; rw [he] at hr; exact (by decide : ¬ 8 < 8) hr
      exact (hqregs r (by omega) hn).trans (hpKeep r (by omega))
    have hq6 : q.regs 6 = 1 := (hqkeep 6 (by decide)).trans ha1
    have hq7 : q.regs 7 = i := hqkeep 7 (by decide)
    have hinc : Fits W (i + 1) := hpoint.of_le (by omega)
    let b := q.set 7 (i + 1)
    have hb : ExecBounded (B := Basis.standard) W L (.op (Op.bin .add 7 7 6)) q b 1 := by
      refine ExecBounded.of_execWithin_regOnly (by decide) ?_
      wram_exec [hq6, hq7, hinc]
    have hbKeep (r : Fin 20) (hr : r.val < 7) : b.regs r = a.regs r := by
      have hn : r ≠ 7 := by intro he; rw [he] at hr; exact (by decide : ¬ 7 < 7) hr
      exact (Data.set_regs_of_ne hn _).trans (hqkeep r (by omega))
    refine ⟨b, (hp.seq (hq.seq hb)).mono ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, Data.set_regs_self _ _ _⟩
    · rw [hp1]
      unfold budget
      omega
    · exact fun r hr => (hbKeep r (by omega)).trans (hregs r hr)
    · exact (hbKeep 5 (by decide)).trans ha0
    · exact (hbKeep 6 (by decide)).trans ha1
    · intro addr haddr
      have hpFrame : q.mem addr = p.mem addr := hqframe addr (by rwa [hp2, hp1])
      exact hpFrame.trans (hframe addr haddr)
    · intro k hk
      change q.mem (x.regs 2 + k) = stageWord j (nodalRow (others.take (i + 1)) k)
      rw [nodalRow_take_succ others hi]
      simpa only [hp2, hp1, i, z] using hqrow k (by rwa [hp1])
  have hWpos : 0 < W := lt_of_le_of_lt (Nat.zero_le _) hW
  obtain ⟨p, hp, hpRow, hpRegs, hp0, hp1, hp7, hpFrame⟩ :=
    initializeRowCode_exec_bounded (j := j) hWpos x (by rwa [hcount]) (by rwa [hcount])
  have hpP : P (p.regs 7) p := by
    refine ⟨hpRegs, hp0, hp1, ?_, ?_⟩
    · simpa only [hcount] using hpFrame
    · simpa only [hcount, hp7, List.take_zero] using hpRow
  obtain ⟨y, hy, ⟨hyRegs, _, _, hyFrame, hyRow⟩, _⟩ := execBounded_loop_count
    (N := M) (index := 7) (limit := 1) P (fun a ha => (ha.1 1 (by decide)).trans hcount)
    hbody (by rw [hp7]; exact Nat.zero_le _) hpP
  refine ⟨y, (hp.seq hy).mono ?_, ?_, hyRegs, hyFrame⟩
  · rw [hp7, hcount, Nat.sub_zero]
    simp only [budget, lagrangeRowBudget, M, show
      others.length * (11 * stageFieldDegree j + 16) + 11 * stageFieldDegree j + 12 + 3 + 2 =
      others.length * (11 * stageFieldDegree j + 16) + 11 * stageFieldDegree j + 17 by omega]
    omega
  · simpa only [M, List.take_length] using hyRow

theorem lagrangeRowCode_exec {j W : ℕ} (hW : stageFieldDegree j < W)
    (x : Data 20) (others : List (StageField j)) (hcount : x.regs 1 = others.length)
    (hm : x.regs 3 = stageModulus j) (hd : x.regs 4 = stageFieldDegree j)
    (hpoint : Fits W (x.regs 0 + others.length))
    (hout : Fits W (x.regs 2 + others.length))
    (hsep : x.regs 0 + others.length ≤ x.regs 2 ∨ x.regs 2 + others.length < x.regs 0)
    (hwords : ∀ i (hi : i < others.length), x.mem (x.regs 0 + i) = stageWord j others[i]) :
    ∃ y, ExecWithin W lagrangeRowCode x y (lagrangeRowBudget j others.length) ∧
      (∀ i ≤ others.length, y.mem (x.regs 2 + i) = stageWord j (nodalRow others i)) ∧
      (∀ r : Fin 20, r.val < 5 → y.regs r = x.regs r) ∧
      (∀ a, a < x.regs 2 ∨ x.regs 2 + others.length < a → y.mem a = x.mem a) := by
  obtain ⟨y, hy, hpost⟩ := lagrangeRowCode_exec_bounded (L := 2 ^ W) hW x others hcount hm hd hpoint hout hpoint.le hout hsep hwords
  exact ⟨y, hy.toExecWithin, hpost⟩


/-- The returned coefficients agree with the product of the linear factors in the
frozen interpolation formula. -/
theorem lagrangeRowCode_exec_coeff {j W : ℕ} (hW : stageFieldDegree j < W)
    (x : Data 20) (others : List (StageField j)) (hcount : x.regs 1 = others.length)
    (hm : x.regs 3 = stageModulus j) (hd : x.regs 4 = stageFieldDegree j)
    (hpoint : Fits W (x.regs 0 + others.length))
    (hout : Fits W (x.regs 2 + others.length))
    (hsep : x.regs 0 + others.length ≤ x.regs 2 ∨ x.regs 2 + others.length < x.regs 0)
    (hwords : ∀ i (hi : i < others.length), x.mem (x.regs 0 + i) = stageWord j others[i]) :
    ∃ y, ExecWithin W lagrangeRowCode x y (lagrangeRowBudget j others.length) ∧
      (∀ i ≤ others.length, y.mem (x.regs 2 + i) =
        stageWord j (((others.map fun z => Polynomial.X - Polynomial.C z).prod).coeff i)) ∧
      (∀ r : Fin 20, r.val < 5 → y.regs r = x.regs r) ∧
      (∀ a, a < x.regs 2 ∨ x.regs 2 + others.length < a → y.mem a = x.mem a) := by
  simpa only [nodalRow_eq_coeff] using lagrangeRowCode_exec hW x others hcount hm hd hpoint hout hsep hwords

private def denominatorSetup : Code Basis.standard 20 :=
  .seq (.op (.const 9 1)) <|
  .seq (.op (.const 7 0)) (.op (.const 6 1))

private def denominatorLoad : Code Basis.standard 20 :=
  .seq (.op (Op.bin .add 10 0 7)) (.op (.load 11 10))

private def denominatorOperands : Code Basis.standard 20 :=
  .seq (.op (.copy 12 9)) (.op (.copy 13 11))

private def denominatorFinish : Code Basis.standard 20 :=
  .seq (.op (.copy 9 14)) (.op (Op.bin .add 7 7 6))

private def denominatorBody : Code Basis.standard 20 :=
  .seq denominatorLoad <|
  .seq (.op (Op.bin .xor 11 8 11)) <|
  .seq denominatorOperands <|
  .seq (fieldMulCode.rename rowMulBank) denominatorFinish

/-- Multiply all differences from the designated interpolation point. Input registers
0 and 1 are the node base and count. Registers 3 and 4 hold the stage modulus and
degree, and register 8 holds the designated point. Register 9 receives the product. -/
def lagrangeDenominatorCode : Code Basis.standard 20 :=
  .seq denominatorSetup (.loop (.lt 7 1) denominatorBody)

private theorem denominatorPrefix_succ {j : ℕ} (xs : List (StageField j)) (x : StageField j)
    {i : ℕ} (hi : i < xs.length) :
    ((xs.take (i + 1)).map (fun z => x - z)).prod =
      ((xs.take i).map (fun z => x - z)).prod * (x - xs[i]) := by
  rw [List.take_succ_eq_append_getElem hi]
  simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]

/-- The denominator needs only one field multiplication per other node. The caller
can invert the resulting product once. The input data and the target are preserved. -/
theorem lagrangeDenominatorCode_exec_bounded {j W L : ℕ} (hW : stageFieldDegree j < W)
    (x : Data 20) (others : List (StageField j)) (point : StageField j)
    (hcount : x.regs 1 = others.length)
    (hm : x.regs 3 = stageModulus j) (hd : x.regs 4 = stageFieldDegree j)
    (hpoint : x.regs 8 = stageWord j point)
    (haddr : Fits W (x.regs 0 + others.length)) (hbound : x.regs 0 + others.length ≤ L)
    (hwords : ∀ i (hi : i < others.length), x.mem (x.regs 0 + i) = stageWord j others[i]) :
    ∃ y, ExecBounded W L lagrangeDenominatorCode x y (others.length * (11 * stageFieldDegree j + 15) + 5) ∧
      y.regs 9 = stageWord j ((others.map (fun z => point - z)).prod) ∧
      (∀ r : Fin 20, r.val < 5 → y.regs r = x.regs r) ∧ y.regs 8 = x.regs 8 ∧ y.mem = x.mem := by
  let M := others.length
  let acc (i : ℕ) := ((others.take i).map (fun z => point - z)).prod
  let P (i : ℕ) (a : Data 20) := (∀ r : Fin 20, r.val < 5 → a.regs r = x.regs r) ∧
    a.regs 6 = 1 ∧ a.regs 8 = x.regs 8 ∧ a.regs 9 = stageWord j (acc i) ∧ a.mem = x.mem
  have body (a : Data 20) (ha : P (a.regs 7) a) (hi : a.regs 7 < M) :
      ∃ b, ExecBounded W L denominatorBody a b (11 * stageFieldDegree j + 13) ∧
        P (a.regs 7 + 1) b ∧ b.regs 7 = a.regs 7 + 1 := by
    obtain ⟨haregs, ha6, ha8, ha9, ham⟩ := ha
    let i := a.regs 7
    let z := others[i]
    let d := point + z
    have hread : a.mem (a.regs 0 + i) = stageWord j z := by
      rw [haregs 0 (by decide), ham]
      exact hwords i hi
    have hfit : Fits W (a.regs 0 + i) := by rw [haregs 0 (by decide)]; exact haddr.of_le (by omega)
    have haccess : a.regs 0 + i < L := by rw [haregs 0 (by decide)]; dsimp [i, M] at *; omega
    let p := (a.set 10 (a.regs 0 + i)).set 11 (stageWord j z)
    have hp : ExecBounded W L denominatorLoad a p 2 := by
      let t := a.set 10 (a.regs 0 + i)
      have ht : ExecBounded W L (.op (.bin .add 10 0 7)) a t 1 := ExecBounded.bin hfit
      have hl : ExecBounded (B := Basis.standard) W L (.op (.load 11 10)) t p 1 := by
        have h := ExecBounded.load (B := Basis.standard) (w := W) (L := L) (d := 11)
          (x := t) (a := 10) (show t.regs 10 < L from haccess)
        simpa only [t, p, Data.set_regs_self, Data.set_mem_apply, hread] using h
      exact ht.seq hl
    have hpKeep (r : Fin 20) (hr : r.val < 10) : p.regs r = a.regs r := by
      have hn (s : Fin 20) (hs : 10 ≤ s.val) : r ≠ s :=
        fun h => (Nat.not_le_of_gt hr) (h.symm ▸ hs)
      simp only [p, Data.set_regs_of_ne (hn 10 (by decide)), Data.set_regs_of_ne (hn 11 (by decide))]
    let q := p.set 11 (stageWord j d)
    have hq : Exec W (.op (Op.bin .xor 11 8 11)) p q 1 :=
      stage_add_exec j hW.le ((hpKeep 8 (by decide)).trans (ha8.trans hpoint)) (Data.set_regs_self _ _ _)
    let r := (q.set 12 (stageWord j (acc i))).set 13 (stageWord j d)
    have hq9 : q.regs 9 = stageWord j (acc i) := by
      rw [show q.regs 9 = p.regs 9 from Data.set_regs_of_ne (by decide) _, hpKeep 9 (by decide), ha9]
    have hq11 : q.regs 11 = stageWord j d := Data.set_regs_self _ _ _
    have hr : ExecBounded W L denominatorOperands q r 2 := by
      unfold denominatorOperands
      refine ExecBounded.of_execWithin_regOnly (by decide) ?_
      wram_exec [hq9, hq11]
    have hrKeep (s : Fin 20) (hs : s.val < 10) : r.regs s = a.regs s := by
      have hn (u : Fin 20) (hu : 10 ≤ u.val) : s ≠ u :=
        fun h => (Nat.not_le_of_gt hs) (h.symm ▸ hu)
      simp only [r, q, Data.set_regs_of_ne (hn 11 (by decide)), Data.set_regs_of_ne (hn 12 (by decide)),
        Data.set_regs_of_ne (hn 13 (by decide)), hpKeep s hs]
    obtain ⟨s, hs, hs14, hsreg, hsm⟩ := rowFieldMul_exec hW r (acc i) d
      (by simp [r, Data.set_regs]) (Data.set_regs_self _ _ _)
      ((hrKeep 3 (by decide)).trans ((haregs 3 (by decide)).trans hm))
      ((hrKeep 4 (by decide)).trans ((haregs 4 (by decide)).trans hd))
    have hsKeep (t : Fin 20) (ht : t.val < 10) : s.regs t = a.regs t :=
      (hsreg t (by omega)).trans (hrKeep t ht)
    have hs7 : s.regs 7 = i := hsKeep 7 (by decide)
    have hs6 : s.regs 6 = 1 := (hsKeep 6 (by decide)).trans ha6
    have hinc : Fits W (i + 1) := haddr.of_le (by omega)
    let b := (s.set 9 (stageWord j (acc i * d))).set 7 (i + 1)
    have hb : ExecBounded W L denominatorFinish s b 2 := by
      unfold denominatorFinish
      refine ExecBounded.of_execWithin_regOnly (by decide) ?_
      wram_exec [hs14, hs7, hs6, hinc]
    have hacc : acc (i + 1) = acc i * d := by
      unfold acc d
      rw [denominatorPrefix_succ others point hi, CharTwo.sub_eq_add]
    refine ⟨b, (hp.seq ((ExecBounded.of_execWithin_regOnly (by decide) hq.within).seq (hr.seq ((ExecBounded.of_execWithin_regOnly (by decide) hs).seq hb)))).mono (by omega),
      ⟨?_, ?_, ?_, ?_, hsm.trans ham⟩, Data.set_regs_self _ _ _⟩
    · intro t ht
      have hn (u : Fin 20) (hu : 5 ≤ u.val) : t ≠ u :=
        fun h => (Nat.not_le_of_gt ht) (h.symm ▸ hu)
      simp only [b, Data.set_regs_of_ne (hn 9 (by decide)), Data.set_regs_of_ne (hn 7 (by decide)),
        hsKeep t (by omega), haregs t ht]
    · simpa [b, Data.set_regs] using hs6
    · simpa [b, Data.set_regs] using hsKeep 8 (by decide) |>.trans ha8
    · simp only [b, Data.set_regs_of_ne (by decide : (9 : Fin 20) ≠ 7), Data.set_regs_self]
      exact congrArg (stageWord j) hacc.symm
  let p := ((x.set 9 1).set 7 0).set 6 1
  have h0 : Fits W 0 := Nat.two_pow_pos _
  have h1 : Fits W 1 := Nat.one_lt_two_pow (by omega)
  have hp : ExecBounded W L denominatorSetup x p 3 := by
    unfold denominatorSetup
    refine ExecBounded.of_execWithin_regOnly (by decide) ?_
    wram_exec [h0, h1]
  have hp7 : p.regs 7 = 0 := by simp [p, Data.set_regs]
  have hP : P (p.regs 7) p := by
    refine ⟨?_, by simp [p, Data.set_regs], by simp [p, Data.set_regs], ?_, rfl⟩
    · intro r hr
      have hn (u : Fin 20) (hu : 5 ≤ u.val) : r ≠ u :=
        fun h => (Nat.not_le_of_gt hr) (h.symm ▸ hu)
      simp only [p, Data.set_regs_of_ne (hn 9 (by decide)), Data.set_regs_of_ne (hn 7 (by decide)),
        Data.set_regs_of_ne (hn 6 (by decide))]
    · simp [p, Data.set_regs, acc, stage_word_one]
  obtain ⟨y, hy, ⟨hyregs, _, hy8, hy9, hym⟩, _⟩ := execBounded_loop_count
    (N := M) (index := 7) (limit := 1) P (fun s hs => (hs.1 1 (by decide)).trans hcount)
    body (by rw [hp7]; exact Nat.zero_le _) hP
  refine ⟨y, (hp.seq hy).mono ?_, ?_, hyregs, hy8, hym⟩
  · rw [hp7, Nat.sub_zero, show 11 * stageFieldDegree j + 13 + 2 = 11 * stageFieldDegree j + 15 by omega]
    exact le_of_eq (by dsimp only [M]; omega)
  · simpa only [acc, M, List.take_length] using hy9

theorem lagrangeDenominatorCode_exec {j W : ℕ} (hW : stageFieldDegree j < W)
    (x : Data 20) (others : List (StageField j)) (point : StageField j)
    (hcount : x.regs 1 = others.length)
    (hm : x.regs 3 = stageModulus j) (hd : x.regs 4 = stageFieldDegree j)
    (hpoint : x.regs 8 = stageWord j point)
    (haddr : Fits W (x.regs 0 + others.length))
    (hwords : ∀ i (hi : i < others.length), x.mem (x.regs 0 + i) = stageWord j others[i]) :
    ∃ y, ExecWithin W lagrangeDenominatorCode x y (others.length * (11 * stageFieldDegree j + 15) + 5) ∧
      y.regs 9 = stageWord j ((others.map (fun z => point - z)).prod) ∧
      (∀ r : Fin 20, r.val < 5 → y.regs r = x.regs r) ∧ y.regs 8 = x.regs 8 ∧ y.mem = x.mem := by
  obtain ⟨y, hy, hpost⟩ := lagrangeDenominatorCode_exec_bounded (L := 2 ^ W) hW x others point hcount hm hd hpoint haddr haddr.le hwords
  exact ⟨y, hy.toExecWithin, hpost⟩


private def functionalDotSetup : Code Basis.standard 20 :=
  .seq (.op (.const 8 0)) <|
  .seq (.op (.const 7 0)) (.op (.const 6 1))

private def functionalDotLoad : Code Basis.standard 20 :=
  .seq (.op (Op.bin .add 10 0 7)) <|
  .seq (.op (.load 11 10)) <|
  .seq (.op (Op.bin .add 10 2 7)) (.op (.load 10 10))

private def functionalDotBody : Code Basis.standard 20 :=
  .seq functionalDotLoad <|
  .seq (.op (Op.bin .mul 11 10 11)) <|
  .seq (.op (Op.bin .xor 8 8 11)) (.op (Op.bin .add 7 7 6))

/-- Sum the field row against binary functional weights. Registers 0, 1, and 2 contain
the field-row base address, length, and weight base address. Register 8 gets the field
result. The weights are stored as one binary digit per word. -/
def functionalRowDotCode : Code Basis.standard 20 :=
  .seq functionalDotSetup (.loop (.lt 7 1) functionalDotBody)

private theorem stage_word_bit_mul (j : ℕ) (b : F2) (c : StageField j) :
    stageWord j (algebraMap F2 (StageField j) b * c) = b.val * stageWord j c := by
  have h := ZMod.val_lt b
  have hb : b.val = 0 ∨ b.val = 1 := by omega
  rcases hb with hb | hb
  · have h0 : b = 0 := ZMod.val_injective 2 (hb.trans ZMod.val_zero.symm)
    subst b
    simp only [map_zero, zero_mul, stage_word_zero, ZMod.val_zero]
  · have h1 : b = 1 := ZMod.val_injective 2 (hb.trans (ZMod.val_one 2).symm)
    subst b
    simp only [map_one, one_mul, ZMod.val_one]

/-- Form the dot product with the functional on each power of the interpolation generator.
Each binary weight is a scalar zero or one, so a native word multiply by the weight is
sufficient before XOR accumulation. Register 9 can hold the denominator across the call. -/
theorem functionalRowDotCode_exec_bounded {j W L : ℕ} (hW : stageFieldDegree j ≤ W)
    (x : Data 20) (row : ℕ → StageField j) (weight : ℕ → F2)
    (hrowAddr : Fits W (x.regs 0 + x.regs 1)) (hweightAddr : Fits W (x.regs 2 + x.regs 1)) (hrowBound : x.regs 0 + x.regs 1 ≤ L) (hweightBound : x.regs 2 + x.regs 1 ≤ L)
    (hrow : ∀ i < x.regs 1, x.mem (x.regs 0 + i) = stageWord j (row i))
    (hweight : ∀ i < x.regs 1, x.mem (x.regs 2 + i) = (weight i).val) :
    ∃ y, ExecBounded W L functionalRowDotCode x y (9 * x.regs 1 + 5) ∧
      y.regs 8 = stageWord j (∑ i ∈ Finset.range (x.regs 1),
        algebraMap F2 (StageField j) (weight i) * row i) ∧
      (∀ r : Fin 20, r.val < 5 ∨ r = 9 → y.regs r = x.regs r) ∧ y.mem = x.mem := by
  let M := x.regs 1
  let acc (i : ℕ) := ∑ k ∈ Finset.range i, algebraMap F2 (StageField j) (weight k) * row k
  let P (i : ℕ) (a : Data 20) := (∀ r : Fin 20, r.val < 5 ∨ r = 9 → a.regs r = x.regs r) ∧
    a.regs 6 = 1 ∧ a.regs 8 = stageWord j (acc i) ∧ a.mem = x.mem
  have body (a : Data 20) (ha : P (a.regs 7) a) (hi : a.regs 7 < M) :
      ∃ b, ExecBounded W L functionalDotBody a b 7 ∧
        P (a.regs 7 + 1) b ∧ b.regs 7 = a.regs 7 + 1 := by
    obtain ⟨haregs, ha6, ha8, ham⟩ := ha
    let i := a.regs 7
    let c := algebraMap F2 (StageField j) (weight i) * row i
    have hreadRow : a.mem (a.regs 0 + i) = stageWord j (row i) := by
      rw [haregs 0 (Or.inl (by decide)), ham]
      exact hrow i hi
    have hreadWeight : a.mem (a.regs 2 + i) = (weight i).val := by
      rw [haregs 2 (Or.inl (by decide)), ham]
      exact hweight i hi
    have hfitRow : Fits W (a.regs 0 + i) := by
      rw [haregs 0 (Or.inl (by decide))]
      exact hrowAddr.of_le (by omega)
    have hfitWeight : Fits W (a.regs 2 + i) := by
      rw [haregs 2 (Or.inl (by decide))]
      exact hweightAddr.of_le (by omega)
    have haccessRow : a.regs 0 + i < L := by rw [haregs 0 (Or.inl (by decide))]; dsimp [i, M] at *; omega
    have haccessWeight : a.regs 2 + i < L := by rw [haregs 2 (Or.inl (by decide))]; dsimp [i, M] at *; omega
    let p := (((a.set 10 (a.regs 0 + i)).set 11 (stageWord j (row i))).set
      10 (a.regs 2 + i)).set 10 (weight i).val
    have hp : ExecBounded W L functionalDotLoad a p 4 := by
      let p₀ := a.set 10 (a.regs 0 + i)
      let p₁ := p₀.set 11 (stageWord j (row i))
      let p₂ := p₁.set 10 (a.regs 2 + i)
      have h₀ : ExecBounded W L (.op (.bin .add 10 0 7)) a p₀ 1 := ExecBounded.bin hfitRow
      have h₁ : ExecBounded (B := Basis.standard) W L (.op (.load 11 10)) p₀ p₁ 1 := by
        have h := ExecBounded.load (B := Basis.standard) (w := W) (L := L) (d := 11)
          (x := p₀) (a := 10) (show p₀.regs 10 < L from haccessRow)
        simpa only [p₀, p₁, Data.set_regs_self, Data.set_mem_apply, hreadRow] using h
      have h₂ : ExecBounded W L (.op (.bin .add 10 2 7)) p₁ p₂ 1 := by
        refine ExecBounded.of_execWithin_regOnly (by decide) ?_
        wram_exec [p₀, p₁, p₂, hfitWeight]
      have h₃ : ExecBounded (B := Basis.standard) W L (.op (.load 10 10)) p₂ p 1 := by
        have h := ExecBounded.load (B := Basis.standard) (w := W) (L := L) (d := 10)
          (x := p₂) (a := 10) (show p₂.regs 10 < L from haccessWeight)
        simpa only [p₀, p₁, p₂, p, Data.set_regs_self, Data.set_mem_apply, hreadWeight] using h
      exact h₀.seq (h₁.seq (h₂.seq h₃))
    have hpKeep (r : Fin 20) (hr : r.val < 10) : p.regs r = a.regs r := by
      have hn (s : Fin 20) (hs : 10 ≤ s.val) : r ≠ s :=
        fun h => (Nat.not_le_of_gt hr) (h.symm ▸ hs)
      simp only [p, Data.set_regs_of_ne (hn 10 (by decide)), Data.set_regs_of_ne (hn 11 (by decide))]
    have hp10 : p.regs 10 = (weight i).val := Data.set_regs_self _ _ _
    have hp11 : p.regs 11 = stageWord j (row i) := by simp [p, Data.set_regs]
    have hmul : p.regs 10 * p.regs 11 = stageWord j c := by
      rw [hp10, hp11]
      exact (stage_word_bit_mul j (weight i) (row i)).symm
    have hfit : Fits W (stageWord j c) :=
      (stage_word_lt j c).trans_le (Nat.pow_le_pow_right (by decide) hW)
    let q := p.set 11 (stageWord j c)
    have hq : ExecBounded (B := Basis.standard) W L (.op (Op.bin .mul 11 10 11)) p q 1 := by
      refine ExecBounded.of_execWithin_regOnly (by decide) ?_
      wram_exec [hmul, hfit]
    let s := q.set 8 (stageWord j (acc i + c))
    have hs : Exec W (.op (Op.bin .xor 8 8 11)) q s 1 :=
      stage_add_exec j hW
        ((Data.set_regs_of_ne (by decide : (8 : Fin 20) ≠ 11) _).trans
          ((hpKeep 8 (by decide)).trans ha8)) (Data.set_regs_self _ _ _)
    have hs7 : s.regs 7 = i := by simp [s, q, Data.set_regs, hpKeep 7 (by decide), i]
    have hs6 : s.regs 6 = 1 := by simp [s, q, Data.set_regs, hpKeep 6 (by decide), ha6]
    have hiFit : Fits W (i + 1) := hrowAddr.of_le (by omega)
    let b := s.set 7 (i + 1)
    have hb : ExecBounded (B := Basis.standard) W L (.op (Op.bin .add 7 7 6)) s b 1 := by
      refine ExecBounded.of_execWithin_regOnly (by decide) ?_
      wram_exec [hs7, hs6, hiFit]
    refine ⟨b, hp.seq (hq.seq ((ExecBounded.of_execWithin_regOnly (by decide) hs.within).seq hb)), ⟨?_, ?_, ?_, ham⟩, Data.set_regs_self _ _ _⟩
    · intro r hr
      have hn (s : Fin 20) (hs : s.val = 7 ∨ s.val = 8 ∨ 10 ≤ s.val) : r ≠ s := by
        intro h
        rcases hr with hr | hr
        · rw [h] at hr
          omega
        · rw [← h, hr] at hs
          change 9 = 7 ∨ 9 = 8 ∨ 10 ≤ 9 at hs
          omega
      simp only [b, s, q, Data.set_regs_of_ne (hn 7 (Or.inl rfl)), Data.set_regs_of_ne (hn 8 (Or.inr (Or.inl rfl))),
        Data.set_regs_of_ne (hn 11 (Or.inr (Or.inr (by decide)))), hpKeep r (by
          rcases hr with hr | rfl
          · omega
          · decide), haregs r hr]
    · simpa [b, Data.set_regs] using hs6
    · have hacc : acc (i + 1) = acc i + c := Finset.sum_range_succ _ _
      simp only [b, s, Data.set_regs_of_ne (by decide : (8 : Fin 20) ≠ 7), Data.set_regs_self]
      exact congrArg (stageWord j) hacc.symm
  let p := ((x.set 8 0).set 7 0).set 6 1
  have h0 : Fits W 0 := Nat.two_pow_pos _
  have h1 : Fits W 1 := Nat.one_lt_two_pow (by unfold stageFieldDegree at hW; omega)
  have hp : ExecBounded W L functionalDotSetup x p 3 := by
    unfold functionalDotSetup
    refine ExecBounded.of_execWithin_regOnly (by decide) ?_
    wram_exec [h0, h1]
  have hp7 : p.regs 7 = 0 := by simp [p, Data.set_regs]
  have hP : P (p.regs 7) p := by
    refine ⟨?_, by simp [p, Data.set_regs], ?_, rfl⟩
    · intro r hr
      have hn (s : Fin 20) (hs : 5 ≤ s.val ∧ s.val < 9) : r ≠ s := by
        intro h
        rcases hr with hr | hr
        · rw [h] at hr
          omega
        · rw [← h, hr] at hs
          exact (by decide : ¬ 9 < 9) hs.2
      simp only [p, Data.set_regs_of_ne (hn 8 (by decide)), Data.set_regs_of_ne (hn 7 (by decide)),
        Data.set_regs_of_ne (hn 6 (by decide))]
    · simp [p, Data.set_regs, acc, stage_word_zero]
  obtain ⟨y, hy, ⟨hyregs, _, hy8, hym⟩, _⟩ := execBounded_loop_count
    (N := M) (index := 7) (limit := 1) P (fun s hs => hs.1 1 (Or.inl (by decide)))
    body (by rw [hp7]; exact Nat.zero_le _) hP
  exact ⟨y, (hp.seq hy).mono (by rw [hp7, Nat.sub_zero]; unfold M; omega), hy8, hyregs, hym⟩

theorem functionalRowDotCode_exec {j W : ℕ} (hW : stageFieldDegree j ≤ W)
    (x : Data 20) (row : ℕ → StageField j) (weight : ℕ → F2)
    (hrowAddr : Fits W (x.regs 0 + x.regs 1)) (hweightAddr : Fits W (x.regs 2 + x.regs 1))
    (hrow : ∀ i < x.regs 1, x.mem (x.regs 0 + i) = stageWord j (row i))
    (hweight : ∀ i < x.regs 1, x.mem (x.regs 2 + i) = (weight i).val) :
    ∃ y, ExecWithin W functionalRowDotCode x y (9 * x.regs 1 + 5) ∧
      y.regs 8 = stageWord j (∑ i ∈ Finset.range (x.regs 1),
        algebraMap F2 (StageField j) (weight i) * row i) ∧
      (∀ r : Fin 20, r.val < 5 ∨ r = 9 → y.regs r = x.regs r) ∧ y.mem = x.mem := by
  obtain ⟨y, hy, hpost⟩ := functionalRowDotCode_exec_bounded (L := 2 ^ W) hW x row weight hrowAddr hweightAddr hrowAddr.le hweightAddr.le hrow hweight
  exact ⟨y, hy.toExecWithin, hpost⟩


/-- The denominator can be inverted once, after taking its product, and multiplied
by the functional dot product. -/
theorem interpolationWeightRow_eq_inv_mul_dot {K E : Type*} [Field K] [Field E] [Algebra F2 K]
    [Algebra F2 E] (θ : K) (ψ : K →ₗ[F2] F2) (others : List E) (x : E) :
    interpolationWeightRow θ ψ others x =
      ((others.map (fun z => x - z)).prod)⁻¹ *
        (∑ i ∈ Finset.range (others.length + 1), algebraMap F2 E (ψ (θ ^ i)) * nodalRow others i) := by
  have hprod : (others.map (fun z => (x - z)⁻¹)).prod = ((others.map (fun z => x - z)).prod)⁻¹ := by
    induction others with
    | nil => simp
    | cons z zs ih => simp only [List.map_cons, List.prod_cons, ih, mul_inv]
  unfold interpolationWeightRow
  rw [hprod, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ac_rfl

end DesignPIR.Lib.SummariesAlt
