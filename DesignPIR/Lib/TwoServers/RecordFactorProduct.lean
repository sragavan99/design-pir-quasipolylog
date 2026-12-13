import DesignPIR.Lib.TwoServers.RecordProjection
import DesignPIR.Lib.TwoServers.TerminalKey
import DesignPIR.Lib.TreeMain.BoundedCalls
import DesignPIR.Lib.TreeServers.RecordScan
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-! # Multiply the terminal factors of a binary record in the shared fiber -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM Finset
open scoped BigOperators

/-- Geometry begins with one answer mask per terminal, followed by the terminal position rows.
The summary and multiplier arrays are in the same terminal order. -/
structure RecordFactorLayout where
  count : ℕ
  sharedMask : ℕ
  sharedRecord : ℕ
  geometry : ℕ
  summaries : ℕ
  multipliers : ℕ

/-- The first position address of terminal `i` in the shared geometry. -/
def RecordFactorLayout.positions (c : RecordFactorLayout) (j i : ℕ) : ℕ :=
  c.geometry + c.count + i * lagrangeWidth j

/-- Slots 0–6 hold the record index and the unchanged layout metadata. -/
structure RecordFactorRegisters (c : RecordFactorLayout) (record : ℕ) (x : Data 24) : Prop where
  record_eq : x.regs 0 = record
  count_eq : x.regs 1 = c.count
  sharedMask_eq : x.regs 2 = c.sharedMask
  sharedRecord_eq : x.regs 3 = c.sharedRecord
  geometry_eq : x.regs 4 = c.geometry
  summaries_eq : x.regs 5 = c.summaries
  multipliers_eq : x.regs 6 = c.multipliers

theorem RecordFactorRegisters.of_frame {c : RecordFactorLayout} {record : ℕ} {x y : Data 24}
    (h : RecordFactorRegisters c record x) (hf : ∀ i : Fin 24, i.val ≤ 6 → y.regs i = x.regs i) :
    RecordFactorRegisters c record y :=
  ⟨(hf _ (by decide)).trans h.record_eq, (hf _ (by decide)).trans h.count_eq,
    (hf _ (by decide)).trans h.sharedMask_eq, (hf _ (by decide)).trans h.sharedRecord_eq,
    (hf _ (by decide)).trans h.geometry_eq, (hf _ (by decide)).trans h.summaries_eq,
    (hf _ (by decide)).trans h.multipliers_eq⟩

/-- Install the current database index without changing the fixed region metadata. -/
theorem RecordFactorRegisters.set_record {c : RecordFactorLayout} {record : ℕ} {x : Data 24}
    (h : RecordFactorRegisters c record x) (i : ℕ) : RecordFactorRegisters c i (x.set 0 i) := by
  refine ⟨Data.set_regs_self .., ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Data.set_regs_of_ne (by decide) _).trans h.count_eq
  · exact (Data.set_regs_of_ne (by decide) _).trans h.sharedMask_eq
  · exact (Data.set_regs_of_ne (by decide) _).trans h.sharedRecord_eq
  · exact (Data.set_regs_of_ne (by decide) _).trans h.geometry_eq
  · exact (Data.set_regs_of_ne (by decide) _).trans h.summaries_eq
  · exact (Data.set_regs_of_ne (by decide) _).trans h.multipliers_eq

/-- The terminal arguments are read from the three arrays and the indicated record positions. -/
structure RecordFactorArguments (j : ℕ) (c : RecordFactorLayout) (record : ℕ)
    (mem : ℕ → ℕ) (args : Fin c.count → TerminalArguments j) : Prop where
  multiplier_eq : ∀ i, mem (c.multipliers + i.val) = (args i).1.val
  summary_eq : ∀ i, mem (c.summaries + i.val) = (args i).2.1.val
  record_eq : ∀ i, projectRecord record (fun k => mem (c.positions j i.val + k)) (lagrangeWidth j) =
    (args i).2.2.1.val
  mask_eq : ∀ i, mem (c.geometry + i.val) = (args i).2.2.2.val

/-- The three complete arrays lie below the same strict memory frontier. -/
structure RecordFactorFits (W L j : ℕ) (c : RecordFactorLayout) : Prop where
  geometryFit : Fits W (c.positions j c.count)
  summariesFit : Fits W (c.summaries + c.count)
  multipliersFit : Fits W (c.multipliers + c.count)
  geometryBound : c.positions j c.count ≤ L
  summariesBound : c.summaries + c.count ≤ L
  multipliersBound : c.multipliers + c.count ≤ L

/-- A record contributes the product of its terminal factors exactly in the shared fiber. -/
noncomputable def recordFactorProduct (j : ℕ) (c : RecordFactorLayout) (record : ℕ)
    (args : Fin c.count → TerminalArguments j) : F2 :=
  if record &&& c.sharedMask = c.sharedRecord then ∏ i, terminalValue j (args i) else 0

private noncomputable def factorPrefix {d : ℕ} (j : ℕ)
    (args : Fin d → TerminalArguments j) (k : ℕ) : F2 :=
  ∏ i ∈ range k, if hi : i < d then terminalValue j (args ⟨i, hi⟩) else 1

private theorem factorPrefix_succ {d j : ℕ} (args : Fin d → TerminalArguments j) (i : Fin d) :
    factorPrefix j args (i.val + 1) = factorPrefix j args i.val * terminalValue j (args i) := by
  simp only [factorPrefix, prod_range_succ, dite_eq_left i.isLt, Fin.eta]

private theorem factorPrefix_full {d j : ℕ} (args : Fin d → TerminalArguments j) :
    factorPrefix j args d = ∏ i, terminalValue j (args i) := by
  rw [factorPrefix, ← Fin.prod_univ_eq_prod_range]
  exact prod_congr rfl (fun i _ => dite_eq_left i.isLt)

private def factorLoad (dst base : Fin 24) : Code Basis.standard 24 :=
  .seq (.op (.bin .add 11 base 8)) (.op (.load dst 11))

private def factorRowCode : Code Basis.standard 24 :=
  .seq (.op (.bin .mul 11 8 9)) <|
  .seq (.op (.bin .add 11 1 11)) (.op (.bin .add 11 4 11))

private def factorProjectBank : Fin 9 → Fin 24 := ![0, 11, 9, 12, 13, 14, 15, 16, 17]
private def factorEvalBank : Fin 7 → Fin 24 := ![18, 19, 13, 20, 21, 22, 23]

private def factorReadCode : Code Basis.standard 24 :=
  .seq (factorLoad 20 4) <|
  .seq (factorLoad 19 5) <|
  .seq (factorLoad 18 6) <|
  .seq factorRowCode (projectRecordCode.rename factorProjectBank)

private def factorUpdateCode : Code Basis.standard 24 :=
  .seq (.op (.bin .mul 7 7 21)) (.op (.bin .add 8 8 10))

private def factorStepCode (eval : Code Basis.standard 7) : Code Basis.standard 24 :=
  .seq factorReadCode <| .seq (eval.rename factorEvalBank) factorUpdateCode

private def factorInitCode (j : ℕ) : Code Basis.standard 24 :=
  .seq (.op (.const 7 1)) <|
  .seq (.op (.const 8 0)) <|
  .seq (.op (.const 9 (lagrangeWidth j))) (.op (.const 10 1))

private def recordFactorProductCodeUsing (eval : Code Basis.standard 7) (j : ℕ) : Code Basis.standard 24 :=
  .seq (.op (.bin .and 11 0 2)) <|
  .branch (.eq 11 3) (.seq (factorInitCode j) (.loop (.lt 8 1) (factorStepCode eval)))
    (.op (.const 7 0))

/-- The callback projects `lagrangeWidth j` positions per terminal. -/
def recordFactorProductSteps (j d : ℕ) : ℕ := d * (12 * lagrangeWidth j + 33) + 8

private theorem factorLoad_exec {W L : ℕ} {x : Data 24} {dst base : Fin 24}
    (hfit : Fits W (x.regs base + x.regs 8)) (hL : x.regs base + x.regs 8 < L) :
    ∃ y, ExecBounded W L (factorLoad dst base) x y 2 ∧
      y.regs dst = x.mem (x.regs base + x.regs 8) ∧ y.mem = x.mem := by
  let s := x.set 11 (x.regs base + x.regs 8)
  have hs : ExecBounded W L (.op (.bin .add 11 base 8)) x s 1 := ExecBounded.bin hfit
  have hSL : s.regs 11 < L := by simpa only [s, Data.set_regs_self] using hL
  refine ⟨s.set dst (s.mem (s.regs 11)), hs.seq (ExecBounded.load hSL), ?_, rfl⟩
  simp only [Data.set_regs_self, s, Data.set_mem]

private theorem factorRow_exec {W L : ℕ} {x : Data 24} (j : ℕ) (c : RecordFactorLayout)
    {i : ℕ} (hx1 : x.regs 1 = c.count) (hx4 : x.regs 4 = c.geometry) (hx8 : x.regs 8 = i)
    (hx9 : x.regs 9 = lagrangeWidth j) (hfit : Fits W (c.positions j i)) :
    ∃ y, ExecBounded W L factorRowCode x y 3 ∧ y.regs 11 = c.positions j i ∧ y.mem = x.mem := by
  have hmul : Fits W (i * lagrangeWidth j) := hfit.of_le (Nat.le_add_left ..)
  have hadd : Fits W (c.count + i * lagrangeWidth j) := hfit.of_le (by simp [RecordFactorLayout.positions, Nat.add_assoc])
  have hfinal : Fits W (c.geometry + (c.count + i * lagrangeWidth j)) := by
    simpa only [RecordFactorLayout.positions, Nat.add_assoc] using hfit
  have h : ∃ y, Exec W factorRowCode x y 3 ∧ y.regs 11 = c.positions j i ∧ y.mem = x.mem := by
    unfold factorRowCode
    wram_exec [hx1, hx4, hx8, hx9, hmul, hadd, hfinal]
    simp [Data.set, RecordFactorLayout.positions, Nat.add_assoc]
  obtain ⟨y, he, hr, hm⟩ := h
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by decide) he.within, hr, hm⟩

private theorem factorRead_exec {W L j record : ℕ} {x : Data 24} {c : RecordFactorLayout}
    {args : Fin c.count → TerminalArguments j} (i : Fin c.count)
    (hW : 0 < W) (hRecord : Fits W record) (hWidth : lagrangeWidth j ≤ W)
    (hFit : RecordFactorFits W L j c) (hRegs : RecordFactorRegisters c record x)
    (hi : x.regs 8 = i.val) (hw : x.regs 9 = lagrangeWidth j)
    (hArgs : RecordFactorArguments j c record x.mem args) :
    ∃ y, ExecBounded W L factorReadCode x y (12 * lagrangeWidth j + 17) ∧
      y.regs 18 = (args i).1.val ∧ y.regs 19 = (args i).2.1.val ∧
      y.regs 13 = (args i).2.2.1.val ∧ y.regs 20 = (args i).2.2.2.val ∧ y.mem = x.mem := by
  have hgm : c.geometry + i.val < c.positions j c.count :=
    (Nat.add_lt_add_left i.isLt _).trans_le (Nat.le_add_right ..)
  have hsm : c.summaries + i.val < c.summaries + c.count := Nat.add_lt_add_left i.isLt _
  have hmm : c.multipliers + i.val < c.multipliers + c.count := Nat.add_lt_add_left i.isLt _
  obtain ⟨m, hm, hm20, hmMem⟩ := factorLoad_exec (x := x) (dst := 20) (base := 4)
    (by rw [hRegs.geometry_eq, hi]; exact hFit.geometryFit.of_le hgm.le)
    (by rw [hRegs.geometry_eq, hi]; exact hgm.trans_le hFit.geometryBound)
  have hm5 : m.regs 5 = c.summaries := (hm.regs_eq (by decide)).trans hRegs.summaries_eq
  have hm8 : m.regs 8 = i.val := (hm.regs_eq (by decide)).trans hi
  obtain ⟨s, hs, hs19, hsMem⟩ := factorLoad_exec (x := m) (dst := 19) (base := 5)
    (by rw [hm5, hm8]; exact hFit.summariesFit.of_le hsm.le)
    (by rw [hm5, hm8]; exact hsm.trans_le hFit.summariesBound)
  have hs6 : s.regs 6 = c.multipliers :=
    ((hs.regs_eq (by decide)).trans (hm.regs_eq (by decide))).trans hRegs.multipliers_eq
  have hs8 : s.regs 8 = i.val := (hs.regs_eq (by decide)).trans hm8
  obtain ⟨u, hu, hu18, huMem⟩ := factorLoad_exec (x := s) (dst := 18) (base := 6)
    (by rw [hs6, hs8]; exact hFit.multipliersFit.of_le hmm.le)
    (by rw [hs6, hs8]; exact hmm.trans_le hFit.multipliersBound)
  have hLoads := hm.seq (hs.seq hu)
  have hu8 : u.regs 8 = i.val := (hLoads.regs_eq (by decide)).trans hi
  have hRowEnd : c.positions j i.val + lagrangeWidth j ≤ c.positions j c.count := by
    have hh := Nat.mul_le_mul_right (lagrangeWidth j) (Nat.succ_le_of_lt i.isLt)
    unfold RecordFactorLayout.positions
    rw [Nat.succ_mul] at hh
    omega
  obtain ⟨v, hv, hv11, hvMem⟩ := factorRow_exec j c
    ((hLoads.regs_eq (by decide)).trans hRegs.count_eq)
    ((hLoads.regs_eq (by decide)).trans hRegs.geometry_eq) hu8
    ((hLoads.regs_eq (by decide)).trans hw)
    (hFit.geometryFit.of_le ((Nat.le_add_right ..).trans hRowEnd))
  have hvMem' : v.mem = x.mem := hvMem.trans (huMem.trans (hsMem.trans hmMem))
  have hRead := hLoads.seq hv
  have hv0 : v.regs 0 = record := (hRead.regs_eq (by decide)).trans hRegs.record_eq
  have hv9 : v.regs 9 = lagrangeWidth j := (hRead.regs_eq (by decide)).trans hw
  have hArg := projectRecordCode_execBounded (x := v.comap factorProjectBank) (L := L) hW
    (show Fits W (v.regs 0) by rwa [hv0]) (show v.regs 9 ≤ W by rwa [hv9])
    (show Fits W (v.regs 11 + v.regs 9) by rw [hv11, hv9]; exact hFit.geometryFit.of_le hRowEnd)
    (show v.regs 11 + v.regs 9 ≤ L by rw [hv11, hv9]; exact hRowEnd.trans hFit.geometryBound)
  obtain ⟨y, hy, ⟨hy13, _, _, _, hym⟩, hframe⟩ :=
    TreeMain.execBounded_rename_post (by decide : Function.Injective factorProjectBank) hArg
  have hy13' : y.regs 13 = (args i).2.2.1.val := by
    change y.regs 13 = projectRecord (v.regs 0) (fun k => v.mem (v.regs 11 + k)) (v.regs 9) at hy13
    rw [hv0, hv11, hv9, hvMem', hArgs.record_eq i] at hy13
    exact hy13
  have h18 : v.regs 18 = (args i).1.val := by
    rw [hv.regs_eq (by decide), hu18, hs6, hs8, hsMem, hmMem, hArgs.multiplier_eq i]
  have h19 : v.regs 19 = (args i).2.1.val := by
    rw [hv.regs_eq (by decide), hu.regs_eq (by decide), hs19, hm5, hm8, hmMem, hArgs.summary_eq i]
  have h20 : v.regs 20 = (args i).2.2.2.val := by
    rw [hv.regs_eq (by decide), hu.regs_eq (by decide), hs.regs_eq (by decide), hm20,
      hRegs.geometry_eq, hi, hArgs.mask_eq i]
  change ExecBounded W L (projectRecordCode.rename factorProjectBank) v y (12 * v.regs 9 + 8) at hy
  rw [hv9] at hy
  exact ⟨y, (hm.seq (hs.seq (hu.seq (hv.seq hy)))).mono (by omega),
    (hframe 18 (by decide)).trans h18, (hframe 19 (by decide)).trans h19, hy13',
    (hframe 20 (by decide)).trans h20, hym.trans hvMem'⟩

private theorem factorRead_preserves (r : Fin 24) (hr : r.val ≤ 10) : factorReadCode.Preserves r := by
  fin_cases r <;> first | decide | (simp at hr)

private theorem factor_eval_bank_ne (r : Fin 24) (hr : r.val ≤ 10) (k : Fin 7) :
    factorEvalBank k ≠ r := by
  have hk : 10 < (factorEvalBank k).val := by fin_cases k <;> decide
  intro h
  rw [h] at hk
  omega

/-- A terminal evaluator returns one factor and leaves memory unchanged. -/
private def FactorEvaluator (eval : Code Basis.standard 7) (W L j : ℕ) : Prop :=
  ∀ (x : Data 7) (a : TerminalArguments j),
    x.regs 0 = a.1.val → x.regs 1 = a.2.1.val → x.regs 2 = a.2.2.1.val → x.regs 3 = a.2.2.2.val →
    ∃ y, ExecBounded W L eval x y 12 ∧ y.regs 4 = (terminalValue j a).val ∧ y.mem = x.mem

private structure FactorLoopState {j : ℕ} (c : RecordFactorLayout) (record : ℕ)
    (mem : ℕ → ℕ) (args : Fin c.count → TerminalArguments j) (k : ℕ) (x : Data 24) : Prop where
  regs : RecordFactorRegisters c record x
  product_eq : x.regs 7 = (factorPrefix j args k).val
  width_eq : x.regs 9 = lagrangeWidth j
  one_eq : x.regs 10 = 1
  mem_eq : x.mem = mem

private theorem factorStep_exec {W L j record : ℕ} {x : Data 24} {c : RecordFactorLayout}
    {mem : ℕ → ℕ} {args : Fin c.count → TerminalArguments j} {eval : Code Basis.standard 7}
    (hW : 0 < W) (hRecord : Fits W record) (hWidth : lagrangeWidth j ≤ W)
    (hFit : RecordFactorFits W L j c) (hEval : FactorEvaluator eval W L j)
    (hArgs : RecordFactorArguments j c record mem args)
    (hState : FactorLoopState c record mem args (x.regs 8) x) (hi : x.regs 8 < c.count) :
    ∃ y, ExecBounded W L (factorStepCode eval) x y (12 * lagrangeWidth j + 31) ∧
      FactorLoopState c record mem args (x.regs 8 + 1) y ∧ y.regs 8 = x.regs 8 + 1 := by
  let i : Fin c.count := ⟨x.regs 8, hi⟩
  obtain ⟨s, hs, hs18, hs19, hs13, hs20, hsMem⟩ := factorRead_exec i hW hRecord hWidth
    hFit hState.regs rfl hState.width_eq (hState.mem_eq.symm ▸ hArgs)
  obtain ⟨t, ht, ⟨ht21, htMem⟩, htFrame⟩ := TreeMain.execBounded_rename_post
    (by decide : Function.Injective factorEvalBank)
    (hEval (s.comap factorEvalBank) (args i) hs18 hs19 hs13 hs20)
  have ht21' : t.regs 21 = (terminalValue j (args i)).val := ht21
  have htStable (r : Fin 24) (hr : r.val ≤ 10) : t.regs r = x.regs r :=
    (htFrame r (factor_eval_bank_ne r hr)).trans (hs.regs_eq (factorRead_preserves r hr))
  let accum := factorPrefix j args i.val
  let next := factorPrefix j args (i.val + 1)
  have hNext : next = accum * terminalValue j (args i) := factorPrefix_succ args i
  have ht7 : t.regs 7 = accum.val := (htStable 7 (by decide)).trans hState.product_eq
  have ht8 : t.regs 8 = i.val := htStable 8 (by decide)
  have ht10 : t.regs 10 = 1 := (htStable 10 (by decide)).trans hState.one_eq
  have hprodLt : t.regs 7 * t.regs 21 < 2 := by
    have ha : accum.val ≤ 1 := Nat.le_of_lt_succ accum.val_lt
    have hb : (terminalValue j (args i)).val ≤ 1 := Nat.le_of_lt_succ (terminalValue j (args i)).val_lt
    rw [ht7, ht21']
    exact (Nat.mul_le_mul ha hb).trans_lt (by decide)
  have hOne : Fits W 1 := Nat.one_lt_two_pow hW.ne'
  have hprod : Fits W (t.regs 7 * t.regs 21) := hOne.of_le (Nat.le_of_lt_succ hprodLt)
  have hnextReg : Fits W (i.val + 1) := hFit.geometryFit.of_le
    (i.isLt.trans_le (by dsimp [RecordFactorLayout.positions]; omega))
  have hnewVal : next.val = t.regs 7 * t.regs 21 := by
    rw [hNext, ht7, ht21']
    have hp : accum.val * (terminalValue j (args i)).val < 2 := by rwa [ht7, ht21'] at hprodLt
    exact ZMod.val_mul_of_lt hp
  have hu : ∃ y, Exec W factorUpdateCode t y 2 ∧
      y.regs 7 = next.val ∧ y.regs 8 = i.val + 1 ∧ y.mem = t.mem := by
    unfold factorUpdateCode
    wram_exec [ht8, ht10, hprod, hnextReg]
    exact ⟨hnewVal.symm, rfl, rfl⟩
  obtain ⟨y, hy, hy7, hy8, hyMem⟩ := hu
  have hyStable (r : Fin 24) (h7 : r ≠ 7) (h8 : r ≠ 8) (hr : r.val ≤ 10) : y.regs r = x.regs r :=
    (hy.regs_eq (by simp [factorUpdateCode, Code.Preserves, Ne.symm h7, Ne.symm h8])).trans (htStable r hr)
  refine ⟨y, hs.seq (ht.seq (ExecBounded.of_execWithin_regOnly (by decide) hy.within)), ?_, hy8⟩
  refine ⟨hState.regs.of_frame (fun r hr => hyStable r ?_ ?_ (by omega)), hy7,
    (hyStable 9 (by decide) (by decide) (by decide)).trans hState.width_eq,
    (hyStable 10 (by decide) (by decide) (by decide)).trans hState.one_eq,
    hyMem.trans (htMem.trans (hsMem.trans hState.mem_eq))⟩
  · rintro rfl
    omega
  · rintro rfl
    omega

private theorem factorInit_exec {W L j record : ℕ} {x : Data 24} {c : RecordFactorLayout}
    {args : Fin c.count → TerminalArguments j} (hW : 0 < W) (hwidth : Fits W (lagrangeWidth j))
    (hRegs : RecordFactorRegisters c record x) :
    ∃ y, ExecBounded W L (factorInitCode j) x y 4 ∧ y.regs 8 = 0 ∧
      FactorLoopState c record x.mem args 0 y := by
  have h1 : Fits W 1 := Nat.one_lt_two_pow hW.ne'
  have h0 : Fits W 0 := h1.of_le (by decide)
  have h : ∃ y, Exec W (factorInitCode j) x y 4 ∧
      y.regs 7 = 1 ∧ y.regs 8 = 0 ∧ y.regs 9 = lagrangeWidth j ∧ y.regs 10 = 1 ∧ y.mem = x.mem := by
    unfold factorInitCode
    wram_exec [h1, h0, hwidth]
    simp [Data.set]
  obtain ⟨y, hy, h7, h8, h9, h10, hm⟩ := h
  have hFrame (r : Fin 24) (hr : r.val ≤ 6) : y.regs r = x.regs r := by
    apply hy.regs_eq
    have hne (k : Fin 24) (hk : 6 < k.val) : k ≠ r := by
      rintro rfl
      omega
    simp [factorInitCode, Code.Preserves, Op.dest, hne 7 (by decide), hne 8 (by decide),
      hne 9 (by decide), hne 10 (by decide)]
  have hCode : IsRegOnlyCode (factorInitCode j) := by
    simp [factorInitCode, IsRegOnlyCode, IsRegOnlyOp]
  exact ⟨y, ExecBounded.of_execWithin_regOnly hCode hy.within, h8, hRegs.of_frame hFrame,
    by simpa [factorPrefix, ZMod.val_one] using h7, h9, h10, hm⟩

private theorem recordFactorProductCodeUsing_exec {W L j record : ℕ} {x : Data 24}
    {c : RecordFactorLayout} {args : Fin c.count → TerminalArguments j} {eval : Code Basis.standard 7}
    (hW : 0 < W) (hRecord : Fits W record) (hWidth : lagrangeWidth j ≤ W)
    (hFit : RecordFactorFits W L j c) (hEval : FactorEvaluator eval W L j)
    (hRegs : RecordFactorRegisters c record x) (hArgs : RecordFactorArguments j c record x.mem args) :
    ∃ y, ExecBounded W L (recordFactorProductCodeUsing eval j) x y (recordFactorProductSteps j c.count) ∧
      y.regs 7 = (recordFactorProduct j c record args).val ∧
      RecordFactorRegisters c record y ∧ y.mem = x.mem := by
  let s := x.set 11 (record &&& c.sharedMask)
  have hMask : Fits W (record &&& c.sharedMask) := hRecord.of_le Nat.and_le_left
  have hAnd : ExecBounded W L (.op (.bin .and 11 0 2)) x s 1 := by
    have hf : Fits W (BinOp.and.eval (x.regs 0) (x.regs 2)) := by
      simpa only [BinOp.eval, hRegs.record_eq, hRegs.sharedMask_eq] using hMask
    simpa only [BinOp.eval, hRegs.record_eq, hRegs.sharedMask_eq] using ExecBounded.bin hf
  have hS : RecordFactorRegisters c record s := hRegs.of_frame fun r hr =>
    hAnd.regs_eq (by simp only [Code.Preserves, Op.dest_bin, ne_eq, Option.some.injEq]; rintro rfl; omega)
  have hs11 : s.regs 11 = record &&& c.sharedMask := Data.set_regs_self ..
  by_cases h : record &&& c.sharedMask = c.sharedRecord
  · have hcond : (Cond.eq (11 : Fin 24) 3).Holds s := by rw [Cond.holds_eq, hs11, hS.sharedRecord_eq, h]
    have hwFit : Fits W (lagrangeWidth j) := hWidth.trans_lt Nat.lt_two_pow_self
    obtain ⟨a, ha, ha8, haI⟩ := factorInit_exec (L := L) (args := args) hW hwFit hS
    let I : ℕ → Data 24 → Prop := FactorLoopState c record s.mem args
    have hIa : I (a.regs 8) a := ha8.symm ▸ haI
    obtain ⟨y, hy, hyI, _⟩ := TreeMain.execBounded_loop_count (limit := 1) (index := 8) I
      (fun _ hz => hz.regs.count_eq)
      (fun _ hz hk => factorStep_exec hW hRecord hWidth hFit hEval hArgs hz hk)
      (by rw [ha8]; exact Nat.zero_le _) hIa
    have hyVal := hyI.product_eq
    rw [factorPrefix_full] at hyVal
    refine ⟨y, (hAnd.seq (.branch_pos hcond (ha.seq hy))).mono ?_, ?_, hyI.regs, hyI.mem_eq⟩
    · rw [ha8, Nat.sub_zero, recordFactorProductSteps,
        show 12 * lagrangeWidth j + 31 + 2 = 12 * lagrangeWidth j + 33 by omega]
      omega
    · simpa only [recordFactorProduct, ite_eq_left h] using hyVal
  · have hcond : ¬ (Cond.eq (11 : Fin 24) 3).Holds s := by
      simpa only [Cond.holds_eq, hs11, hS.sharedRecord_eq] using h
    let y := s.set 7 0
    have he : ExecBounded (B := Basis.standard) W L (.op (.const 7 0)) s y 1 :=
      ExecBounded.const (Nat.two_pow_pos W)
    refine ⟨y, (hAnd.seq (.branch_neg hcond he)).mono ?_, ?_, hS.of_frame ?_, rfl⟩
    · unfold recordFactorProductSteps
      omega
    · simp [y, Data.set, recordFactorProduct, h]
    · intro r hr
      apply he.regs_eq
      simp only [Code.Preserves, Op.dest, ne_eq, Option.some.injEq]
      rintro rfl
      omega

/-- The fixed-cutoff record callback returns the product in register 7. It takes the record
and layout in registers 0–6 and uses only registers 8–23 as scratch. -/
noncomputable def recordFactorProductCode (j : ℕ) : Code Basis.standard 24 :=
  recordFactorProductCodeUsing (evalTerminalCode j) j

/-- Read only the three supplied arrays and return the terminal product in the shared fiber.
The callback retains the record, the geometry metadata, and the entire input memory. -/
theorem recordFactorProductCode_execBounded {W L j record : ℕ} {x : Data 24}
    {c : RecordFactorLayout} {args : Fin c.count → TerminalArguments j}
    (hW : 0 < W) (hTable : terminalTableSize j ≤ W) (hRecord : Fits W record)
    (hFit : RecordFactorFits W L j c) (hRegs : RecordFactorRegisters c record x)
    (hArgs : RecordFactorArguments j c record x.mem args) :
    ∃ y, ExecBounded W L (recordFactorProductCode j) x y (recordFactorProductSteps j c.count) ∧
      y.regs 7 = (recordFactorProduct j c record args).val ∧
      RecordFactorRegisters c record y ∧ y.mem = x.mem := by
  have hPow : 2 ^ lagrangeWidth j ≤ terminalTableSize j := by
    unfold terminalTableSize
    exact (Nat.le_mul_of_pos_right _ (by positivity)).trans
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_left _ (by positivity)))
  have hWidth := Nat.lt_two_pow_self.le.trans (hPow.trans hTable)
  have hEval : FactorEvaluator (evalTerminalCode j) W L j := by
    intro z a hζ hh hσ hm
    obtain ⟨y, he, hv, hmem, _⟩ := evalTerminalCode_exec hW hTable a hζ hh hσ hm
    exact ⟨y, ExecBounded.of_execWithin_regOnly (evalTerminalCode_isRegOnly j) he.within, hv, hmem⟩
  exact recordFactorProductCodeUsing_exec hW hRecord hWidth hFit hEval hRegs hArgs

/-- Reading a row from a packed binary record gives the packed restriction of that record. -/
theorem projectRecord_word_of_bits {w k : ℕ} (z : Bits w) (position : ℕ → ℕ)
    (p : Fin k → Fin w) (hp : ∀ i : Fin k, position i.val = (p i).val) :
    projectRecord (RamKit.wordOfBits z) position k = RamKit.wordOfBits (z ∘ p) := by
  have hsum (u : ℕ) : projectRecord (RamKit.wordOfBits z) position u =
      ∑ i ∈ range u, RamKit.wordBit (RamKit.wordOfBits z) (position i) * 2 ^ i := by
    induction u with
    | zero => simp [projectRecord]
    | succ u ih => rw [projectRecord, sum_range_succ, ih]; rfl
  rw [hsum, ← Fin.sum_univ_eq_sum_range]
  change (∑ i : Fin k, RamKit.wordBit (RamKit.wordOfBits z) (position i.val) * 2 ^ i.val) =
    ∑ i : Fin k, (z (p i)).val * 2 ^ i.val
  apply sum_congr rfl
  intro i _
  rw [hp i, RamKit.word_bit_word_of_bits, dite_eq_left (p i).isLt]

/-- Specialize the bounded packed database scan to the fixed binary record callback. -/
theorem recordFactorProduct_databaseOracleBounded {W L j n : ℕ} {db : Bits n}
    {c : RecordFactorLayout} {mem : ℕ → ℕ} {args : Fin n → Fin c.count → TerminalArguments j}
    {keeps : ℕ → Prop} (hW : 0 < W) (hTable : terminalTableSize j ≤ W) (hN : Fits W n)
    (hFit : RecordFactorFits W L j c)
    (hArgs : ∀ i : Fin n, RecordFactorArguments j c i.val mem (args i)) :
    TreeServers.DatabaseScanOracleBounded (W := W) (L := L) (T := recordFactorProductSteps j c.count)
      (recordFactorProductCode j) 0 7 db (fun i => recordFactorProduct j c i.val (args i))
      (fun x => RecordFactorRegisters c (x.regs 0) x ∧ x.mem = mem) keeps := by
  intro i _ a ha
  obtain ⟨y, he, hv, hr, hm⟩ := recordFactorProductCode_execBounded hW hTable
    (i.isLt.trans hN) hFit (ha.1.set_record i.val)
    (show RecordFactorArguments j c i.val (a.set 0 i.val).mem (args i) from ha.2.symm ▸ hArgs i)
  exact ⟨y, he, hv, ⟨hr.record_eq.symm ▸ hr, hm.trans ha.2⟩, fun addr _ => congrFun hm addr⟩

end DesignPIR.Lib.TwoServers
