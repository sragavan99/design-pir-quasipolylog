import DesignPIR.Lib.TreeServers.SelectorProduct
import DesignPIR.Lib.BooleanCube.Coefficients
import DesignPIR.Lib.TreeBuild.Tasks
import CslibFrontier.Computability.WordRAM.Allocation

/-! The coefficient rows of root point selectors are affine and have two possible nonzero words. -/

namespace DesignPIR.Lib.TreeServers

set_option maxHeartbeats 900000

open Cslib.WordRAM TreeBuild TreeClient SummariesAlt RamKit Tables

/-- The constant coefficient is (1-a). The only unit coefficient occurs at the
selector's position. Ordinal zero is the empty monomial. -/
def rootSelectorCoefficient (p : ℕ) (a : F2) (i : ℕ) : F2 :=
  if i = 0 then 1 - a else if i = p + 1 then 1 else 0

private theorem root_selector_empty (n : ℕ) (p : Fin (lagrangeWidth (firstTreeStage n))) (a : F2) :
    cubeCoeff (fun x => (rootTask n).selectors x () p a) ∅ = 1 - a := by
  change cubeCoeff (fun x => pointSelectors x p a) ∅ = _
  rw [cubeCoeff, Finset.powerset_empty, Finset.sum_singleton]
  rcases BooleanCube.bit_eq_zero_or_one a with h | h <;> simp [h, pointSelectors, ind]

private theorem root_selector_singleton (n : ℕ) (p q : Fin (lagrangeWidth (firstTreeStage n))) (a : F2) :
    cubeCoeff (fun x => (rootTask n).selectors x () p a) {q} = if q = p then 1 else 0 := by
  change cubeCoeff (fun x => pointSelectors x p a) {q} = _
  rw [show ({q} : Finset (Fin (lagrangeWidth (firstTreeStage n)))) = insert q ∅ from rfl]
  simp only [cubeCoeff, Finset.sum_powerset_insert (by simp : q ∉ (∅ : Finset (Fin (lagrangeWidth (firstTreeStage n))))),
    Finset.powerset_empty, Finset.sum_singleton, pointSelectors]
  by_cases hqp : q = p
  · subst q
    rcases BooleanCube.bit_eq_zero_or_one a with h | h <;> simp [h, ind]
  · rcases BooleanCube.bit_eq_zero_or_one a with h | h <;> simp [h, ind, hqp, Ne.symm hqp]
    decide

/-- A root real-selector row has the uniform affine formula in the frozen colex ordering. -/
theorem root_selector_factor_coefficient (n base j : ℕ) (p : Fin (lagrangeWidth (firstTreeStage n)))
    (a : F2) (i : Fin (maskLength (lagrangeWidth (firstTreeStage n)) 1)) :
    (realSelectorFactor (rootTask n) () (Equiv.refl _) base 1 j p a).coefficients i =
      algebraMap F2 (StageField j) (rootSelectorCoefficient p.val a i.val) := by
  let coord := Equiv.refl (Fin (lagrangeWidth (firstTreeStage n)))
  let s := (selectorOrdinal coord 1).symm i
  have hs : selectorDictionary coord 1 i = s.val := rfl
  have hi := (selectorOrdinal coord 1).apply_symm_apply i
  change algebraMap F2 (StageField j) (cubeCoeff (fun x => (rootTask n).selectors x () p a)
      (selectorDictionary coord 1 i)) = _
  congr 1
  rw [hs]
  have hcard : s.val.card ≤ 1 := by simpa using s.property
  rcases Nat.eq_zero_or_pos s.val.card with he | hp
  · have hse := Finset.card_eq_zero.mp he
    have hs' : s = ⟨∅, by simp⟩ := Subtype.ext hse
    have hiv : i.val = 0 := by
      rw [← hi]
      change (selectorOrdinal coord 1 s).val = 0
      rw [hs', selectorOrdinal_empty_val]
    rw [hse, hiv, rootSelectorCoefficient, ite_eq_left rfl, root_selector_empty]
  · obtain ⟨q, hsq⟩ := Finset.card_eq_one.mp (by omega : s.val.card = 1)
    have hs' : s = ⟨{q}, by simp⟩ := Subtype.ext hsq
    have hiv : i.val = q.val + 1 := by
      rw [← hi]
      change (selectorOrdinal coord 1 s).val = q.val + 1
      rw [hs', selectorOrdinal_singleton_val]
      rfl
    have hnz : q.val + 1 ≠ 0 := by omega
    rw [hsq, hiv, root_selector_singleton, rootSelectorCoefficient, ite_eq_right hnz]
    by_cases hqp : q = p
    · simp [hqp]
    · have hvp : q.val ≠ p.val := fun hval => hqp (Fin.ext hval)
      simp [hqp, hvp]

private def rootSelectorSetup : Code Basis.standard 10 :=
  .seq (.op (.const 4 0)) <|
  .seq (.op (.const 5 1)) <|
  .seq (.op (.copy 6 3)) <|
  .seq (.op (.bin .add 7 0 5)) <|
  .seq (.op (.bin .add 7 3 7)) <|
  .seq (.op (.bin .sub 8 5 2)) <|
  .seq (.op (.bin .add 9 1 5)) (.op (.bin .add 9 3 9))

/-- Write all coefficients of one root selector. Registers 0 to 3 supply target length,
selector position, bit letter and output row base. -/
def rootSelectorRowCode : Code Basis.standard 10 :=
  .seq rootSelectorSetup <|
  .seq (zeroFill 6 7 4 5) (.seq (.op (.store 3 8)) (.op (.store 9 5)))

private theorem root_selector_setup_exec {W L N p base : ℕ} {a : F2} {x : Data 10}
    (hW : 0 < W) (hN : x.regs 0 = N) (hp : x.regs 1 = p) (ha : x.regs 2 = a.val)
    (hbase : x.regs 3 = base) (hpN : p < N) (hfit : Fits W (base + (N + 1))) :
    ∃ y, ExecBounded W L rootSelectorSetup x y 8 ∧
      y.regs 3 = base ∧ y.regs 4 = 0 ∧ y.regs 5 = 1 ∧ y.regs 6 = base ∧
      y.regs 7 = base + (N + 1) ∧ y.regs 8 = (1 - a).val ∧
      y.regs 9 = base + (p + 1) ∧ y.mem = x.mem := by
  have hf0 := fits_zero W
  have hf1 := fits_one hW.ne'
  have hfN := hfit.of_le (by omega : N + 1 ≤ base + (N + 1))
  have hfp := hfit.of_le (by omega : p + 1 ≤ base + (N + 1))
  have hfP := hfit.of_le (by omega : base + (p + 1) ≤ base + (N + 1))
  have hsub : 1 - a.val = (1 - a).val := (show ∀ v : F2, 1 - v.val = (1 - v).val from by decide) a
  have hfSub : Fits W (1 - a.val) := hf1.of_le (Nat.sub_le _ _)
  obtain ⟨y, hy, hyPost⟩ : ∃ y, Exec W rootSelectorSetup x y 8 ∧
      y.regs 3 = base ∧ y.regs 4 = 0 ∧ y.regs 5 = 1 ∧ y.regs 6 = base ∧
      y.regs 7 = base + (N + 1) ∧ y.regs 8 = (1 - a).val ∧
      y.regs 9 = base + (p + 1) ∧ y.mem = x.mem := by
    unfold rootSelectorSetup
    wram_exec [hf0, hf1, hfN, hfp, hfP, hfSub, hN, hp, ha, hbase, hfit]
    wram_simp [hN, hp, ha, hbase, hsub]
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by unfold rootSelectorSetup; repeat' constructor)
    hy.within, hyPost⟩

private theorem clear_root_selector_row_exec {W L base stop : ℕ} {x : Data 10}
    (hbase : x.regs 6 = base) (hstop : x.regs 7 = stop)
    (hzero : x.regs 4 = 0) (hone : x.regs 5 = 1)
    (hle : base ≤ stop) (hfit : Fits W stop) (hL : stop ≤ L) :
    ∃ y, ExecBounded W L (zeroFill 6 7 4 5) x y (4 * (stop - base) + 2) ∧
      y.mem = clear x.mem base (stop - base) ∧
      ∀ j : Fin 10, j ≠ 6 → y.regs j = x.regs j := by
  let states (i : ℕ) : Data 10 := ⟨Function.update x.regs 6 (base + i), clear x.mem base i⟩
  have hc (i : ℕ) : (states i).regs 6 = base + i := by simp [states]
  have hs (i : ℕ) : (states i).regs 7 = stop := by simp [states, hstop]
  have hz (i : ℕ) : (states i).regs 4 = 0 := by simp [states, hzero]
  have ho (i : ℕ) : (states i).regs 5 = 1 := by simp [states, hone]
  have hfirst : states 0 = x := by
    ext j <;> simp [states, ← hbase]
  refine ⟨states (stop - base), ?_, rfl, fun j hj => by simp [states, hj]⟩
  rw [← hfirst, Nat.mul_comm 4]
  unfold zeroFill
  refine ExecBounded.loop (cond := .lt 6 7) states (stop - base) 2
    (fun i hi => Cond.holds_lt.mpr (by rw [hc, hs]; omega))
    (fun h => by have h' := Cond.holds_lt.mp h; rw [hc, hs] at h'; omega) ?_
  intro i hi
  have haddr : base + i < L := by omega
  have hpost : ((states i).write (base + i) 0).set 6 (base + i + 1) = states (i + 1) := by
    ext j
    · simp [states, Data.set, Data.write, Nat.add_assoc]
    · simp [states, Data.set, Data.write, clear_succ, Nat.add_assoc]
  have hval : Fits W (base + i + 1) := hfit.of_le (by omega)
  have hstore : ExecBounded (B := Basis.standard) W L (.op (.store 6 4)) (states i)
      ((states i).write (base + i) 0) 1 := by
    simpa only [hc, hz] using
      (ExecBounded.store (B := Basis.standard) (w := W) (x := states i) (a := 6) (s := 4)
        ((hc i).symm ▸ haddr))
  have hadd : ExecBounded W L (.op (.bin .add 6 6 5)) ((states i).write (base + i) 0)
      (states (i + 1)) 1 := by
    rw [← hpost]
    simpa only [BinOp.eval, Data.write_regs, hc, ho] using
      (ExecBounded.bin (L := L) (x := (states i).write (base + i) 0)
        (f := .add) (d := 6) (i := 6) (j := 5)
        (by simpa only [BinOp.eval, Data.write_regs, hc, ho] using hval))
  exact hstore.seq hadd

/-- The root point selector row starts from arbitrary scratch contents. Its exact
affine coefficient array is produced below the callback frontier. -/
theorem root_selector_row_execBounded {W L N base : ℕ} {x : Data 10}
    (p : Fin N) (a : F2) (hW : 0 < W) (hN : x.regs 0 = N) (hp : x.regs 1 = p.val)
    (ha : x.regs 2 = a.val) (hbase : x.regs 3 = base)
    (hfit : Fits W (base + (N + 1))) (hL : base + (N + 1) ≤ L) :
    ∃ y, ExecBounded W L rootSelectorRowCode x y (4 * (N + 1) + 12) ∧
      (∀ i ≤ N, y.mem (base + i) = (rootSelectorCoefficient p.val a i).val) ∧
      ∀ addr, OutsideWords base (N + 1) addr → y.mem addr = x.mem addr := by
  have hpN := p.isLt
  obtain ⟨u, hu, hu3, hu4, hu5, hu6, hu7, hu8, hu9, huMem⟩ :=
    root_selector_setup_exec (L := L) hW hN hp ha hbase hpN hfit
  obtain ⟨v, hv, hvMem, hvRegs⟩ := clear_root_selector_row_exec hu6 hu7 hu4 hu5
    (by omega) hfit hL
  have hv3 := (hvRegs 3 (by decide)).trans hu3
  have hv5 := (hvRegs 5 (by decide)).trans hu5
  have hv8 := (hvRegs 8 (by decide)).trans hu8
  have hv9 := (hvRegs 9 (by decide)).trans hu9
  let b := v.write base (1 - a).val
  let y := b.write (base + (p.val + 1)) 1
  have hstore0 : ExecBounded (B := Basis.standard) W L (.op (.store 3 8)) v b 1 := by
    simpa only [b, hv3, hv8] using
      (ExecBounded.store (B := Basis.standard) (w := W) (x := v) (a := 3) (s := 8)
        (hv3.symm ▸ (show base < L by omega)))
  have hstore1 : ExecBounded (B := Basis.standard) W L (.op (.store 9 5)) b y 1 := by
    have hb9 : b.regs 9 = base + (p.val + 1) := hv9
    have hb5 : b.regs 5 = 1 := hv5
    simpa only [y, hb9, hb5] using
      (ExecBounded.store (B := Basis.standard) (w := W) (x := b) (a := 9) (s := 5)
        (hb9.symm ▸ (show base + (p.val + 1) < L by omega)))
  have hvMem' : v.mem = clear x.mem base (N + 1) := by rw [hvMem, huMem]; congr 2; omega
  refine ⟨y, (hu.seq (hv.seq (hstore0.seq hstore1))).mono (by omega), ?_, ?_⟩
  · intro i hi
    by_cases h0 : i = 0
    · subst i
      simp [rootSelectorCoefficient, y, b, Data.write]
    · by_cases hp : i = p.val + 1
      · subst i
        simp [rootSelectorCoefficient, y, Data.write, show (1 : F2).val = 1 from rfl]
      · have hOwn : (Block.mk base (N + 1)).Owns (base + i) := by
          change base ≤ base + i ∧ base + i < base + (N + 1)
          omega
        simp [rootSelectorCoefficient, h0, hp, y, b, Data.write, hvMem', clear_of_owns hOwn]
  · intro addr hout
    have hne0 : addr ≠ base := by rcases hout with h | h <;> omega
    have hne1 : addr ≠ base + (p.val + 1) := by rcases hout with h | h <;> omega
    have hnot : ¬(Block.mk base (N + 1)).Owns addr := by
      change ¬(base ≤ addr ∧ addr < base + (N + 1))
      rintro ⟨h₀, h₁⟩
      rcases hout with h | h <;> omega
    simp [y, b, Data.write, hvMem', Function.update_of_ne hne0, Function.update_of_ne hne1,
      clear_of_not_owns hnot]

/-- The emitted row is suitable for the same selector-product code used at later stages. -/
theorem root_selector_factor_execBounded {W L n base j : ℕ} {x : Data 10}
    (p : Fin (lagrangeWidth (firstTreeStage n))) (a : F2)
    (hW : 0 < W) (hN : x.regs 0 = lagrangeWidth (firstTreeStage n)) (hp : x.regs 1 = p.val)
    (ha : x.regs 2 = a.val) (hbase : x.regs 3 = base)
    (hfit : Fits W (base + (lagrangeWidth (firstTreeStage n) + 1)))
    (hL : base + (lagrangeWidth (firstTreeStage n) + 1) ≤ L) :
    ∃ y, ExecBounded W L rootSelectorRowCode x y (4 * (lagrangeWidth (firstTreeStage n) + 1) + 12) ∧
      SelectorFactorsAt [realSelectorFactor (rootTask n) () (Equiv.refl _) base 1 j p a] y.mem ∧
      ∀ addr, OutsideWords base (lagrangeWidth (firstTreeStage n) + 1) addr → y.mem addr = x.mem addr := by
  obtain ⟨y, hy, hyRow, hyMem⟩ := root_selector_row_execBounded p a hW hN hp ha hbase hfit hL
  refine ⟨y, hy, ?_, hyMem⟩
  intro f hf i
  simp only [List.mem_singleton] at hf
  subst f
  have hcoeff := root_selector_factor_coefficient n base j p a i
  change y.mem (base + i.val) =
    stageWord j ((realSelectorFactor (rootTask n) () (Equiv.refl _) base 1 j p a).coefficients i)
  rw [hcoeff, stage_word_algebra_map_bit]
  apply hyRow
  have hi := i.isLt
  change i.val < maskLength (lagrangeWidth (firstTreeStage n)) 1 at hi
  have hLen : maskLength (lagrangeWidth (firstTreeStage n)) 1 = lagrangeWidth (firstTreeStage n) + 1 := by
    generalize lagrangeWidth (firstTreeStage n) = N
    cases N with
    | zero => simp [maskLength]
    | succ k => simp [maskLength, Finset.sum_range_succ, Nat.add_comm]
  rw [hLen] at hi
  omega

end DesignPIR.Lib.TreeServers
