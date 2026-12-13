import DesignPIR.Lib.Summaries.ReadNode
import DesignPIR.Lib.TreeMain.BoundedCalls

/-! Address-frontier refinement of the ordinary packed node decoder. -/

namespace DesignPIR.Lib.Summaries

open Cslib.WordRAM RamKit

private theorem exec_comap {B : Basis} {r s W n : ℕ} {f : Fin r → Fin s}
    (hf : f.Injective) {c : Code B r} {x y : Data s}
    (h : Exec W (c.rename f) x y n) : Exec W c (x.comap f) (y.comap f) n := by
  generalize hc : c.rename f = d at h
  induction h generalizing c with
  | @op o x y ho =>
    cases c <;> simp only [Code.rename, Code.op.injEq, reduceCtorEq] at hc
    rename_i p
    subst o
    rw [Op.eval_rename hf] at ho
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp ho
    rw [Data.comap_extend hf]
    exact .op hz
  | seq _ _ ih₁ ih₂ =>
    cases c <;> simp only [Code.rename, Code.seq.injEq, reduceCtorEq] at hc
    exact .seq (ih₁ hc.1) (ih₂ hc.2)
  | branch_pos hcond _ ih =>
    cases c <;> simp only [Code.rename, Code.branch.injEq, reduceCtorEq] at hc
    rename_i q p b
    exact .branch_pos ((Cond.holds_rename q _).mp (hc.1.symm ▸ hcond)) (ih hc.2.1)
  | branch_neg hcond _ ih =>
    cases c <;> simp only [Code.rename, Code.branch.injEq, reduceCtorEq] at hc
    rename_i q p b
    exact .branch_neg (fun h => hcond (hc.1 ▸ (Cond.holds_rename q _).mpr h)) (ih hc.2.2)
  | loop_exit hcond =>
    cases c <;> simp only [Code.rename, Code.loop.injEq, reduceCtorEq] at hc
    rename_i q b
    exact .loop_exit (fun h => hcond (hc.1 ▸ (Cond.holds_rename q _).mpr h))
  | loop_iter hcond _ _ ihb ihl =>
    cases c <;> simp only [Code.rename, Code.loop.injEq, reduceCtorEq] at hc
    rename_i q b
    exact .loop_iter ((Cond.holds_rename q _).mp (hc.1.symm ▸ hcond))
      (ihb hc.2) (ihl (by rw [Code.rename, hc.1, hc.2]))

private theorem bound_renamed {r s W L n : ℕ} {f : Fin r → Fin s} {c : Code Basis.standard r}
    {x y : Data s} (hf : f.Injective) (h : Exec W (c.rename f) x y n)
    (small : ExecBoundedExact W L c (x.comap f) (y.comap f) n) :
    ExecBoundedExact W L (c.rename f) x y n := by
  have hrename := TreeMain.execBoundedExact_rename hf small
  obtain ⟨he, _⟩ := h.unique hrename.toExec
  rwa [← he] at hrename

private theorem bound_op {r W L n : ℕ} {o : Op Basis.standard r} {x y : Data r}
    (h : Exec W (.op o) x y n) (ha : o.BoundedAccess L x) : ExecBoundedExact W L (.op o) x y n := by
  cases h with
  | op h => exact .op ha h

private theorem exec_bin_state {r W n : ℕ} {x y : Data r} {f : BinOp} {d a b : Fin r}
    (h : Exec W (.op (.bin f d a b)) x y n) :
    y = x.set d (f.eval (x.regs a) (x.regs b)) := by
  cases h with
  | op he =>
    rw [Op.eval_bin] at he
    exact (Data.put_eq_some.mp he).2.symm

private theorem exec_const_state {r W n v : ℕ} {x y : Data r} {d : Fin r}
    (h : Exec (B := Basis.standard) W (.op (.const d v)) x y n) : y = x.set d v := by
  cases h with
  | op he => exact (Data.put_eq_some.mp he).2.symm

private theorem exec_copy_state {r W n : ℕ} {x y : Data r} {d a : Fin r}
    (h : Exec (B := Basis.standard) W (.op (.copy d a)) x y n) : y = x.set d (x.regs a) := by
  exact (h.unique Exec.copy).1

private theorem exec_store_state {r W n : ℕ} {x y : Data r} {a s : Fin r}
    (h : Exec (B := Basis.standard) W (.op (.store a s)) x y n) : y = x.write (x.regs a) (x.regs s) := by
  exact (h.unique Exec.store).1

private theorem exec_width_state {r W n : ℕ} {x y : Data r} {d : Fin r}
    (h : Exec W (.op (.width d)) x y n) : y = x.set d W := by
  exact (h.unique Exec.width).1

private theorem bound_loop {r W L n : ℕ} {c : Cond r} {body : Code Basis.standard r}
    {x y : Data r} (P : Data r → Prop) (h : Exec W (.loop c body) x y n) (hx : P x)
    (hbody : ∀ a b t, P a → c.Holds a → Exec W body a b t → ExecBoundedExact W L body a b t ∧ P b) :
    ExecBoundedExact W L (.loop c body) x y n ∧ P y ∧ ¬ c.Holds y := by
  generalize hcode : Code.loop c body = code at h
  induction h with
  | loop_exit hn =>
    obtain ⟨rfl, rfl⟩ := Code.loop.inj hcode
    exact ⟨.loop_exit hn, hx, hn⟩
  | loop_iter hc hb _ _ ih =>
    obtain ⟨rfl, rfl⟩ := Code.loop.inj hcode
    obtain ⟨hbound, hnext⟩ := hbody _ _ _ hx hc hb
    obtain ⟨hloop, hfinal, hstop⟩ := ih hnext rfl
    exact ⟨.loop_iter hc hbound hloop, hfinal, hstop⟩
  | op | seq | branch_pos | branch_neg => cases hcode

private theorem bound_writeRegisters {r W L n : ℕ} {x y : Data r}
    (cursor one : Fin r) (sources : List (Fin r))
    (h : Exec W (storeRegistersCode cursor one sources) x y n)
    (hone : x.regs one = 1) (hne : one ≠ cursor)
    (hlimit : x.regs cursor + sources.length ≤ L) :
    ExecBoundedExact W L (storeRegistersCode cursor one sources) x y n ∧
      y.regs cursor = x.regs cursor + sources.length ∧
      ∀ r, r ≠ cursor → y.regs r = x.regs r := by
  induction sources generalizing x y n with
  | nil =>
    have hs : y = x := by rw [exec_copy_state h]; exact Data.ext (Function.update_eq_self _ _) rfl
    exact ⟨ExecBoundedExact.of_exec_regOnly trivial h, by simp [hs], fun _ _ => by rw [hs]⟩
  | cons src rest ih =>
    unfold storeRegistersCode at h ⊢
    cases h with
    | seq hstore htail =>
      cases htail with
      | @seq _ _ _ after _ _ _ hinc hrest =>
        have hwr := exec_store_state hstore
        have hin := exec_bin_state hinc
        have hout : after.regs cursor = x.regs cursor + 1 := by
          rw [hin, hwr, Data.write_regs, Data.set_regs_self, BinOp.eval, hone]
        have hnext : after.regs one = 1 := by
          rw [hin, Data.set_regs_of_ne hne, hwr, Data.write_regs, hone]
        obtain ⟨hb, hcursor, hframe⟩ := ih hrest hnext (by rw [hout]; simp only [List.length_cons] at hlimit; omega)
        exact ⟨.seq (bound_op hstore (by change x.regs cursor < L; simp only [List.length_cons] at hlimit; omega))
          (.seq (ExecBoundedExact.of_exec_regOnly trivial hinc) hb), by
          rw [hcursor, hout, List.length_cons]; omega, fun r hr => by
            rw [hframe r hr, hin, Data.set_regs_of_ne hr, hwr, Data.write_regs]⟩

private theorem bound_readBit {W L n : ℕ} {x y : Data 11}
    (h : Exec W (readBitCode 7 1 6 8 9 10) x y n)
    (hlimit : x.regs 1 + x.regs 6 / W < L) :
    ExecBoundedExact W L (readBitCode 7 1 6 8 9 10) x y n := by
  have hcode : (readBitCode 7 1 6 8 9 10 : Code Basis.standard 11) =
      (.seq (.op (.width 8)) <|
      .seq (.op (.bin .div 9 6 8)) <|
      .seq (.op (.bin .mod 10 6 8)) <|
      .seq (.op (.bin .add 9 1 9)) <|
      .seq (.op (.load 7 9)) <|
      .seq (.op (.bin .shiftRight 7 7 10)) <|
      .seq (.op (.const 8 1)) (.op (.bin .and 7 7 8))) := by
    change (Code.seq (.op (.width 3)) <|
      .seq (.op (.bin .div 4 2 3)) <|
      .seq (.op (.bin .mod 5 2 3)) <|
      .seq (.op (.bin .add 4 1 4)) <|
      .seq (.op (.load 0 4)) <|
      .seq (.op (.bin .shiftRight 0 0 5)) <|
      .seq (.op (.const 3 1)) (.op (.bin .and 0 0 3))).rename
        ![7, 1, 6, 8, 9, 10] = _
    simp only [Code.rename, Op.rename_width, Op.rename_bin]
    rfl
  rw [hcode] at h ⊢
  cases h with
  | seq hw h =>
    cases h with
    | seq hd h =>
      cases h with
      | seq hm h =>
        cases h with
        | @seq _ _ _ beforeLoad _ _ _ ha h =>
          cases h with
          | seq hr ht =>
            have hreg : beforeLoad.regs 9 = x.regs 1 + x.regs 6 / W := by
              rw [exec_bin_state ha, exec_bin_state hm, exec_bin_state hd, exec_width_state hw]
              wram_simp
            exact .seq (ExecBoundedExact.of_exec_regOnly (by decide) hw)
              (.seq (ExecBoundedExact.of_exec_regOnly (by decide) hd)
                (.seq (ExecBoundedExact.of_exec_regOnly (by decide) hm)
                  (.seq (ExecBoundedExact.of_exec_regOnly (by decide) ha)
                    (.seq (bound_op hr (by change _ < L; rw [hreg]; exact hlimit))
                      (ExecBoundedExact.of_exec_regOnly (by decide) ht)))))

private theorem bound_readField {W L n : ℕ} {x y : Data 11}
    (h : Exec W readFieldCode x y n)
    (hlimit : ∀ i < x.regs 3, x.regs 1 + (x.regs 2 + i) / W < L) :
    ExecBoundedExact W L readFieldCode x y n := by
  unfold readFieldCode at h ⊢
  cases h with
  | seq h0 h =>
    cases h with
    | seq h4 h =>
      cases h with
      | @seq _ _ _ after _ _ _ h5 hloop =>
        let P (s : Data 11) := ∀ r, r = 1 ∨ r = 2 ∨ r = 3 → s.regs r = x.regs r
        have hstart : P after := by
          intro r hr
          rw [exec_const_state h5, exec_const_state h4, exec_const_state h0]
          rcases hr with rfl | rfl | rfl <;> rfl
        refine .seq (ExecBoundedExact.of_exec_regOnly (by decide) h0)
          (.seq (ExecBoundedExact.of_exec_regOnly (by decide) h4)
            (.seq (ExecBoundedExact.of_exec_regOnly (by decide) h5) ((bound_loop P hloop hstart ?_).1)))
        intro a b t ha hc he
        refine ⟨?_, fun r hr => ?_⟩
        · unfold readFieldBody at he ⊢
          cases he with
          | @seq _ _ _ beforeRead _ _ _ hoff ht =>
            cases ht with
            | seq hread hend =>
              have hlt := hlimit (a.regs 4) (by
                rw [Cond.holds_lt, ha 3 (by decide)] at hc
                exact hc)
              have haddr : beforeRead.regs 1 + beforeRead.regs 6 / W < L := by
                rw [exec_bin_state hoff]
                wram_simp [ha 1 (by decide), ha 2 (by decide)]
                exact hlt
              exact .seq (ExecBoundedExact.of_exec_regOnly (by decide) hoff)
                (.seq (bound_readBit hread haddr) (ExecBoundedExact.of_exec_regOnly (by decide) hend))
        · have hp : ∀ r : Fin 11, r = 1 ∨ r = 2 ∨ r = 3 → readFieldBody.Preserves r := by decide
          exact (he.regs_eq (hp r hr)).trans (ha r hr)

private theorem bound_childSlots {W L n : ℕ} {x y : Data 22}
    (h : Exec W readChildSlotsCode x y n)
    (hlimit : ∀ i < x.regs 12 * x.regs 11, x.regs 9 + (x.regs 10 + i) / W < L) :
    ExecBoundedExact W L readChildSlotsCode x y n := by
  unfold readChildSlotsCode at h ⊢
  cases h with
  | @seq _ _ _ after _ _ _ hs hl =>
    let P (s : Data 22) := s.regs 9 = x.regs 9 ∧ s.regs 11 = x.regs 11 ∧
      s.regs 12 = x.regs 12 ∧ s.regs 7 = 1 ∧
      s.regs 14 = x.regs 10 + s.regs 13 * x.regs 11
    have hstart : P after := by
      unfold readChildSetupCode at hs
      cases hs with
      | seq h0 hs =>
        cases hs with
        | seq h1 hs =>
          cases hs with
          | seq h2 hs =>
            cases hs with
            | seq h3 hs =>
              cases hs with
              | seq h6 hs =>
                cases hs with
                | seq h7 hs =>
                  cases hs with
                  | seq h13 h14 =>
                    simp only [P, exec_copy_state h14, exec_const_state h13, exec_const_state h7,
                      exec_const_state h6, exec_const_state h3, exec_const_state h2, exec_const_state h1,
                      exec_const_state h0]
                    wram_simp
                    simp
    refine .seq (ExecBoundedExact.of_exec_regOnly (by decide) hs) ((bound_loop P hl hstart ?_).1)
    intro a b t ha hc h
    have ha9 := ha.1
    have ha11 := ha.2.1
    have ha12 := ha.2.2.1
    have ha7 := ha.2.2.2.1
    have ha14 := ha.2.2.2.2
    have hstep : a.regs 13 < x.regs 12 := by
      rw [Cond.holds_lt, ha12] at hc
      exact hc
    unfold readChildBody at h ⊢
    cases h with
    | @seq _ _ _ afterRead _ _ _ hr ht =>
      cases ht with
      | @seq _ _ _ afterCheck _ _ _ hk hf =>
        have hread := exec_comap childScanFieldBank_injective hr
        have hrBound := bound_readField (L := L) hread (by
          intro i hi
          change i < a.regs 11 at hi
          change a.regs 9 + (a.regs 14 + i) / W < L
          rw [ha11] at hi
          rw [ha9, ha14, Nat.add_assoc]
          apply hlimit
          have hle : (a.regs 13 + 1) * x.regs 11 ≤ x.regs 12 * x.regs 11 :=
            Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hstep)
          rw [Nat.add_mul, one_mul] at hle
          omega)
        refine ⟨.seq (bound_renamed childScanFieldBank_injective hr hrBound)
          (.seq (ExecBoundedExact.of_exec_regOnly (by decide) hk)
            (ExecBoundedExact.of_exec_regOnly (by decide) hf)), ?_⟩
        have hkeep : ∀ r : Fin 22, r = 9 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 7 →
            afterCheck.regs r = a.regs r := by
          intro r h
          have hrp : ∀ r : Fin 22, r = 9 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 7 →
              (readFieldCode.rename childScanFieldBank).Preserves r := by decide
          have hkp : ∀ r : Fin 22, r = 9 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 7 →
              (childSlotStepCode.rename childScanCheckBank).Preserves r := by decide
          exact (hk.regs_eq (hkp r h)).trans (hr.regs_eq (hrp r h))
        unfold readChildAdvanceCode at hf
        cases hf with
        | seq hidx hpos =>
          simp only [P, exec_bin_state hpos, exec_bin_state hidx]
          wram_simp [fun r hr => hkeep r hr, hkeep 9 (by decide), hkeep 11 (by decide),
            hkeep 12 (by decide), hkeep 13 (by decide), hkeep 14 (by decide), hkeep 7 (by decide),
            ha9, ha11, ha12, ha7, ha14]
          rw [Nat.add_mul, one_mul, Nat.add_assoc]

private theorem bound_nodeChild {W L n : ℕ} {x y : Data 38} (right : Bool)
    (h : Exec W (nodePrefixChildCode right) x y n)
    (hlimit : ∀ i < x.regs 8 * x.regs 7, x.regs 9 + (x.regs 10 + i) / W < L) :
    ExecBoundedExact W L (nodePrefixChildCode right) x y n ∧
      y.regs 10 = x.regs 10 + x.regs 37 := by
  unfold nodePrefixChildCode at h ⊢
  cases h with
  | @seq _ _ _ a _ _ _ hread hadd =>
    have hinj := nodePrefixChildBank_inj right
    have hsmall := bound_childSlots (L := L) (exec_comap hinj hread) (by
      change ∀ i < x.regs 8 * x.regs 7, _
      exact hlimit)
    have hkeep : ∀ r : Fin 38, r = 10 ∨ r = 37 →
        (readChildSlotsCode.rename (nodePrefixChildBank right)).Preserves r := by
      cases right <;> decide
    have h10 := hread.regs_eq (hkeep 10 (by decide))
    have h37 := hread.regs_eq (hkeep 37 (by decide))
    exact ⟨.seq (bound_renamed hinj hread hsmall) (ExecBoundedExact.of_exec_regOnly (by decide) hadd),
      by rw [exec_bin_state hadd, Data.set_regs_self, BinOp.eval, h10, h37]⟩

private theorem bound_nodePrefix {W L j n : ℕ} {x y : Data 38}
    (h : Exec W readNodePrefixCode x y n)
    (hslots : x.regs 8 = j) (hchild : x.regs 7 = j + 1) (hpivot : x.regs 12 = j + 2)
    (hlimit : ∀ i < nodePrefixBits j, x.regs 9 + (x.regs 10 + i) / W < L) :
    ExecBoundedExact W L readNodePrefixCode x y n ∧
      y.regs 10 = x.regs 10 + nodePrefixBits j := by
  unfold readNodePrefixCode at h ⊢
  cases h with
  | @seq _ _ _ a _ _ _ hp ht =>
    cases ht with
    | @seq _ _ _ b _ _ _ hs ht =>
      cases ht with
      | @seq _ _ _ c _ _ _ hl ht =>
        cases ht with
        | @seq _ _ _ d _ _ _ hr hv =>
          have hpBound := bound_readField (L := L) (exec_comap nodePrefixPivotBank_inj hp) (by
            change ∀ i < x.regs 12, x.regs 9 + (x.regs 10 + i) / W < L
            intro i hi
            apply hlimit
            rw [hpivot] at hi
            unfold nodePrefixBits
            omega)
          have hpKeep : ∀ r : Fin 38, r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 12 →
              (readFieldCode.rename nodePrefixPivotBank).Preserves r := by decide
          have a7 := (hp.regs_eq (hpKeep 7 (by decide))).trans hchild
          have a8 := (hp.regs_eq (hpKeep 8 (by decide))).trans hslots
          have a9 := hp.regs_eq (hpKeep 9 (by decide))
          have a10 := hp.regs_eq (hpKeep 10 (by decide))
          have a12 := (hp.regs_eq (hpKeep 12 (by decide))).trans hpivot
          have hb : b.regs 7 = j + 1 ∧ b.regs 8 = j ∧ b.regs 9 = x.regs 9 ∧
              b.regs 10 = x.regs 10 + (j + 2) ∧ b.regs 37 = j * (j + 1) := by
            unfold nodePrefixSetupCode at hs
            cases hs with
            | seq hmul hadd =>
              rw [exec_bin_state hadd, exec_bin_state hmul]
              wram_simp [a7, a8, a9, a10, a12]
          obtain ⟨b7, b8, b9, b10, b37⟩ := hb
          obtain ⟨hlBound, hc10⟩ := bound_nodeChild false hl (by
            intro i hi
            rw [b7, b8] at hi
            rw [b9, b10, Nat.add_assoc]
            apply hlimit
            unfold nodePrefixBits
            omega)
          have hlKeep : ∀ r : Fin 38, r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 37 →
              (nodePrefixChildCode false).Preserves r := by decide
          have c7 := (hl.regs_eq (hlKeep 7 (by decide))).trans b7
          have c8 := (hl.regs_eq (hlKeep 8 (by decide))).trans b8
          have c9 := (hl.regs_eq (hlKeep 9 (by decide))).trans b9
          have c37 := (hl.regs_eq (hlKeep 37 (by decide))).trans b37
          have c10 : c.regs 10 = x.regs 10 + (j + 2) + j * (j + 1) := by rwa [b10, b37] at hc10
          obtain ⟨hrBound, hd10⟩ := bound_nodeChild true hr (by
            intro i hi
            rw [c7, c8] at hi
            rw [c9, c10, Nat.add_assoc, Nat.add_assoc]
            apply hlimit
            unfold nodePrefixBits
            omega)
          have hy10 := hv.regs_eq (by decide : nodePrefixCheckCode.Preserves 10)
          refine ⟨.seq (bound_renamed nodePrefixPivotBank_inj hp hpBound)
            (.seq (ExecBoundedExact.of_exec_regOnly (by decide) hs)
              (.seq hlBound (.seq hrBound (ExecBoundedExact.of_exec_regOnly (by decide) hv)))), ?_⟩
          rw [hy10, hd10, c10, c37, nodePrefixBits]
          omega


private theorem renamed_preserves_outside {r s W n : ℕ} {f : Fin r → Fin s} {c : Code Basis.standard r}
    {x y : Data s} (hf : f.Injective) (h : Exec W (c.rename f) x y n)
    {i : Fin s} (hi : ∀ r, f r ≠ i) : y.regs i = x.regs i := by
  have hback := (exec_comap hf h).rename hf
  rw [(h.unique hback).1]
  exact Function.extend_apply' _ _ _ (by rintro ⟨r, hr⟩; exact hi r hr)

private theorem bound_readFields {W L n : ℕ} {x y : Data 32} (fields : List FieldRegisters)
    (h : Exec W (readFieldsCode fields) x y n)
    (hwidths : ∀ f ∈ fields, ∀ g ∈ fields, f.1 ≠ g.2)
    (hlimit : ∀ i < (fields.map fun f => x.regs (fieldRegister f.2)).sum,
      x.regs 30 + (x.regs 31 + i) / W < L) :
    ExecBoundedExact W L (readFieldsCode fields) x y n ∧ y.regs 30 = x.regs 30 ∧
      y.regs 31 = x.regs 31 + (fields.map fun f => x.regs (fieldRegister f.2)).sum := by
  induction fields generalizing x y n with
  | nil =>
    have hs : y = x := by rw [exec_copy_state h]; exact Data.ext (Function.update_eq_self _ _) rfl
    exact ⟨ExecBoundedExact.of_exec_regOnly (by decide) h, by rw [hs], by rw [hs]; simp⟩
  | cons field fields ih =>
    unfold readFieldsCode at h ⊢
    cases h with
    | @seq _ _ _ c _ _ _ hone htail =>
      unfold readOneFieldCode at hone
      cases hone with
      | @seq _ _ _ b _ _ _ hr ha =>
        have hf := fieldBank_inj field (hwidths field (by simp) field (by simp))
        have hsmall := exec_comap hf hr
        have hrBound := bound_readField (L := L) hsmall (by
          change ∀ i < x.regs (fieldRegister field.2), x.regs 30 + (x.regs 31 + i) / W < L
          intro i hi
          apply hlimit
          simp only [List.map_cons, List.sum_cons]
          omega)
        have hb30 : b.regs 30 = x.regs 30 := hsmall.regs_eq (by decide : readFieldCode.Preserves 1)
        have hb31 : b.regs 31 = x.regs 31 := hsmall.regs_eq (by decide : readFieldCode.Preserves 2)
        have hbWidth : b.regs (fieldRegister field.2) = x.regs (fieldRegister field.2) :=
          hsmall.regs_eq (by decide : readFieldCode.Preserves 3)
        have hc30 : c.regs 30 = x.regs 30 := by
          rw [exec_bin_state ha, Data.set_regs_of_ne (by decide : (30 : Fin 32) ≠ 31), hb30]
        have hc31 : c.regs 31 = x.regs 31 + x.regs (fieldRegister field.2) := by
          rw [exec_bin_state ha, Data.set_regs_self, BinOp.eval, hb31, hbWidth]
        have hcWidth (g : FieldRegisters) (hg : g ∈ fields) :
            c.regs (fieldRegister g.2) = x.regs (fieldRegister g.2) := by
          have hne : fieldRegister g.2 ≠ 31 := by
            intro h
            have hv : g.2.val = 31 := congrArg Fin.val h
            have := g.2.isLt
            omega
          rw [exec_bin_state ha, Data.set_regs_of_ne hne]
          by_cases heq : g.2 = field.2
          · rwa [heq]
          · apply renamed_preserves_outside hf hr
            intro r he
            have hne' : g.2 ≠ field.1 := (hwidths field (by simp) g (by simp [hg])).symm
            have hv := congrArg Fin.val he
            have := g.2.isLt
            fin_cases r <;> simp [fieldBank, fieldRegister] at hv <;> omega
        have widthSum :
            (fields.map fun f => c.regs (fieldRegister f.2)).sum =
              (fields.map fun f => x.regs (fieldRegister f.2)).sum :=
          congrArg List.sum (List.map_congr_left hcWidth)
        obtain ⟨ht, ht30, ht31⟩ := ih htail
          (fun f hf g hg => hwidths f (by simp [hf]) g (by simp [hg])) (by
            intro i hi
            rw [widthSum] at hi
            rw [hc30, hc31, Nat.add_assoc]
            apply hlimit
            simp only [List.map_cons, List.sum_cons]
            omega)
        refine ⟨.seq (.seq (bound_renamed (L := L) hf hr hrBound)
          (ExecBoundedExact.of_exec_regOnly trivial ha)) ht, ht30.trans hc30, ?_⟩
        rw [ht31, hc31, widthSum, List.map_cons, List.sum_cons, Nat.add_assoc]

private theorem bound_lowering {W L j n : ℕ} {x y : Data 32}
    (h : Exec W readLoweringCode x y n)
    (h17 : x.regs 17 = 1) (h18 : x.regs 18 = 2 * j + 1) (h19 : x.regs 19 = 2 * j + 3)
    (hlimit : ∀ i < 6 * (j + 1), x.regs 30 + (x.regs 31 + i) / W < L) :
    ExecBoundedExact W L readLoweringCode x y n ∧ y.regs 30 = x.regs 30 ∧
      y.regs 31 = x.regs 31 + 6 * (j + 1) := by
  have hlen : (packedLoweringFields.map fun f => x.regs (fieldRegister f.2)).sum = 6 * (j + 1) := by
    simp [packedLoweringFields, fieldRegister, h17, h18, h19]
    omega
  unfold readLoweringCode at h ⊢
  cases h with
  | seq hfields hcheck =>
    have hwidths : ∀ f ∈ packedLoweringFields, ∀ g ∈ packedLoweringFields, f.1 ≠ g.2 := by
      intro f hf g hg
      simp only [packedLoweringFields, List.mem_cons, List.not_mem_nil, or_false] at hf hg
      rcases hf with rfl | rfl | rfl | rfl <;> rcases hg with rfl | rfl | rfl | rfl <;> decide
    obtain ⟨hb, hbase, hc⟩ := bound_readFields packedLoweringFields hfields hwidths
      (by rw [hlen]; exact hlimit)
    rw [hlen] at hc
    exact ⟨.seq hb (ExecBoundedExact.of_exec_regOnly (by decide) hcheck),
      (hcheck.regs_eq (by decide)).trans hbase, (hcheck.regs_eq (by decide)).trans hc⟩

private theorem bound_suffix {W L j n : ℕ} {x y : Data 32}
    (h : Exec W readNodeSuffixCode x y n)
    (h17 : x.regs 17 = j + 4) (h18 : x.regs 18 = 2 * j + 4)
    (hlimit : ∀ i < nodeSuffixBits j, x.regs 30 + (x.regs 31 + i) / W < L) :
    ExecBoundedExact W L readNodeSuffixCode x y n := by
  have hlen : (nodeSuffixFields.map fun f => x.regs (fieldRegister f.2)).sum = nodeSuffixBits j := by
    simp [nodeSuffixFields, nodeSuffixBits, fieldRegister, h17, h18]
    omega
  unfold readNodeSuffixCode at h ⊢
  cases h with
  | seq hfields hcheck =>
    have hwidths : ∀ f ∈ nodeSuffixFields, ∀ g ∈ nodeSuffixFields, f.1 ≠ g.2 := by
      intro f hf g hg
      simp only [nodeSuffixFields, List.mem_cons, List.not_mem_nil, or_false] at hf hg
      rcases hf with rfl | rfl | rfl <;> rcases hg with rfl | rfl | rfl <;> decide
    obtain ⟨hb, _, _⟩ := bound_readFields nodeSuffixFields hfields hwidths (by rw [hlen]; exact hlimit)
    exact .seq hb (ExecBoundedExact.of_exec_regOnly (by decide) hcheck)

private theorem loweringPrepare_widths {W n : ℕ} {x y : Data 40}
    (h : Exec W loweringRowsPrepare x y n) :
    y.regs 17 = x.regs 35 ∧ y.regs 18 = x.regs 36 ∧ y.regs 19 = x.regs 37 := by
  unfold loweringRowsPrepare at h
  cases h with
  | seq hone ht =>
    cases ht with
    | seq hsmall ht =>
      cases ht with
      | seq hindex hc =>
        have hkeep : ∀ r : Fin 40, r = 17 ∨ r = 18 ∨ r = 19 →
            (Code.seq (.op (.bin .sub 6 5 35))
              (.seq (.op (.bin .mul 6 6 38)) (.op (.bin .add 6 6 35))) : Code Basis.standard 40).Preserves r :=
          by decide
        rw [hc.regs_eq (hkeep 17 (by decide)), hc.regs_eq (hkeep 18 (by decide)),
          hc.regs_eq (hkeep 19 (by decide)), exec_copy_state hindex, exec_copy_state hsmall,
          exec_copy_state hone]
        wram_simp

private theorem loweringFinish_index {W n : ℕ} {x y : Data 40}
    (h : Exec W loweringRowsFinish x y n) : y.regs 33 = x.regs 33 + x.regs 35 := by
  unfold loweringRowsFinish at h
  cases h with
  | seq hflag ht =>
    cases ht with
    | seq hcopy ht =>
      cases ht with
      | seq hinc hend =>
        rw [exec_bin_state hend, exec_bin_state hinc, exec_copy_state hcopy, exec_bin_state hflag]
        wram_simp

private theorem bound_loweringRows {W L j n : ℕ} {x y : Data 40}
    (h : Exec W readLoweringRowsCode x y n)
    (hstage : x.regs 32 = j) (h36 : x.regs 36 = 2 * j + 1) (h37 : x.regs 37 = 2 * j + 3)
    (hlimit : ∀ i < nodeLoweringBits j, x.regs 30 + (x.regs 31 + i) / W < L)
    (hwrite : x.regs 39 + 5 * j ≤ L) :
    ExecBoundedExact W L readLoweringRowsCode x y n ∧ y.regs 30 = x.regs 30 ∧
      y.regs 31 = x.regs 31 + nodeLoweringBits j := by
  let bits := 6 * (j + 1)
  let P (s : Data 40) :=
    s.regs 32 = j ∧ s.regs 35 = 1 ∧ s.regs 36 = 2 * j + 1 ∧ s.regs 37 = 2 * j + 3 ∧
    s.regs 30 = x.regs 30 ∧ s.regs 31 = x.regs 31 + s.regs 33 * bits ∧
    s.regs 39 = x.regs 39 + 5 * s.regs 33 ∧ s.regs 33 ≤ j
  have hbody (a b : Data 40) (n : ℕ) (ha : P a) (hc : (Cond.lt (33 : Fin 40) 32).Holds a)
      (h : Exec W loweringRowsBody a b n) : ExecBoundedExact W L loweringRowsBody a b n ∧ P b := by
    obtain ⟨ha32, ha35, ha36, ha37, ha30, ha31, ha39, _⟩ := ha
    rw [Cond.holds_lt, ha32] at hc
    have hbnd : a.regs 33 * bits + bits ≤ j * bits := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hc
    unfold loweringRowsBody at h ⊢
    cases h with
    | @seq _ _ _ p _ _ _ hp ht =>
      cases ht with
      | @seq _ _ _ q _ _ _ hread ht =>
        cases ht with
        | @seq _ _ _ r _ _ _ hstore hfinish =>
          obtain ⟨hp17, hp18, hp19⟩ := loweringPrepare_widths hp
          have hpKeep : ∀ t : Fin 40, t = 30 ∨ t = 31 → loweringRowsPrepare.Preserves t := by decide
          have hp30 := (hp.regs_eq (hpKeep 30 (by decide))).trans ha30
          have hp31 := (hp.regs_eq (hpKeep 31 (by decide))).trans ha31
          obtain ⟨hreadBound, hq30, hq31⟩ := bound_lowering (j := j) (L := L) (exec_comap loweringRowsBank_inj hread)
            (hp17.trans ha35) (hp18.trans ha36) (hp19.trans ha37) (by
              intro i hi
              change p.regs 30 + (p.regs 31 + i) / W < L
              rw [hp30, hp31, Nat.add_assoc]
              apply hlimit
              change a.regs 33 * bits + i < j * bits
              omega)
          change q.regs 31 = p.regs 31 + bits at hq31
          have hpre : ∀ t : Fin 40, 32 ≤ t.val →
              loweringRowsPrepare.Preserves t ∧ (readLoweringCode.rename loweringRowsBank).Preserves t := by decide
          have hqKeep (t : Fin 40) (ht : 32 ≤ t.val) : q.regs t = a.regs t :=
            (hread.regs_eq (hpre t ht).2).trans (hp.regs_eq (hpre t ht).1)
          obtain ⟨hstoreBound, hr39, hrKeep⟩ := bound_writeRegisters 39 35 loweringRowsStores hstore
            ((hqKeep 35 (by decide)).trans ha35) (by decide) (by
              change q.regs 39 + 5 ≤ L
              rw [hqKeep 39 (by decide), ha39]
              omega)
          have hfKeep : ∀ t : Fin 40, t ≠ 3 → t ≠ 5 → t ≠ 33 → t ≠ 34 →
              loweringRowsFinish.Preserves t := by decide
          have hKeep (t : Fin 40) (ht : t ≠ 3) (h5 : t ≠ 5) (h33 : t ≠ 33)
              (h34 : t ≠ 34) (h39 : t ≠ 39) : b.regs t = q.regs t :=
            (hfinish.regs_eq (hfKeep t ht h5 h33 h34)).trans (hrKeep t h39)
          have hb33 : b.regs 33 = a.regs 33 + 1 := by
            rw [loweringFinish_index hfinish, hrKeep 33 (by decide),
              hrKeep 35 (by decide), hqKeep 33 (by decide), hqKeep 35 (by decide), ha35]
          refine ⟨.seq (ExecBoundedExact.of_exec_regOnly (by decide) hp)
            (.seq (bound_renamed loweringRowsBank_inj hread hreadBound)
              (.seq hstoreBound (ExecBoundedExact.of_exec_regOnly (by decide) hfinish))), ?_⟩
          change q.regs 30 = p.regs 30 at hq30
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hKeep 32 (by decide) (by decide) (by decide) (by decide) (by decide), hqKeep 32 (by decide), ha32]
          · rw [hKeep 35 (by decide) (by decide) (by decide) (by decide) (by decide), hqKeep 35 (by decide), ha35]
          · rw [hKeep 36 (by decide) (by decide) (by decide) (by decide) (by decide), hqKeep 36 (by decide), ha36]
          · rw [hKeep 37 (by decide) (by decide) (by decide) (by decide) (by decide), hqKeep 37 (by decide), ha37]
          · rw [hKeep 30 (by decide) (by decide) (by decide) (by decide) (by decide), hq30, hp30]
          · rw [hKeep 31 (by decide) (by decide) (by decide) (by decide) (by decide), hq31, hp31, hb33,
              Nat.add_mul, one_mul, Nat.add_assoc]
          · have hb39 := hfinish.regs_eq (hfKeep 39 (by decide) (by decide) (by decide) (by decide))
            rw [hb39, hr39, hqKeep 39 (by decide), ha39, hb33]
            change _ + 5 = _
            omega
          · rw [hb33]
            exact Nat.succ_le_of_lt hc
  unfold readLoweringRowsCode at h ⊢
  cases h with
  | @seq _ _ _ z _ _ _ hinit hloop =>
    have hstart : P z := by
      unfold loweringRowsInit at hinit
      cases hinit with
      | seq h33 h =>
        cases h with
        | seq h34 h35 =>
          simp only [P, exec_const_state h35, exec_const_state h34, exec_const_state h33]
          wram_simp [hstage, h36, h37]
          simp
    obtain ⟨hl, hfinal, hstop⟩ := bound_loop P hloop hstart hbody
    have hlast : y.regs 33 = j := by
      rw [Cond.holds_lt, hfinal.1] at hstop
      exact Nat.le_antisymm hfinal.2.2.2.2.2.2.2 (Nat.le_of_not_gt hstop)
    refine ⟨.seq (ExecBoundedExact.of_exec_regOnly (by decide) hinit) hl, hfinal.2.2.2.2.1, ?_⟩
    rw [hfinal.2.2.2.2.2.1, hlast]
    rfl

private theorem bound_header {W L n : ℕ} {x y : Data 80}
    (h : Exec W nodeWriteHeader x y n) (hone : x.regs 69 = 1) (hlimit : x.regs 67 + 9 ≤ L) :
    ExecBoundedExact W L nodeWriteHeader x y n := by
  unfold nodeWriteHeader at h ⊢
  cases h with
  | seq hflag ht =>
    cases ht with
    | seq hcursor ht =>
      cases ht with
      | @seq _ _ _ a _ _ _ hbase hstore =>
        have ha61 : a.regs 61 = x.regs 67 := by
          rw [exec_copy_state hbase, exec_copy_state hcursor, exec_bin_state hflag]
          wram_simp
        have ha69 : a.regs 69 = 1 := by
          rw [exec_copy_state hbase, exec_copy_state hcursor, exec_bin_state hflag]
          wram_simp [hone]
        have hlim : a.regs 61 + nodeHeaderRegisters.length ≤ L := by rwa [ha61]
        exact .seq (ExecBoundedExact.of_exec_regOnly (by decide) hflag)
          (.seq (ExecBoundedExact.of_exec_regOnly (by decide) hcursor)
            (.seq (ExecBoundedExact.of_exec_regOnly (by decide) hbase)
              (bound_writeRegisters 61 69 nodeHeaderRegisters hstore ha69 (by decide) hlim).1))

private theorem bound_node {W L j n : ℕ} {x y : Data 80} (call : ReadNodeInput W j x)
    (h : Exec W readNodeCode x y n)
    (hinput : ∀ i < stageCodeLength (j + 1), x.regs 65 + (x.regs 66 + i) / W < L)
    (hworkspace : x.regs 67 + (9 + 5 * j) ≤ L) :
    ExecBoundedExact W L readNodeCode x y n := by
  unfold readNodeCode at h ⊢
  cases h with
  | seq hsetup ht =>
    cases ht with
    | @seq _ _ _ b _ _ _ hprefix hbranch =>
      obtain ⟨a, ha, _, _, ha7, ha8, ha9, ha10, ha12, ha43, ha44, _, ha46, ha47, _, _,
        ha64, ha65, _, ha67, ha69, ha71, _⟩ := nodeSetupCode_exec x call.stage call.field_width
      obtain ⟨rfl, _⟩ := ha.unique hsetup
      obtain ⟨hpBound, hb10⟩ := bound_nodePrefix (L := L) (exec_comap nodePrefixBank_inj hprefix)
        ha8 ha7 ha12 (by
          intro i hi
          change a.regs 9 + (a.regs 10 + i) / W < L
          rw [ha9, ha10]
          apply hinput
          rw [nodeCodeLength_eq_fields]
          omega)
      change b.regs 10 = a.regs 10 + nodePrefixBits j at hb10
      rw [ha10] at hb10
      refine .seq (ExecBoundedExact.of_exec_regOnly (by decide) hsetup)
        (.seq (bound_renamed nodePrefixBank_inj hprefix hpBound) ?_)
      cases hbranch with
      | branch_neg hc he => exact .branch_neg hc (ExecBoundedExact.of_exec_regOnly (by decide) he)
      | branch_pos hc he =>
        refine .branch_pos hc ?_
        have hpKeep : ∀ i : Fin 80, 38 ≤ i.val →
            (readNodePrefixCode.rename nodePrefixBank).Preserves i := by decide
        have hbp (i : Fin 80) (hi : 38 ≤ i.val) : b.regs i = a.regs i := hprefix.regs_eq (hpKeep i hi)
        have hb64 := (hbp 64 (by decide)).trans ha64
        have hb65 := (hbp 65 (by decide)).trans ha65
        have hb67 := (hbp 67 (by decide)).trans ha67
        have hb69 := (hbp 69 (by decide)).trans ha69
        have hb71 := (hbp 71 (by decide)).trans ha71
        have hbFit : Fits W (b.regs 67 + b.regs 71) := by
          rw [hb67, hb71]
          exact call.end_words_fit.of_le (by omega)
        unfold nodeAfterPrefix at he ⊢
        cases he with
        | seq hprep ht =>
          cases ht with
          | @seq _ _ _ d _ _ _ hrows ht =>
            cases ht with
            | seq hprepSuffix ht =>
              cases ht with
              | @seq _ _ _ f _ _ _ hsuffix hheader =>
                obtain ⟨c, hc, _, _, _, _, _, hc30, hc31, hc32, _, hc36, hc37, _, hc39,
                  _, hc46, hc47, _, _, _, _, _, hc67, hc69, _⟩ := nodePrepareRows_exec b hbFit
                obtain ⟨rfl, _⟩ := hc.unique hprep
                rw [hb65] at hc30
                rw [hb10] at hc31
                rw [hb64] at hc32
                rw [hbp 43 (by decide), ha43] at hc36
                rw [hbp 44 (by decide), ha44] at hc37
                rw [hb67, hb71] at hc39
                obtain ⟨hrBound, hd30, hd31⟩ := bound_loweringRows (L := L) (exec_comap nodeRowsBank_inj hrows)
                  hc32 hc36 hc37 (by
                    intro i hi
                    change c.regs 30 + (c.regs 31 + i) / W < L
                    rw [hc30, hc31, Nat.add_assoc]
                    apply hinput
                    rw [nodeCodeLength_eq_fields]
                    omega) (by
                      change c.regs 39 + 5 * j ≤ L
                      rw [hc39, Nat.add_assoc]
                      exact hworkspace)
                change d.regs 31 = c.regs 31 + nodeLoweringBits j at hd31
                have hrKeep : ∀ i : Fin 80, 40 ≤ i.val →
                    (readLoweringRowsCode.rename nodeRowsBank).Preserves i := by decide
                have hdp (i : Fin 80) (hi : 40 ≤ i.val) : d.regs i = c.regs i :=
                  hrows.regs_eq (hrKeep i hi)
                obtain ⟨e, he, _, _, _, he17, he18, _, _, he30, he31, _, _, _, _,
                  _, _, _, he67, he69, _⟩ := nodePrepareSuffix_exec (W := W) d
                obtain ⟨rfl, _⟩ := he.unique hprepSuffix
                rw [hdp 46 (by decide), hc46, hbp 46 (by decide), ha46] at he17
                rw [hdp 47 (by decide), hc47, hbp 47 (by decide), ha47] at he18
                change d.regs 30 = c.regs 30 at hd30
                rw [hd30, hc30] at he30
                rw [hd31, hc31] at he31
                rw [hdp 67 (by decide), hc67, hb67] at he67
                rw [hdp 69 (by decide), hc69, hb69] at he69
                have hsBound := bound_suffix (L := L) (exec_comap nodeSuffixBank_inj hsuffix)
                  he17 he18 (by
                    intro i hi
                    change e.regs 30 + (e.regs 31 + i) / W < L
                    rw [he30, he31, Nat.add_assoc, Nat.add_assoc]
                    apply hinput
                    rw [nodeCodeLength_eq_fields]
                    omega)
                have hf67 := (hsuffix.regs_eq (by decide)).trans he67
                have hf69 := (hsuffix.regs_eq (by decide)).trans he69
                have hhBound := bound_header (L := L) hheader hf69 (by rw [hf67]; omega)
                exact .seq (ExecBoundedExact.of_exec_regOnly (by decide) hprep)
                  (.seq (bound_renamed nodeRowsBank_inj hrows hrBound)
                    (.seq (ExecBoundedExact.of_exec_regOnly (by decide) hprepSuffix)
                      (.seq (bound_renamed nodeSuffixBank_inj hsuffix hsBound) hhBound)))

/-- The ordinary decoder has the same exact result and time allowance under the
supplied frontier for packed input words and the node workspace. -/
theorem readNodeCode_execBounded {W L j : ℕ} (x : Data 80) (call : ReadNodeInput W j x)
    (hinput : ∀ i < stageCodeLength (j + 1), x.regs 65 + (x.regs 66 + i) / W < L)
    (hworkspace : x.regs 67 + (9 + 5 * j) ≤ L) :
    ∃ y, ExecBounded W L readNodeCode x y (readNodeBudget j) ∧ ReadNodeResult W j x y := by
  obtain ⟨y, ⟨n, ht, he⟩, hresult⟩ := readNodeCode_exec x call
  exact ⟨y, ⟨n, ht, bound_node call he hinput hworkspace⟩, hresult⟩

end DesignPIR.Lib.Summaries
