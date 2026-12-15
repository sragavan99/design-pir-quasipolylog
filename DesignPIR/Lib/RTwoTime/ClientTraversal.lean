import DesignPIR.Lib.SummariesAlt.BoundedColex
import DesignPIR.Lib.TwoClient.RoleVisits

/-! The two-server client table traversal with an explicit address frontier. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM DesignPIR.WordRAM TwoClient RamKit

private theorem bin_state {W r n : ℕ} {x y : Data r} {f : BinOp} {d a b : Fin r}
    (h : Exec W (.op (.bin f d a b)) x y n) :
    y = x.set d (f.eval (x.regs a) (x.regs b)) := by
  cases h with
  | op he =>
    rw [Op.eval_bin] at he
    exact (Data.put_eq_some.mp he).2.symm

private theorem bound_load {W L r n : ℕ} {x y : Data r} {dst addr : Fin r}
    (h : Exec (B := Basis.standard) W (.op (.load dst addr)) x y n) (ha : x.regs addr < L) :
    ExecBoundedExact (B := Basis.standard) W L (.op (.load dst addr)) x y n := by
  cases h with
  | op he => exact .op ha he

private theorem read_bit_bound {W L r n : ℕ} {x y : Data r}
    {dst base index width addr offset : Fin r}
    (hregs : Function.Injective ![dst, base, index, width, addr, offset])
    (h : Exec W (readBitCode dst base index width addr offset) x y n)
    (hBelow : x.regs base + x.regs index / W < L) :
    ExecBoundedExact W L (readBitCode dst base index width addr offset) x y n := by
  have hCode : readBitCode dst base index width addr offset =
      (.seq (.op (.width width)) <|
      .seq (.op (.bin .div addr index width)) <|
      .seq (.op (.bin .mod offset index width)) <|
      .seq (.op (.bin .add addr base addr)) <|
      .seq (.op (.load dst addr)) <|
      .seq (.op (.bin .shiftRight dst dst offset)) <|
      .seq (.op (.const width 1)) (.op (.bin .and dst dst width))) := by
    change (Code.seq (.op (.width 3)) <|
      .seq (.op (.bin .div 4 2 3)) <|
      .seq (.op (.bin .mod 5 2 3)) <|
      .seq (.op (.bin .add 4 1 4)) <|
      .seq (.op (.load 0 4)) <|
      .seq (.op (.bin .shiftRight 0 0 5)) <|
      .seq (.op (.const 3 1)) (.op (.bin .and 0 0 3))).rename
        ![dst, base, index, width, addr, offset] = _
    simp only [Code.rename, Op.rename_width, Op.rename_bin]
    rfl
  have hBaseOffset : base ≠ offset := hregs.ne (by decide : (1 : Fin 6) ≠ 5)
  have hBaseAddr : base ≠ addr := hregs.ne (by decide : (1 : Fin 6) ≠ 4)
  have hBaseWidth : base ≠ width := hregs.ne (by decide : (1 : Fin 6) ≠ 3)
  have hAddrOffset : addr ≠ offset := hregs.ne (by decide : (4 : Fin 6) ≠ 5)
  have hIndexWidth : index ≠ width := hregs.ne (by decide : (2 : Fin 6) ≠ 3)
  rw [hCode] at h ⊢
  cases h with
  | seq hWidth h =>
    cases h with
    | seq hDiv h =>
      cases h with
      | seq hMod h =>
        cases h with
        | @seq _ _ _ beforeLoad _ _ _ hAdd h =>
          cases h with
          | seq hLoad hFinish =>
            have hAddress : beforeLoad.regs addr = x.regs base + x.regs index / W := by
              rw [bin_state hAdd, bin_state hMod, bin_state hDiv,
                (hWidth.unique Exec.width).1]
              simp only [BinOp.eval, Data.set_regs_self, Data.set_regs_of_ne hBaseOffset,
                Data.set_regs_of_ne hBaseAddr, Data.set_regs_of_ne hBaseWidth,
                Data.set_regs_of_ne hAddrOffset, Data.set_regs_of_ne hIndexWidth]
            exact .seq (ExecBoundedExact.of_exec_regOnly trivial hWidth)
              (.seq (ExecBoundedExact.of_exec_regOnly trivial hDiv)
                (.seq (ExecBoundedExact.of_exec_regOnly trivial hMod)
                  (.seq (ExecBoundedExact.of_exec_regOnly trivial hAdd)
                    (.seq (bound_load hLoad (hAddress ▸ hBelow))
                      (ExecBoundedExact.of_exec_regOnly ⟨trivial, trivial, trivial⟩ hFinish)))))

private def recordProjectionBody : Code Basis.standard 7 :=
  .seq (.op (.bin .add 5 0 4)) <|
  .seq (.op (.load 5 5)) <|
  .seq (.op (.bin .shiftRight 5 2 5)) <|
  .seq (.op (.bin .and 5 5 6)) <|
  .seq (.op (.bin .shiftLeft 5 5 4)) <|
  .seq (.op (.bin .add 3 3 5)) (.op (.bin .add 4 4 6))

private theorem record_projection_code_bounded {W L base count target : ℕ} (x : Data 7)
    (hbase : x.regs 0 = base) (hcount : x.regs 1 = count) (htarget : x.regs 2 = target)
    (haddr : Fits W (base + count)) (hrecord : Fits W target) (hbits : count < W) (hL : base + count ≤ L) :
    ∃ y, ExecBounded W L recordProjectionCode x y (9 * count + 5) ∧ y.mem = x.mem ∧
      y.regs 0 = base ∧ y.regs 1 = count ∧ y.regs 2 = target ∧
      y.regs 3 = recordProjection target base x.mem count := by
  let I (i : ℕ) (y : Data 7) : Prop :=
    y.regs 0 = base ∧ y.regs 1 = count ∧ y.regs 2 = target ∧ y.regs 6 = 1 ∧
      y.regs 3 = recordProjection target base x.mem i ∧ y.mem = x.mem
  have hbody (s : Data 7) (hI : I (s.regs 4) s) (hi : s.regs 4 < count) :
      ∃ z, ExecBounded W L recordProjectionBody s z 7 ∧ I (s.regs 4 + 1) z ∧
        z.regs 4 = s.regs 4 + 1 := by
    obtain ⟨h0, h1, h2, h6, h3, hm⟩ := hI
    let i := s.regs 4
    let pos := x.mem (base + i)
    let digit := RamKit.wordBit target pos
    have ha : Fits W (base + i) := haddr.of_le (by omega)
    have hshift : Fits W (target >>> pos) := hrecord.of_le (Nat.shiftRight_le _ _)
    have hd : Fits W digit := (RamKit.word_bit_lt _ _).trans_le
      (by simpa using Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) (show 1 ≤ W by omega))
    have hsmall (v : ℕ) (hv : v < 2 ^ (i + 1)) : Fits W v :=
      hv.trans_le (Nat.pow_le_pow_right two_pos (by omega))
    have hmul : Fits W (digit * 2 ^ i) := by
      apply hsmall
      rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_right (RamKit.word_bit_lt _ _) (Nat.two_pow_pos _)
    have hshl : Fits W (digit <<< i) := by simpa only [Nat.shiftLeft_eq] using hmul
    have hsum : recordProjection target base x.mem (i + 1) =
        recordProjection target base x.mem i + digit * 2 ^ i := by
      exact Finset.sum_range_succ _ _
    have hadd : Fits W (recordProjection target base x.mem i + digit <<< i) := by
      rw [Nat.shiftLeft_eq, ← hsum]
      exact hsmall _ (record_projection_lt _ _ _ _)
    have hinc : Fits W (i + 1) := haddr.of_le (by omega)
    unfold digit RamKit.wordBit pos i at hd hshl hadd
    have hOrd : ∃ z, ExecWithin W recordProjectionBody s z 7 ∧
        I (s.regs 4 + 1) z ∧ z.regs 4 = s.regs 4 + 1 := by
      apply WP.exists_execWithin
      unfold recordProjectionBody
      wram_exec [h0, h2, h3, h6, hm, ha, hshift, hd, hshl, hadd, hinc, i, pos, digit]
      wram_simp [I, h0, h1, h2, h3, h6, hm, hsum, i, pos, digit, RamKit.wordBit, Nat.shiftLeft_eq]
    obtain ⟨z, ⟨m, hmTime, he⟩, hInv, hIndex⟩ := hOrd
    have hBound : s.regs 0 + s.regs 4 < L := by rw [h0]; omega
    have hExact : ExecBoundedExact W L recordProjectionBody s z m := by
      cases he with
      | seq hAddress hRest =>
        cases hRest with
        | seq hRead hFinish =>
          have hAccess : _ := bound_load hRead (by rw [bin_state hAddress]; simpa using hBound)
          exact .seq (ExecBoundedExact.of_exec_regOnly (by decide) hAddress)
            (.seq hAccess (ExecBoundedExact.of_exec_regOnly (by decide) hFinish))
    exact ⟨z, hExact.within.mono hmTime, hInv, hIndex⟩
  let x1 := x.set 3 0
  let x2 := x1.set 4 0
  let x3 := x2.set 6 1
  have hf0 : Fits W 0 := Nat.two_pow_pos W
  have hf1 : Fits W 1 := Nat.one_lt_two_pow (by omega)
  have h1 : Exec (B := Basis.standard) W (.op (.const 3 0)) x x1 1 := Exec.const hf0
  have h2 : Exec (B := Basis.standard) W (.op (.const 4 0)) x1 x2 1 := Exec.const hf0
  have h3 : Exec (B := Basis.standard) W (.op (.const 6 1)) x2 x3 1 := Exec.const hf1
  have hzero : x3.regs 4 = 0 := by simp [x3, x2, Data.set]
  have hstart : I (x3.regs 4) x3 := by
    simp [I, x3, x2, x1, Data.set, hbase, hcount, htarget, recordProjection]
  obtain ⟨y, he, ⟨hb, hc, ht, _, hp, hm⟩, _⟩ :=
    TreeMain.execBounded_loop_count (index := 4) (limit := 1) (N := count) I
      (fun _ h => h.2.1) hbody (by omega) hstart
  refine ⟨y, ?_, hm, hb, hc, ht, hp⟩
  have he₁ := ExecBoundedExact.of_exec_regOnly (L := L) (by decide) h1
  have he₂ := ExecBoundedExact.of_exec_regOnly (L := L) (by decide) h2
  have he₃ := ExecBoundedExact.of_exec_regOnly (L := L) (by decide) h3
  exact (he₁.within.seq (he₂.within.seq (he₃.within.seq he))).mono (by rw [hzero]; omega)

/-- Selecting the target bit takes one projection and one addition. -/
private theorem select_table_bit_code_bounded {W L : ℕ} (x : Data 48)
    (haddr : Fits W (x.regs 17 + x.regs 18)) (htarget : Fits W (x.regs 16))
    (hcount : x.regs 18 < W) (hL : x.regs 17 + x.regs 18 ≤ L)
    (hidx : Fits W (x.regs 20 + recordProjection (x.regs 16) (x.regs 17) x.mem (x.regs 18))) :
    ∃ y, ExecBounded W L selectTableBitCode x y (9 * x.regs 18 + 6) ∧
      y.mem = x.mem ∧
      y.regs 22 = x.regs 20 + recordProjection (x.regs 16) (x.regs 17) x.mem (x.regs 18) := by
  have he := record_projection_code_bounded (x.comap projectBank) rfl rfl rfl haddr htarget hcount hL
  obtain ⟨s, hs, ⟨hm, _, _, _, hprojection⟩, _⟩ :=
    TreeMain.execBounded_rename_post (show Function.Injective projectBank by decide) he
  change s.mem = x.mem at hm
  change s.regs 22 = recordProjection (x.regs 16) (x.regs 17) x.mem (x.regs 18) at hprojection
  have h20 : s.regs 20 = x.regs 20 := hs.regs_eq (by decide)
  let y := s.set 22 (s.regs 20 + s.regs 22)
  have hLast : Exec W (.op (.bin .add 22 20 22)) s y 1 :=
    Exec.bin (by simpa only [BinOp.eval, h20, hprojection] using hidx)
  exact ⟨y, hs.seq (ExecBoundedExact.of_exec_regOnly (by decide) hLast).within, hm, by simp [y, Data.set, h20, hprojection]⟩

/-- If there is a next set, the traversal advances the array by one colex rank. -/
private theorem continue_tables_step_bounded {W L width cap : ℕ} (x : Data 48)
    (u : CappedPositions width cap) (hone : Fits W 1)
    (hwidth : x.regs 19 = width) (hwFit : Fits W width)
    (haddr : Fits W (x.regs 17 + x.regs 18 + 1))
    (hL : x.regs 17 + x.regs 18 + 1 < L) (hMore : x.regs 20 < x.regs 21)
    (hArray : TreeClient.MaskInArray (x.regs 17) (x.regs 18) x.mem u)
    (hNext : (setRank width cap u).val + 1 < TreeClient.maskLength width (1 * cap)) :
    ∃ y v, ExecBounded W L continueTablesCode x y (16 * x.regs 18 + 16) ∧
      (setRank width cap v).val = (setRank width cap u).val + 1 ∧
      y.regs 17 = x.regs 17 ∧ y.regs 19 = width ∧ y.regs 20 = x.regs 20 ∧
      TreeClient.MaskInArray (y.regs 17) (y.regs 18) y.mem v ∧
      ∀ a, a < x.regs 17 → y.mem a = x.mem a := by
  have he := TreeClient.nextColexCode_execBounded_mask (x.comap nextBank) u
    hone haddr hwFit hwidth hArray hNext hL
  have he' : ∃ s,
      ExecBounded W L TreeClient.nextColexCode (x.comap nextBank) s (16 * x.regs 18 + 15) ∧
      ∃ v : CappedPositions width cap,
        (setRank width cap v).val = (setRank width cap u).val + 1 ∧
        s.regs 0 = x.regs 17 ∧ s.regs 2 = width ∧
        TreeClient.MaskInArray (s.regs 0) (s.regs 1) s.mem v ∧
        ∀ a, a < x.regs 17 → s.mem a = x.mem a := by
    obtain ⟨s, v, he, hv, hb, hw, hA, hm⟩ := he
    exact ⟨s, he, v, hv, hb, hw, hA, fun a ha => hm a (by
      change ¬ (x.regs 17 ≤ a ∧ a ≤ x.regs 17 + x.regs 18 + 1)
      omega)⟩
  obtain ⟨y, hy, ⟨v, hv, hb, hw, hA, hm⟩, _⟩ :=
    TreeMain.execBounded_rename_post (show Function.Injective nextBank by decide) he'
  refine ⟨y, v, ?_, hv, hb, hw, hy.regs_eq (by decide), hA, hm⟩
  exact (ExecBounded.branch_pos (show (Cond.lt 20 21).Holds x from hMore) hy).mono (by omega)

private theorem bound_store {W L r m : ℕ} {x y : Data r} {addr src : Fin r}
    (h : Exec (B := Basis.standard) W (.op (.store addr src)) x y m)
    (ha : x.regs addr < L) :
    ExecBoundedExact (B := Basis.standard) W L (.op (.store addr src)) x y m := by
  cases h with
  | op he => exact .op ha he

private theorem prepare_traversal_bound {W L m : ℕ} {x y : Data 48}
    (h : Exec W prepareTraversalCode x y m) (hBelow : x.regs 17 < L) :
    ExecBoundedExact W L prepareTraversalCode x y m := by
  cases h with
  | seq hSize h =>
    cases h with
    | seq hOffset h =>
      cases h with
      | seq hDimension h =>
        cases h with
        | seq hOne hStore =>
          have hAddr := (hOne.regs_eq (i := 17) (by decide)).trans
            ((hDimension.regs_eq (i := 17) (by decide)).trans
              ((hOffset.regs_eq (i := 17) (by decide)).trans (hSize.regs_eq (i := 17) (by decide))))
          exact .seq (ExecBoundedExact.of_exec_regOnly (by decide) hSize)
            (.seq (ExecBoundedExact.of_exec_regOnly (by decide) hOffset)
              (.seq (ExecBoundedExact.of_exec_regOnly (by decide) hDimension)
                (.seq (ExecBoundedExact.of_exec_regOnly (by decide) hOne)
                  (bound_store hStore (hAddr.symm ▸ hBelow)))))

private theorem write_bit_bound {W L m : ℕ} {x y : Data 48}
    (h : Exec W (writeBitCode 26 22 24 32 33 34 35 36) x y m)
    (hBelow : x.regs 26 + x.regs 22 / W < L) :
    ExecBoundedExact W L (writeBitCode 26 22 24 32 33 34 35 36) x y m := by
  let code : Code Basis.standard 48 :=
    .seq (.op (.width 32)) <|
    .seq (.op (.bin .div 33 22 32)) <|
    .seq (.op (.bin .mod 34 22 32)) <|
    .seq (.op (.bin .add 33 26 33)) <|
    .seq (.op (.load 36 33)) <|
    .seq (.op (.bin .shiftRight 32 36 34)) <|
    .seq (.op (.const 35 1)) <|
    .seq (.op (.bin .and 32 32 35)) <|
    .seq (.op (.bin .xor 32 32 24)) <|
    .seq (.op (.bin .shiftLeft 32 32 34)) <|
    .seq (.op (.bin .xor 36 36 32)) (.op (.store 33 36))
  have hcode : writeBitCode 26 22 24 32 33 34 35 36 = code := by
    change (Code.seq (.op (.width 3)) <|
      .seq (.op (.bin .div 4 1 3)) <|
      .seq (.op (.bin .mod 5 1 3)) <|
      .seq (.op (.bin .add 4 0 4)) <|
      .seq (.op (.load 7 4)) <|
      .seq (.op (.bin .shiftRight 3 7 5)) <|
      .seq (.op (.const 6 1)) <|
      .seq (.op (.bin .and 3 3 6)) <|
      .seq (.op (.bin .xor 3 3 2)) <|
      .seq (.op (.bin .shiftLeft 3 3 5)) <|
      .seq (.op (.bin .xor 7 7 3)) (.op (.store 4 7))).rename
        ![26, 22, 24, 32, 33, 34, 35, 36] = code
    simp only [Code.rename, Op.rename_width, Op.rename_bin]
    rfl
  rw [hcode] at h ⊢
  dsimp only [code] at h ⊢
  cases h with
  | seq hWidth h =>
    cases h with
    | seq hDiv h =>
      cases h with
      | seq hMod h =>
        cases h with
        | @seq _ _ _ beforeLoad _ _ _ hAdd h =>
          cases h with
          | seq hLoad h =>
            cases h with
            | seq hShiftR h =>
              cases h with
              | seq hOne h =>
                cases h with
                | seq hAnd h =>
                  cases h with
                  | seq hXorBit h =>
                    cases h with
                    | seq hShiftL h =>
                      cases h with
                      | @seq _ _ _ beforeStore _ _ _ hXorWord hStore =>
                        have hAddress : beforeLoad.regs 33 = x.regs 26 + x.regs 22 / W := by
                          rw [bin_state hAdd, bin_state hMod, bin_state hDiv,
                            (hWidth.unique Exec.width).1]
                          simp [BinOp.eval, Data.set]
                        have hUnchanged : beforeStore.regs 33 = beforeLoad.regs 33 :=
                          (hLoad.seq (hShiftR.seq (hOne.seq (hAnd.seq
                            (hXorBit.seq (hShiftL.seq hXorWord)))))).regs_eq (by decide)
                        have hLoadBound := bound_load hLoad (hAddress ▸ hBelow)
                        have hStoreBound := bound_store hStore ((hUnchanged.trans hAddress) ▸ hBelow)
                        exact .seq (ExecBoundedExact.of_exec_regOnly (by decide) hWidth)
                          (.seq (ExecBoundedExact.of_exec_regOnly (by decide) hDiv)
                            (.seq (ExecBoundedExact.of_exec_regOnly (by decide) hMod)
                              (.seq (ExecBoundedExact.of_exec_regOnly (by decide) hAdd)
                                (.seq hLoadBound
                                  (.seq (ExecBoundedExact.of_exec_regOnly (by decide) hShiftR)
                                    (.seq (ExecBoundedExact.of_exec_regOnly (by decide) hOne)
                                      (.seq (ExecBoundedExact.of_exec_regOnly (by decide) hAnd)
                                        (.seq (ExecBoundedExact.of_exec_regOnly (by decide) hXorBit)
                                          (.seq (ExecBoundedExact.of_exec_regOnly (by decide) hShiftL)
                                            (.seq (ExecBoundedExact.of_exec_regOnly (by decide) hXorWord)
                                              hStoreBound))))))))))

private theorem query_visit_bound {W L m : ℕ} {x y : Data 48}
    (h : Exec W queryVisitCode x y m) (hBelow : x.regs 26 + x.regs 22 / W < L) :
    ExecBoundedExact W L queryVisitCode x y m := by
  cases h with
  | seq hRead h =>
    cases h with
    | seq hXor hWrite =>
      have h26 := (hRead.seq hXor).regs_eq (i := 26) (by decide)
      have h22 := (hRead.seq hXor).regs_eq (i := 22) (by decide)
      exact .seq (read_bit_bound (by decide) hRead hBelow)
        (.seq (ExecBoundedExact.of_exec_regOnly (by decide) hXor)
          (write_bit_bound hWrite (by rwa [h26, h22])))

private theorem reconstruct_visit_bound {W L m : ℕ} {x y : Data 48}
    (h : Exec W reconstructVisitCode x y m)
    (hLeft : x.regs 25 + x.regs 22 / W < L) (hRight : x.regs 26 + x.regs 22 / W < L) :
    ExecBoundedExact W L reconstructVisitCode x y m := by
  cases h with
  | seq hRead h =>
    cases h with
    | seq hSecond hXor =>
      have h26 := hRead.regs_eq (i := 26) (by decide)
      have h22 := hRead.regs_eq (i := 22) (by decide)
      exact .seq (read_bit_bound (by decide) hRead hLeft)
        (.seq (read_bit_bound (by decide) hSecond (by rwa [h26, h22]))
          (ExecBoundedExact.of_exec_regOnly (by decide) hXor))

private theorem execBounded_loop_invariant {B : Basis} {r W L T : ℕ} {cond : Cond r}
    {body : Code B r} {x : Data r} (I : Data r → Prop) (measure : Data r → ℕ)
    (hbody : ∀ x, I x → cond.Holds x →
      ∃ y, ExecBounded W L body x y T ∧ I y ∧ measure y < measure x)
    (hx : I x) :
    ∃ y, ExecBounded W L (.loop cond body) x y (measure x * (T + 2) + 2) ∧
      I y ∧ ¬cond.Holds y := by
  induction hmeasure : measure x using Nat.strong_induction_on generalizing x with
  | _ m ih =>
    subst hmeasure
    by_cases hc : cond.Holds x
    · obtain ⟨y, hy, hIy, hDecrease⟩ := hbody x hx hc
      obtain ⟨z, hz, hIz, hcz⟩ := ih (measure y) hDecrease hIy rfl
      refine ⟨z, (ExecBounded.loop_iter hc hy hz).mono ?_, hIz, hcz⟩
      have hTime := Nat.mul_le_mul_right (T + 2) (Nat.succ_le_of_lt hDecrease)
      rw [Nat.succ_mul] at hTime
      omega
    · exact ⟨x, (ExecBounded.loop_exit hc).mono (by omega), hx, hc⟩

/-- One callback runs on the selected bit of the current set, keeps the traversal registers
and position array, and advances its own invariant by one rank. -/
def BoundedTableVisitSpec (c : TraversalContext) (W L T : ℕ) (visit : Code Basis.standard 48)
    (P : ℕ → TablePayload → Prop) : Prop :=
  ∀ x (u : CappedPositions c.width c.cap),
    c.Registers x → c.ArrayState x u → x.regs 22 = c.selected x u →
    P (c.rank u) (tablePayload c.base x) →
    ∃ y, ExecBounded W L visit x y T ∧ c.Registers y ∧ c.ArrayState y u ∧
      P (c.rank u + 1) (tablePayload c.base y)

private def TraversalInvariant (c : TraversalContext) (P : ℕ → TablePayload → Prop)
    (x : Data 48) : Prop :=
  c.Registers x ∧
    ((∃ u : CappedPositions c.width c.cap, c.ArrayState x u ∧
      P (c.rank u) (tablePayload c.base x)) ∨
      x.regs 20 = c.length ∧ P c.setCount (tablePayload c.base x))

private theorem traversal_body_exec {W L T : ℕ} {c : TraversalContext} {visit : Code Basis.standard 48}
    {P : ℕ → TablePayload → Prop}
    (hVisitor : BoundedTableVisitSpec c W L T visit P)
    (hfAddr : Fits W (c.base + c.width + 1)) (hL : c.base + c.width + 1 < L) (hfTarget : Fits W c.target)
    (hfLength : Fits W c.length) (hfOne : Fits W 1)
    (x : Data 48) (hx : TraversalInvariant c P x) (hLoop : x.regs 20 < x.regs 21) :
    ∃ y, ExecBounded W L (traversalBody visit) x y (T + 25 * c.cap + 24) ∧
      TraversalInvariant c P y ∧ c.length - y.regs 20 < c.length - x.regs 20 := by
  have hfWidth : Fits W c.width := hfAddr.of_le (by omega)
  obtain ⟨hx, hs | ⟨hdone, _⟩⟩ := hx
  · obtain ⟨u, hs, hp⟩ := hs
    have hsize := hs.array.1
    have hsizeCap : x.regs 18 ≤ c.cap := by
      rw [hsize]
      simpa only [one_mul] using u.property
    have hsizeWidth : x.regs 18 ≤ c.width := by
      rw [hsize]
      simpa using Finset.card_le_univ u.val
    have hfSize : Fits W (2 ^ u.val.card) :=
      hfLength.of_le ((Nat.le_add_left _ _).trans (c.offset_add_le_length u))
    have hSizeW : x.regs 18 < W := by
      rw [hsize]
      by_contra! hge
      exact (Nat.not_le_of_lt hfSize) (Nat.pow_le_pow_right two_pos hge)
    have hfSelect : Fits W (x.regs 20 + recordProjection (x.regs 16) (x.regs 17) x.mem (x.regs 18)) := by
      rw [hs.offset, hx.target, hx.base, hsize]
      exact (c.selected_lt_length x u).trans hfLength
    have hfArrayAddr : Fits W (x.regs 17 + x.regs 18) := by
      rw [hx.base]
      exact hfAddr.of_le (by omega)
    obtain ⟨s, heS, hmS, hsel⟩ :=
      select_table_bit_code_bounded (L := L) x hfArrayAddr (hx.target ▸ hfTarget) hSizeW
        (by rw [hx.base]; omega) hfSelect
    have regsS : c.Registers s := ⟨(heS.regs_eq (by decide)).trans hx.target,
      (heS.regs_eq (by decide)).trans hx.base, (heS.regs_eq (by decide)).trans hx.width,
      (heS.regs_eq (by decide)).trans hx.length, (heS.regs_eq (by decide)).trans hx.one⟩
    have arrayS : c.ArrayState s u := by
      refine ⟨(heS.regs_eq (by decide)).trans hs.offset, ?_⟩
      rw [heS.regs_eq (reg := 18) (by decide), hmS]
      exact hs.array
    have selectS : s.regs 22 = c.selected s u := by
      simpa only [hs.offset, hmS, hx.target, hx.base, hsize, TraversalContext.selected] using hsel
    have obsS : tablePayload c.base s = tablePayload c.base x :=
      table_payload_congr (fun a _ => congrFun hmS a)
        (heS.regs_eq (by decide)) (heS.regs_eq (by decide)) (heS.regs_eq (by decide))
        (heS.regs_eq (by decide)) (heS.regs_eq (by decide))
    obtain ⟨v, heV, regsV, arrayV, hpV⟩ := hVisitor s u regsS arrayS selectS (obsS ▸ hp)
    have hfAdvance : Fits W (v.regs 20 + 2 ^ v.regs 18) := by
      rw [arrayV.offset, arrayV.array.1]
      exact hfLength.of_le (c.offset_add_le_length u)
    obtain ⟨w, heW, hmW, offW⟩ := advance_table_offset_code_exec v regsV.one hfAdvance
    rw [arrayV.offset, arrayV.array.1] at offW
    have heWBound := ExecBoundedExact.of_exec_regOnly (L := L) (by decide) heW
    have regsW : c.Registers w := ⟨(heW.regs_eq (by decide)).trans regsV.target,
      (heW.regs_eq (by decide)).trans regsV.base, (heW.regs_eq (by decide)).trans regsV.width,
      (heW.regs_eq (by decide)).trans regsV.length, (heW.regs_eq (by decide)).trans regsV.one⟩
    have sizeW : w.regs 18 = u.val.card :=
      (heW.regs_eq (by decide)).trans arrayV.array.1
    have memW : TreeClient.MaskInArray (w.regs 17) (w.regs 18) w.mem u := by
      rw [regsW.base, heW.regs_eq (i := 18) (by decide), hmW]
      exact arrayV.array
    have obsW : tablePayload c.base w = tablePayload c.base v :=
      table_payload_congr (fun a _ => congrFun hmW a)
        (heW.regs_eq (by decide)) (heW.regs_eq (by decide)) (heW.regs_eq (by decide))
        (heW.regs_eq (by decide)) (heW.regs_eq (by decide))
    have hprefix := c.offset_add_le_length u
    have hoffIncrease : x.regs 20 < w.regs 20 := by
      rw [hs.offset, offW]
      exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)
    by_cases hMore : w.regs 20 < w.regs 21
    · have hNext := (c.rank_succ_lt_iff_offset_add_lt_length u).mpr
        (by simpa only [offW, regsW.length] using hMore)
      have hfNext : Fits W (w.regs 17 + w.regs 18 + 1) := by
        rw [regsW.base, sizeW]
        exact hfAddr.of_le (by omega)
      obtain ⟨y, u', heY, hRank, hB, hD, hout, hArrayY, hmY⟩ :=
        continue_tables_step_bounded (L := L) w u hfOne regsW.width hfWidth hfNext
          (by rw [regsW.base, sizeW]; omega) hMore memW hNext
      have regsY : c.Registers y := ⟨(heY.regs_eq (by decide)).trans regsW.target,
        hB.trans regsW.base, hD, (heY.regs_eq (by decide)).trans regsW.length,
        (heY.regs_eq (by decide)).trans regsW.one⟩
      have hNew : c.ArrayState y u' := by
        refine ⟨?_, regsY.base ▸ hArrayY⟩
        rw [hout, offW, c.offset_add_eq_boundary_succ]
        change _ = tableBoundary c.width c.cap (c.rank u')
        rw [show c.rank u' = c.rank u + 1 from hRank]
      have obsY : tablePayload c.base y = tablePayload c.base w :=
        table_payload_congr (fun a ha => hmY a (regsW.base ▸ ha))
          (heY.regs_eq (by decide)) (heY.regs_eq (by decide)) (heY.regs_eq (by decide))
          (heY.regs_eq (by decide)) (heY.regs_eq (by decide))
      refine ⟨y, ?_, ⟨regsY, Or.inl ⟨u', hNew, ?_⟩⟩, ?_⟩
      · exact (heS.seq (heV.seq (heWBound.within.seq heY))).mono (by omega)
      · simpa only [obsY, obsW, show c.rank u' = c.rank u + 1 from hRank] using hpV
      · rw [hout]
        exact Nat.sub_lt_sub_left (by simpa only [hs.offset] using c.offset_lt_length u) hoffIncrease
    · have heEnd := continue_tables_exit_exec (W := W) w hMore
      have heEndBound : ExecBoundedExact W L continueTablesCode w w 3 := by
        unfold continueTablesCode at heEnd ⊢
        cases heEnd with
        | branch_pos hc _ => exact (hMore hc).elim
        | branch_neg hc h => exact .branch_neg hc (ExecBoundedExact.of_exec_regOnly (by decide) h)
      have hLen : w.regs 20 = c.length := by
        rw [offW]
        rw [regsW.length, offW, not_lt] at hMore
        exact hprefix.antisymm hMore
      have hRank : c.rank u + 1 = c.setCount := by
        have hNot := mt (c.rank_succ_lt_iff_offset_add_lt_length u).mp (by
          simpa only [offW, regsW.length] using hMore)
        have := c.rank_lt u
        omega
      refine ⟨w, ?_, ⟨regsW, Or.inr ⟨hLen, ?_⟩⟩, ?_⟩
      · exact (heS.seq (heV.seq (heWBound.within.seq heEndBound.within))).mono (by omega)
      · simpa only [obsW, hRank] using hpV
      · exact Nat.sub_lt_sub_left (by simpa only [hs.offset] using c.offset_lt_length u) hoffIncrease
  · rw [hdone, hx.length] at hLoop
    exact (Nat.lt_irrefl _ hLoop).elim

/-- Traverse the tables and establish the callback invariant at the last rank. The number of
tables is charged against their total bit length because every table has at least one entry. -/
theorem traverse_tables_code_bounded {W L T : ℕ} (c : TraversalContext) (x : Data 48)
    {visit : Code Basis.standard 48} {P : ℕ → TablePayload → Prop}
    (hVisitor : BoundedTableVisitSpec c W L T visit P)
    (htarget : x.regs 16 = c.target) (hbase : x.regs 17 = c.base)
    (hwidth : x.regs 2 = c.width) (hLength : x.regs 21 = c.length)
    (hfAddr : Fits W (c.base + c.width + 1)) (hL : c.base + c.width + 1 < L) (hfTarget : Fits W c.target)
    (hfLength : Fits W c.length) (hfOne : Fits W 1)
    (hStart : P 0 (tablePayload c.base x)) :
    ∃ y, ExecBounded W L (traverseTablesCode visit) x y (c.length * (T + 25 * c.cap + 26) + 7) ∧
      P c.setCount (tablePayload c.base y) ∧ y.regs 30 = 1 := by
  obtain ⟨s, heS, hSize, hOffset, hWidth, hOne, hm⟩ := prepare_traversal_code_exec x hfOne
  have regS : c.Registers s := ⟨(heS.regs_eq (by decide)).trans htarget,
    (heS.regs_eq (by decide)).trans hbase, hWidth.trans hwidth,
    (heS.regs_eq (by decide)).trans hLength, hOne⟩
  have obsS : tablePayload c.base s = tablePayload c.base x := by
    apply table_payload_congr (fun a ha => ?_) (heS.regs_eq (by decide))
      (heS.regs_eq (by decide)) (heS.regs_eq (by decide)) (heS.regs_eq (by decide))
      (heS.regs_eq (by decide))
    rw [hm, hbase, Function.update_of_ne (by omega)]
  let u : CappedPositions c.width c.cap := ⟨∅, by simp⟩
  have hRank : c.rank u = 0 := TreeClient.maskCoord_empty
  have hArray : c.ArrayState s u := by
    refine ⟨?_, ?_⟩
    · rw [hOffset, TraversalContext.offset, hRank, table_boundary_zero]
    · rw [hSize]
      apply TreeClient.emptyMaskInArray
      rw [hm, hbase, Function.update_self, hwidth]
  have hs : TraversalInvariant c P s := ⟨regS, Or.inl ⟨u, hArray, by
    simpa only [hRank, obsS] using hStart⟩⟩
  obtain ⟨y, heY, ⟨hy, hcase⟩, hEnd⟩ :=
    execBounded_loop_invariant (TraversalInvariant c P) (fun z => c.length - z.regs 20)
      (cond := .lt 20 21) (body := traversalBody visit)
      (fun z hz hc => traversal_body_exec hVisitor hfAddr hL hfTarget hfLength hfOne z hz hc) hs
  have hResult : P c.setCount (tablePayload c.base y) := by
    rcases hcase with ⟨q, hq, _⟩ | ⟨_, hd⟩
    · exact (hEnd (by simpa only [Cond.holds_lt, hq.offset, hy.length] using
        c.offset_lt_length q)).elim
    · exact hd
  have hsAccess := prepare_traversal_bound (L := L) heS (by rw [hbase]; omega)
  refine ⟨y, (hsAccess.within.seq heY).mono ?_, hResult, hy.one⟩
  rw [hOffset, Nat.sub_zero, show T + 25 * c.cap + 24 + 2 = T + 25 * c.cap + 26 by omega]
  omega

/-- The query visitor flips the bit in the query buffer below the traversal workspace. -/
theorem query_visit_bounded_spec {n W L : ℕ} (i : Fin n)
    (seed : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n))))
    (hW : 0 < W) (hfAddr : Fits W (queryContext W i).base)
    (hfLength : Fits W (queryContext W i).length) (hL : (queryContext W i).base ≤ L) :
    BoundedTableVisitSpec (queryContext W i) W L 21 queryVisitCode (QueryInvariant W i seed) := by
  let c := queryContext W i
  intro x u hx hs hSel hp
  let j : Fin (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n))) :=
    selectedIndex (cap := lagrangeQueryCap (firstTreeStage n)) i u
  have hIndex : x.regs 22 = j.val := by
    have h := selected_index_val (cap := lagrangeQueryCap (firstTreeStage n)) i u hs.array
    change j.val = c.offset u + recordProjection c.target c.base x.mem (x.regs 18) at h
    rw [hs.array.1] at h
    exact hSel.trans h.symm
  have hWord : j.val / W < queryWords W n := by
    rw [← length_pack_query hW seed]
    exact div_lt_pack_length hW seed j
  have hBase : x.regs 26 = 3 + queryWords W n := hp.1
  have hAddr : x.regs 26 + x.regs 22 / W < L := by
    rw [hBase, hIndex]
    change 3 + 2 * queryWords W n ≤ L at hL
    omega
  obtain ⟨y, ⟨m, hTime, he⟩, hPost⟩ :=
    query_visit_spec i seed hW hfAddr hfLength x u hx hs hSel hp
  exact ⟨y, (query_visit_bound he hAddr).within.mono hTime, hPost⟩

/-- The reconstruction visitor reads both selected answer words below the workspace. -/
theorem reconstruct_visit_bounded_spec {n W L : ℕ} (i : Fin n)
    (answers : Fin 2 → Bits (Fintype.card (TwoBuild.AnswerCoord (firstTreeStage n))))
    (hW : 0 < W) (hfAddr : Fits W (reconstructContext W i).base)
    (hfLength : Fits W (reconstructContext W i).length)
    (hL : (reconstructContext W i).base ≤ L) :
    BoundedTableVisitSpec (reconstructContext W i) W L 18 reconstructVisitCode
      (ReconstructInvariant W i answers) := by
  let c := reconstructContext W i
  intro x u hx hs hSel hp
  let j : Fin (Fintype.card (TwoBuild.AnswerCoord (firstTreeStage n))) :=
    selectedIndex (cap := firstTreeStage n) i u
  have hIndex : x.regs 22 = j.val := by
    have h := selected_index_val (cap := firstTreeStage n) i u hs.array
    change j.val = c.offset u + recordProjection c.target c.base x.mem (x.regs 18) at h
    rw [hs.array.1] at h
    exact hSel.trans h.symm
  have hWord : j.val / W < answerWords W n := by
    rw [← length_pack_answer hW (answers 0)]
    exact div_lt_pack_length hW (answers 0) j
  have hLeftBase : x.regs 25 = 3 + queryWords W n := hp.1
  have hRightBase : x.regs 26 = 3 + queryWords W n + answerWords W n := hp.2.1
  change 3 + queryWords W n + 2 * answerWords W n ≤ L at hL
  have hLeft : x.regs 25 + x.regs 22 / W < L := by rw [hLeftBase, hIndex]; omega
  have hRight : x.regs 26 + x.regs 22 / W < L := by rw [hRightBase, hIndex]; omega
  obtain ⟨y, ⟨m, hTime, he⟩, hPost⟩ :=
    reconstruct_visit_spec i answers hW hfAddr hfLength x u hx hs hSel hp
  exact ⟨y, (reconstruct_visit_bound he hLeft hRight).within.mono hTime, hPost⟩

end DesignPIR.Lib.RTwoTime
