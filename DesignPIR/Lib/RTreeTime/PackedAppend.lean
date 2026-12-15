import DesignPIR.Lib.TreeMain.BoundedCalls
import DesignPIR.Lib.TreeServers.RegionCopy

/-! # Address certificate for copying a packed leaf into the shared stored string -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM
open RamKit TreeServers

private theorem bin_state {W n : ℕ} {x y : Data 13} {f : BinOp} {d a b : Fin 13}
    (h : Exec W (.op (.bin f d a b)) x y n) :
    y = x.set d (f.eval (x.regs a) (x.regs b)) := by
  cases h with
  | op he =>
    rw [Op.eval_bin] at he
    exact (Data.put_eq_some.mp he).2.symm

private def packedAccess (base index : Fin 13) (tail : Code Basis.standard 13) :
    Code Basis.standard 13 :=
  .seq (.op (.width 8)) <|
  .seq (.op (.bin .div 9 index 8)) <|
  .seq (.op (.bin .mod 10 index 8)) <|
  .seq (.op (.bin .add 9 base 9)) tail

/-- The register-only address calculation installs precisely the packed word address. -/
private theorem packedAccess_bound {W B n : ℕ} {x y : Data 13} {base index : Fin 13}
    {tail : Code Basis.standard 13} (hbaseWidth : base ≠ 8) (hbaseAddress : base ≠ 9)
    (hbaseOffset : base ≠ 10) (hindexWidth : index ≠ 8)
    (h : Exec W (packedAccess base index tail) x y n)
    (haddr : x.regs base + x.regs index / W < B)
    (htail : ∀ {a b : Data 13} {k : ℕ}, Exec W tail a b k →
      a.regs 9 < B → ExecBoundedExact W B tail a b k) :
    ExecBoundedExact W B (packedAccess base index tail) x y n := by
  unfold packedAccess at h ⊢
  cases h with
  | seq hWidth h =>
    cases h with
    | seq hDiv h =>
      cases h with
      | seq hMod h =>
        cases h with
        | @seq _ _ _ start _ _ _ hAdd hFinish =>
          have hAddress : start.regs 9 = x.regs base + x.regs index / W := by
            rw [bin_state hAdd, bin_state hMod, bin_state hDiv, (hWidth.unique Exec.width).1]
            simp only [BinOp.eval, Data.set_regs_self, Data.set_regs_of_ne hbaseWidth,
              Data.set_regs_of_ne hbaseAddress, Data.set_regs_of_ne hbaseOffset,
              Data.set_regs_of_ne hindexWidth, Data.set_regs_of_ne (by decide : (9 : Fin 13) ≠ 10)]
          exact .seq (ExecBoundedExact.of_exec_regOnly trivial hWidth)
            (.seq (ExecBoundedExact.of_exec_regOnly trivial hDiv)
              (.seq (ExecBoundedExact.of_exec_regOnly trivial hMod)
                (.seq (ExecBoundedExact.of_exec_regOnly trivial hAdd)
                  (htail hFinish (hAddress ▸ haddr)))))

private theorem read_bound {W B n : ℕ} {x y : Data 13}
    (h : Exec W (readBitCode 7 0 4 8 9 10) x y n) (haddr : x.regs 0 + x.regs 4 / W < B) :
    ExecBoundedExact W B (readBitCode 7 0 4 8 9 10) x y n := by
  have hCode : readBitCode 7 0 4 8 9 10 = packedAccess 0 4
      (.seq (.op (.load 7 9)) <|
        .seq (.op (.bin .shiftRight 7 7 10)) <|
        .seq (.op (.const 8 1)) (.op (.bin .and 7 7 8))) := by
    change (Code.seq (.op (.width 3)) <|
      .seq (.op (.bin .div 4 2 3)) <|
      .seq (.op (.bin .mod 5 2 3)) <|
      .seq (.op (.bin .add 4 1 4)) <|
      .seq (.op (.load 0 4)) <|
      .seq (.op (.bin .shiftRight 0 0 5)) <|
      .seq (.op (.const 3 1)) (.op (.bin .and 0 0 3))).rename
        ![7, 0, 4, 8, 9, 10] = _
    simp only [packedAccess, Code.rename, Op.rename_width, Op.rename_bin]
    rfl
  rw [hCode] at h ⊢
  refine packedAccess_bound (by decide) (by decide) (by decide) (by decide) h haddr ?_
  intro a b k he ha
  cases he with
  | seq hLoad hRest =>
    cases hLoad with
    | op hLoad => exact .seq (.op ha hLoad) (ExecBoundedExact.of_exec_regOnly (by decide) hRest)

private theorem write_bound {W B n : ℕ} {x y : Data 13}
    (h : Exec W (writeBitCode 1 6 7 8 9 10 11 12) x y n) (haddr : x.regs 1 + x.regs 6 / W < B) :
    ExecBoundedExact W B (writeBitCode 1 6 7 8 9 10 11 12) x y n := by
  have hCode : writeBitCode 1 6 7 8 9 10 11 12 = packedAccess 1 6
      (.seq (.op (.load 12 9)) <|
        .seq (.op (.bin .shiftRight 8 12 10)) <|
        .seq (.op (.const 11 1)) <|
        .seq (.op (.bin .and 8 8 11)) <|
        .seq (.op (.bin .xor 8 8 7)) <|
        .seq (.op (.bin .shiftLeft 8 8 10)) <|
        .seq (.op (.bin .xor 12 12 8)) (.op (.store 9 12))) := by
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
        ![1, 6, 7, 8, 9, 10, 11, 12] = _
    simp only [packedAccess, Code.rename, Op.rename_width, Op.rename_bin]
    rfl
  rw [hCode] at h ⊢
  refine packedAccess_bound (by decide) (by decide) (by decide) (by decide) h haddr ?_
  intro a b k he ha
  cases he with
  | seq hLoad he =>
    cases he with
    | seq hExtract he =>
      cases he with
      | seq hOne he =>
        cases he with
        | seq hAnd he =>
          cases he with
          | seq hDelta he =>
            cases he with
            | seq hShift he =>
              cases he with
              | @seq _ _ _ beforeStore _ _ _ hWord hStore =>
                have hStoreAddress : beforeStore.regs 9 = a.regs 9 :=
                  (hWord.regs_eq (by decide)).trans ((hShift.regs_eq (by decide)).trans
                    ((hDelta.regs_eq (by decide)).trans ((hAnd.regs_eq (by decide)).trans
                    ((hOne.regs_eq (by decide)).trans ((hExtract.regs_eq (by decide)).trans
                    (hLoad.regs_eq (by decide)))))))
                cases hLoad with
                | op hLoad =>
                  cases hStore with
                  | op hStore =>
                    have hStoreBound : beforeStore.regs 9 < B := hStoreAddress ▸ ha
                    exact .seq (.op ha hLoad)
                      (.seq (ExecBoundedExact.of_exec_regOnly trivial hExtract)
                        (.seq (ExecBoundedExact.of_exec_regOnly trivial hOne)
                          (.seq (ExecBoundedExact.of_exec_regOnly trivial hAnd)
                            (.seq (ExecBoundedExact.of_exec_regOnly trivial hDelta)
                              (.seq (ExecBoundedExact.of_exec_regOnly trivial hShift)
                                (.seq (ExecBoundedExact.of_exec_regOnly trivial hWord)
                                  (.op hStoreBound hStore)))))))

-- These definitions expose the original packed copy for bounded loop induction.
private def copyBitBody : Code Basis.standard 13 :=
  .seq (.op (.bin .add 6 2 4)) <|
  .seq (readBitCode 7 0 4 8 9 10) <|
  .seq (writeBitCode 1 6 7 8 9 10 11 12) <|
  .op (.bin .add 4 4 5)

private def copyPackedRegionCore : Code Basis.standard 13 :=
  .seq (.op (.const 4 0)) <|
  .seq (.op (.const 5 1)) <|
  .loop (.lt 4 3) copyBitBody

private structure CopyBoundInvariant (W : ℕ) (x y : Data 13) : Prop where
  srcReg : y.regs 0 = x.regs 0
  dstReg : y.regs 1 = x.regs 1
  offsetReg : y.regs 2 = x.regs 2
  limitReg : y.regs 3 = x.regs 3
  oneReg : y.regs 5 = 1
  sourceUnchanged : ∀ i < x.regs 3, y.mem (x.regs 0 + i / W) = x.mem (x.regs 0 + i / W)
  destinationFits : ∀ i < x.regs 3, Fits W (y.mem (x.regs 1 + (x.regs 2 + i) / W))

private theorem copyBitBody_execBounded {W B : ℕ} {x y : Data 13} (hW : 0 < W)
    (bounds : PackedRegionBounds W (x.regs 0) (x.regs 1) (x.regs 2) (x.regs 3) x.mem)
    (hsrc : ∀ i < x.regs 3, x.regs 0 + i / W < B)
    (hdst : ∀ i < x.regs 3, x.regs 1 + (x.regs 2 + i) / W < B)
    (hy : CopyBoundInvariant W x y) (hi : y.regs 4 < x.regs 3) :
    ∃ z, ExecBounded W B copyBitBody y z 22 ∧
      CopyBoundInvariant W x z ∧ z.regs 4 = y.regs 4 + 1 := by
  let i := y.regs 4
  have hiFit : Fits W i := bounds.countFits.of_le (Nat.le_of_lt hi)
  have hiNext : Fits W (i + 1) := bounds.countFits.of_le hi
  let a := y.set 6 (y.regs 2 + i)
  have hadd : ExecBounded (B := Basis.standard) W B (.op (.bin .add 6 2 4)) y a 1 :=
    ExecBounded.bin (by
      change Fits W (y.regs 2 + i)
      rw [hy.offsetReg]
      exact bounds.indexFits i hi)
  have ha0 : a.regs 0 = x.regs 0 := by wram_simp [a, hy.srcReg]
  have ha4 : a.regs 4 = i := by wram_simp [a, i]
  have ha6 : a.regs 6 = x.regs 2 + i := by wram_simp [a, hy.offsetReg]
  obtain ⟨b, hread, hb7, _, _, hbmem, _⟩ :=
    read_bit_code_exec (x := a) (dst := 7) (base := 0) (index := 4)
      (width := 8) (addr := 9) (offset := 10) (by decide) hW (ha4.symm ▸ hiFit)
      (by rw [ha0, ha4]; exact bounds.srcAddressFits i hi)
      (by rw [ha0, ha4, show a.mem = y.mem from rfl, hy.sourceUnchanged i hi]
          exact bounds.srcWordFits i hi)
  have hb1 : b.regs 1 = x.regs 1 := (hread.regs_eq (by decide)).trans (by wram_simp [a, hy.dstReg])
  have hb6 : b.regs 6 = x.regs 2 + i := (hread.regs_eq (by decide)).trans ha6
  have hbit : b.regs 7 < 2 := hb7 ▸ read_bit_lt W (a.regs 0) (a.regs 4) a.mem
  obtain ⟨c, hwrite, hcmem, _, _, _, _⟩ :=
    write_bit_code_exec (x := b) (base := 1) (index := 6) (src := 7)
      (width := 8) (addr := 9) (offset := 10) (mask := 11) (word := 12) (by decide) hW
      (by rw [hb6]; exact bounds.indexFits i hi)
      (by rw [hb1, hb6]; exact bounds.dstAddressFits i hi)
      (by rw [hb1, hb6, hbmem]; exact hy.destinationFits i hi) hbit
  have hc4 : c.regs 4 = i :=
    (hwrite.regs_eq (by decide)).trans ((hread.regs_eq (by decide)).trans ha4)
  have hc5 : c.regs 5 = 1 :=
    (hwrite.regs_eq (by decide)).trans ((hread.regs_eq (by decide)).trans (by wram_simp [a, hy.oneReg]))
  let z := c.set 4 (c.regs 4 + c.regs 5)
  have hinc : ExecBounded (B := Basis.standard) W B (.op (.bin .add 4 4 5)) c z 1 :=
    ExecBounded.bin (by
      change Fits W (c.regs 4 + c.regs 5)
      rwa [hc4, hc5])
  have hreadBound := (read_bound hread (by rw [ha0, ha4]; exact hsrc i hi)).within
  have hwriteBound := (write_bound hwrite (by rw [hb1, hb6]; exact hdst i hi)).within
  have he : ExecBounded W B copyBitBody y z 22 := hadd.seq (hreadBound.seq (hwriteBound.seq hinc))
  have hm : z.mem = writeBit W (x.regs 1) (x.regs 2 + i) y.mem (b.regs 7) := by
    change c.mem = _
    rw [hcmem, hb1, hb6, hbmem, show a.mem = y.mem from rfl]
  refine ⟨z, he, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (he.regs_eq (by decide)).trans hy.srcReg
  · exact (he.regs_eq (by decide)).trans hy.dstReg
  · exact (he.regs_eq (by decide)).trans hy.offsetReg
  · exact (he.regs_eq (by decide)).trans hy.limitReg
  · exact (he.regs_eq (by decide)).trans hy.oneReg
  · intro k hk
    rw [hm, write_bit_outside_word y.mem (bounds.disjoint k hk i hi)]
    exact hy.sourceUnchanged k hk
  · intro k hk
    rw [hm]
    exact write_bit_fits_at y.mem hW (hy.destinationFits k hk) hbit
  · wram_simp [z, hc4, hc5, i]

private theorem copyPackedRegionCore_execBounded {W B : ℕ} {x : Data 13} (hW : 0 < W)
    (bounds : PackedRegionBounds W (x.regs 0) (x.regs 1) (x.regs 2) (x.regs 3) x.mem)
    (hsrc : ∀ i < x.regs 3, x.regs 0 + i / W < B)
    (hdst : ∀ i < x.regs 3, x.regs 1 + (x.regs 2 + i) / W < B) :
    ∃ y, ExecBounded W B copyPackedRegionCore x y (24 * x.regs 3 + 4) := by
  let a := (x.set 4 0).set 5 1
  have ha4 : a.regs 4 = 0 := by wram_simp [a]
  have ha : CopyBoundInvariant W x a := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ _ => rfl, bounds.dstWordFits⟩
    all_goals wram_simp [a]
  obtain ⟨y, hy, _, _⟩ := TreeMain.execBounded_loop_count
    (body := copyBitBody) (index := 4) (limit := 3) (T := 22)
    (fun _ => CopyBoundInvariant W x) (fun _ h => h.limitReg)
    (fun _ h => copyBitBody_execBounded hW bounds hsrc hdst h)
    (x := a) (by rw [ha4]; exact Nat.zero_le _) ha
  have h0 : ExecBounded (B := Basis.standard) W B (.op (.const 4 0)) x (x.set 4 0) 1 :=
    ExecBounded.const (fits_zero W)
  have h1 : ExecBounded (B := Basis.standard) W B (.op (.const 5 1)) (x.set 4 0) a 1 :=
    ExecBounded.const (fits_one hW.ne')
  exact ⟨y, (h0.seq (h1.seq hy)).mono (by rw [ha4]; omega)⟩

/-- A packed copy touches only the source and destination words of its logical interval.
The destination retains the original bit and word frames, including any padding. -/
theorem copyPackedRegionCode_execBounded {W B r : ℕ} {x : Data r} (bank : Fin 13 → Fin r)
    (hbank : Function.Injective bank) (hW : 0 < W)
    (bounds : PackedRegionBounds W (x.regs (bank 0)) (x.regs (bank 1))
      (x.regs (bank 2)) (x.regs (bank 3)) x.mem)
    (hsrc : ∀ i < x.regs (bank 3), x.regs (bank 0) + i / W < B)
    (hdst : ∀ i < x.regs (bank 3), x.regs (bank 1) + (x.regs (bank 2) + i) / W < B) :
    ∃ y, ExecBounded W B (copyPackedRegionCode bank) x y (24 * x.regs (bank 3) + 4) ∧
      PackedRegionCopied W (x.regs (bank 0)) (x.regs (bank 1))
        (x.regs (bank 2)) (x.regs (bank 3)) x.mem y.mem ∧
      (∀ i : Fin 4, y.regs (bank (i.castLE (by decide))) = x.regs (bank (i.castLE (by decide)))) ∧
      ∀ i, (∀ j, bank j ≠ i) → y.regs i = x.regs i := by
  obtain ⟨z, steps, hsteps, hz⟩ :=
    copyPackedRegionCore_execBounded (x := x.comap bank) hW bounds hsrc hdst
  have hbounded : ExecBoundedExact W B (copyPackedRegionCode bank) x (z.extend bank x) steps :=
    TreeMain.execBoundedExact_rename hbank hz
  obtain ⟨y, ⟨_, _, hy⟩, hcopy, hregs, hframe⟩ :=
    copyPackedRegionCode_execWithin bank hbank hW bounds
  -- Determinism carries the original copy theorem’s memory and register frames to this execution.
  have he := (hbounded.toExec.unique hy).1
  exact ⟨y, ⟨steps, hsteps, he ▸ hbounded⟩, hcopy, hregs, hframe⟩

end DesignPIR.Lib.RTreeTime
