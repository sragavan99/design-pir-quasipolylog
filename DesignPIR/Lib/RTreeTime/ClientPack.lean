import DesignPIR.Lib.RTreeTime.ClientArrays

/-! Address certificates for packing a tree client's leaf query. -/

open private writeBitCore write_bit_core_exec from DesignPIR.Lib.RamKit.Packed
open private packWriteBody packWriteLoop prefixBits prefixBits_succ PackInvariant
  from DesignPIR.Lib.TreeClient.BitArrays

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit TreeClient

private theorem packed_bin_state {W r m : ℕ} {x y : Data r}
    {f : BinOp} {d i j : Fin r}
    (h : Exec W (.op (.bin f d i j)) x y m) :
    y = x.set d (f.eval (x.regs i) (x.regs j)) := by
  cases h with
  | op h =>
    rw [Op.eval_bin] at h
    exact (Data.put_eq_some.mp h).2.symm

private theorem write_bit_core_bound {W L m : ℕ} {x y : Data 8}
    (h : Exec W writeBitCore x y m) (hAddr : x.regs 0 + x.regs 1 / W < L) :
    ExecBoundedExact W L writeBitCore x y m := by
  unfold writeBitCore at h ⊢
  cases h with
  | seq hWidth h =>
    cases h with
    | seq hDiv h =>
      cases h with
      | seq hMod h =>
        cases h with
        | @seq _ _ _ beforeLoad _ _ _ hAdd h =>
          have hLoadAddr : beforeLoad.regs 4 < L := by
            rw [packed_bin_state hAdd, packed_bin_state hMod, packed_bin_state hDiv,
              (hWidth.unique Exec.width).1]
            simpa [Data.set, BinOp.eval] using hAddr
          refine .seq (.of_exec_regOnly trivial hWidth) <| .seq (.of_exec_regOnly trivial hDiv) <|
            .seq (.of_exec_regOnly trivial hMod) <| .seq (.of_exec_regOnly trivial hAdd) ?_
          cases h with
          | seq hLoad h =>
            cases h with
            | seq hExtract h =>
              cases h with
              | seq hOne h =>
                cases h with
                | seq hAnd h =>
                  cases h with
                  | seq hDelta h =>
                    cases h with
                    | seq hShift h =>
                      cases h with
                      | @seq _ _ _ beforeStore _ _ _ hWord hStore =>
                        have hStoreAddr : beforeStore.regs 4 < L := by
                          rwa [hWord.regs_eq (by decide), hShift.regs_eq (by decide),
                            hDelta.regs_eq (by decide), hAnd.regs_eq (by decide),
                            hOne.regs_eq (by decide), hExtract.regs_eq (by decide),
                            hLoad.regs_eq (by decide)]
                        cases hLoad with
                        | op hLoad =>
                          cases hStore with
                          | op hStore =>
                            exact .seq (.op hLoadAddr hLoad) <|
                              .seq (.of_exec_regOnly trivial hExtract) <|
                              .seq (.of_exec_regOnly trivial hOne) <|
                              .seq (.of_exec_regOnly trivial hAnd) <|
                              .seq (.of_exec_regOnly trivial hDelta) <|
                              .seq (.of_exec_regOnly trivial hShift) <|
                              .seq (.of_exec_regOnly trivial hWord) (.op hStoreAddr hStore)

theorem client_write_bit_execBounded {W L r : ℕ} {x : Data r}
    {base index src width addr offset mask word : Fin r}
    (hregs : Function.Injective ![base, index, src, width, addr, offset, mask, word]) (hW : 0 < W)
    (hi : Fits W (x.regs index)) (ha : Fits W (x.regs base + x.regs index / W))
    (hm : Fits W (x.mem (x.regs base + x.regs index / W))) (hb : x.regs src < 2)
    (hAccess : x.regs base + x.regs index / W < L) :
    ∃ y, ExecBounded W L (writeBitCode base index src width addr offset mask word) x y 12 ∧
      y.mem = writeBit W (x.regs base) (x.regs index) x.mem (x.regs src) ∧
      y.regs base = x.regs base ∧ y.regs index = x.regs index ∧ y.regs src = x.regs src ∧
      ∀ i, i ≠ base → i ≠ index → i ≠ src → i ≠ width → i ≠ addr → i ≠ offset →
        i ≠ mask → i ≠ word → y.regs i = x.regs i := by
  obtain ⟨y, h, hy, hf⟩ := TreeMain.execBoundedExact_rename_post hregs (by
    obtain ⟨y, he, hy⟩ :=
      write_bit_core_exec (x := x.comap ![base, index, src, width, addr, offset, mask, word])
        hW hi ha hm hb
    exact ⟨y, write_bit_core_bound he hAccess, hy⟩)
  refine ⟨y, h.within, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2, ?_⟩
  intro i hb hi hs hw ha ho hm hd
  apply hf
  intro j
  fin_cases j
  · exact Ne.symm hb
  · exact Ne.symm hi
  · exact Ne.symm hs
  · exact Ne.symm hw
  · exact Ne.symm ha
  · exact Ne.symm ho
  · exact Ne.symm hm
  · exact Ne.symm hd

private theorem client_zero_fill_bound {W L r : ℕ} {cur stop zero one : Fin r} {x : Data r}
    (hcs : cur ≠ stop) (hcz : cur ≠ zero) (hco : cur ≠ one)
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1)
    (hle : x.regs cur ≤ x.regs stop) (hw : Fits W (x.regs stop)) (hBound : x.regs stop ≤ L) :
    ExecBounded W L (zeroFill cur stop zero one) x
      ⟨Function.update x.regs cur (x.regs stop), clear x.mem (x.regs cur) (x.regs stop - x.regs cur)⟩
      (4 * (x.regs stop - x.regs cur) + 2) := by
  let P (i : ℕ) (s : Data r) := s.regs cur = i ∧ s.regs stop = x.regs stop ∧
    s.regs zero = 0 ∧ s.regs one = 1
  obtain ⟨y, h, _, _⟩ := TreeMain.execBounded_loop_count
    (W := W) (L := L) (T := 2) (index := cur) (limit := stop)
    (body := .seq (.op (.store cur zero)) (.op (.bin .add cur cur one))) P (fun _ h => h.2.1) (by
      intro s hs hlt
      obtain ⟨_, hsStop, hsZero, hsOne⟩ := hs
      let a := s.write (s.regs cur) (s.regs zero)
      let b := a.set cur (s.regs cur + 1)
      have ha : ExecBounded (B := Basis.standard) W L (.op (.store cur zero)) s a 1 :=
        ExecBounded.store (hlt.trans_le hBound)
      have hb : ExecBounded W L (.op (.bin .add cur cur one)) a b 1 :=
        client_bin_bounded (by simp [a, BinOp.eval, Data.write, hsOne]) (hw.of_le (by omega))
      have hCur : b.regs cur = s.regs cur + 1 := Data.set_regs_self ..
      refine ⟨b, ha.seq hb, ⟨hCur, ?_, ?_, ?_⟩, hCur⟩
      · simpa [b, a, Data.set, Data.write, Function.update_of_ne hcs.symm] using hsStop
      · simpa [b, a, Data.set, Data.write, Function.update_of_ne hcz.symm] using hsZero
      · simpa [b, a, Data.set, Data.write, Function.update_of_ne hco.symm] using hsOne)
    (x := x) hle ⟨rfl, rfl, h0, h1⟩
  have h' : ExecBounded W L (zeroFill cur stop zero one) x y (4 * (x.regs stop - x.regs cur) + 2) := by
    simpa only [zeroFill, Nat.mul_comm 4] using h
  exact bounded_of_same_exec (zeroFill_exec hcs hcz hco h0 h1 hle hw).within h'

private theorem pack_write_loop_execBounded {W L N : ℕ} (xs : Bits N) (x : Data 12)
    (hW : 0 < W) (hSrcFit : Fits W (x.regs 0 + N))
    (hOutFit : Fits W (x.regs 1 + packedWordCount W N))
    (hSrcBelow : x.regs 0 + N ≤ L) (hOutBelow : x.regs 1 + packedWordCount W N ≤ L)
    (hDisjoint : x.regs 0 + N ≤ x.regs 1 ∨ x.regs 1 + packedWordCount W N ≤ x.regs 0)
    (hSrc : BitsAt (x.regs 0) x.mem xs)
    {z : Data 12} (hInit : PackInvariant (W := W) xs x 0 z) :
    ∃ y, ExecBounded W L packWriteLoop z y (17 * N + 2) ∧
      PackInvariant (W := W) xs x N y := by
  have hZero := hInit.2.2.2.1
  obtain ⟨y, he, hy, _⟩ := TreeMain.execBounded_loop_count
    (W := W) (L := L) (body := packWriteBody) (index := 3) (limit := 2)
    (T := 15) (N := N) (PackInvariant (W := W) xs x) (fun _ h => h.2.2.1) (by
      intro s hs hi
      obtain ⟨h0, h1, h2, _, h4, hOld, hFrame⟩ := hs
      let i : Fin N := ⟨s.regs 3, hi⟩
      have hiVal : i.val = s.regs 3 := rfl
      have hRead : s.mem (x.regs 0 + i.val) = (xs i).val := by
        rw [hFrame]
        · exact hSrc i
        · unfold Outside
          omega
      have hLoadAddr : Fits W (x.regs 0 + i.val) := hSrcFit.of_le (by omega)
      have hInc : Fits W (i.val + 1) := hSrcFit.of_le (by omega)
      have hIndexFit : Fits W i.val := hSrcFit.of_le (by omega)
      have hWord : i.val / W < (pack W (prefixBits xs i.val)).length := div_lt_pack_length hW _ i
      have hWord' : i.val / W < packedWordCount W N := (length_pack hW _ ▸ hWord)
      have hFit : Fits W (s.mem (x.regs 1 + i.val / W)) := by
        rw [hOld.get _ hWord]
        exact pack_fits _ (List.getElem_mem hWord)
      let a := s.set 5 (x.regs 0 + i.val)
      let u := a.set 6 (xs i).val
      have ha : ExecBounded W L (.op (.bin .add 5 0 3)) s a 1 :=
        client_bin_bounded (by simp only [BinOp.eval, h0, hiVal]) hLoadAddr
      have hu : ExecBounded (B := Basis.standard) W L (.op (.load 6 5)) a u 1 := by
        have hAddr : a.regs 5 = x.regs 0 + i.val := Data.set_regs_self ..
        have hBelow : a.regs 5 < L := by rw [hAddr]; omega
        simpa only [u, hAddr, show a.mem = s.mem from rfl, hRead] using
          (ExecBounded.load (B := Basis.standard) (w := W) (d := 6) hBelow)
      have hu1 : u.regs 1 = x.regs 1 := by simp [u, a, Data.set, h1]
      have hu3 : u.regs 3 = i.val := by simp [u, a, Data.set, hiVal]
      have hu6 : u.regs 6 = (xs i).val := Data.set_regs_self ..
      have huMem : u.mem = s.mem := rfl
      have hFits : Fits W (u.regs 1 + u.regs 3 / W) := hOutFit.of_le (by rw [hu1, hu3]; omega)
      have hFitsWord : Fits W (u.mem (u.regs 1 + u.regs 3 / W)) := by rwa [hu1, hu3, huMem]
      have hBelow : u.regs 1 + u.regs 3 / W < L := by rw [hu1, hu3]; omega
      obtain ⟨v, hv, hvMem, hv1, hv3, _, hvFrame⟩ :=
        client_write_bit_execBounded (base := 1) (index := 3) (src := 6) (width := 7) (addr := 8)
          (offset := 9) (mask := 10) (word := 11) (by decide) hW (hu3.symm ▸ hIndexFit) hFits
          hFitsWord (hu6.symm ▸ ZMod.val_lt (xs i)) hBelow
      have hv0 : v.regs 0 = x.regs 0 := by
        rw [hvFrame 0 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]
        simp [u, a, Data.set, h0]
      have hv2 : v.regs 2 = N := by
        rw [hvFrame 2 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]
        simp [u, a, Data.set, h2]
      have hv4 : v.regs 4 = 1 := by
        rw [hvFrame 4 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]
        simp [u, a, Data.set, h4]
      let next := v.set 3 (i.val + 1)
      have hNext : ExecBounded W L (.op (.bin .add 3 3 4)) v next 1 :=
        client_bin_bounded (by simp only [BinOp.eval, hv3, hu3, hv4]) hInc
      refine ⟨next, ha.seq (hu.seq (hv.seq hNext)), ?_, ?_⟩
      · have hPack : Block.HoldsList (x.regs 1) (pack W (prefixBits xs (i.val + 1))) next.mem := by
          rw [show next.mem = v.mem from rfl, hvMem, hu1, hu3, hu6, huMem, prefixBits_succ]
          exact holds_pack_write_bit hW hOld i (xs i)
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [next, Data.set, hv0]
        · simp [next, Data.set, hv1, hu1]
        · simp [next, Data.set, hv2]
        · simp [next, Data.set, hiVal]
        · simp [next, Data.set, hv4]
        · exact hPack
        · intro addr hOut
          have hDiff : addr ≠ x.regs 1 + i.val / W := by
            intro he
            rcases hOut with hLeft | hRight
            · rw [he] at hLeft
              exact (Nat.le_add_right _ _).not_gt hLeft
            · rw [he] at hRight
              exact (Nat.add_lt_add_left hWord' _).not_ge hRight
          rw [show next.mem = v.mem from rfl, hvMem, hu1, hu3, hu6, huMem, write_bit_outside_word _ hDiff]
          exact hFrame addr hOut
      · simp [next, Data.set, hiVal])
    (by omega) (hZero.symm ▸ hInit)
  exact ⟨y, by simpa [packWriteLoop, hZero, Nat.mul_comm] using he, hy⟩


/-- Pack a vector inside the designated source and destination intervals. -/
theorem pack_bits_execBounded {W L N : ℕ} (xs : Bits N) (x : Data 12) (hW : 0 < W)
    (hLen : x.regs 2 = N) (hSrcFit : Fits W (x.regs 0 + N))
    (hOutFit : Fits W (x.regs 1 + packedWordCount W N))
    (hSrcBelow : x.regs 0 + N ≤ L) (hOutBelow : x.regs 1 + packedWordCount W N ≤ L)
    (hDisjoint : x.regs 0 + N ≤ x.regs 1 ∨ x.regs 1 + packedWordCount W N ≤ x.regs 0)
    (hSrc : BitsAt (x.regs 0) x.mem xs) :
    ∃ y, ExecBounded W L packBitsCode x y (21 * N + 16) ∧ y.regs 0 = x.regs 0 ∧
      y.regs 1 = x.regs 1 ∧ y.regs 2 = N ∧ Block.HoldsList (x.regs 1) (pack W xs) y.mem ∧
      (∀ addr, Outside (x.regs 1) (packedWordCount W N) addr → y.mem addr = x.mem addr) := by
  let words := packedWordCount W N
  have hOne : Fits W 1 := Nat.one_lt_two_pow hW.ne'
  have hLenFits : Fits W (x.regs 2) := hSrcFit.of_le (by omega)
  obtain ⟨v, hv, hv5, hv2, hvMem, hvFrame⟩ :=
    packed_word_count_code_exec_within (dst := 5) (len := 2) (width := 7) (rem := 8) (scratch := 9)
      (by decide) hW hLenFits
  have hv0 := hvFrame 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hv1 := hvFrame 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hv5' : v.regs 5 = words := by rw [hv5, hLen]
  let a := v.set 7 (x.regs 1 + words)
  let b := a.set 8 (x.regs 1)
  let c := b.set 3 0
  let u := c.set 4 1
  have hvBound : ExecBounded W L (packedWordCountCode 5 2 7 8 9) x v 8 :=
    ExecBounded.of_execWithin_regOnly (by decide) hv
  have ha : ExecBounded W L (.op (.bin .add 7 1 5)) v a 1 :=
    client_bin_bounded (by simp only [BinOp.eval, hv1, hv5']) hOutFit
  have hab : ExecBounded (B := Basis.standard) W L (.op (.copy 8 1)) a b 1 := by
    simpa only [b, show a.regs 1 = x.regs 1 by simp [a, Data.set, hv1]] using
      (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := a) (d := 8) (s := 1))
  have hc : ExecBounded (B := Basis.standard) W L (.op (.const 3 0)) b c 1 :=
    ExecBounded.const (hOne.of_le (by decide : 0 ≤ 1))
  have hu : ExecBounded (B := Basis.standard) W L (.op (.const 4 1)) c u 1 := ExecBounded.const hOne
  have hu7 : u.regs 7 = x.regs 1 + words := by simp [u, c, b, a, Data.set]
  have hu8 : u.regs 8 = x.regs 1 := by simp [u, c, b, a, Data.set]
  have hu3 : u.regs 3 = 0 := by simp [u, c, b, a, Data.set]
  have hu4 : u.regs 4 = 1 := by simp [u, c, b, a, Data.set]
  have hClear := client_zero_fill_bound
    (cur := 8) (stop := 7) (zero := 3) (one := 4)
    (by decide) (by decide) (by decide) hu3 hu4 (by omega : u.regs 8 ≤ u.regs 7)
    (hu7.symm ▸ hOutFit) (hu7.symm ▸ hOutBelow)
  let z : Data 12 := ⟨Function.update u.regs 8 (u.regs 7),
    clear u.mem (u.regs 8) (u.regs 7 - u.regs 8)⟩
  have hzMem : z.mem = clear x.mem (x.regs 1) words := by
    have huMem : u.mem = x.mem := hvMem
    simp [z, hu7, hu8, huMem]
  have hInit : PackInvariant (W := W) xs x 0 z := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [z, u, c, b, a, Data.set, hv0]
    · simp [z, u, c, b, a, Data.set, hv1]
    · simp [z, u, c, b, a, Data.set, hv2, hLen]
    · simp [z, hu3]
    · simp [z, hu4]
    · intro j
      have hWord : j.val < words := by
        rw [show words = (pack W (prefixBits xs 0)).length from (length_pack hW _).symm]
        exact j.isLt
      change z.mem (x.regs 1 + j.val) = (pack W (prefixBits xs 0))[j.val]
      have hOwn : (Block.mk (x.regs 1) words).Owns (x.regs 1 + j.val) := by
        change x.regs 1 ≤ x.regs 1 + j.val ∧ x.regs 1 + j.val < x.regs 1 + words
        omega
      rw [hzMem, clear_of_owns hOwn]
      simp [pack, prefixBits]
    · intro addr hOut
      rw [hzMem, clear_of_not_owns]
      unfold Outside at hOut
      change ¬ (x.regs 1 ≤ addr ∧ addr < x.regs 1 + words)
      omega
  obtain ⟨y, hy, h0, h1, h2, _, _, hPack, hMemory⟩ :=
    pack_write_loop_execBounded xs x hW hSrcFit hOutFit hSrcBelow hOutBelow hDisjoint hSrc hInit
  have hXs : prefixBits xs N = xs := by funext j; simp [prefixBits, j.isLt]
  rw [hXs] at hPack
  refine ⟨y, ?_, h0, h1, h2, hPack, hMemory⟩
  unfold packBitsCode
  have hWords : words ≤ N := packed_word_count_le hW N
  exact (hvBound.seq (ha.seq (hab.seq (hc.seq (hu.seq (hClear.seq hy)))))).mono (by rw [hu7, hu8]; omega)

end DesignPIR.Lib.RTreeTime
