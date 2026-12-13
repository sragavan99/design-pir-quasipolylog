import DesignPIR.Lib.TwoClient.Programs

/-! # Input headers, message buffers, and output headers of the two-server client -/

namespace DesignPIR.Lib.TwoMain

open Cslib.WordRAM TwoClient

private theorem client_input_header_code_exec {W n i : ℕ} {x : Data 48}
    (hmem1 : x.mem 1 = n) (hmem2 : x.mem 2 = i) (hfit : Fits W 2) :
    ∃ y, Exec W clientInputHeaderCode x y 4 ∧
      y.regs 0 = n ∧ y.regs 16 = i ∧ y.mem = x.mem := by
  have hfit1 := hfit.of_le (show 1 ≤ 2 by decide)
  unfold clientInputHeaderCode
  wram_exec [hfit1, hfit, hmem1, hmem2]
  wram_simp [hmem1, hmem2]

/-- The setup loads the two input words and computes the stage, width, and dictionary sizes
without changing memory or disturbing the target while computing sizes. -/
theorem client_setup_code_exec {W n i : ℕ} (x : Data 48) (hn : 2 ≤ n)
    (hmem1 : x.mem 1 = n) (hmem2 : x.mem 2 = i)
    (hfit : Fits W (clientSizesWordBound n)) :
    ∃ y, ExecWithin W clientSetupCode x y (4 + clientSizesSteps n) ∧
      y.mem = x.mem ∧ y.regs 0 = n ∧ y.regs 1 = firstTreeStage n ∧
      y.regs 2 = lagrangeWidth (firstTreeStage n) ∧ y.regs 16 = i ∧
      y.regs 10 = queryLength (firstTreeStage n) ∧ y.regs 11 = answerLength (firstTreeStage n) := by
  have h2 : Fits W 2 := hfit.of_le
    ((show 2 ≤ 2 * n by omega).trans (le_max_left _ _))
  obtain ⟨z, hz, h0, hi, hm⟩ := client_input_header_code_exec hmem1 hmem2 h2
  have hbank : Function.Injective sizesBank := Fin.castLE_injective _
  have hinput : (z.comap sizesBank).regs 0 = n := h0
  obtain ⟨y, hy, ⟨hmy, hny, hJ, hw, hQ, hA⟩, hframe⟩ :=
    ExecWithin.rename_post hbank (client_sizes_code_exec (z.comap sizesBank) hn hinput hfit)
  have hTarget : y.regs 16 = i := (hframe 16 (by decide)).trans hi
  exact ⟨y, hz.within.seq hy, hmy.trans hm, hny, hJ, hw, hTarget, hQ, hA⟩

private theorem query_count_bank_injective :
    Function.Injective (![27, 10, 32, 33, 34] : Fin 5 → Fin 48) := by
  unfold Function.Injective
  decide

private theorem answer_count_bank_injective :
    Function.Injective (![28, 11, 32, 33, 34] : Fin 5 → Fin 48) := by
  unfold Function.Injective
  decide

/-- Reconstruction locates its two separately packed answers and begins the accumulator at
zero. The first scratch address is immediately after both answers. -/
theorem reconstruct_setup_code_exec {W Q A : ℕ} (x : Data 48)
    (hW : 0 < W) (hQ : x.regs 10 = Q) (hA : x.regs 11 = A)
    (hQfit : Fits W Q) (hAfit : Fits W A)
    (hbuf : Fits W (3 + RamKit.packedWordCount W Q + 2 * RamKit.packedWordCount W A)) :
    let q := RamKit.packedWordCount W Q
    let a := RamKit.packedWordCount W A
    ∃ y, ExecWithin W reconstructSetupCode x y 22 ∧
      y.mem = x.mem ∧ y.regs 2 = x.regs 2 ∧ y.regs 16 = x.regs 16 ∧
      y.regs 17 = 3 + q + 2 * a ∧ y.regs 21 = A ∧ y.regs 24 = 0 ∧
      y.regs 25 = 3 + q ∧ y.regs 26 = 3 + q + a ∧ y.regs 27 = q ∧ y.regs 28 = a := by
  intro q a
  have hfQ : Fits W (x.regs 10) := by rwa [hQ]
  obtain ⟨z, hz, hq, _, hmz, hframez⟩ := RamKit.packed_word_count_code_exec_within
    (x := x) query_count_bank_injective hW hfQ
  have hz11 : z.regs 11 = A := (hframez 11 (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans hA
  have hqz : z.regs 27 = q := by simpa only [hQ] using hq
  have hfA : Fits W (z.regs 11) := by rwa [hz11]
  obtain ⟨u, hu, ha, hAu, hmu, hframeu⟩ := RamKit.packed_word_count_code_exec_within
    (x := z) answer_count_bank_injective hW hfA
  have hqu : u.regs 27 = q := (hframeu 27 (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans hqz
  have hau : u.regs 28 = a := by simpa only [hz11] using ha
  have hu11 : u.regs 11 = A := hAu.trans hz11
  have hu2 : u.regs 2 = x.regs 2 :=
    (hframeu 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (hframez 2 (by decide) (by decide) (by decide) (by decide) (by decide))
  have hu16 : u.regs 16 = x.regs 16 :=
    (hframeu 16 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (hframez 16 (by decide) (by decide) (by decide) (by decide) (by decide))
  have hf0 : Fits W 0 := Nat.two_pow_pos W
  have hf3 : Fits W 3 := hbuf.of_le (by omega : 3 ≤ 3 + q + 2 * a)
  have hqf : Fits W (3 + q) := hbuf.of_le (by omega : 3 + q ≤ 3 + q + 2 * a)
  have haf : Fits W (3 + q + a) := hbuf.of_le (by omega : 3 + q + a ≤ 3 + q + 2 * a)
  have hfin : Fits W (3 + q + a + a) := by
    simpa only [two_mul, Nat.add_assoc] using hbuf
  let finish : Code Basis.standard 48 :=
    .seq (.op (.const 25 3)) <|
    .seq (.op (.bin .add 25 25 27)) <|
    .seq (.op (.bin .add 26 25 28)) <|
    .seq (.op (.bin .add 17 26 28)) <|
    .seq (.op (.copy 21 11)) (.op (.const 24 0))
  have hfinish : ∃ y, Exec W finish u y 6 ∧
      y.mem = u.mem ∧ y.regs 2 = u.regs 2 ∧ y.regs 16 = u.regs 16 ∧
      y.regs 17 = 3 + q + 2 * a ∧ y.regs 21 = A ∧ y.regs 24 = 0 ∧
      y.regs 25 = 3 + q ∧ y.regs 26 = 3 + q + a ∧ y.regs 27 = q ∧ y.regs 28 = a := by
    unfold finish
    wram_exec [hqu, hau, hu11, hf0, hf3, hqf, haf, hfin]
    wram_simp [hqu, hau, hu11, two_mul, Nat.add_assoc]
  obtain ⟨y, hy, hym, hy2, hy16, hy17, hy21, hy24, hy25, hy26, hy27, hy28⟩ := hfinish
  exact ⟨y, hz.seq (hu.seq hy.within), hym.trans (hmu.trans hmz), hy2.trans hu2, hy16.trans hu16,
    hy17, hy21, hy24, hy25, hy26, hy27, hy28⟩

private theorem query_copy_bank_injective : Function.Injective queryCopyBank := by
  unfold queryCopyBank Function.Injective
  decide

/-- Query setup preserves the initial packed seed and copies it into the second query's
buffer, then places scratch memory just after those two buffers. -/
theorem query_setup_code_exec {W Q : ℕ} (x : Data 48)
    (hW : 0 < W) (hQ : x.regs 10 = Q) (hQfit : Fits W Q)
    (hbuf : Fits W (3 + 2 * RamKit.packedWordCount W Q)) :
    let q := RamKit.packedWordCount W Q
    ∃ y, ExecWithin W querySetupCode x y (7 * q + 16) ∧
      y.mem = ArrayCopy.copyPrefix x.mem 3 (3 + q) q ∧
      y.regs 2 = x.regs 2 ∧ y.regs 16 = x.regs 16 ∧
      y.regs 17 = 3 + 2 * q ∧ y.regs 21 = Q ∧
      y.regs 25 = 3 ∧ y.regs 26 = 3 + q ∧ y.regs 27 = q := by
  intro q
  have hfQ : Fits W (x.regs 10) := by rwa [hQ]
  obtain ⟨z, hz, hq, hQz, hmz, hframez⟩ := RamKit.packed_word_count_code_exec_within
    (x := x) query_count_bank_injective hW hfQ
  have hQz := hQz.trans hQ
  have hqz : z.regs 27 = q := by simpa only [hQ] using hq
  have hz2 := hframez 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hz16 := hframez 16 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hf1 : Fits W 1 := hbuf.of_le (by omega : 1 ≤ 3 + 2 * q)
  have hf3 : Fits W 3 := hbuf.of_le (by omega : 3 ≤ 3 + 2 * q)
  have hfsrc : Fits W (3 + q) := hbuf.of_le (by omega : 3 + q ≤ 3 + 2 * q)
  have hfdst : Fits W (3 + q + q) := by simpa only [two_mul, Nat.add_assoc] using hbuf
  let prepare : Code Basis.standard 48 :=
    .seq (.op (.const 25 3)) <|
    .seq (.op (.bin .add 26 25 27)) <|
    .seq (.op (.bin .add 17 26 27)) (.op (.copy 21 10))
  have hprepare : ∃ u, Exec W prepare z u 4 ∧ u.mem = z.mem ∧
      u.regs 2 = z.regs 2 ∧ u.regs 16 = z.regs 16 ∧ u.regs 17 = 3 + 2 * q ∧
      u.regs 21 = Q ∧ u.regs 25 = 3 ∧ u.regs 26 = 3 + q ∧ u.regs 27 = q := by
    unfold prepare
    wram_exec [hqz, hQz, hf3, hfsrc, hfdst]
    wram_simp [hqz, hQz, two_mul, Nat.add_assoc]
  obtain ⟨u, hu, hmu, hu2, hu16, hu17, hu21, hu25, hu26, hu27⟩ := hprepare
  have hs : Fits W ((u.comap queryCopyBank).regs ArrayCopy.src +
      (u.comap queryCopyBank).regs ArrayCopy.len) := by
    change Fits W (u.regs 25 + u.regs 27)
    rwa [hu25, hu27]
  have hd : Fits W ((u.comap queryCopyBank).regs ArrayCopy.dst +
      (u.comap queryCopyBank).regs ArrayCopy.len) := by
    change Fits W (u.regs 26 + u.regs 27)
    rwa [hu26, hu27]
  have hdisj : (u.comap queryCopyBank).regs ArrayCopy.src +
      (u.comap queryCopyBank).regs ArrayCopy.len ≤ (u.comap queryCopyBank).regs ArrayCopy.dst := by
    change u.regs 25 + u.regs 27 ≤ u.regs 26
    rw [hu25, hu27, hu26]
  obtain ⟨v, hv, ⟨hmv, hv25, hv26, hv27⟩, hframev⟩ :=
    ExecWithin.rename_post query_copy_bank_injective (ArrayCopy.exec (u.comap queryCopyBank) hf1 hs hd hdisj)
  change v.mem = ArrayCopy.copyPrefix u.mem (u.regs 25) (u.regs 26) (u.regs 27) at hmv
  rw [hmu, hmz, hu25, hu26, hu27] at hmv
  change ExecWithin W (ArrayCopy.program.rename queryCopyBank) u v (7 * u.regs 27 + 4) at hv
  rw [hu27] at hv
  refine ⟨v, ?_, hmv, ?_, ?_, ?_, ?_, hv25.trans hu25, hv26.trans hu26, hv27.trans hu27⟩
  · unfold querySetupCode
    obtain ⟨_, _, hstep⟩ := hu.within
    unfold prepare at hstep
    cases hstep with
    | seq h1 hrest =>
      cases hrest with
      | seq h2 hrest =>
        cases hrest with
        | seq h3 h4 =>
          exact (hz.seq (h1.within.seq (h2.within.seq (h3.within.seq
            (h4.within.seq hv))))).mono (by omega)
  · exact (hframev 2 (by decide)).trans (hu2.trans hz2)
  · exact (hframev 16 (by decide)).trans (hu16.trans hz16)
  · exact (hframev 17 (by decide)).trans hu17
  · exact (hframev 21 (by decide)).trans hu21

/-- Copying the list into the adjacent buffer preserves its original words and gives
the concatenation of the two copies. -/
theorem holdsList_copy_adjacent {base : ℕ} {words : List ℕ} {mem : ℕ → ℕ}
    (h : Block.HoldsList base words mem) :
    Block.HoldsList base (words ++ words)
      (ArrayCopy.copyPrefix mem base (base + words.length) words.length) := by
  refine (h.frame fun _ _ hlt => ArrayCopy.copyPrefix_outside (by omega)).append ?_
  intro i
  exact (ArrayCopy.copyPrefix_read i.isLt).trans (h.get i.val i.isLt)

/-- The query output routine writes the combined word count at address two and leaves both
packed queries intact. -/
theorem query_output_code_exec {W q : ℕ} (x : Data 48)
    (hq : x.regs 27 = q) (hfit : Fits W (2 + 2 * q)) :
    ∃ y, Exec W queryOutputCode x y 3 ∧ y.regs 29 = 2 ∧
      y.mem 2 = 2 * q ∧ ∀ a, a ≠ 2 → y.mem a = x.mem a := by
  have hf2 : Fits W 2 := hfit.of_le (by omega : 2 ≤ 2 + 2 * q)
  have hfq : Fits W (q + q) := hfit.of_le (by omega : q + q ≤ 2 + 2 * q)
  unfold queryOutputCode
  wram_exec [hq, hf2, hfq]
  wram_simp [Data.write_mem, Function.update_apply, two_mul, hq]
  intro a ha
  rw [ite_eq_right ha]

/-- The packed queries already in the adjacent buffers are returned as one list. -/
theorem query_output_code_exec_list {W q : ℕ} {words : List ℕ} (x : Data 48)
    (hq : x.regs 27 = q) (hfit : Fits W (2 + 2 * q))
    (hlen : words.length = 2 * q) (hwords : Block.HoldsList 3 words x.mem) :
    ∃ y, Exec W queryOutputCode x y 3 ∧ y.regs 29 = 2 ∧ outputList y.mem 2 = words := by
  obtain ⟨y, hy, hbase, hlen', hframe⟩ := query_output_code_exec x hq hfit
  refine ⟨y, hy, hbase, outputList_eq_iff.2 ⟨hlen'.trans hlen.symm, ?_⟩⟩
  exact hwords.frame fun a ha _ => hframe a (by omega)

/-- Reconstruction returns a one-word list whose entry is the accumulator. -/
theorem reconstruct_output_code_exec {W : ℕ} (x : Data 48) (hfit : Fits W 3)
    (h1 : x.regs 30 = 1) :
    ∃ y, Exec W reconstructOutputCode x y 4 ∧ y.regs 29 = 2 ∧
      outputList y.mem 2 = [x.regs 24] := by
  have hf2 := hfit.of_le (show 2 ≤ 3 by decide)
  unfold reconstructOutputCode
  wram_exec [h1, hfit, hf2]
  wram_simp [outputList, Data.write_mem, Function.update_apply, h1]
  simp [List.range_succ]

end DesignPIR.Lib.TwoMain
