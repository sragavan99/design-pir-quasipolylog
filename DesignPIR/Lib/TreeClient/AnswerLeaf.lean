import DesignPIR.Lib.TreeClient.Traversal

namespace DesignPIR.Lib.TreeClient

open Cslib.WordRAM DesignPIR.WordRAM RamKit TreeBuild

/-- The preceding internal row also records the answer length of a leaf. -/
def leafAnswerField (level : ℕ) : ℕ := 7 * (level - 1) + 4

private def unpackLeafBank : Fin 10 → Fin 36 := Fin.castAdd 26

private theorem unpackLeafBank_injective : unpackLeafBank.Injective := Fin.castAdd_injective 10 26

private def loadAnswerLeaf (level : ℕ) : Code Basis.standard 36 :=
  .seq (readClientLevel (leafAnswerField level) 2) <|
    .seq (.op (.copy 0 30)) (.op (.copy 1 29))

private def recordLeafAnswer (offset : ℕ) : Code Basis.standard 36 :=
  .seq (.op (.const 21 offset)) <|
    .seq (.op (.bin .add 22 31 21)) <|
    .seq (.op (.store 22 29)) <|
    .seq (.op (.bin .add 29 29 2)) <|
    .op (.bin .add 30 30 24)

private def finishAnswerLeaf (offset : ℕ) : Code Basis.standard 36 :=
  .seq (packedWordCountCode 24 2 21 22 23) (recordLeafAnswer offset)

/-- Decode the next packed answer and store its pointer in the answer table. -/
def unpackAnswerLeafCode (level offset : ℕ) : Code Basis.standard 36 :=
  .seq (loadAnswerLeaf level) <|
    .seq (unpackCode.rename unpackLeafBank) (finishAnswerLeaf offset)

private theorem loadAnswerLeaf_execWithin {W level N : ℕ} {x : Data 36}
    (hAddr : Fits W (x.regs 26 + leafAnswerField level))
    (hLen : x.mem (x.regs 26 + leafAnswerField level) = N) (_hN : Fits W N) :
    ∃ y, ExecWithin W (loadAnswerLeaf level) x y 5 ∧
      y.regs 0 = x.regs 30 ∧ y.regs 1 = x.regs 29 ∧ y.regs 2 = N ∧ y.mem = x.mem ∧
      ∀ i, 26 ≤ i.val → y.regs i = x.regs i := by
  apply WP.exists_execWithin
  unfold loadAnswerLeaf readClientLevel
  wram_exec (disch := first | assumption | exact hAddr.of_le (by omega)) [hLen]
  wram_simp
  intro i hi
  have h0 : i ≠ 0 := by intro h; subst i; omega
  have h1 : i ≠ 1 := by intro h; subst i; omega
  have h2 : i ≠ 2 := by intro h; subst i; omega
  have h21 : i ≠ 21 := by intro h; subst i; omega
  have h22 : i ≠ 22 := by intro h; subst i; omega
  wram_simp [h0, h1, h2, h21, h22]

private theorem recordLeafAnswer_execWithin {W offset : ℕ} {x : Data 36}
    (hAddr : Fits W (x.regs 31 + offset)) (hF : Fits W (x.regs 29 + x.regs 2))
    (hS : Fits W (x.regs 30 + x.regs 24)) :
    ∃ y, ExecWithin W (recordLeafAnswer offset) x y 5 ∧
      y.regs 26 = x.regs 26 ∧ y.regs 27 = x.regs 27 ∧ y.regs 31 = x.regs 31 ∧
      y.regs 29 = x.regs 29 + x.regs 2 ∧ y.regs 30 = x.regs 30 + x.regs 24 ∧
      y.mem = Function.update x.mem (x.regs 31 + offset) (x.regs 29) := by
  apply WP.exists_execWithin
  unfold recordLeafAnswer
  wram_exec (disch := first | assumption | exact hAddr.of_le (by omega))
  wram_simp

private theorem finishAnswerLeaf_execWithin {W offset : ℕ} {x : Data 36}
    (hW : 0 < W) (hAddr : Fits W (x.regs 31 + offset)) (hF : Fits W (x.regs 29 + x.regs 2))
    (hS : Fits W (x.regs 30 + packedWordCount W (x.regs 2))) :
    ∃ y, ExecWithin W (finishAnswerLeaf offset) x y 13 ∧
      y.regs 26 = x.regs 26 ∧ y.regs 27 = x.regs 27 ∧ y.regs 31 = x.regs 31 ∧
      y.regs 29 = x.regs 29 + x.regs 2 ∧ y.regs 30 = x.regs 30 + packedWordCount W (x.regs 2) ∧
      y.mem = Function.update x.mem (x.regs 31 + offset) (x.regs 29) := by
  obtain ⟨u, hu, hu24, hu2, huMem, huFrame⟩ :=
    packed_word_count_code_exec_within (x := x) (dst := 24) (len := 2) (width := 21) (rem := 22)
      (scratch := 23) (by decide) hW (hF.of_le (by omega))
  have huHigh (i : Fin 36) (hi : 26 ≤ i.val) : u.regs i = x.regs i := by
    apply huFrame <;> intro h <;> subst i <;> omega
  have hu31 := huHigh 31 (by decide)
  have hu29 := huHigh 29 (by decide)
  have hu30 := huHigh 30 (by decide)
  obtain ⟨y, hy, hy26, hy27, hy31, hy29, hy30, hyMem⟩ :=
    recordLeafAnswer_execWithin (offset := offset)
      (by rwa [hu31]) (by rwa [hu29, hu2]) (by rwa [hu30, hu24])
  refine ⟨y, hu.seq hy, hy26.trans (huHigh 26 (by decide)),
    hy27.trans (huHigh 27 (by decide)), hy31.trans hu31, ?_, ?_, ?_⟩
  · simpa only [hu29, hu2] using hy29
  · simpa only [hu30, hu24] using hy30
  · simpa only [huMem, hu31, hu29] using hyMem

/-- Leaf unpacking decodes the precise packed block and preserves every earlier cell except
the leaf's answer descriptor. -/
theorem unpackAnswerLeafCode_execWithin {W N level offset : ℕ} (answer : Bits N) (x : Data 36)
    (hW : 0 < W) (hMeta : x.regs 26 + leafAnswerField level < x.regs 29)
    (hDesc : x.regs 31 + offset < x.regs 29)
    (hPackedEnd : x.regs 30 + (pack W answer).length ≤ x.regs 29)
    (hLen : x.mem (x.regs 26 + leafAnswerField level) = N)
    (hPacked : Block.HoldsList (x.regs 30) (pack W answer) x.mem)
    (hFit : Fits W (x.regs 29 + N)) :
    ∃ y, ExecWithin W (unpackAnswerLeafCode level offset) x y (13 * N + 22) ∧
      y.regs 26 = x.regs 26 ∧ y.regs 27 = x.regs 27 ∧ y.regs 31 = x.regs 31 ∧
      y.regs 29 = x.regs 29 + N ∧ y.regs 30 = x.regs 30 + (pack W answer).length ∧
      y.mem (x.regs 31 + offset) = x.regs 29 ∧ BitsAt (x.regs 29) y.mem answer ∧
      ∀ a < x.regs 29, a ≠ x.regs 31 + offset → y.mem a = x.mem a := by
  have hPackLen : (pack W answer).length = packedWordCount W N := length_pack hW _
  obtain ⟨u, hu, hu0, hu1, hu2, huMem, huFrame⟩ := loadAnswerLeaf_execWithin
    (level := level) (hFit.of_le (by omega)) hLen (hFit.of_le (by omega))
  obtain ⟨v, hv, hvP, hvFrame⟩ := ExecWithin.rename_post unpackLeafBank_injective (x := u)
    (Q := fun v => v.regs 2 = N ∧ BitsAt (x.regs 29) v.mem answer ∧
      ∀ a < x.regs 29, v.mem a = x.mem a) (by
      obtain ⟨v, hv, _, _, hv2, hvBits, hvFrame⟩ := unpackCode_execWithin answer
        (u.comap unpackLeafBank) hW hu2
        (by change Fits W (u.regs 1 + N); rwa [hu1])
        (by change u.regs 0 + (pack W answer).length ≤ u.regs 1; rwa [hu0, hu1])
        (by change Block.HoldsList (u.regs 0) (pack W answer) u.mem; rwa [hu0, huMem])
      exact ⟨v, hv, hv2, hu1 ▸ hvBits, fun a ha =>
        (hvFrame a (Or.inl (by change a < u.regs 1; rwa [hu1]))).trans (congrFun huMem a)⟩)
  obtain ⟨hv2, hvBits, hvMem⟩ := hvP
  change v.regs 2 = N at hv2
  have hvHigh (i : Fin 36) (hi : 26 ≤ i.val) : v.regs i = x.regs i :=
    (hvFrame i (by
      intro j he
      have h := congrArg Fin.val he
      change j.val = i.val at h
      have := j.isLt
      omega)).trans (huFrame i hi)
  have hv31 := hvHigh 31 (by decide)
  have hv29 := hvHigh 29 (by decide)
  have hv30 := hvHigh 30 (by decide)
  obtain ⟨y, hy, hy26, hy27, hy31, hy29, hy30, hyMem⟩ := finishAnswerLeaf_execWithin
    (offset := offset) hW (by rw [hv31]; exact hFit.of_le (by omega))
    (by rwa [hv29, hv2]) (by rw [hv30, hv2, ← hPackLen]; exact hFit.of_le (by omega))
  rw [hv31, hv29] at hyMem
  exact ⟨y, (hu.seq (hv.seq hy)).mono (by omega),
    hy26.trans (hvHigh 26 (by decide)), hy27.trans (hvHigh 27 (by decide)), hy31.trans hv31,
    by simpa only [hv29, hv2] using hy29, by simpa only [hv30, hv2, ← hPackLen] using hy30,
    by simp only [hyMem, Function.update_self], fun i => by
      rw [hyMem, Function.update_of_ne (by omega)]
      exact hvBits i,
    fun a ha hout => by rw [hyMem, Function.update_of_ne hout]; exact hvMem a ha⟩

end DesignPIR.Lib.TreeClient
