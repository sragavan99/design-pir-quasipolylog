import DesignPIR.Lib.TreeClient.Traversal

namespace DesignPIR.Lib.TreeClient

open Cslib.WordRAM DesignPIR.WordRAM RamKit TreeBuild

/-- The preceding internal row stores the length of a leaf's target. -/
def leafTargetField (level : ℕ) : ℕ := 7 * (level - 1) + 2

private def packLeafBank : Fin 12 → Fin 36 := Fin.castAdd 24

private theorem packLeafBank_injective : packLeafBank.Injective := Fin.castAdd_injective 12 24

private def loadQueryLeaf (level offset : ℕ) : Code Basis.standard 36 :=
  .seq (readTargetPointer offset 0) <|
    .seq (readClientLevel (leafTargetField level) 2) <|
    .op (.copy 1 30)

private def advanceQueryOutput : Code Basis.standard 36 :=
  .seq (packedWordCountCode 24 2 21 22 23) (.op (.bin .add 30 30 24))

/-- Pack one leaf target into the output and advance the packed-word cursor in register 30. -/
def packQueryLeafCode (level offset : ℕ) : Code Basis.standard 36 :=
  .seq (loadQueryLeaf level offset) <|
    .seq (packBitsCode.rename packLeafBank) advanceQueryOutput

private theorem loadQueryLeaf_execWithin {W level offset N base : ℕ} {x : Data 36}
    (hDescFit : Fits W (x.regs 27 + offset))
    (hLevelFit : Fits W (x.regs 26 + leafTargetField level))
    (hPtr : x.mem (x.regs 27 + offset) = base)
    (hLength : x.mem (x.regs 26 + leafTargetField level) = N)
    (_hBase : Fits W base) (_hN : Fits W N) :
    ∃ y, ExecWithin W (loadQueryLeaf level offset) x y 7 ∧
      y.regs 0 = base ∧ y.regs 1 = x.regs 30 ∧ y.regs 2 = N ∧ y.mem = x.mem ∧
      ∀ i, 26 ≤ i.val → y.regs i = x.regs i := by
  apply WP.exists_execWithin
  unfold loadQueryLeaf readTargetPointer readClientLevel
  wram_exec (disch := first | assumption | exact hDescFit.of_le (by omega) |
    exact hLevelFit.of_le (by omega)) [hPtr, hLength]
  wram_simp
  intro i hi
  have h0 : i ≠ 0 := by intro h; subst i; omega
  have h1 : i ≠ 1 := by intro h; subst i; omega
  have h2 : i ≠ 2 := by intro h; subst i; omega
  have h21 : i ≠ 21 := by intro h; subst i; omega
  have h22 : i ≠ 22 := by intro h; subst i; omega
  wram_simp [h0, h1, h2, h21, h22]

private theorem advanceQueryOutput_execWithin {W : ℕ} {x : Data 36}
    (hW : 0 < W) (hN : Fits W (x.regs 2)) (hFit : Fits W (x.regs 30 + packedWordCount W (x.regs 2))) :
    ∃ y, ExecWithin W advanceQueryOutput x y 9 ∧
      y.regs 30 = x.regs 30 + packedWordCount W (x.regs 2) ∧ y.mem = x.mem ∧
      (∀ i, 26 ≤ i.val → i ≠ 30 → y.regs i = x.regs i) := by
  obtain ⟨u, hu, hu24, _, huMem, huFrame⟩ :=
    packed_word_count_code_exec_within (dst := 24) (len := 2) (width := 21) (rem := 22)
      (scratch := 23) (by decide) hW hN
  have huHigh (i : Fin 36) (hi : 26 ≤ i.val) : u.regs i = x.regs i := by
    apply huFrame <;> intro h <;> subst i <;> omega
  have hu30 := huHigh 30 (by decide)
  apply WP.exists_execWithin
  unfold advanceQueryOutput
  apply WP.seq
  apply WP.of_execWithin hu
  wram_exec [hu24, hu30, hFit]
  wram_simp [huMem, huHigh]
  intro i hi hne
  wram_simp [hne, huHigh i hi]

/-- The packed words of a leaf write exactly its output block and preserve all other memory. -/
theorem packQueryLeafCode_execWithin {W N level offset : ℕ} (target : Bits N) (x : Data 36)
    (hW : 0 < W) (hMeta : x.regs 26 + leafTargetField level < x.regs 29)
    (hDesc : x.regs 27 + offset < x.regs 29) (hDst : x.regs 29 ≤ x.regs 30)
    (hLen : x.mem (x.regs 26 + leafTargetField level) = N)
    (hTarget : TargetAt (x.regs 27 + offset) 0 (x.regs 29) x.mem target)
    (hFit : Fits W (x.regs 30 + (pack W target).length)) :
    ∃ y, ExecWithin W (packQueryLeafCode level offset) x y (21 * N + 32) ∧
      y.regs 26 = x.regs 26 ∧ y.regs 27 = x.regs 27 ∧ y.regs 29 = x.regs 29 ∧
      y.regs 30 = x.regs 30 + (pack W target).length ∧
      Block.HoldsList (x.regs 30) (pack W target) y.mem ∧
      ∀ a, Outside (x.regs 30) (pack W target).length a → y.mem a = x.mem a := by
  obtain ⟨base, hPtr, _, hBase, hBits⟩ := hTarget
  have hN : Fits W N := hFit.of_le (by omega)
  have hWords : (pack W target).length = packedWordCount W N := length_pack hW _
  obtain ⟨u, hu, hu0, hu1, hu2, huMem, huFrame⟩ :=
    loadQueryLeaf_execWithin (level := level) (offset := offset)
      (hFit.of_le (by omega)) (hFit.of_le (by omega)) hPtr hLen (hFit.of_le (by omega)) hN
  obtain ⟨v, hv, hvP, hvFrame⟩ := ExecWithin.rename_post packLeafBank_injective (x := u)
    (Q := fun v => v.regs 2 = N ∧ Block.HoldsList (x.regs 30) (pack W target) v.mem ∧
      ∀ a, Outside (x.regs 30) (pack W target).length a → v.mem a = x.mem a) (by
      obtain ⟨v, hv, _, _, hv2, hvBits, hvMem⟩ :=
        packBitsCode_execWithin target (u.comap packLeafBank) hW hu2
          (by change Fits W (u.regs 0 + N); rw [hu0]; exact hFit.of_le (by omega))
          (by change Fits W (u.regs 1 + packedWordCount W N); rwa [hu1, ← hWords])
          (Or.inl (by change u.regs 0 + N ≤ u.regs 1; omega))
          (by change BitsAt (u.regs 0) u.mem target; rwa [hu0, huMem])
      exact ⟨v, hv, hv2, hu1 ▸ hvBits, fun a ha =>
        (hvMem a (by change Outside (u.regs 1) (packedWordCount W N) a; rwa [hu1, ← hWords])).trans
          (congrFun huMem a)⟩)
  obtain ⟨hv2, hvPack, hvMem⟩ := hvP
  change v.regs 2 = N at hv2
  have hvHigh (i : Fin 36) (hi : 26 ≤ i.val) : v.regs i = x.regs i :=
    (hvFrame i (by
      intro j he
      have h := congrArg Fin.val he
      change j.val = i.val at h
      have := j.isLt
      omega)).trans (huFrame i hi)
  have hv30 := hvHigh 30 (by decide)
  obtain ⟨y, hy, hy30, hyMem, hyFrame⟩ := advanceQueryOutput_execWithin hW (hv2.symm ▸ hN)
    (by rwa [hv2, hv30, ← hWords])
  rw [hv30, hv2, ← hWords] at hy30
  exact ⟨y, (hu.seq (hv.seq hy)).mono (by omega),
    (hyFrame 26 (by decide) (by decide)).trans (hvHigh 26 (by decide)),
    (hyFrame 27 (by decide) (by decide)).trans (hvHigh 27 (by decide)),
    (hyFrame 29 (by decide) (by decide)).trans (hvHigh 29 (by decide)), hy30,
    hyMem.symm ▸ hvPack, fun a ha => (congrFun hyMem a).trans (hvMem a ha)⟩

end DesignPIR.Lib.TreeClient
