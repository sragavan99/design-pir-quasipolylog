import DesignPIR.Lib.RTreeTime.ClientPack
import DesignPIR.Lib.TreeClient.QueryPacking

/-! Bounded packing of the query vectors in leaf order. -/

open private loadQueryLeaf loadQueryLeaf_execWithin advanceQueryOutput advanceQueryOutput_execWithin
  packLeafBank packLeafBank_injective from DesignPIR.Lib.TreeClient.QueryLeaf

open private packed_bin_state from DesignPIR.Lib.RTreeTime.ClientPack

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit TreeBuild TreeClient

/-- An indexed memory access built from a constant offset, addition and a final instruction. -/
theorem client_indexed_access_bound {W L k offset : ℕ} {base : Fin 36} {x y : Data 36}
    {tail : Code Basis.standard 36} (hBase : base ≠ 21)
    (h : Exec W (.seq (.op (.const 21 offset)) (.seq (.op (.bin .add 22 base 21)) tail)) x y k)
    (hAddr : x.regs base + offset < L)
    (hTail : ∀ {a b : Data 36} {m : ℕ}, Exec W tail a b m → a.regs 22 < L →
      ExecBoundedExact W L tail a b m) :
    ExecBoundedExact W L (.seq (.op (.const 21 offset)) (.seq (.op (.bin .add 22 base 21)) tail)) x y k := by
  cases h with
  | seq hConst h =>
    cases h with
    | @seq _ _ _ beforeTail _ _ _ hAdd hRest =>
      have hConstState {a b : Data 36} {steps : ℕ}
          (h : Exec W (.op (.const (B := Basis.standard) 21 offset)) a b steps) :
          b = a.set 21 offset := by
        cases h with
        | op h => exact (Data.put_eq_some.mp h).2.symm
      have hTailAddr : beforeTail.regs 22 < L := by
        rw [packed_bin_state hAdd, hConstState hConst, BinOp.eval, Data.set_regs_self, Data.set_regs_of_ne hBase,
          Data.set_regs_self]
        exact hAddr
      exact .seq (.of_exec_regOnly trivial hConst) <|
        .seq (.of_exec_regOnly trivial hAdd) (hTail hRest hTailAddr)

theorem client_read_level_bound {W L k off : ℕ} {x y : Data 36} {out : Fin 36}
    (h : Exec W (readClientLevel off out) x y k) (hAddr : x.regs 26 + off < L) :
    ExecBoundedExact W L (readClientLevel off out) x y k := by
  apply client_indexed_access_bound (by decide) h hAddr
  intro a b m h hAddr
  cases h with
  | op h => exact .op hAddr h

theorem client_read_pointer_bound {W L k off : ℕ} {x y : Data 36} {out : Fin 36}
    (h : Exec W (readTargetPointer off out) x y k) (hAddr : x.regs 27 + off < L) :
    ExecBoundedExact W L (readTargetPointer off out) x y k := by
  apply client_indexed_access_bound (by decide) h hAddr
  intro a b m h hAddr
  cases h with
  | op h => exact .op hAddr h

private theorem load_query_leaf_bound {W L k level off : ℕ} {x y : Data 36}
    (h : Exec W (loadQueryLeaf level off) x y k)
    (hMeta : x.regs 26 + leafTargetField level < L) (hDesc : x.regs 27 + off < L) :
    ExecBoundedExact W L (loadQueryLeaf level off) x y k := by
  unfold loadQueryLeaf at h ⊢
  cases h with
  | seq hPointer h =>
    cases h with
    | seq hLevel hCopy =>
      exact .seq (client_read_pointer_bound hPointer hDesc) <|
        .seq (client_read_level_bound hLevel (by
          rwa [hPointer.regs_eq (show (readTargetPointer off 0).Preserves 26 by
            simp only [readTargetPointer, Code.Preserves, Op.dest]; decide)]))
          (.of_exec_regOnly trivial hCopy)

/-- The packed words of a leaf write exactly its output block and preserve all other memory. -/
theorem pack_query_leaf_execBounded {W L N level offset : ℕ} (target : Bits N) (x : Data 36)
    (hW : 0 < W) (hMeta : x.regs 26 + leafTargetField level < x.regs 29)
    (hDesc : x.regs 27 + offset < x.regs 29) (hDst : x.regs 29 ≤ x.regs 30)
    (hLen : x.mem (x.regs 26 + leafTargetField level) = N)
    (hTarget : TargetAt (x.regs 27 + offset) 0 (x.regs 29) x.mem target)
    (hFit : Fits W (x.regs 30 + (pack W target).length))
    (hBelow : x.regs 30 + (pack W target).length ≤ L) :
    ∃ y, ExecBounded W L (packQueryLeafCode level offset) x y (21 * N + 32) ∧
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
  have huBound : ExecBounded W L (loadQueryLeaf level offset) x u 7 := by
    obtain ⟨steps, ht, he⟩ := hu
    exact ⟨steps, ht, load_query_leaf_bound he (by omega) (by omega)⟩
  obtain ⟨v, hv, hvP, hvFrame⟩ := TreeMain.execBounded_rename_post packLeafBank_injective (x := u)
    (Q := fun v => v.regs 2 = N ∧ Block.HoldsList (x.regs 30) (pack W target) v.mem ∧
      ∀ a, Outside (x.regs 30) (pack W target).length a → v.mem a = x.mem a) (by
      obtain ⟨v, hv, _, _, hv2, hvBits, hvMem⟩ :=
        pack_bits_execBounded target (u.comap packLeafBank) hW hu2
          (by change Fits W (u.regs 0 + N); rw [hu0]; exact hFit.of_le (by omega))
          (by change Fits W (u.regs 1 + packedWordCount W N); rwa [hu1, ← hWords])
          (by change u.regs 0 + N ≤ L; rw [hu0]; omega)
          (by change u.regs 1 + packedWordCount W N ≤ L; rwa [hu1, ← hWords])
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
  have hyBound : ExecBounded W L advanceQueryOutput v y 9 :=
    ExecBounded.of_execWithin_regOnly (by decide) hy
  exact ⟨y, (huBound.seq (hv.seq hyBound)).mono (by omega),
    (hyFrame 26 (by decide) (by decide)).trans (hvHigh 26 (by decide)),
    (hyFrame 27 (by decide) (by decide)).trans (hvHigh 27 (by decide)),
    (hyFrame 29 (by decide) (by decide)).trans (hvHigh 29 (by decide)), hy30,
    hyMem.symm ▸ hvPack, fun a ha => (congrFun hyMem a).trans (hvMem a ha)⟩

set_option maxHeartbeats 1000000 in
/-- Leaf packing returns the exact ordered words and preserves the pointers and target vectors. -/
theorem pack_tree_query_execBounded {W L J jStar level offset floor : ℕ} (T : ServerTree)
    (target : Bits (targetLength J jStar level)) (seed : Bits (seedLength J jStar T level))
    (x : Data 36) (hW : 0 < W)
    (hDesc : x.regs 27 + (offset + descriptorCount T) ≤ x.regs 29) (hDst : x.regs 29 ≤ x.regs 30)
    (hLevels : LeafTargetLengthsAt J jStar T level (x.regs 26) (x.regs 29) x.mem)
    (hTree : TargetSubtreeAt J jStar T level (x.regs 27 + offset) floor (x.regs 29)
      x.mem target seed)
    (hFit : Fits W (x.regs 30 + (packedTreeQuery W J jStar T level target seed).length))
    (hBelow : x.regs 30 + (packedTreeQuery W J jStar T level target seed).length ≤ L) :
    ∃ y, ExecBounded W L (packTreeQueryCode T level offset) x y (packTreeQueryTime J jStar T level) ∧
      y.regs 26 = x.regs 26 ∧ y.regs 27 = x.regs 27 ∧ y.regs 29 = x.regs 29 ∧
      y.regs 30 = x.regs 30 + (packedTreeQuery W J jStar T level target seed).length ∧
      Block.HoldsList (x.regs 30) (packedTreeQuery W J jStar T level target seed) y.mem ∧
      ∀ a, Outside (x.regs 30) (packedTreeQuery W J jStar T level target seed).length a →
        y.mem a = x.mem a := by
  induction T generalizing level offset x with
  | nil =>
    obtain ⟨base, hPtr, _, hBase, hBits⟩ := hTree
    have hDesc' : x.regs 27 + offset < x.regs 29 := by simp only [descriptorCount] at hDesc; omega
    exact pack_query_leaf_execBounded target x hW hLevels.1 hDesc' hDst hLevels.2
      ⟨base, hPtr, Nat.zero_le _, hBase, hBits⟩ hFit hBelow
  | node label left right ihL ihR =>
    cases label
    let split := splitTargetSeed left right seed
    let Lw := packedTreeQuery W J jStar left (level + 1) split.1 split.2.1
    let R := packedTreeQuery W J jStar right (level + 1) (rightTarget target split.1) split.2.2
    let DL := offset + 1
    let DR := DL + descriptorCount left
    have hDesc' : x.regs 27 + (DR + descriptorCount right) ≤ x.regs 29 := by
      simpa only [DL, DR, descriptorCount, Nat.add_assoc] using hDesc
    change Fits W (x.regs 30 + (Lw ++ R).length) at hFit
    change x.regs 30 + (Lw ++ R).length ≤ L at hBelow
    rw [List.length_append] at hFit hBelow
    rw [TargetSubtreeAt] at hTree
    obtain ⟨u, hu, hu26, hu27, hu29, hu30, huList, huMem⟩ := ihL
      (level := level + 1) (offset := DL) split.1 split.2.1 x (by omega) hDst hLevels.1
      (by simpa only [DL, Nat.add_assoc] using hTree.2.1)
      (by change Fits W (x.regs 30 + Lw.length); exact hFit.of_le (by omega))
      (by change x.regs 30 + Lw.length ≤ L; omega)
    change u.regs 30 = x.regs 30 + Lw.length at hu30
    have huBelow (a : ℕ) (ha : a < x.regs 29) : u.mem a = x.mem a :=
      huMem a (Or.inl (by omega))
    have huLevels : LeafTargetLengthsAt J jStar right (level + 1) (u.regs 26) (u.regs 29) u.mem := by
      rw [hu26, hu29]
      exact hLevels.2.of_frame huBelow
    have huTree : TargetSubtreeAt J jStar right (level + 1) (u.regs 27 + DR) floor (u.regs 29)
        u.mem (rightTarget target split.1) split.2.2 := by
      rw [hu27, hu29]
      have hRight : TargetSubtreeAt J jStar right (level + 1) (x.regs 27 + DR) floor
          (x.regs 29) x.mem (rightTarget target split.1) split.2.2 := by
        simpa only [DR, DL, Nat.add_assoc] using hTree.2.2
      exact hRight.mono le_rfl (fun a ha hb => huBelow a (by omega)) (fun a _ ha => huBelow a ha)
    obtain ⟨y, hy, hy26, hy27, hy29, hy30, hyList, hyMem⟩ := ihR
      (level := level + 1) (offset := DR) (rightTarget target split.1) split.2.2 u
      (by rw [hu27, hu29]; exact hDesc') (by omega) huLevels huTree
      (by change Fits W (u.regs 30 + R.length); simpa only [hu30, Nat.add_assoc] using hFit)
      (by change u.regs 30 + R.length ≤ L; omega)
    change y.regs 30 = u.regs 30 + R.length at hy30
    change Block.HoldsList (u.regs 30) R y.mem at hyList
    change Block.HoldsList (x.regs 30) Lw u.mem at huList
    change ∀ a, Outside (x.regs 30) Lw.length a → u.mem a = x.mem a at huMem
    change ∀ a, Outside (u.regs 30) R.length a → y.mem a = u.mem a at hyMem
    have hFirst : Block.HoldsList (x.regs 30) Lw y.mem :=
      huList.frame fun a _ ha => hyMem a (Or.inl (by omega))
    refine ⟨y, hu.seq hy, hy26.trans hu26, hy27.trans hu27, hy29.trans hu29, ?_, ?_, ?_⟩
    · change y.regs 30 = x.regs 30 + (Lw ++ R).length
      rw [List.length_append]
      omega
    · change Block.HoldsList (x.regs 30) (Lw ++ R) y.mem
      exact hFirst.append (hu30 ▸ hyList)
    · intro a ha
      change Outside (x.regs 30) (Lw ++ R).length a at ha
      unfold Outside at ha
      rw [List.length_append] at ha
      exact (hyMem a (ha.imp (by omega) (by omega))).trans (huMem a (ha.imp id (by omega)))

end DesignPIR.Lib.RTreeTime
