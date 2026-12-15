import DesignPIR.Lib.TreeServers.StoredLength
import DesignPIR.Lib.TreeMain.BoundedCalls
import DesignPIR.Lib.RTreeTime.LeafAddress
import DesignPIR.Lib.TreeServers.LengthBounds

/-! Compute the actual total and prefix leaf storage without reading any of the stored string. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM TreeServers

private def storedLengthThroughCode (jStar : ℕ) : ℕ → Code Basis.standard 8
  | 0 => storedLengthCode jStar 0
  | level + 1 => .seq (storedLengthThroughCode jStar level) (storedLengthCode jStar (level + 1))

private theorem stored_length_regOnly (jStar level : ℕ) :
    IsRegOnlyCode (storedLengthCode jStar level) := by
  unfold storedLengthCode
  repeat' constructor

private theorem stored_length_through_execBounded {W B J jStar level : ℕ} {x : Data 8}
    (hJ : x.regs 0 = J) (h0 : x.regs 1 = 0)
    (hJfit : Fits W J) (hStage : (level + 1) * jStar ≤ J)
    (hFits : ∀ k ≤ level, Fits W (2 ^ storageBits J jStar k)) :
    ∃ y, ExecBounded W B (storedLengthThroughCode jStar level) x y (11 * (level + 1)) ∧
      y.regs 0 = J ∧ y.regs 1 = componentBits J jStar (level + 1) ∧
      y.regs 2 = 2 ^ storageBits J jStar level ∧ y.mem = x.mem := by
  induction level with
  | zero =>
    obtain ⟨y, hy, hregs⟩ := stored_length_code_exec (jStar := jStar) (level := 0) hJ h0 hStage hJfit (hFits 0 le_rfl)
    exact ⟨y, ExecBounded.of_execWithin_regOnly (stored_length_regOnly ..) hy.within, hregs⟩
  | succ level ih =>
    obtain ⟨y, hy, hyJ, hyC, _, hyMem⟩ := ih
      ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hStage)
      (fun i hi => hFits i (hi.trans (Nat.le_succ _)))
    obtain ⟨z, hz, hzJ, hzC, hzLen, hzMem⟩ :=
      stored_length_code_exec hyJ hyC hStage hJfit (hFits (level + 1) le_rfl)
    refine ⟨z, ?_, hzJ, hzC, hzLen, hzMem.trans hyMem⟩
    exact (hy.seq (ExecBounded.of_execWithin_regOnly (stored_length_regOnly ..) hz.within)).mono
      (by omega)

private def storageLengthBank : Fin 8 → Fin 10 := Fin.castAdd 2

private def addLeafLengthCode (jStar level : ℕ) (before : Bool) : Code Basis.standard 10 :=
  .seq (.op (.const 1 0)) <|
  .seq ((storedLengthThroughCode jStar level).rename storageLengthBank) <|
  let addTotal : Code Basis.standard 10 := .op (.bin .add 8 8 2)
  if before then .seq addTotal (.op (.bin .add 9 9 2)) else addTotal

private theorem add_leaf_length_execBounded {W B J jStar level total prior : ℕ} {x : Data 10}
    (before : Bool) (hJ : x.regs 0 = J) (hTot : x.regs 8 = total) (hPre : x.regs 9 = prior)
    (hJfit : Fits W J) (hStage : (level + 1) * jStar ≤ J)
    (hFits : ∀ k ≤ level, Fits W (2 ^ storageBits J jStar k))
    (hTotal : Fits W (total + 2 ^ storageBits J jStar level))
    (hPrefix : Fits W (prior + if before then 2 ^ storageBits J jStar level else 0)) :
    ∃ y, ExecBounded W B (addLeafLengthCode jStar level before) x y (11 * (level + 1) + 3) ∧
      y.regs 0 = J ∧ y.regs 8 = total + 2 ^ storageBits J jStar level ∧
      y.regs 9 = prior + (if before then 2 ^ storageBits J jStar level else 0) ∧ y.mem = x.mem := by
  let x₁ := x.set 1 0
  have hx₁ : ExecBounded (B := Basis.standard) W B (.op (.const 1 0)) x x₁ 1 :=
    ExecBounded.const (fits_zero W)
  obtain ⟨a, ha, ⟨haJ, haLen, haMem⟩, haFrame⟩ :=
    TreeMain.execBounded_rename_post (x := x₁) (Fin.castAdd_injective 8 2)
      (Q := fun z : Data 8 => z.regs 0 = J ∧ z.regs 2 = 2 ^ storageBits J jStar level ∧ z.mem = x.mem)
      (by
        obtain ⟨y, hy, hyJ, _, hyLen, hyMem⟩ :=
          stored_length_through_execBounded (B := B) (x := x₁.comap storageLengthBank)
            (show x₁.regs 0 = J from hJ) rfl hJfit hStage hFits
        exact ⟨y, hy, hyJ, hyLen, hyMem⟩)
  change a.regs 0 = J at haJ
  change a.regs 2 = 2 ^ storageBits J jStar level at haLen
  have haTot : a.regs 8 = total := (haFrame 8 (by decide)).trans hTot
  have haPre : a.regs 9 = prior := (haFrame 9 (by decide)).trans hPre
  let b := a.set 8 (total + 2 ^ storageBits J jStar level)
  have hb : ExecBounded (B := Basis.standard) W B (.op (.bin .add 8 8 2)) a b 1 := by
    have h : BinOp.add.eval (a.regs 8) (a.regs 2) = total + 2 ^ storageBits J jStar level := by
      simp only [BinOp.eval, haTot, haLen]
    simpa only [b, h] using (ExecBounded.bin (f := .add) (x := a) (d := 8) (i := 8) (j := 2)
      (h.symm ▸ hTotal))
  cases before with
  | false =>
    refine ⟨b, (hx₁.seq (ha.seq hb)).mono (by omega), haJ, rfl, ?_, haMem⟩
    simpa only [b, Data.set_regs_of_ne (by decide : (9 : Fin 10) ≠ 8),
      Bool.false_eq_true, ite_false, Nat.add_zero] using haPre
  | true =>
    let c := b.set 9 (prior + 2 ^ storageBits J jStar level)
    have hc : ExecBounded (B := Basis.standard) W B (.op (.bin .add 9 9 2)) b c 1 := by
      have h : BinOp.add.eval (b.regs 9) (b.regs 2) = prior + 2 ^ storageBits J jStar level := by
        rw [show b.regs 9 = a.regs 9 from Data.set_regs_of_ne (by decide) _,
          show b.regs 2 = a.regs 2 from Data.set_regs_of_ne (by decide) _]
        exact congrArg₂ Nat.add haPre haLen
      have hFit : Fits W (prior + 2 ^ storageBits J jStar level) := hPrefix
      simpa only [c, h] using (ExecBounded.bin (f := .add) (x := b) (d := 9) (i := 9) (j := 2)
        (h.symm ▸ hFit))
    exact ⟨c, (hx₁.seq (ha.seq (hb.seq hc))).mono (by omega), haJ, rfl, rfl, haMem⟩

private def leafLength (J jStar : ℕ) (level : ℕ) : ℕ :=
  2 ^ storageBits J jStar level

private def leafPrefixLength (J jStar : ℕ) (p : ℕ × Bool) : ℕ :=
  if p.2 then leafLength J jStar p.1 else 0

private def addLeafLengthsCode (jStar : ℕ) : List (ℕ × Bool) → Code Basis.standard 10
  | [] => .op (.copy 0 0)
  | (level, before) :: tail => .seq (addLeafLengthCode jStar level before) (addLeafLengthsCode jStar tail)

private def addLeafLengthsTime : List (ℕ × Bool) → ℕ
  | [] => 1
  | (level, _) :: tail => 11 * (level + 1) + 3 + addLeafLengthsTime tail

private theorem add_leaf_lengths_execBounded {W B J jStar total prior : ℕ} {x : Data 10}
    (leaves : List (ℕ × Bool)) (hJ : x.regs 0 = J)
    (hTot : x.regs 8 = total) (hPre : x.regs 9 = prior) (hJfit : Fits W J)
    (hStage : ∀ p ∈ leaves, (p.1 + 1) * jStar ≤ J)
    (hFits : ∀ p ∈ leaves, ∀ k ≤ p.1, Fits W (2 ^ storageBits J jStar k))
    (hTotal : Fits W (total + (leaves.map (fun p => leafLength J jStar p.1)).sum))
    (hPrefix : Fits W (prior + (leaves.map (leafPrefixLength J jStar)).sum)) :
    ∃ y, ExecBounded W B (addLeafLengthsCode jStar leaves) x y (addLeafLengthsTime leaves) ∧
      y.regs 0 = J ∧ y.regs 8 = total + (leaves.map (fun p => leafLength J jStar p.1)).sum ∧
      y.regs 9 = prior + (leaves.map (leafPrefixLength J jStar)).sum ∧ y.mem = x.mem := by
  induction leaves generalizing x total prior with
  | nil =>
    refine ⟨x.set 0 (x.regs 0), ExecBounded.copy, ?_, ?_, ?_, rfl⟩
    · simpa only [Data.set_regs_self] using hJ
    · simpa only [Data.set_regs_of_ne (by decide : (8 : Fin 10) ≠ 0), List.map_nil,
        List.sum_nil, Nat.add_zero] using hTot
    · simpa only [Data.set_regs_of_ne (by decide : (9 : Fin 10) ≠ 0), List.map_nil,
        List.sum_nil, Nat.add_zero] using hPre
  | cons p tail ih =>
    obtain ⟨level, before⟩ := p
    have hTotal' : Fits W (total + leafLength J jStar level) := hTotal.of_le (by
      rw [List.map_cons, List.sum_cons, ← Nat.add_assoc]
      exact Nat.le_add_right _ _)
    have hPrefix' : Fits W (prior + leafPrefixLength J jStar (level, before)) := hPrefix.of_le (by
      rw [List.map_cons, List.sum_cons, ← Nat.add_assoc]
      exact Nat.le_add_right _ _)
    obtain ⟨a, ha, haJ, haTotal, haPrefix, haMem⟩ := add_leaf_length_execBounded (level := level) before
      hJ hTot hPre hJfit (hStage (level, before) (by simp)) (hFits (level, before) (by simp)) hTotal' hPrefix'
    have hTailTotal : Fits W ((total + leafLength J jStar level) +
        (tail.map (fun p => leafLength J jStar p.1)).sum) := by
      simpa only [List.map_cons, List.sum_cons, Nat.add_assoc] using hTotal
    have hTailPrefix : Fits W ((prior + leafPrefixLength J jStar (level, before)) +
        (tail.map (leafPrefixLength J jStar)).sum) := by
      simpa only [List.map_cons, List.sum_cons, Nat.add_assoc] using hPrefix
    obtain ⟨y, hy, hyJ, hyTotal, hyPrefix, hyMem⟩ :=
      ih haJ haTotal haPrefix (fun q hq => hStage q (List.mem_cons_of_mem _ hq))
        (fun q hq => hFits q (List.mem_cons_of_mem _ hq)) hTailTotal hTailPrefix
    refine ⟨y, ha.seq hy, hyJ, ?_, ?_, hyMem.trans haMem⟩
    · simpa only [List.map_cons, List.sum_cons, Nat.add_assoc, leafLength] using hyTotal
    · simpa only [List.map_cons, List.sum_cons, Nat.add_assoc, leafLength, leafPrefixLength, Prod.fst, Prod.snd] using hyPrefix

/-- Given the stage in register zero, compute the combined length and one prefix address.
Each entry specifies a leaf's parent level and whether it precedes the selected server.
Registers 8 and 9 receive the two sums. No memory loads or stores are needed. -/
def onlineLeafOffsetsCode (jStar : ℕ) (leaves : List (ℕ × Bool)) : Code Basis.standard 10 :=
  .seq (.op (.const 8 0)) <| .seq (.op (.const 9 0)) (addLeafLengthsCode jStar leaves)

/-- The setup cost depends only on the fixed server tree, not on the database length. -/
def onlineLeafOffsetsTime (leaves : List (ℕ × Bool)) : ℕ := addLeafLengthsTime leaves + 2

theorem online_leaf_offsets_execBounded {W B J jStar : ℕ} {x : Data 10}
    (leaves : List (ℕ × Bool)) (hJ : x.regs 0 = J) (hJfit : Fits W J)
    (hStage : ∀ p ∈ leaves, (p.1 + 1) * jStar ≤ J)
    (hFits : ∀ p ∈ leaves, ∀ k ≤ p.1, Fits W (2 ^ storageBits J jStar k))
    (hTotal : Fits W ((leaves.map (fun p => leafLength J jStar p.1)).sum))
    (hPrefix : Fits W ((leaves.map (leafPrefixLength J jStar)).sum)) :
    ∃ y, ExecBounded W B (onlineLeafOffsetsCode jStar leaves) x y (onlineLeafOffsetsTime leaves) ∧
      y.regs 0 = J ∧ y.regs 8 = (leaves.map (fun p => leafLength J jStar p.1)).sum ∧
      y.regs 9 = (leaves.map (leafPrefixLength J jStar)).sum ∧ y.mem = x.mem := by
  let x₁ := x.set 8 0
  let x₂ := x₁.set 9 0
  have hx₁ : ExecBounded (B := Basis.standard) W B (.op (.const 8 0)) x x₁ 1 :=
    ExecBounded.const (fits_zero W)
  have hx₂ : ExecBounded (B := Basis.standard) W B (.op (.const 9 0)) x₁ x₂ 1 :=
    ExecBounded.const (fits_zero W)
  obtain ⟨y, hy, hyJ, hyTot, hyPre, hyMem⟩ := add_leaf_lengths_execBounded (x := x₂) (total := 0) (prior := 0) leaves
    (show x₂.regs 0 = J from hJ) rfl rfl hJfit hStage hFits
    (by simpa only [Nat.zero_add] using hTotal) (by simpa only [Nat.zero_add] using hPrefix)
  exact ⟨y, (hx₁.seq (hx₂.seq hy)).mono (by unfold onlineLeafOffsetsTime; omega),
    hyJ, by simpa only [Nat.zero_add] using hyTot, by simpa only [Nat.zero_add] using hyPre, hyMem⟩

open RTimingFacts TreeBuild Finset

/-- Fixed leaf levels and prefix flags in server order. -/
def treeLeafOffsetLevels {t : ℕ} (b : Fin (t + 1)) : List (ℕ × Bool) :=
  List.ofFn fun i : Fin (t + 1) => (treeParentLevel i, decide (i.val < b.val))

private theorem leafOffset_eq_sum_filter {n s : ℕ} (L : LeafTableLayout n s) (b : Fin s) :
    leafOffset L b = ∑ i, if i.val < b.val then L.length i else 0 := by
  let e := Fin.castLEEmb b.isLt.le
  have he : univ.map e = univ.filter (fun i : Fin s => i.val < b.val) := by
    ext i
    simp only [mem_map, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨k, rfl⟩
      exact k.isLt
    · intro hi
      exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
  unfold leafOffset
  rw [← sum_filter, ← he]
  exact (sum_map univ e L.length).symm

/-- The offset routine computes the full packed input's logical bit length and the selected
leaf's offset. The caller supplies the stage and the fitted sizes of the storage levels. -/
theorem tree_leaf_offsets_execBounded {W B n t jStar : ℕ}
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hStar : 1 ≤ jStar)
    (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) (b : Fin (t + 1)) {x : Data 10}
    (hx : x.regs 0 = firstTreeStage n) (hStageFit : Fits W (firstTreeStage n))
    (hFit : ∀ level < (tree t).height, Fits W (2 ^ storageBits (firstTreeStage n) jStar level))
    (hTotal : Fits W (TREE n t jStar hn ht hStar hJ).dlen) :
    ∃ y, ExecBounded W B (onlineLeafOffsetsCode jStar (treeLeafOffsetLevels b)) x y
        (onlineLeafOffsetsTime (treeLeafOffsetLevels b)) ∧
      y.regs 0 = firstTreeStage n ∧ y.regs 8 = (TREE n t jStar hn ht hStar hJ).dlen ∧
      y.regs 9 = leafOffset (treeLayout n t jStar hn ht hStar hJ) b ∧ y.mem = x.mem := by
  let J := firstTreeStage n
  let L := treeLayout n t jStar hn ht hStar hJ
  have hDepth (i : Fin (t + 1)) : treeParentLevel i + 1 ≤ (tree t).height := by
    rw [← tree_leafDepth ht i]
    exact leaf_depth_le_height (tree t) (leaves t i)
  have hLen (i : Fin (t + 1)) : leafLength J jStar (treeParentLevel i) = L.length i := by
    change 2 ^ storageBits J jStar (treeParentLevel i) = (treeLegacy n t jStar hn ht hStar hJ).dlen i
    rw [treeLegacy_storageLength, timingTreeLeafStorage, stored_length_eq_two_pow]
  have hSum : ((treeLeafOffsetLevels b).map (fun p => leafLength J jStar p.1)).sum =
      (TREE n t jStar hn ht hStar hJ).dlen := by
    rw [treeLeafOffsetLevels, List.map_ofFn, List.sum_ofFn]
    change (∑ i : Fin (t + 1), leafLength J jStar (treeParentLevel i)) = ∑ i, L.length i
    exact sum_congr rfl fun i _ => hLen i
  have hPre : ((treeLeafOffsetLevels b).map (leafPrefixLength J jStar)).sum = leafOffset L b := by
    rw [treeLeafOffsetLevels, List.map_ofFn, List.sum_ofFn, leafOffset_eq_sum_filter]
    apply sum_congr rfl
    intro i _
    simp only [Function.comp_apply, leafPrefixLength, decide_eq_true_eq, hLen]
  have hStage (p : ℕ × Bool) (hp : p ∈ treeLeafOffsetLevels b) : (p.1 + 1) * jStar ≤ J := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact (Nat.mul_le_mul_right _ ((hDepth i).trans (tree_height_le t))).trans hJ.le
  have hStored (p : ℕ × Bool) (hp : p ∈ treeLeafOffsetLevels b) (k : ℕ) (hk : k ≤ p.1) :
      Fits W (2 ^ storageBits J jStar k) := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact hFit k (by have := hDepth i; dsimp only at hk; omega)
  have hPreFit : Fits W (leafOffset L b) :=
    hTotal.of_le ((Nat.le_add_right ..).trans (leaf_offset_add_length_le L b))
  obtain ⟨y, hy, hyJ, hyTotal, hyPre, hyMem⟩ :=
    online_leaf_offsets_execBounded (jStar := jStar) (treeLeafOffsetLevels b) hx hStageFit hStage hStored
      (hSum.symm ▸ hTotal) (hPre.symm ▸ hPreFit)
  exact ⟨y, hy, hyJ, hyTotal.trans hSum, hyPre.trans hPre, hyMem⟩

end DesignPIR.Lib.RTreeTime
