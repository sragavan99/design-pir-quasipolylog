import DesignPIR.Lib.TreeClient.QueryLeaf
import DesignPIR.Lib.TreeBuild.ClientProof

namespace DesignPIR.Lib.TreeClient

open Cslib.WordRAM DesignPIR.WordRAM RamKit TreeBuild

/-- All the terminal target lengths appear in preceding internal rows. -/
def LeafTargetLengthsAt (J jStar : ℕ) : ServerTree → ℕ → ℕ → ℕ → (ℕ → ℕ) → Prop
  | .nil, level, table, limit, mem =>
    table + leafTargetField level < limit ∧
      mem (table + leafTargetField level) = targetLength J jStar level
  | .node _ left right, level, table, limit, mem =>
    LeafTargetLengthsAt J jStar left (level + 1) table limit mem ∧
      LeafTargetLengthsAt J jStar right (level + 1) table limit mem

theorem LeafTargetLengthsAt.of_levels {J jStar first last level table limit : ℕ}
    {T : ServerTree} {mem : ℕ → ℕ}
    (hLevels : ClientLevelsAt J jStar first last table mem)
    (hTable : table + 7 * last ≤ limit) (hFirst : first < level ∨ first = level ∧ T ≠ .nil)
    (hLast : level + T.height ≤ last) :
    LeafTargetLengthsAt J jStar T level table limit mem := by
  induction T generalizing level with
  | nil =>
    have h : first < level := by simpa using hFirst
    have hPrev : level - 1 + 1 = level := by omega
    have hRead := hLevels (level - 1) (by omega) (by omega) 2
    change mem (table + 7 * (level - 1) + 2) = targetLength J jStar (level - 1 + 1) at hRead
    rw [hPrev] at hRead
    exact ⟨by unfold leafTargetField; omega, by simpa only [leafTargetField, Nat.add_assoc] using hRead⟩
  | node label left right ihL ihR =>
    have hl := le_max_left left.height right.height
    have hr := le_max_right left.height right.height
    simp only [BinaryTree.height] at hLast
    exact ⟨ihL (Or.inl (by omega)) (by omega), ihR (Or.inl (by omega)) (by omega)⟩

theorem LeafTargetLengthsAt.of_frame {J jStar level table limit : ℕ} {T : ServerTree} {mem mem' : ℕ → ℕ}
    (h : LeafTargetLengthsAt J jStar T level table limit mem)
    (hFrame : ∀ a < limit, mem' a = mem a) : LeafTargetLengthsAt J jStar T level table limit mem' := by
  induction T generalizing level with
  | nil =>
    exact ⟨h.1, (hFrame _ h.1).trans h.2⟩
  | node label left right ihL ihR =>
    exact ⟨ihL h.1, ihR h.2⟩

/-- The client query words, concatenating the separately packed terminal targets. -/
noncomputable def packedTreeQuery (W J jStar : ℕ) : (T : ServerTree) → (level : ℕ) →
    Bits (targetLength J jStar level) → Bits (seedLength J jStar T level) → List ℕ
  | .nil, _, target, _ => pack W target
  | .node () left right, level, target, seed =>
    let split := splitTargetSeed left right seed
    packedTreeQuery W J jStar left (level + 1) split.1 split.2.1 ++
      packedTreeQuery W J jStar right (level + 1) (rightTarget target split.1) split.2.2

/-- Pack the leaves in order into consecutive blocks. -/
def packTreeQueryCode : ServerTree → ℕ → ℕ → Code Basis.standard 36
  | .nil, level, offset => packQueryLeafCode level offset
  | .node _ left right, level, offset =>
    .seq (packTreeQueryCode left (level + 1) (offset + 1))
      (packTreeQueryCode right (level + 1) (offset + 1 + descriptorCount left))

def packTreeQueryTime (J jStar : ℕ) : ServerTree → ℕ → ℕ
  | .nil, level => 21 * targetLength J jStar level + 32
  | .node _ left right, level =>
    packTreeQueryTime J jStar left (level + 1) + packTreeQueryTime J jStar right (level + 1)

set_option maxHeartbeats 1000000 in
/-- Leaf packing returns the exact ordered words and preserves the pointers and target vectors. -/
theorem packTreeQueryCode_execWithin {W J jStar level offset floor : ℕ} (T : ServerTree)
    (target : Bits (targetLength J jStar level)) (seed : Bits (seedLength J jStar T level))
    (x : Data 36) (hW : 0 < W)
    (hDesc : x.regs 27 + (offset + descriptorCount T) ≤ x.regs 29) (hDst : x.regs 29 ≤ x.regs 30)
    (hLevels : LeafTargetLengthsAt J jStar T level (x.regs 26) (x.regs 29) x.mem)
    (hTree : TargetSubtreeAt J jStar T level (x.regs 27 + offset) floor (x.regs 29)
      x.mem target seed)
    (hFit : Fits W (x.regs 30 + (packedTreeQuery W J jStar T level target seed).length)) :
    ∃ y, ExecWithin W (packTreeQueryCode T level offset) x y (packTreeQueryTime J jStar T level) ∧
      y.regs 26 = x.regs 26 ∧ y.regs 27 = x.regs 27 ∧ y.regs 29 = x.regs 29 ∧
      y.regs 30 = x.regs 30 + (packedTreeQuery W J jStar T level target seed).length ∧
      Block.HoldsList (x.regs 30) (packedTreeQuery W J jStar T level target seed) y.mem ∧
      ∀ a, Outside (x.regs 30) (packedTreeQuery W J jStar T level target seed).length a →
        y.mem a = x.mem a := by
  induction T generalizing level offset x with
  | nil =>
    obtain ⟨base, hPtr, _, hBase, hBits⟩ := hTree
    have hDesc' : x.regs 27 + offset < x.regs 29 := by simp only [descriptorCount] at hDesc; omega
    exact packQueryLeafCode_execWithin target x hW hLevels.1 hDesc' hDst hLevels.2
      ⟨base, hPtr, Nat.zero_le _, hBase, hBits⟩ hFit
  | node label left right ihL ihR =>
    cases label
    let split := splitTargetSeed left right seed
    let L := packedTreeQuery W J jStar left (level + 1) split.1 split.2.1
    let R := packedTreeQuery W J jStar right (level + 1) (rightTarget target split.1) split.2.2
    let DL := offset + 1
    let DR := DL + descriptorCount left
    have hDesc' : x.regs 27 + (DR + descriptorCount right) ≤ x.regs 29 := by
      simpa only [DL, DR, descriptorCount, Nat.add_assoc] using hDesc
    change Fits W (x.regs 30 + (L ++ R).length) at hFit
    rw [List.length_append] at hFit
    rw [TargetSubtreeAt] at hTree
    obtain ⟨u, hu, hu26, hu27, hu29, hu30, huList, huMem⟩ := ihL
      (level := level + 1) (offset := DL) split.1 split.2.1 x (by omega) hDst hLevels.1
      (by simpa only [DL, Nat.add_assoc] using hTree.2.1)
      (by change Fits W (x.regs 30 + L.length); exact hFit.of_le (by omega))
    change u.regs 30 = x.regs 30 + L.length at hu30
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
    change y.regs 30 = u.regs 30 + R.length at hy30
    change Block.HoldsList (u.regs 30) R y.mem at hyList
    change Block.HoldsList (x.regs 30) L u.mem at huList
    change ∀ a, Outside (x.regs 30) L.length a → u.mem a = x.mem a at huMem
    change ∀ a, Outside (u.regs 30) R.length a → y.mem a = u.mem a at hyMem
    have hFirst : Block.HoldsList (x.regs 30) L y.mem :=
      huList.frame fun a _ ha => hyMem a (Or.inl (by omega))
    refine ⟨y, hu.seq hy, hy26.trans hu26, hy27.trans hu27, hy29.trans hu29, ?_, ?_, ?_⟩
    · change y.regs 30 = x.regs 30 + (L ++ R).length
      rw [List.length_append]
      omega
    · change Block.HoldsList (x.regs 30) (L ++ R) y.mem
      exact hFirst.append (hu30 ▸ hyList)
    · intro a ha
      change Outside (x.regs 30) (L ++ R).length a at ha
      unfold Outside at ha
      rw [List.length_append] at ha
      exact (hyMem a (ha.imp (by omega) (by omega))).trans (huMem a (ha.imp id (by omega)))

/-- Pack a finite bit list using the word layout of the client interface. -/
def packBitList (W : ℕ) (xs : List F2) : List ℕ :=
  pack W (fun i : Fin xs.length => xs[i.val])

@[simp]
theorem packBitList_ofFn (W N : ℕ) (xs : Bits N) :
    packBitList W (List.ofFn xs) = pack W xs := by
  apply List.ext_getElem?
  intro k
  simp [packBitList, pack]

theorem flatMap_finRange_eq_flatten_ofFn {α : Type} {s : ℕ} (f : Fin s → List α) :
    (List.finRange s).flatMap f = (List.ofFn f).flatten := by
  rw [List.ofFn_eq_map, List.flatMap_def]

/-- The packing traversal agrees with the exact encoded client query. -/
theorem packedTreeQuery_eq_encoded (W J jStar : ℕ) (T : ServerTree) (level : ℕ)
    (target : Bits (targetLength J jStar level)) (seed : Bits (seedLength J jStar T level)) :
    packedTreeQuery W J jStar T level target seed =
      (List.ofFn fun b => packBitList W
        (encodedQuery J jStar T level (List.ofFn target) (List.ofFn seed) b)).flatten := by
  induction T generalizing level with
  | nil => simp [packedTreeQuery, encodedQuery]
  | node label left right ihL ihR =>
    cases label
    let split := splitTargetSeed left right seed
    let inputs := childInputs J jStar level left (List.ofFn target) (List.ofFn seed)
    obtain ⟨hL, hR, hSL, hSR⟩ := childInputs_ofFn J jStar level left right target seed
    change inputs.leftTarget = List.ofFn split.1 at hL
    change inputs.rightTarget = List.ofFn (rightTarget target split.1) at hR
    change inputs.leftSeed = List.ofFn split.2.1 at hSL
    change inputs.rightSeed = List.ofFn split.2.2 at hSR
    have hEq (b : Fin (left.numLeaves + right.numLeaves)) :
        packBitList W (encodedQuery J jStar (.node () left right) level (List.ofFn target) (List.ofFn seed) b) =
          Fin.append
            (fun i => packBitList W (encodedQuery J jStar left (level + 1)
              (List.ofFn split.1) (List.ofFn split.2.1) i))
            (fun i => packBitList W (encodedQuery J jStar right (level + 1)
              (List.ofFn (rightTarget target split.1)) (List.ofFn split.2.2) i)) b := by
      change packBitList W (Fin.addCases
        (encodedQuery J jStar left (level + 1) inputs.leftTarget inputs.leftSeed)
        (encodedQuery J jStar right (level + 1) inputs.rightTarget inputs.rightSeed) b) = _
      induction b using Fin.addCases with
      | left b => rw [Fin.addCases_left, Fin.append_left, hL, hSL]
      | right b => rw [Fin.addCases_right, Fin.append_right, hR, hSR]
    simp only [packedTreeQuery]
    erw [show (fun b => packBitList W
      (encodedQuery J jStar (.node () left right) level (List.ofFn target) (List.ofFn seed) b)) = _
      from funext hEq, List.ofFn_fin_append, List.flatten_append]
    exact congrArg₂ (· ++ ·) (ihL (level + 1) split.1 split.2.1)
      (ihR (level + 1) (rightTarget target split.1) split.2.2)

end DesignPIR.Lib.TreeClient
