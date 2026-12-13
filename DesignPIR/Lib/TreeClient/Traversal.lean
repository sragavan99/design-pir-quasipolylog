import DesignPIR.Lib.TreeClient.TraversalNode
import DesignPIR.Lib.TreeBuild.ClientSetup

namespace DesignPIR.Lib.TreeClient

open Cslib.WordRAM TreeBuild

/-- One node's pointer and coordinate vector, with its data held between the two bounds. -/
def TargetAt {N : ℕ} (desc floor frontier : ℕ) (mem : ℕ → ℕ) (target : Bits N) : Prop :=
  ∃ base, mem desc = base ∧ floor ≤ base ∧ base + N ≤ frontier ∧ BitsAt base mem target

theorem TargetAt.mono {N desc floor frontier frontier' : ℕ} {mem mem' : ℕ → ℕ}
    {target : Bits N} (h : TargetAt desc floor frontier mem target) (hFront : frontier ≤ frontier')
    (hDesc : mem' desc = mem desc) (hData : ∀ a, floor ≤ a → a < frontier → mem' a = mem a) :
    TargetAt desc floor frontier' mem' target := by
  obtain ⟨base, hPtr, hLo, hHi, hBits⟩ := h
  exact ⟨base, hDesc.trans hPtr, hLo, hHi.trans hFront, fun i =>
    (hData _ (by omega) (by have := i.isLt; omega)).trans (hBits i)⟩

/-- The preorder split of the binary client seed at an internal node. -/
def splitTargetSeed {J jStar level : ℕ} (left right : ServerTree)
    (seed : Bits (seedLength J jStar (.node () left right) level)) :=
  splitSeed (Equiv.refl (Fin (targetLength J jStar (level + 1))))
    (seedLength J jStar left (level + 1)) (seedLength J jStar right (level + 1)) seed

/-- The right child adds the target monomials to the node's random mask. -/
noncomputable def rightTarget {J jStar level : ℕ}
    (target : Bits (targetLength J jStar level)) (mask : Bits (targetLength J jStar (level + 1))) :
    Bits (targetLength J jStar (level + 1)) :=
  fun i => mask i + monomialTable (selectorDegree jStar level)
    (lagrangeQueryCap (J - level * jStar)) target i

/-- Every subtree target is present at the address recorded by its preorder descriptor. -/
noncomputable def TargetSubtreeAt (J jStar : ℕ) : (T : ServerTree) →
    (level desc floor frontier : ℕ) → (ℕ → ℕ) →
    Bits (targetLength J jStar level) → Bits (seedLength J jStar T level) → Prop
  | .nil, _, desc, floor, frontier, mem, target, _ => TargetAt desc floor frontier mem target
  | .node () left right, level, desc, floor, frontier, mem, target, seed =>
    let split := splitTargetSeed left right seed
    TargetAt desc floor frontier mem target ∧
      TargetSubtreeAt J jStar left (level + 1) (desc + 1) floor frontier mem split.1 split.2.1 ∧
      TargetSubtreeAt J jStar right (level + 1) (desc + 1 + descriptorCount left)
        floor frontier mem (rightTarget target split.1) split.2.2

theorem TargetSubtreeAt.mono {J jStar : ℕ} {T : ServerTree}
    {level desc floor frontier frontier' : ℕ} {mem mem' : ℕ → ℕ}
    {target : Bits (targetLength J jStar level)} {seed : Bits (seedLength J jStar T level)}
    (h : TargetSubtreeAt J jStar T level desc floor frontier mem target seed)
    (hFront : frontier ≤ frontier')
    (hDesc : ∀ a, desc ≤ a → a < desc + descriptorCount T → mem' a = mem a)
    (hData : ∀ a, floor ≤ a → a < frontier → mem' a = mem a) :
    TargetSubtreeAt J jStar T level desc floor frontier' mem' target seed := by
  induction T generalizing level desc with
  | nil =>
    exact TargetAt.mono h hFront (hDesc _ le_rfl (by simp [descriptorCount])) hData
  | node u left right ihLeft ihRight =>
    cases u
    rw [TargetSubtreeAt] at h ⊢
    have hLeft := descriptorCount_pos left
    have hRight := descriptorCount_pos right
    simp only [descriptorCount] at hDesc
    refine ⟨h.1.mono hFront (hDesc _ le_rfl (by omega)) hData, ?_, ?_⟩
    · exact ihLeft h.2.1 (fun a ha hd => hDesc a (by omega) (by omega))
    · exact ihRight h.2.2 (fun a ha hd => hDesc a (by omega) (by omega))

/-- Generate every target in preorder with a fixed-size register file. Registers 26 and 27
hold the depth metadata and descriptor bases. Registers 28 and 29 are the seed cursor and
the allocation frontier. -/
def traverseTargetsCode : ServerTree → (level offset : ℕ) → Code Basis.standard 36
  | .nil, _, _ => .op (.copy 26 26)
  | .node _ left right, level, offset =>
    .seq (splitTargetCode offset level (offset + 1) (offset + 1 + descriptorCount left)) <|
      .seq (traverseTargetsCode left (level + 1) (offset + 1))
        (traverseTargetsCode right (level + 1) (offset + 1 + descriptorCount left))

/-- The frontier moves only when an internal node forms its right child's target. -/
def traverseTargetsSpace (J jStar : ℕ) : ServerTree → ℕ → ℕ
  | .nil, _ => 0
  | .node _ left right, level =>
    splitTargetSpace J jStar level +
      (traverseTargetsSpace J jStar left (level + 1) + traverseTargetsSpace J jStar right (level + 1))

def traverseTargetsTime (J jStar : ℕ) : ServerTree → ℕ → ℕ
  | .nil, _ => 1
  | .node _ left right, level =>
    splitTargetTime J jStar level +
      (traverseTargetsTime J jStar left (level + 1) + traverseTargetsTime J jStar right (level + 1))

/-- Metadata for the internal depths covered by a subtree. -/
def ClientLevelsAt (J jStar first last base : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ d, first ≤ d → d < last → ∀ tag : Fin 7,
    mem (base + 7 * d + tag.val) = clientLevelValues J jStar d tag

theorem ClientLevelsAt.of_frame {J jStar first last first' last' base : ℕ} {mem mem' : ℕ → ℕ}
    (h : ClientLevelsAt J jStar first last base mem)
    (hFirst : first ≤ first') (hLast : last' ≤ last)
    (hFrame : ∀ a < base + 7 * last', mem' a = mem a) :
    ClientLevelsAt J jStar first' last' base mem' := by
  intro d hd1 hd2 tag
  exact (hFrame _ (by have := tag.isLt; omega)).trans (h d (by omega) (by omega) tag)

private theorem seedBits_mask {J jStar level addr : ℕ} {left right : ServerTree}
    {seed : Bits (seedLength J jStar (.node () left right) level)} {mem : ℕ → ℕ}
    (h : BitsAt addr mem seed) : BitsAt addr mem (splitTargetSeed left right seed).1 := by
  intro i
  exact h (Fin.castAdd _ i)

private theorem seedBits_left {J jStar level addr : ℕ} {left right : ServerTree}
    {seed : Bits (seedLength J jStar (.node () left right) level)} {mem : ℕ → ℕ}
    (h : BitsAt addr mem seed) :
    BitsAt (addr + targetLength J jStar (level + 1)) mem (splitTargetSeed left right seed).2.1 := by
  intro i
  erw [splitTargetSeed, splitSeed_left]
  have hi := h (Fin.natAdd (targetLength J jStar (level + 1)) (Fin.castAdd _ i))
  simpa only [Fin.val_natAdd, Fin.val_castAdd, Nat.add_assoc] using hi

private theorem seedBits_right {J jStar level addr : ℕ} {left right : ServerTree}
    {seed : Bits (seedLength J jStar (.node () left right) level)} {mem : ℕ → ℕ}
    (h : BitsAt addr mem seed) :
    BitsAt (addr + targetLength J jStar (level + 1) + seedLength J jStar left (level + 1))
      mem (splitTargetSeed left right seed).2.2 := by
  intro i
  erw [splitTargetSeed, splitSeed_right]
  have hi := h (Fin.natAdd (targetLength J jStar (level + 1)) (Fin.natAdd (seedLength J jStar left (level + 1)) i))
  simpa only [Fin.val_natAdd, Nat.add_assoc] using hi


set_option maxHeartbeats 1000000 in
/-- Traverse a subtree, consuming its exact seed slice and producing every target pointer and
vector. The only changes below the starting frontier are strict descendants' pointers. -/
theorem traverseTargetsCode_execWithin {W J jStar level offset floor : ℕ} (T : ServerTree)
    (target : Bits (targetLength J jStar level)) (seed : Bits (seedLength J jStar T level))
    (x : Data 36) (hW : 0 < W)
    (hDesc : x.regs 27 + (offset + descriptorCount T) ≤ floor)
    (hTable : x.regs 26 + 7 * (level + T.height) ≤ x.regs 27)
    (hLevels : ClientLevelsAt J jStar level (level + T.height) (x.regs 26) x.mem)
    (hTarget : TargetAt (x.regs 27 + offset) floor (x.regs 29) x.mem target)
    (hSeedLo : floor ≤ x.regs 28) (hSeedHi : x.regs 28 + seedLength J jStar T level ≤ x.regs 29)
    (hSeed : BitsAt (x.regs 28) x.mem seed)
    (hFit : Fits W (x.regs 29 + traverseTargetsSpace J jStar T level)) :
    ∃ y, ExecWithin W (traverseTargetsCode T level offset) x y (traverseTargetsTime J jStar T level) ∧
      y.regs 26 = x.regs 26 ∧ y.regs 27 = x.regs 27 ∧
      y.regs 28 = x.regs 28 + seedLength J jStar T level ∧
      y.regs 29 = x.regs 29 + traverseTargetsSpace J jStar T level ∧
      TargetSubtreeAt J jStar T level (x.regs 27 + offset) floor (y.regs 29) y.mem target seed ∧
      (∀ addr < x.regs 29, addr ≤ x.regs 27 + offset ∨
        x.regs 27 + (offset + descriptorCount T) ≤ addr → y.mem addr = x.mem addr) ∧
      ∀ i, 30 ≤ i.val → y.regs i = x.regs i := by
  induction T generalizing level offset x with
  | nil =>
    refine ⟨x.set 26 (x.regs 26), ExecWithin.copy, ?_⟩
    simp only [TargetSubtreeAt, seedLength, traverseTargetsSpace, Nat.add_zero]
    wram_simp [hTarget]
    refine ⟨fun _ _ _ => trivial, ?_⟩
    intro i hi
    have h26 : i ≠ 26 := by intro h; subst i; omega
    wram_simp [h26]
  | node label left right ihLeft ihRight =>
    cases label
    let Q := targetLength J jStar (level + 1)
    let SL := seedLength J jStar left (level + 1)
    let SR := seedLength J jStar right (level + 1)
    let FL := traverseTargetsSpace J jStar left (level + 1)
    let FR := traverseTargetsSpace J jStar right (level + 1)
    let DL := offset + 1
    let DR := DL + descriptorCount left
    let F := x.regs 29 + splitTargetSpace J jStar level
    let rightBase := x.regs 29 + (2 * Q + 2)
    let split := splitTargetSeed left right seed
    have hEnd : x.regs 27 + (DR + descriptorCount right) ≤ floor := by
      simpa only [DL, DR, descriptorCount, Nat.add_assoc] using hDesc
    have hDL : offset < DL := by omega
    have hDR : DL < DR := by have := descriptorCount_pos left; omega
    have hCountR := descriptorCount_pos right
    have hDR' : x.regs 27 + DR < floor := by omega
    have h₀ : x.regs 28 + (Q + (SL + SR)) ≤ x.regs 29 := hSeedHi
    have hf : floor ≤ x.regs 29 := by omega
    have hFit' : Fits W (F + (FL + FR)) := by
      simpa only [F, FL, FR, traverseTargetsSpace, Nat.add_assoc] using hFit
    have hleftHeight := le_max_left left.height right.height
    have hrightHeight := le_max_right left.height right.height
    simp only [BinaryTree.height] at hTable hLevels
    have hN := hLevels level le_rfl (by omega) 0
    have hQ := hLevels level le_rfl (by omega) 2
    change x.mem (x.regs 26 + 7 * level + 0) = targetLength J jStar level at hN
    change x.mem (x.regs 26 + 7 * level + 2) = Q at hQ
    obtain ⟨base, hPtr, hBase, hBaseEnd, hTargetBits⟩ := hTarget
    obtain ⟨u, hu, hu26, hu27, hu28, hu29, huPtrL, huPtrR, huBits, huMem, huRegs⟩ :=
      splitTargetCode_execWithin (leftOffset := DL) (rightOffset := DR) target split.1 x hW
        hDL hDR (by omega) (by omega) hPtr (by simpa only [Nat.add_zero] using hN)
        (by simpa only [Nat.add_assoc] using hQ) hBaseEnd (by omega)
        (hFit'.of_le (by omega)) hTargetBits (seedBits_mask hSeed)
    have huData (a : ℕ) (ha : floor ≤ a) (hb : a < x.regs 29) : u.mem a = x.mem a :=
      huMem a hb (by omega) (by omega)
    have huTable (a : ℕ) (ha : a < x.regs 27) : u.mem a = x.mem a :=
      huMem a (by omega) (by omega) (by omega)
    have huSeedL : BitsAt (u.regs 28) u.mem split.2.1 := by
      intro i
      rw [hu28, huData _ (by omega) (by have := i.isLt; change i.val < SL at this; omega)]
      exact seedBits_left hSeed i
    have huTargetL : TargetAt (u.regs 27 + DL) floor (u.regs 29) u.mem split.1 := by
      refine ⟨x.regs 28, by rwa [hu27], hSeedLo, by omega, fun i => ?_⟩
      rw [huData _ (by omega) (by have := i.isLt; change i.val < Q at this; omega)]
      exact seedBits_mask hSeed i
    have huLevelsL : ClientLevelsAt J jStar (level + 1) (level + 1 + left.height) (u.regs 26) u.mem := by
      rw [hu26]
      exact hLevels.of_frame (by omega) (by omega) (fun a ha => huTable a (by omega))
    have huTableL : u.regs 26 + 7 * (level + 1 + left.height) ≤ u.regs 27 := by omega
    obtain ⟨v, hv, hv26, hv27, hv28, hv29, hvTree, hvMem, hvRegs⟩ :=
      ihLeft (level := level + 1) (offset := DL) split.1 split.2.1 u
        (by rw [hu27]; omega) huTableL huLevelsL huTargetL (by omega) (by omega) huSeedL
        (by change Fits W (u.regs 29 + FL); rw [hu29]; exact hFit'.of_le (by omega))
    change v.regs 28 = u.regs 28 + SL at hv28
    change v.regs 29 = u.regs 29 + FL at hv29
    have hvData (a : ℕ) (ha : floor ≤ a) (hb : a < u.regs 29) : v.mem a = u.mem a :=
      hvMem a hb (Or.inr (by omega))
    have hvTable (a : ℕ) (ha : a < x.regs 27) : v.mem a = x.mem a :=
      (hvMem a (by omega) (Or.inl (by omega))).trans (huTable a ha)
    have hvLevelsR : ClientLevelsAt J jStar (level + 1) (level + 1 + right.height) (v.regs 26) v.mem := by
      rw [hv26, hu26]
      exact hLevels.of_frame (by omega) (by omega) (fun a ha => hvTable a (by omega))
    have hvTableR : v.regs 26 + 7 * (level + 1 + right.height) ≤ v.regs 27 := by omega
    have hvPtrR : v.mem (v.regs 27 + DR) = rightBase := by
      rw [hv27, hu27, hvMem _ (by omega) (Or.inr (by omega))]
      exact huPtrR
    have hRightBaseEnd : rightBase + Q = u.regs 29 := by
      rw [hu29]
      simp only [rightBase, splitTargetSpace, Q]
      omega
    have hvTargetR : TargetAt (v.regs 27 + DR) floor (v.regs 29) v.mem (rightTarget target split.1) := by
      refine ⟨rightBase, hvPtrR, by omega, by omega, fun i => ?_⟩
      rw [hvData _ (by omega) (by have := i.isLt; change i.val < Q at this; omega)]
      exact huBits i
    have hvSeedR : BitsAt (v.regs 28) v.mem split.2.2 := by
      intro i
      rw [hv28, hu28, hvData _ (by omega) (by have := i.isLt; change i.val < SR at this; omega),
        huData _ (by omega) (by have := i.isLt; change i.val < SR at this; omega)]
      exact seedBits_right hSeed i
    obtain ⟨y, hy, hy26, hy27, hy28, hy29, hyTree, hyMem, hyRegs⟩ :=
      ihRight (level := level + 1) (offset := DR) (rightTarget target split.1) split.2.2 v
        (by rw [hv27, hu27]; exact hEnd) hvTableR hvLevelsR hvTargetR (by omega) (by omega) hvSeedR
        (by change Fits W (v.regs 29 + FR); rw [hv29, hu29]; simpa only [F, Nat.add_assoc] using hFit')
    change y.regs 29 = v.regs 29 + FR at hy29
    have hFrame (addr : ℕ) (ha : addr < x.regs 29)
        (hSide : addr ≤ x.regs 27 + offset ∨ x.regs 27 + (offset + descriptorCount (.node () left right)) ≤ addr) :
        y.mem addr = x.mem addr := by
      have hSide' : addr ≤ x.regs 27 + offset ∨ x.regs 27 + (DR + descriptorCount right) ≤ addr := by
        simpa only [DL, DR, descriptorCount, Nat.add_assoc] using hSide
      have hU := huMem addr ha (by omega) (by omega)
      have hV := hvMem addr (by omega) (hSide'.imp (by omega) (by omega))
      have hY := hyMem addr (by omega) (hSide'.imp (by omega) (by omega))
      exact hY.trans (hV.trans hU)
    refine ⟨y, (hu.seq (hv.seq hy)).mono (by simp only [traverseTargetsTime]; omega),
      hy26.trans (hv26.trans hu26), hy27.trans (hv27.trans hu27), ?_, ?_, ?_, hFrame,
      fun i hi => (hyRegs i hi).trans ((hvRegs i hi).trans (huRegs i hi))⟩
    · rw [hy28, hv28, hu28, seedLength]
      omega
    · rw [hy29, hv29, hu29, traverseTargetsSpace]
      omega
    · rw [TargetSubtreeAt]
      change TargetAt (x.regs 27 + offset) floor (y.regs 29) y.mem target ∧
        TargetSubtreeAt J jStar left (level + 1) (x.regs 27 + offset + 1) floor (y.regs 29) y.mem
          split.1 split.2.1 ∧
        TargetSubtreeAt J jStar right (level + 1) (x.regs 27 + offset + 1 + descriptorCount left)
          floor (y.regs 29) y.mem (rightTarget target split.1) split.2.2
      refine ⟨⟨base, (hFrame _ (by omega) (Or.inl le_rfl)).trans hPtr, hBase, by omega, ?_⟩, ?_, ?_⟩
      · intro i
        have hBaseAbove : x.regs 27 + (offset + descriptorCount (.node () left right)) ≤ base :=
          hDesc.trans hBase
        exact (hFrame _ (by have := i.isLt; omega) (Or.inr (by omega))).trans (hTargetBits i)
      · have hLeftTree := hvTree.mono (by omega : v.regs 29 ≤ y.regs 29)
          (fun a ha hb => hyMem a (by omega) (Or.inl (by omega)))
          (fun a ha hb => hyMem a hb (Or.inr (by omega)))
        simpa only [hu27, DL, Nat.add_assoc] using hLeftTree
      · simpa only [hv27, hu27, DR, DL, Nat.add_assoc] using hyTree

end DesignPIR.Lib.TreeClient
