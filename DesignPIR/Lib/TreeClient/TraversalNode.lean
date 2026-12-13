import DesignPIR.Lib.TreeClient.Node
import DesignPIR.Lib.TreeBuild.Coordinates

namespace DesignPIR.Lib.TreeClient

open Cslib.WordRAM TreeBuild

/-- Number of entries in a preorder node-pointer table. -/
def descriptorCount : ServerTree → ℕ
  | .nil => 1
  | .node _ left right => 1 + descriptorCount left + descriptorCount right

theorem descriptorCount_pos (T : ServerTree) : 0 < descriptorCount T := by
  cases T <;> simp [descriptorCount]

/-- Read one field of the fixed-depth dimension table. -/
def readClientLevel (offset : ℕ) (dest : Fin 36) : Code Basis.standard 36 :=
  .seq (.op (.const 21 offset)) <|
    .seq (.op (.bin .add 22 26 21)) <|
    .op (.load dest 22)

/-- Read a pointer at a fixed offset in the preorder descriptor table. -/
def readTargetPointer (offset : ℕ) (dest : Fin 36) : Code Basis.standard 36 :=
  .seq (.op (.const 21 offset)) <|
    .seq (.op (.bin .add 22 27 21)) <|
    .op (.load dest 22)

private def writeTargetPointer (offset : ℕ) (src : Fin 36) : Code Basis.standard 36 :=
  .seq (.op (.const 21 offset)) <|
    .seq (.op (.bin .add 22 27 21)) <|
    .op (.store 22 src)

private def nodeInputsCode (offset level : ℕ) : Code Basis.standard 36 :=
  .seq (readTargetPointer offset 0) <|
    .seq (readClientLevel (7 * level) 1) <|
    .seq (readClientLevel (7 * level + 2) 3) <|
    .seq (.op (.copy 2 28)) <|
    .op (.copy 4 29)

private def nodeOutputsCode (leftOffset rightOffset : ℕ) : Code Basis.standard 36 :=
  .seq (writeTargetPointer leftOffset 2) <|
    .seq (writeTargetPointer rightOffset 5) <|
    .seq (.op (.bin .add 28 28 3)) <|
    .op (.copy 29 7)

private def nodeBank : Fin 26 → Fin 36 := Fin.castAdd 10

private theorem nodeBank_injective : nodeBank.Injective := Fin.castAdd_injective 26 10

/-- Generate the two child targets and write their bases to the designated pointer slots. -/
def splitTargetCode (offset level leftOffset rightOffset : ℕ) : Code Basis.standard 36 :=
  .seq (nodeInputsCode offset level) <|
    .seq (prepareNodeCode.rename nodeBank) (nodeOutputsCode leftOffset rightOffset)

/-- Number of words used to split one target at the current frontier. -/
def splitTargetSpace (J jStar level : ℕ) : ℕ :=
  3 * targetLength J jStar (level + 1) + 2

/-- Charged instructions for one split, including pointer and dimension accesses. -/
def splitTargetTime (J jStar level : ℕ) : ℕ :=
  (24 * min (targetLength J jStar level)
    (selectorDegree jStar level * lagrangeQueryCap (J - level * jStar)) + 37) *
    targetLength J jStar (level + 1) + 34

private theorem nodeInputsCode_execWithin {W N Q offset level target : ℕ} {x : Data 36}
    (hDescFit : Fits W (x.regs 27 + offset)) (hLevelFit : Fits W (x.regs 26 + (7 * level + 2)))
    (hPtr : x.mem (x.regs 27 + offset) = target)
    (hN : x.mem (x.regs 26 + 7 * level) = N)
    (hQ : x.mem (x.regs 26 + (7 * level + 2)) = Q) (_hTargetFit : Fits W target)
    (_hNFit : Fits W N) (_hQFit : Fits W Q) :
    ∃ y, ExecWithin W (nodeInputsCode offset level) x y 11 ∧
      y.regs 0 = target ∧ y.regs 1 = N ∧ y.regs 2 = x.regs 28 ∧ y.regs 3 = Q ∧
      y.regs 4 = x.regs 29 ∧ y.mem = x.mem ∧
      ∀ i, 26 ≤ i.val → y.regs i = x.regs i := by
  apply WP.exists_execWithin
  unfold nodeInputsCode readTargetPointer readClientLevel
  wram_exec (disch := first | assumption | exact hDescFit.of_le (by omega) |
    exact hLevelFit.of_le (by omega)) [hPtr, hN, hQ]
  wram_simp
  intro i hi
  have h0 : i ≠ 0 := by intro h; subst i; omega
  have h1 : i ≠ 1 := by intro h; subst i; omega
  have h2 : i ≠ 2 := by intro h; subst i; omega
  have h3 : i ≠ 3 := by intro h; subst i; omega
  have h4 : i ≠ 4 := by intro h; subst i; omega
  have h21 : i ≠ 21 := by intro h; subst i; omega
  have h22 : i ≠ 22 := by intro h; subst i; omega
  wram_simp [h0, h1, h2, h3, h4, h21, h22]

private theorem nodeOutputsCode_execWithin {W leftOffset rightOffset : ℕ} {x : Data 36}
    (hLeft : Fits W (x.regs 27 + leftOffset)) (hRight : Fits W (x.regs 27 + rightOffset))
    (hSeed : Fits W (x.regs 28 + x.regs 3)) :
    ∃ y, ExecWithin W (nodeOutputsCode leftOffset rightOffset) x y 8 ∧
      y.regs 26 = x.regs 26 ∧ y.regs 27 = x.regs 27 ∧
      y.regs 28 = x.regs 28 + x.regs 3 ∧ y.regs 29 = x.regs 7 ∧
      y.mem = Function.update (Function.update x.mem (x.regs 27 + leftOffset) (x.regs 2))
        (x.regs 27 + rightOffset) (x.regs 5) ∧
      ∀ i, 30 ≤ i.val → y.regs i = x.regs i := by
  apply WP.exists_execWithin
  unfold nodeOutputsCode writeTargetPointer
  wram_exec (disch := first | assumption | exact hLeft.of_le (by omega) |
    exact hRight.of_le (by omega))
  wram_simp
  intro i hi
  have h21 : i ≠ 21 := by intro h; subst i; omega
  have h22 : i ≠ 22 := by intro h; subst i; omega
  have h28 : i ≠ 28 := by intro h; subst i; omega
  have h29 : i ≠ 29 := by intro h; subst i; omega
  wram_simp [h21, h22, h28, h29]

/-- Exact child pointers and targets, together with the mutable parts of the machine state. -/
theorem splitTargetCode_execWithin {W J jStar level offset leftOffset rightOffset targetBase : ℕ}
    (target : Bits (targetLength J jStar level)) (mask : Bits (targetLength J jStar (level + 1)))
    (x : Data 36) (hW : 0 < W)
    (hRoot : offset < leftOffset) (hChildren : leftOffset < rightOffset)
    (hSlots : x.regs 27 + rightOffset < x.regs 29)
    (hTable : x.regs 26 + (7 * level + 2) < x.regs 27)
    (hPtr : x.mem (x.regs 27 + offset) = targetBase)
    (hN : x.mem (x.regs 26 + 7 * level) = targetLength J jStar level)
    (hQ : x.mem (x.regs 26 + (7 * level + 2)) = targetLength J jStar (level + 1))
    (hTargetSep : targetBase + targetLength J jStar level ≤ x.regs 29)
    (hSeedSep : x.regs 28 + targetLength J jStar (level + 1) ≤ x.regs 29)
    (hFit : Fits W (x.regs 29 + splitTargetSpace J jStar level))
    (hTarget : BitsAt targetBase x.mem target) (hMask : BitsAt (x.regs 28) x.mem mask) :
    ∃ y, ExecWithin W (splitTargetCode offset level leftOffset rightOffset) x y
        (splitTargetTime J jStar level) ∧
      y.regs 26 = x.regs 26 ∧ y.regs 27 = x.regs 27 ∧
      y.regs 28 = x.regs 28 + targetLength J jStar (level + 1) ∧
      y.regs 29 = x.regs 29 + splitTargetSpace J jStar level ∧
      y.mem (x.regs 27 + leftOffset) = x.regs 28 ∧
      y.mem (x.regs 27 + rightOffset) = x.regs 29 + (2 * targetLength J jStar (level + 1) + 2) ∧
      BitsAt (x.regs 29 + (2 * targetLength J jStar (level + 1) + 2)) y.mem
        (fun i => mask i + monomialTable (selectorDegree jStar level)
          (lagrangeQueryCap (J - level * jStar)) target i) ∧
      (∀ addr < x.regs 29, addr ≠ x.regs 27 + leftOffset → addr ≠ x.regs 27 + rightOffset →
        y.mem addr = x.mem addr) ∧
      ∀ i, 30 ≤ i.val → y.regs i = x.regs i := by
  let Q := targetLength J jStar (level + 1)
  have h29 : Fits W (x.regs 29) := hFit.of_le (by omega)
  obtain ⟨u, hu, hu0, hu1, hu2, hu3, hu4, huMem, huFrame⟩ := nodeInputsCode_execWithin
    (h29.of_le (by omega)) (h29.of_le (by omega)) hPtr hN hQ
    (h29.of_le (by omega)) (h29.of_le (by omega)) (h29.of_le (by omega))
  have huTarget : BitsAt (u.regs 0) u.mem target := by rwa [hu0, huMem]
  have huMask : BitsAt (u.regs 2) u.mem mask := by rwa [hu2, huMem]
  obtain ⟨v, hv, hvPost, hvFrame⟩ := ExecWithin.rename_post nodeBank_injective (x := u)
    (Q := fun v => v.regs 2 = x.regs 28 ∧ v.regs 3 = Q ∧
      v.regs 5 = x.regs 29 + (2 * Q + 2) ∧ v.regs 7 = x.regs 29 + splitTargetSpace J jStar level ∧
      BitsAt (x.regs 29 + (2 * Q + 2)) v.mem (fun i => mask i +
        monomialTable (selectorDegree jStar level) (lagrangeQueryCap (J - level * jStar)) target i) ∧
      ∀ addr < x.regs 29, v.mem addr = x.mem addr) (by
      obtain ⟨v, hv, _, _, hv2, hv3, hv5, hv7, hvBits, hvMem⟩ :=
        prepareNodeCode_execWithin (e := selectorDegree jStar level)
          (cap := lagrangeQueryCap (J - level * jStar)) target mask (u.comap nodeBank) hW hu1 hu3
          (by change Fits W (u.regs 4 + splitTargetSpace J jStar level); rwa [hu4])
          (by change u.regs 0 + targetLength J jStar level ≤ u.regs 4; rwa [hu0, hu4])
          (by change u.regs 2 + Q ≤ u.regs 4; rwa [hu2, hu4]) huTarget huMask
      change v.regs 5 = u.regs 4 + (2 * Q + 2) at hv5
      rw [hu4] at hv5
      change v.regs 7 = u.regs 4 + splitTargetSpace J jStar level at hv7
      rw [hu4] at hv7
      exact ⟨v, hv, hv2.trans hu2, hv3, hv5, hv7, hv5 ▸ hvBits,
        fun addr ha => (hvMem addr (by change addr < u.regs 4; rwa [hu4])).trans
          (congrFun huMem addr)⟩)
  obtain ⟨hv2, hv3, hv5, hv7, hvBits, hvMem⟩ := hvPost
  change v.regs 2 = x.regs 28 at hv2
  change v.regs 3 = Q at hv3
  change v.regs 5 = x.regs 29 + (2 * Q + 2) at hv5
  change v.regs 7 = x.regs 29 + splitTargetSpace J jStar level at hv7
  change BitsAt (x.regs 29 + (2 * Q + 2)) v.mem _ at hvBits
  change ∀ addr < x.regs 29, v.mem addr = x.mem addr at hvMem
  have hvHigh (i : Fin 36) (hi : 26 ≤ i.val) : v.regs i = x.regs i :=
    (hvFrame i (by
      intro j he
      have h := congrArg Fin.val he
      change j.val = i.val at h
      have := j.isLt
      omega)).trans (huFrame i hi)
  have hv26 := hvHigh 26 (by decide)
  have hv27 := hvHigh 27 (by decide)
  have hv28 := hvHigh 28 (by decide)
  obtain ⟨y, hy, hy26, hy27, hy28, hy29, hyMem, hyHigh⟩ :=
    nodeOutputsCode_execWithin (x := v) (leftOffset := leftOffset) (rightOffset := rightOffset)
      (by rw [hv27]; exact h29.of_le (by omega))
      (by rw [hv27]; exact h29.of_le (by omega))
      (by rw [hv28, hv3]; exact h29.of_le hSeedSep)
  rw [hv27, hv2, hv5] at hyMem
  have hDistinct : x.regs 27 + leftOffset ≠ x.regs 27 + rightOffset := by omega
  change ExecWithin W (prepareNodeCode.rename nodeBank) u v ((24 * min
    (targetLength J jStar level) (selectorDegree jStar level * lagrangeQueryCap (J - level * jStar))
    + 37) * Q + 15) at hv
  have hExec : ExecWithin W (splitTargetCode offset level leftOffset rightOffset) x y
      (splitTargetTime J jStar level) := by
    apply (hu.seq (hv.seq hy)).mono
    dsimp only [splitTargetTime, Q]
    exact Nat.le_of_eq (by omega)
  exact ⟨y, hExec,
    hy26.trans hv26, hy27.trans hv27, hy28.trans (by rw [hv28, hv3]), hy29.trans hv7,
    by rw [hyMem, Function.update_of_ne hDistinct, Function.update_self],
    by rw [hyMem, Function.update_self], by
      intro i
      have hL : x.regs 29 + (2 * Q + 2) + i.val ≠ x.regs 27 + leftOffset := by omega
      have hR : x.regs 29 + (2 * Q + 2) + i.val ≠ x.regs 27 + rightOffset := by omega
      rw [hyMem, Function.update_of_ne hR, Function.update_of_ne hL]
      exact hvBits i,
    fun addr ha hL hR => by rw [hyMem, Function.update_of_ne hR, Function.update_of_ne hL, hvMem _ ha],
    fun i hi => (hyHigh i hi).trans (hvHigh i (by omega))⟩

end DesignPIR.Lib.TreeClient
