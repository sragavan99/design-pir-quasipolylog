import DesignPIR.Lib.TreeClient.TraversalNode
import DesignPIR.Lib.TreeClient.Dimensions
import DesignPIR.Lib.TreeServers.LengthBounds

/-! Reconstruction of one internal node from its target and two child answers. -/

namespace DesignPIR.Lib.TreeBuild

open Cslib.WordRAM TreeClient TreeServers

private def readAnswerPointer (offset : ℕ) (dest : Fin 36) : Code Basis.standard 36 :=
  .seq (.op (.const 21 offset)) <|
    .seq (.op (.bin .add 22 31 21)) <|
    .op (.load dest 22)

private def contractNodeInputs (offset level leftOffset rightOffset : ℕ) : Code Basis.standard 36 :=
  .seq (readTargetPointer offset 6) <|
    .seq (readAnswerPointer leftOffset 1) <|
    .seq (readAnswerPointer rightOffset 2) <|
    .seq (readClientLevel (7 * level) 7) <|
    .seq (readClientLevel (7 * level + 3) 3) <|
    .seq (readClientLevel (7 * level + 1) 4) <|
    .seq (.op (.const 8 2)) <|
    .seq (.op (.bin .add 0 29 3)) <|
    .seq (.op (.bin .add 0 0 8)) <|
    .op (.bin .add 5 0 3)

private def contractMonomialBank : Fin 17 → Fin 36 :=
  ![29, 8, 6, 7, 0, 3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]

private def contractAnswerBank : Fin 18 → Fin 36 := Fin.castLE (by decide)

private def contractNodeOutputs (offset : ℕ) : Code Basis.standard 36 :=
  .seq (.op (.const 21 offset)) <|
    .seq (.op (.bin .add 22 31 21)) <|
    .seq (.op (.store 22 5)) <|
    .op (.bin .add 29 5 4)

/-- Generate the ordered weights for the target, contract both child answers and publish the
parent answer in its preorder pointer slot. Register 29 is the scratch frontier. -/
def contractNodeCode (offset level leftOffset rightOffset : ℕ) : Code Basis.standard 36 :=
  .seq (contractNodeInputs offset level leftOffset rightOffset) <|
    .seq (monomialTableCode.rename contractMonomialBank) <|
    .seq (contractAnswersCode.rename contractAnswerBank) <|
    contractNodeOutputs offset

/-- Words allocated for enumeration scratch, weights and the parent answer. -/
def contractNodeSpace (J jStar level : ℕ) : ℕ :=
  2 * answerWeightCount J jStar level + 2 + outputCount J jStar level

/-- Instruction allowance for one contraction and its pointer and dimension accesses. -/
def contractNodeTime (J jStar level : ℕ) : ℕ :=
  (24 * min (targetLength J jStar level) (answerCap J jStar level) + 27) *
      answerWeightCount J jStar level +
    (12 * answerWeightCount J jStar level + 13) * outputCount J jStar level + 36

/-- The reconstructed node uses at most three words per bit of its child answer, plus two. -/
theorem contractNodeSpace_le {J jStar level C : ℕ}
    (hChild : outputCount J jStar (level + 1) ≤ C) :
    contractNodeSpace J jStar level ≤ 3 * C + 2 := by
  have hA : answerWeightCount J jStar level ≤ C :=
    (Nat.le_mul_of_pos_left _ (output_count_pos J jStar level)).trans hChild
  have hR : outputCount J jStar level ≤ C :=
    (output_count_mono J jStar (Nat.le_succ level)).trans hChild
  unfold contractNodeSpace
  omega

/-- All row contractions are linear in the child answer length. Weight generation adds a
factor bounded by the masked answer cap. -/
theorem contractNodeTime_le {J jStar level C : ℕ}
    (hChild : outputCount J jStar (level + 1) ≤ C) :
    contractNodeTime J jStar level ≤ (24 * (2 ^ jStar * J) + 52) * C + 36 := by
  let A := answerWeightCount J jStar level
  let R := outputCount J jStar level
  let B := 2 ^ jStar * J
  have hAR : R * A ≤ C := hChild
  have hA : A ≤ C := (Nat.le_mul_of_pos_left _ (output_count_pos J jStar level)).trans hAR
  have hR : R ≤ C := (output_count_mono J jStar (Nat.le_succ level)).trans hChild
  have hCap : min (targetLength J jStar level) (answerCap J jStar level) ≤ B :=
    (min_le_right ..).trans (Nat.mul_le_mul (selectorDegree_le ..) (Nat.sub_le ..))
  have hMono := Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 24 hCap) 27) hA
  have hContract : (12 * A + 13) * R ≤ 25 * C := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm A R, show 25 = 12 + 13 by decide, Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left 12 hAR) (Nat.mul_le_mul_left 13 hR)
  calc
    contractNodeTime J jStar level ≤ (24 * B + 27) * C + 25 * C + 36 :=
      Nat.add_le_add_right (Nat.add_le_add hMono hContract) 36
    _ = (24 * B + 52) * C + 36 := by
      rw [← Nat.add_mul, show 24 * B + 27 + 25 = 24 * B + 52 by omega]

private theorem contractNodeInputs_execWithin
    {W level offset leftOffset rightOffset N A R targetBase leftBase rightBase : ℕ}
    (x : Data 36)
    (hLevel : x.regs 26 + (7 * level + 3) < x.regs 29)
    (hTargetSlot : x.regs 27 + offset < x.regs 29)
    (hLeftSlot : x.regs 31 + leftOffset < x.regs 29)
    (hRightSlot : x.regs 31 + rightOffset < x.regs 29)
    (hTargetPtr : x.mem (x.regs 27 + offset) = targetBase)
    (hLeftPtr : x.mem (x.regs 31 + leftOffset) = leftBase)
    (hRightPtr : x.mem (x.regs 31 + rightOffset) = rightBase)
    (hN : x.mem (x.regs 26 + 7 * level) = N)
    (hA : x.mem (x.regs 26 + (7 * level + 3)) = A)
    (hR : x.mem (x.regs 26 + (7 * level + 1)) = R)
    (hFit : Fits W (x.regs 29 + (2 * A + 2 + R))) :
    ∃ y, ExecWithin W (contractNodeInputs offset level leftOffset rightOffset) x y 22 ∧
      y.regs 0 = x.regs 29 + (A + 2) ∧ y.regs 1 = leftBase ∧ y.regs 2 = rightBase ∧
      y.regs 3 = A ∧ y.regs 4 = R ∧ y.regs 5 = x.regs 29 + (2 * A + 2) ∧
      y.regs 6 = targetBase ∧ y.regs 7 = N ∧ y.mem = x.mem := by
  apply WP.exists_execWithin
  unfold contractNodeInputs readTargetPointer readAnswerPointer readClientLevel
  wram_exec (disch := exact hFit.of_le (by omega)) [hTargetPtr, hLeftPtr, hRightPtr, hN, hA, hR]
  wram_simp [hTargetPtr, hLeftPtr, hRightPtr, hN, hA, hR]
  exact ⟨by omega, by omega⟩

private theorem contractNodeOutputs_execWithin {W offset : ℕ} (x : Data 36)
    (hSlot : Fits W (x.regs 31 + offset)) (hEnd : Fits W (x.regs 5 + x.regs 4)) :
    ∃ y, ExecWithin W (contractNodeOutputs offset) x y 4 ∧
      y.regs 29 = x.regs 5 + x.regs 4 ∧
      y.mem = Function.update x.mem (x.regs 31 + offset) (x.regs 5) := by
  apply WP.exists_execWithin
  unfold contractNodeOutputs
  wram_exec (disch := first | assumption | exact hSlot.of_le (Nat.le_add_left ..)) []
  wram_simp

private theorem contractNode_preserves {offset level leftOffset rightOffset : ℕ}
    (i : Fin 36) (hi : 26 ≤ i.val) (h29 : i ≠ 29) :
    (contractNodeCode offset level leftOffset rightOffset).Preserves i := by
  change (contractNodeCode 0 0 0 0).Preserves i
  have h : ∀ r : Fin 36, 26 ≤ r.val → r ≠ 29 → (contractNodeCode 0 0 0 0).Preserves r :=
    by decide
  exact h i hi h29

/-- Read the three input vectors from the pointer tables and contract the two answers.
Only the parent answer slot may change below the old scratch frontier. -/
theorem contractNodeCode_execWithin {W J jStar level offset leftOffset rightOffset
    targetBase leftBase rightBase : ℕ}
    (target : Bits (targetLength J jStar level))
    (left right : Bits (outputCount J jStar (level + 1)))
    (x : Data 36) (hW : 0 < W)
    (hLevel : x.regs 26 + (7 * level + 3) < x.regs 29)
    (hTargetSlot : x.regs 27 + offset < x.regs 29)
    (hParentSlot : x.regs 31 + offset < x.regs 29)
    (hLeftSlot : x.regs 31 + leftOffset < x.regs 29)
    (hRightSlot : x.regs 31 + rightOffset < x.regs 29)
    (hTargetPtr : x.mem (x.regs 27 + offset) = targetBase)
    (hLeftPtr : x.mem (x.regs 31 + leftOffset) = leftBase)
    (hRightPtr : x.mem (x.regs 31 + rightOffset) = rightBase)
    (hN : x.mem (x.regs 26 + 7 * level) = targetLength J jStar level)
    (hA : x.mem (x.regs 26 + (7 * level + 3)) = answerWeightCount J jStar level)
    (hR : x.mem (x.regs 26 + (7 * level + 1)) = outputCount J jStar level)
    (hTargetSep : targetBase + targetLength J jStar level ≤ x.regs 29)
    (hLeftSep : leftBase + outputCount J jStar (level + 1) ≤ x.regs 29)
    (hRightSep : rightBase + outputCount J jStar (level + 1) ≤ x.regs 29)
    (hFit : Fits W (x.regs 29 + contractNodeSpace J jStar level))
    (hTarget : BitsAt targetBase x.mem target)
    (hLeft : BitsAt leftBase x.mem left) (hRight : BitsAt rightBase x.mem right) :
    ∃ y, ExecWithin W (contractNodeCode offset level leftOffset rightOffset) x y
        (contractNodeTime J jStar level) ∧
      y.regs 29 = x.regs 29 + contractNodeSpace J jStar level ∧
      y.mem (x.regs 31 + offset) = x.regs 29 + (2 * answerWeightCount J jStar level + 2) ∧
      BitsAt (x.regs 29 + (2 * answerWeightCount J jStar level + 2)) y.mem
        (contractAnswers (monomialTable (selectorDegree jStar level) (J - level * jStar) target)
          left right) ∧
      (∀ addr < x.regs 29, addr ≠ x.regs 31 + offset → y.mem addr = x.mem addr) ∧
      ∀ i, 26 ≤ i.val → i ≠ 29 → y.regs i = x.regs i := by
  let N := targetLength J jStar level
  let e := selectorDegree jStar level
  let cap := J - level * jStar
  let K := min N (e * cap)
  let A := answerWeightCount J jStar level
  let R := outputCount J jStar level
  let weightsBase := x.regs 29 + (A + 2)
  let out := x.regs 29 + (2 * A + 2)
  have hK : K ≤ A := min_le_maskLength N (e * cap)
  have hScratch : x.regs 29 + K + 2 ≤ weightsBase := by
    dsimp only [weightsBase]
    omega
  have hWeightEnd : weightsBase + A = out := by
    dsimp only [weightsBase, out]
    omega
  have hOutEnd : out + R = x.regs 29 + contractNodeSpace J jStar level := by
    simp only [out, contractNodeSpace, A, R, Nat.add_assoc]
  have hStartWeights : x.regs 29 ≤ weightsBase := Nat.le_add_right ..
  have hWeightsOut : weightsBase ≤ out := hWeightEnd ▸ Nat.le_add_right ..
  have hStartOut : x.regs 29 ≤ out := hStartWeights.trans hWeightsOut
  have hOutFit : Fits W (out + R) := hOutEnd.symm ▸ hFit
  have hOutBaseFit := hOutFit.of_le (Nat.le_add_right out R)
  have hStartFit := hOutBaseFit.of_le hStartOut
  have hNFit : Fits W N := hStartFit.of_le ((Nat.le_add_left N targetBase).trans hTargetSep)
  have hOne : Fits W 1 := Nat.one_lt_two_pow hW.ne'
  obtain ⟨u, hu, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, huMem⟩ :=
    contractNodeInputs_execWithin x hLevel hTargetSlot hLeftSlot hRightSlot
      hTargetPtr hLeftPtr hRightPtr hN hA hR hFit
  change u.regs 0 = weightsBase at hu0
  change u.regs 5 = out at hu5
  have hu29 : u.regs 29 = x.regs 29 := hu.regs_eq (by
    change (contractNodeInputs 0 0 0 0).Preserves 29
    decide)
  have huTarget : BitsAt (u.regs 6) u.mem target := by rwa [hu6, huMem]
  obtain ⟨v, hv, ⟨_, _, _, hv0, hv3, hvBits, hvMem⟩, hvFrame⟩ :=
    ExecWithin.rename_post (show contractMonomialBank.Injective by decide)
      (monomialTableCode_execWithin (e := e) (cap := cap) target (u.comap contractMonomialBank)
        hOne hNFit
        (by change Fits W (u.regs 29 + K + 2); rw [hu29]
            exact hOutBaseFit.of_le (hScratch.trans hWeightsOut))
        (by change Fits W (u.regs 0 + A); rw [hu0, hWeightEnd]; exact hOutBaseFit)
        hu7 hu3
        (by change u.regs 6 + N ≤ u.regs 29; rwa [hu6, hu29])
        (by change u.regs 29 + K + 2 ≤ u.regs 0; rwa [hu29, hu0])
        huTarget)
  change v.regs 0 = u.regs 0 at hv0
  change v.regs 3 = A at hv3
  change BitsAt (u.regs 0) v.mem (monomialTable e cap target) at hvBits
  change (∀ addr, Outside (u.regs 29) (K + 2) addr →
    Outside (u.regs 0) A addr → v.mem addr = u.mem addr) at hvMem
  rw [hu0] at hv0 hvBits
  rw [hu29, hu0] at hvMem
  have hvBelow (addr : ℕ) (ha : addr < x.regs 29) : v.mem addr = x.mem addr :=
    (hvMem addr (.inl ha) (.inl (ha.trans_le hStartWeights))).trans (congrFun huMem addr)
  have hv1 := (hvFrame 1 (by decide)).trans hu1
  have hv2 := (hvFrame 2 (by decide)).trans hu2
  have hv4 := (hvFrame 4 (by decide)).trans hu4
  have hv5 := (hvFrame 5 (by decide)).trans hu5
  have hvLeft : BitsAt (v.regs 1) v.mem left := by
    rw [hv1]
    intro i
    exact (hvBelow (leftBase + i.val)
      ((Nat.add_lt_add_left i.isLt leftBase).trans_le hLeftSep)).trans (hLeft i)
  have hvRight : BitsAt (v.regs 2) v.mem right := by
    rw [hv2]
    intro i
    exact (hvBelow (rightBase + i.val)
      ((Nat.add_lt_add_left i.isLt rightBase).trans_le hRightSep)).trans (hRight i)
  obtain ⟨z, hz, ⟨_, _, _, _, hz4, hz5, hzBits, hzMem⟩, hzFrame⟩ :=
    ExecWithin.rename_post (show contractAnswerBank.Injective from Fin.castLE_injective _)
      (contractAnswersCode_execWithin (W := W) (R := R) (A := A) (monomialTable e cap target)
        left right (v.comap contractAnswerBank) hW hv3 hv4
        (by change Fits W (v.regs 5 + R); rwa [hv5])
        (by change v.regs 0 + A ≤ v.regs 5; rw [hv0, hv5, hWeightEnd])
        (by change v.regs 1 + R * A ≤ v.regs 5; rw [hv1, hv5]
            exact hLeftSep.trans hStartOut)
        (by change v.regs 2 + R * A ≤ v.regs 5; rw [hv2, hv5]
            exact hRightSep.trans hStartOut)
        (by change BitsAt (v.regs 0) v.mem _; rwa [hv0]) hvLeft hvRight)
  change z.regs 4 = R at hz4
  change z.regs 5 = v.regs 5 at hz5
  change BitsAt (v.regs 5) z.mem (contractAnswers (monomialTable e cap target) left right) at hzBits
  change (∀ addr, Outside (v.regs 5) R addr → z.mem addr = v.mem addr) at hzMem
  rw [hv5] at hz5 hzBits hzMem
  have hu31 : u.regs 31 = x.regs 31 := hu.regs_eq (by
    change (contractNodeInputs 0 0 0 0).Preserves 31
    decide)
  have hz31 : z.regs 31 = x.regs 31 :=
    (hzFrame 31 (by decide)).trans ((hvFrame 31 (by decide)).trans hu31)
  obtain ⟨y, hy, hy29, hyMem⟩ := contractNodeOutputs_execWithin (offset := offset) z
    (by rw [hz31]; exact hStartFit.of_le hParentSlot.le)
    (by rw [hz5, hz4]; exact hOutFit)
  rw [hz5, hz4, hOutEnd] at hy29
  rw [hz31, hz5] at hyMem
  have hExec : ExecWithin W (contractNodeCode offset level leftOffset rightOffset) x y
      (contractNodeTime J jStar level) := by
    change ExecWithin W (monomialTableCode.rename contractMonomialBank) u v
      ((24 * K + 27) * A + 6) at hv
    unfold contractNodeCode
    apply (hu.seq (hv.seq (hz.seq hy))).mono
    apply Nat.le_of_eq
    calc
      _ = (24 * K + 27) * A + (12 * A + 13) * R + (22 + 6 + 4 + 4) := by ac_rfl
      _ = _ := rfl
  refine ⟨y, hExec, hy29, ?_, ?_, ?_, fun i hi h29 => hExec.regs_eq
    (contractNode_preserves i hi h29)⟩
  · rw [hyMem, Function.update_self]
  · intro i
    have hi : x.regs 31 + offset < out + i.val :=
      hParentSlot.trans_le (hStartOut.trans (Nat.le_add_right ..))
    change y.mem (out + i.val) = _
    rw [hyMem, Function.update_of_ne hi.ne.symm]
    exact hzBits i
  · intro addr hAddr hNe
    rw [hyMem, Function.update_of_ne hNe, hzMem addr (.inl (hAddr.trans_le hStartOut))]
    exact hvBelow addr hAddr

end DesignPIR.Lib.TreeBuild
