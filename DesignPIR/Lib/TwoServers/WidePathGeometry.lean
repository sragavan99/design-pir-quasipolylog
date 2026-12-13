import DesignPIR.Lib.TwoServers.WidePathInput
import DesignPIR.Lib.TwoServers.PrepDecoderBounds

/-! # Build terminal geometry from the accepted preorder path -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM Summaries

private def geometryBank : Fin 32 → Fin 160 :=
  fun i => ⟨64 + i.val, by have := i.isLt; omega⟩

private theorem geometryBank_inj : Function.Injective geometryBank := by
  intro i j h
  apply Fin.ext
  have h' := congrArg (fun k : Fin 160 => k.val) h
  change 64 + i.val = 64 + j.val at h'
  omega

/-- The successful parser end is in slot 155. Capture it before reconstructing the
initial parser addresses, and put the geometry beyond the parser workspace. -/
private def wideGeometryArgsTail (jStar : ℕ) : Code Basis.standard 160 :=
  .seq (.op (.copy 64 155)) <|
  .seq (.op (Op.bin .sub 71 159 64)) <|
  .seq (.op (.copy 67 151)) <|
  .seq (.op (.copy 68 152)) <|
  .seq (.op (Op.bin .add 65 14 14)) <|
  .seq (.op (Op.bin .sub 65 65 5)) <|
  .seq (.op (.const 66 3)) <|
  .seq (.op (Op.bin .mul 65 65 66)) <|
  .seq (.op (Op.bin .add 65 150 65)) <|
  .seq (.op (.const 66 (lagrangeWidth jStar + 1))) <|
  .seq (.op (Op.bin .mul 66 66 14)) <|
  .seq (.op (Op.bin .add 66 65 66)) <|
  .seq (.op (.copy 23 65)) <|
  .seq (.op (Op.bin .add 24 23 14)) <|
  .seq (.op (.copy 30 64)) (.op (.copy 31 71))

private def wideGeometryArgs (jStar : ℕ) : Code Basis.standard 160 :=
  .seq (.op (.copy 159 155)) <|
    .seq (twoPathArgsCode jStar) (wideGeometryArgsTail jStar)

/-- Registers 23 and 24 retain the two geometry array starts. Registers 26 and 28
hold the shared and answer masks, and 30 and 31 retain the preorder address and span. -/
def widePathGeometryCode (jStar : ℕ) : Code Basis.standard 160 :=
  .seq (wideGeometryArgs jStar) <|
    .seq (emitPathGeometryCode.rename geometryBank) <|
      .seq (.op (.copy 26 70)) (.op (.copy 28 69))

def widePathGeometrySteps (J jStar : ℕ) : ℕ :=
  30 + emitPathGeometryBudget jStar (J - jStar)

private theorem wideGeometryArgsTail_exec {W H J jStar : ℕ} {x : Data 160}
    (hEnd : Fits W (twoPrepGeometryEnd H J jStar))
    (h150 : x.regs 150 = twoPathStack H J jStar)
    (h151 : x.regs 151 = jStar) (h152 : x.regs 152 = J - jStar)
    (h155 : x.regs 155 = twoPathRoot H)
    (h159 : x.regs 159 = twoPathRoot H + nodeWorkspaceWords jStar (J - jStar))
    (hOne : x.regs 5 = 1) (hD : x.regs 14 = truncationBlocks J jStar) :
    ∃ y, Exec W (wideGeometryArgsTail jStar) x y 16 ∧
      y.regs (geometryBank 0) = twoPathRoot H ∧
      y.regs (geometryBank 1) = twoPrepGeometryBase H J jStar ∧
      y.regs (geometryBank 2) = twoPrepAncestryBase H J jStar ∧
      y.regs (geometryBank 3) = jStar ∧ y.regs (geometryBank 4) = J - jStar ∧
      y.regs (geometryBank 7) = nodeWorkspaceWords jStar (J - jStar) ∧
      y.regs 23 = twoPrepGeometryBase H J jStar ∧
      y.regs 24 = twoPrepGeometryBase H J jStar + truncationBlocks J jStar ∧
      y.regs 30 = twoPathRoot H ∧
      y.regs 31 = nodeWorkspaceWords jStar (J - jStar) ∧
      y.mem = x.mem ∧ (∀ r : Fin 160, r.val ≤ 22 ∨ r = 27 → y.regs r = x.regs r) := by
  let d := truncationBlocks J jStar
  let w := lagrangeWidth jStar
  let g := twoPrepGeometryBase H J jStar
  let a := twoPrepAncestryBase H J jStar
  have hd : 0 < d := Nat.two_pow_pos _
  have hg : g = twoPathStack H J jStar + 3 * (2 * d - 1) := by
    unfold g twoPrepGeometryBase twoPathEnd
    rw [pathDecodeTaskCount_eq, pow_succ]
    have htwo : 2 ^ (J - jStar) * 2 = 2 * d := by dsimp [d, truncationBlocks]; omega
    rw [htwo]
  have ha : a = g + (w + 1) * d := by
    dsimp [a, g, w, d, twoPrepAncestryBase, emitPathGeometryWords, truncationBlocks]
    ring
  have hEndA : Fits W a := hEnd.of_le (Nat.le_add_right a _)
  have hAAddr : Fits W (g + (lagrangeWidth jStar + 1) * truncationBlocks J jStar) := ha ▸ hEndA
  have hEndG : Fits W g := hEndA.of_le (ha ▸ Nat.le_add_right g _)
  have hCount : Fits W (2 * d) := hEndG.of_le (by rw [hg]; omega)
  have hPred : Fits W (2 * d - 1) := hCount.of_le (Nat.sub_le ..)
  have hShift : Fits W (3 * (2 * d - 1)) := hEndG.of_le (by rw [hg]; omega)
  have hThree : Fits W 3 := hShift.of_le (by omega)
  have hSpan : Fits W (nodeWorkspaceWords jStar (J - jStar)) := hEndG.of_le (by
    have hn := twoPathRoot_workspace_le_stack (H := H) (J := J) (jStar := jStar)
    by_cases h : jStar ≤ J
    · have hw := hn h
      rw [hg]
      omega
    · have hz : J - jStar = 0 := by omega
      rw [hz]
      exact Nat.zero_le _)
  have hWidth : Fits W (w + 1) := hEndA.of_le (by
    have he := Nat.le_mul_of_pos_right (w + 1) hd
    rw [ha]
    omega)
  have hSlots : Fits W ((w + 1) * d) := hEndA.of_le (by rw [ha]; omega)
  have hPos : Fits W (g + d) := hEndA.of_le (by
    have he := Nat.le_mul_of_pos_left d (show 0 < w + 1 by omega)
    rw [ha]
    omega)
  have hAdd : truncationBlocks J jStar + truncationBlocks J jStar = 2 * d := by change d + d = 2 * d; omega
  have hMul : (2 * d - 1) * 3 = 3 * (2 * d - 1) := by omega
  unfold wideGeometryArgsTail
  wram_exec [h150, h151, h152, h155, h159, hOne, hD, hCount, hPred, hShift, hThree,
    hSpan, hWidth, hSlots, hPos, ← hg, ← ha, hAdd, hMul, hEndG, hEndA, hAAddr, Nat.add_sub_cancel_left]
  refine ⟨rfl, rfl, ha.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro r hr
  have hn (i : Fin 160) (hi : 23 ≤ i.val) (hne : i ≠ 27) : r ≠ i := by
    rintro rfl
    exact hr.elim (fun hh => by omega) (fun he => hne he)
  simp [hn 64 (by decide) (by decide), hn 71 (by decide) (by decide),
    hn 67 (by decide) (by decide), hn 68 (by decide) (by decide),
    hn 65 (by decide) (by decide), hn 66 (by decide) (by decide),
    hn 23 (by decide) (by decide), hn 24 (by decide) (by decide),
    hn 30 (by decide) (by decide), hn 31 (by decide) (by decide)]

set_option maxHeartbeats 1800000 in
/-- Emit exact geometry and the two root masks from a successful parser state.
All memory outside the geometry and ancestry allocations is preserved. -/
theorem widePathGeometryCode_execBounded {W L H J jStar : ℕ} {x : Data 160}
    {path : DecodedPath} (hj : jStar < J) (hWidth : lagrangeWidth J < W)
    (hEnd : Fits W (twoPrepGeometryEnd H J jStar)) (hL : twoPrepGeometryEnd H J jStar ≤ L)
    (hH : x.regs 20 = H) (hJ : x.regs 11 = J)
    (hOne : x.regs 5 = 1) (hD : x.regs 14 = truncationBlocks J jStar)
    (hCursor : x.regs (twoPathBank 91) = twoPathRoot H + nodeWorkspaceWords jStar (J - jStar))
    (hWords : Block.HoldsList (twoPathRoot H) path.workspaceWords x.mem)
    (hShape : GeometryWorkspace jStar (J - jStar) path) :
    ∃ y, ExecBounded W L (widePathGeometryCode jStar) x y (widePathGeometrySteps J jStar) ∧
      y.regs 23 = twoPrepGeometryBase H J jStar ∧
      y.regs 24 = twoPrepGeometryBase H J jStar + truncationBlocks J jStar ∧
      y.regs 26 = path.sharedMask ∧ y.regs 28 = path.answerMask ∧
      y.regs 30 = twoPathRoot H ∧ y.regs 31 = nodeWorkspaceWords jStar (J - jStar) ∧
      Block.HoldsList (twoPrepGeometryBase H J jStar) (path.geometryWords jStar) y.mem ∧
      (∀ a, a < twoPrepGeometryBase H J jStar ∨ twoPrepGeometryEnd H J jStar ≤ a →
        y.mem a = x.mem a) ∧
      ∀ r : Fin 160, r.val ≤ 22 ∨ r = 27 → y.regs r = x.regs r := by
  let g := twoPrepGeometryBase H J jStar
  let a := twoPrepAncestryBase H J jStar
  let e := twoPrepGeometryEnd H J jStar
  let d := J - jStar
  have hSrc : twoPathRoot H + nodeWorkspaceWords jStar d ≤ g :=
    (twoPathRoot_workspace_le_stack hj.le).trans (Nat.le_add_right _ _)
  have hga : g ≤ a := Nat.le_add_right _ _
  have hae : a ≤ e := Nat.le_add_right _ _
  let s := x.set 159 (x.regs 155)
  have hs : ExecBounded W L (.op (.copy 159 155) : Code Basis.standard 160) x s 1 :=
    ExecBounded.copy
  have hsLow (r : Fin 160) (hr : r.val < 64) : s.regs r = x.regs r :=
    Data.set_regs_of_ne (by rintro rfl; omega) _
  obtain ⟨t, ht, ht150, ht151, ht152, _, _, ht155, htm, htLow⟩ :=
    twoPathArgsCode_exec hj.le (hEnd.of_le (hga.trans hae))
      ((hsLow 20 (by decide)).trans hH) ((hsLow 11 (by decide)).trans hJ)
      ((hsLow 5 (by decide)).trans hOne) ((hsLow 14 (by decide)).trans hD)
  have htOnly : IsRegOnlyCode (twoPathArgsCode jStar) := by
    simp [twoPathArgsCode, IsRegOnlyCode, IsRegOnlyOp, Op.bin]
  have ht159 : t.regs 159 = twoPathRoot H + nodeWorkspaceWords jStar d :=
    (ht.regs_eq (by simp [twoPathArgsCode, Code.Preserves, Op.dest, Op.bin])).trans hCursor
  have htMem : t.mem = x.mem := htm
  have htLow' (r : Fin 160) (hr : r.val < 64) : t.regs r = x.regs r :=
    (htLow r hr).trans (hsLow r hr)
  obtain ⟨u, hu, hu64, hu65, hu66, hu67, hu68, hu71, hu23, hu24, hu30, hu31, hum, huLow⟩ :=
    wideGeometryArgsTail_exec hEnd ht150 ht151 ht152 ht155 ht159
      ((htLow' 5 (by decide)).trans hOne) ((htLow' 14 (by decide)).trans hD)
  have huOnly : IsRegOnlyCode (wideGeometryArgsTail jStar) := by
    simp [wideGeometryArgsTail, IsRegOnlyCode, IsRegOnlyOp, Op.bin]
  have huMem : u.mem = x.mem := hum.trans htMem
  have huGeomEnd : (u.comap geometryBank).regs 1 + emitPathGeometryWords jStar d = a := by
    change u.regs (geometryBank 1) + _ = _
    rw [hu65]
    rfl
  have huAncEnd : (u.comap geometryBank).regs 2 + 2 * d = e := by
    change u.regs (geometryBank 2) + _ = _
    rw [hu66]
    rfl
  have huSrcEnd : (u.comap geometryBank).regs 0 + nodeWorkspaceWords jStar d =
      twoPathRoot H + nodeWorkspaceWords jStar d := congrArg (· + nodeWorkspaceWords jStar d) hu64
  have hCall : EmitPathGeometryCall W L jStar d path (u.comap geometryBank) := {
    stageReg := hu67
    depthReg := hu68
    sourceCount := hu71
    depthPos := Nat.sub_pos_of_lt hj
    shape := hShape
    sourceWords := by change Block.HoldsList (u.regs (geometryBank 0)) _ u.mem; rwa [hu64, huMem]
    width := by dsimp [d]; rwa [Nat.add_sub_of_le hj.le]
    sourceFits := huSrcEnd.symm ▸ hEnd.of_le (hSrc.trans (hga.trans hae))
    geomFits := huGeomEnd.symm ▸ hEnd.of_le hae
    ancestryFits := huAncEnd.symm ▸ hEnd
    sourceBound := huSrcEnd.symm ▸ hSrc.trans (hga.trans (hae.trans hL))
    geomBound := huGeomEnd.symm ▸ hae.trans hL
    ancestryBound := huAncEnd.symm ▸ hL
    sourceAncestry := Or.inl (huSrcEnd.symm ▸ hu66.symm ▸ hSrc.trans hga)
    sourceGeometry := Or.inl (huSrcEnd.symm ▸ hu65.symm ▸ hSrc)
    geomAncestry := Or.inl (huGeomEnd.symm ▸ hu66.symm ▸ le_rfl) }
  obtain ⟨v, hv, ⟨hv5, hv6, hvWords, hvFrame⟩, hvLow⟩ :=
    TreeMain.execBounded_rename_post (x := u) geometryBank_inj (emitPathGeometryCode_execBounded hCall)
  have hvLow' (r : Fin 160) (hr : r.val < 64) : v.regs r = u.regs r :=
    hvLow r (fun i hi => by
      have hv := congrArg (fun x : Fin 160 => x.val) hi
      change 64 + i.val = r.val at hv
      omega)
  let y := (v.set 26 (v.regs 70)).set 28 (v.regs 69)
  have hCopy : ExecBounded W L
      (.seq (.op (.copy 26 70)) (.op (.copy 28 69)) : Code Basis.standard 160) v y (1 + 1) := by
    exact ExecBounded.copy.seq (by simpa only [Data.set_regs_of_ne (show (69 : Fin 160) ≠ 26 by decide)]
      using (ExecBounded.copy (x := v.set 26 (v.regs 70)) (d := 28) (s := 69) (w := W) (L := L)
        (B := Basis.standard)))
  have hY (r : Fin 160) (hr : r.val < 64) (h26 : r ≠ 26) (h28 : r ≠ 28) :
      y.regs r = u.regs r :=
    (Data.set_regs_of_ne h28 _).trans ((Data.set_regs_of_ne h26 _).trans (hvLow' r hr))
  refine ⟨y, ?_, (hY 23 (by decide) (by decide) (by decide)).trans hu23,
    (hY 24 (by decide) (by decide) (by decide)).trans hu24, ?_, ?_,
    (hY 30 (by decide) (by decide) (by decide)).trans hu30,
    (hY 31 (by decide) (by decide) (by decide)).trans hu31, ?_, ?_, ?_⟩
  · have h := (hs.seq ((ExecBounded.of_execWithin_regOnly htOnly ht.within).seq
      (ExecBounded.of_execWithin_regOnly huOnly hu.within))).seq (hv.seq hCopy)
    apply h.mono
    dsimp only [widePathGeometrySteps, d]
    omega
  · exact (Data.set_regs_of_ne (show (26 : Fin 160) ≠ 28 by decide) _).trans hv6
  · exact hv5
  · change Block.HoldsList (u.regs (geometryBank 1)) _ y.mem at hvWords
    rwa [hu65] at hvWords
  · intro p hp
    apply Eq.trans (hvFrame p ?_ ?_) (congrFun huMem p)
    · change p < u.regs (geometryBank 1) ∨
        (u.comap geometryBank).regs 1 + emitPathGeometryWords jStar d ≤ p
      rw [hu65, huGeomEnd]
      exact hp.imp id (hae.trans ·)
    · change p < u.regs (geometryBank 2) ∨ (u.comap geometryBank).regs 2 + 2 * d ≤ p
      rw [hu66, huAncEnd]
      exact hp.imp (·.trans_le hga) id
  · intro r hr
    have h26 : r ≠ 26 := by rintro rfl; exact hr.elim (by decide) (by decide)
    have h28 : r ≠ 28 := by rintro rfl; exact hr.elim (by decide) (by decide)
    have h64 : r.val < 64 := hr.elim (fun h => by omega) (fun h => h ▸ (by decide))
    exact (hY r h64 h26 h28).trans ((huLow r hr).trans (htLow' r h64))

end DesignPIR.Lib.TwoServers
