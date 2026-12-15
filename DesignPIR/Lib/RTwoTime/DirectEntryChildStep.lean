import DesignPIR.Lib.RTwoTime.DirectEntryGenerator
import DesignPIR.Lib.RAddr.WideLoweringStores

/-! Enter a child of a direct entry-generator frame. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM RAddr Summaries Tables

/-- Mark the parent as waiting for its child, rotate the logical mask, and push
the initialized child frame. The only memory writes lie in the two frame rows. -/
theorem direct_enter_child_exec {W L : ℕ} {x : Data 64}
    (hW : 0 < W) (hone : x.regs 27 = 1) (hzero : x.regs 28 = 0)
    (hsix : x.regs 32 = 6) (height : x.regs 34 = 8)
    (hwidth : Fits W (x.regs 19)) (hpair : x.regs 19 ≤ 2 * W)
    (hshift : x.regs 20 ≤ x.regs 19) (hlo : Fits W (x.regs 13)) (hhi : Fits W (x.regs 50))
    (hmask : twoWordValue W (x.regs 13) (x.regs 50) < 2 ^ x.regs 19)
    (hlevel : Fits W (directNextLevel x)) (hfit : Fits W (x.regs 11 + 16))
    (hbelow : x.regs 11 + 16 ≤ L) :
    let rotated := rotateMask (x.regs 19) (twoWordValue W (x.regs 13) (x.regs 50)) (x.regs 20)
    ∃ y, ExecBounded W L directEnterChildCode x y (17 * x.regs 19 + 80) ∧
      y.regs 11 = x.regs 11 + 8 ∧
      directFieldsAt y.mem (x.regs 11)
        ![x.regs 12, x.regs 13, x.regs 14, 1, x.regs 16, x.regs 17, x.regs 50, x.regs 51] ∧
      directFieldsAt y.mem (x.regs 11 + 8)
        ![directNextLevel x, rotated % 2 ^ W, x.regs 14, 0, 0, 0, rotated / 2 ^ W, 0] ∧
      FrameWords x y (x.regs 11) 16 ∧
      (∀ i ∈ ([1, 6, 7, 8, 9, 10, 27, 28, 29, 30, 32, 34, 35, 55] : List (Fin 64)),
        y.regs i = x.regs i) := by
  dsimp only
  let rotated := rotateMask (x.regs 19) (twoWordValue W (x.regs 13) (x.regs 50)) (x.regs 20)
  let a := x.set 15 (x.regs 27)
  have ha : ExecBounded (B := Basis.standard) W L (.op (.copy 15 27)) x a 1 :=
    ExecBounded.copy
  have haFrame : a.regs 11 = x.regs 11 := rfl
  obtain ⟨b, hb, hbParent, hbMem, hbRegs⟩ := direct_write_frame_exec
    (show a.regs 27 = 1 from hone)
    (show Fits W (a.regs 11 + 8) from hfit.of_le (by rw [haFrame]; omega))
    (show a.regs 11 + 8 ≤ L by rw [haFrame]; omega)
  change directFieldsAt b.mem (a.regs 11) (directFrameRegisterWords a) at hbParent
  have hbWords : directFrameRegisterWords a =
      ![x.regs 12, x.regs 13, x.regs 14, 1, x.regs 16, x.regs 17, x.regs 50, x.regs 51] := by
    funext i
    fin_cases i <;> first | rfl | exact hone
  rw [haFrame, hbWords] at hbParent
  let c := b.set 43 (b.regs 13)
  let d := c.set 44 (c.regs 50)
  have hc : ExecBounded (B := Basis.standard) W L (.op (.copy 43 13)) b c 1 :=
    ExecBounded.copy
  have hd : ExecBounded (B := Basis.standard) W L (.op (.copy 44 50)) c d 1 :=
    ExecBounded.copy
  have hdRegs (i : Fin 64) (h15 : i ≠ 15) (h24 : i ≠ 24) (h43 : i ≠ 43) (h44 : i ≠ 44) :
      d.regs i = x.regs i :=
    (Data.set_regs_of_ne h44 _).trans ((Data.set_regs_of_ne h43 _).trans
      ((hbRegs i h24).trans (Data.set_regs_of_ne h15 _)))
  have hd19 : d.regs 19 = x.regs 19 := hdRegs 19 (by decide) (by decide) (by decide) (by decide)
  have hd20 : d.regs 20 = x.regs 20 := hdRegs 20 (by decide) (by decide) (by decide) (by decide)
  have hdLo : d.regs 43 = x.regs 13 := (hbRegs 13 (by decide)).trans rfl
  have hdHi : d.regs 44 = x.regs 50 := (hbRegs 50 (by decide)).trans rfl
  obtain ⟨e, he, ⟨heLo, heHi, heMask, _, heMem⟩, heRegs⟩ :=
    ExecWithin.rename_post (by decide : directRotateBank.Injective)
      (rotate_two_word_mask_code_exec (d.comap directRotateBank) hW
        (show Fits W (d.regs 19) by rwa [hd19]) (show d.regs 19 ≤ 2 * W by rwa [hd19])
        (show d.regs 20 ≤ d.regs 19 by rwa [hd19, hd20])
        (show Fits W (d.regs 43) by rwa [hdLo]) (show Fits W (d.regs 44) by rwa [hdHi])
        (show twoWordValue W (d.regs 43) (d.regs 44) < 2 ^ d.regs 19 by rwa [hdLo, hdHi, hd19]))
  change twoWordValue W (e.regs 13) (e.regs 50) =
    rotateMask (d.regs 19) (twoWordValue W (d.regs 43) (d.regs 44)) (d.regs 20) at heMask
  rw [hd19, hd20, hdLo, hdHi] at heMask
  change twoWordValue W (e.regs 13) (e.regs 50) = rotated at heMask
  have heLoEq : e.regs 13 = rotated % 2 ^ W := by
    rw [← heMask, twoWordValue_low (show Fits W (e.regs 13) from heLo)]
  have heHiEq : e.regs 50 = rotated / 2 ^ W := by
    rw [← heMask, twoWordValue_high (show Fits W (e.regs 13) from heLo)]
  have heRun : ExecBounded W L (rotateTwoWordMaskCode.rename directRotateBank) d e
      (17 * x.regs 19 + 8) := by
    change ExecWithin W (rotateTwoWordMaskCode.rename directRotateBank) d e
      (17 * d.regs 19 + 8) at he
    rw [hd19] at he
    exact ExecBounded.of_execWithin_regOnly (by decide) he
  let retained : List (Fin 64) := [1, 6, 7, 8, 9, 10, 11, 12, 14, 27, 28, 29, 30, 32, 34, 35, 55]
  have hRetained (i : Fin 64) (hi : i ∈ retained) : e.regs i = x.regs i := by
    have hRot : ∀ i ∈ retained, ∀ j, directRotateBank j ≠ i := by decide
    have hn : ∀ i ∈ retained, i ≠ 15 ∧ i ≠ 24 ∧ i ≠ 43 ∧ i ≠ 44 := by decide
    obtain ⟨h15, h24, h43, h44⟩ := hn i hi
    exact (heRegs i (hRot i hi)).trans (hdRegs i h15 h24 h43 h44)
  have he11 := hRetained 11 (by decide)
  have he12 := hRetained 12 (by decide)
  have he14 := hRetained 14 (by decide)
  have he55 := hRetained 55 (by decide)
  have heNext : directNextLevel e = directNextLevel x := by
    simp only [directNextLevel, he12, he55]
  obtain ⟨y, hy, hy11, hyChild, hyMem, hyKeep⟩ := direct_push_frame_exec
    ((hRetained 27 (by decide)).trans hone) ((hRetained 28 (by decide)).trans hzero)
    ((hRetained 32 (by decide)).trans hsix) ((hRetained 34 (by decide)).trans height)
    (heNext.symm ▸ hlevel) (he11.symm ▸ hfit) (he11.symm ▸ hbelow)
  rw [he11] at hy11 hyChild hyMem
  rw [heNext, heLoEq, he14, heHiEq] at hyChild
  have heMemory : e.mem = b.mem := heMem
  change FrameWords x b (x.regs 11) 8 at hbMem
  refine ⟨y, ?_, hy11, ?_, hyChild, ?_, ?_⟩
  · exact (ha.seq (hb.seq (hc.seq (hd.seq (heRun.seq hy))))).mono (by omega)
  · intro i
    have hp : OutsideWords (x.regs 11 + 8) 8 (x.regs 11 + i.val) :=
      Or.inl (Nat.add_lt_add_left i.isLt _)
    exact (hyMem _ hp).trans ((congrFun heMemory _).trans (hbParent i))
  · intro p hp
    have hp₁ : OutsideWords (x.regs 11) 8 p := hp.imp id (fun h => by omega)
    have hp₂ : OutsideWords (x.regs 11 + 8) 8 p := hp.imp (fun h => by omega) (fun h => by omega)
    exact (hyMem p hp₂).trans ((congrFun heMemory p).trans (hbMem p hp₁))
  · intro i hi
    let fixed : List (Fin 64) := [1, 6, 7, 8, 9, 10, 27, 28, 29, 30, 32, 34, 35, 55]
    have hKeep : ∀ i ∈ fixed, i ∈ retained ∧ i ∉ ([11, 12, 15, 16, 17, 24, 51] : List (Fin 64)) := by decide
    exact (hyKeep i (hKeep i hi).2).trans (hRetained i (hKeep i hi).1)

end DesignPIR.Lib.RTwoTime
