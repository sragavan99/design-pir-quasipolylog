import DesignPIR.Lib.RTwoTime.DirectEntryGenerator

/-! The initial lowering transition of the direct entry generator. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM Tables

/-- Save the pending lowering bits in the parent and push the initial child frame.
The two adjacent frame rows contain all memory writes. -/
theorem direct_enter_lower_exec {W L : ℕ} {x : Data 64}
    (hConsts : DirectEntryConstants x) (hCounterFit : Fits W (x.regs 14 + 1))
    (hNextFit : Fits W (directNextLevel x)) (hEndFit : Fits W (x.regs 11 + 16))
    (hEndBelow : x.regs 11 + 16 ≤ L) :
    ∃ y, ExecBounded W L directEnterLowerCode x y 49 ∧
      y.regs 11 = x.regs 11 + 8 ∧
      directFieldsAt y.mem (x.regs 11)
        ![x.regs 12, x.regs 13, x.regs 14, 1, x.regs 19, x.regs 17, x.regs 50, x.regs 52] ∧
      directFieldsAt y.mem (x.regs 11 + 8)
        ![directNextLevel x, x.regs 13, x.regs 14 + 1, 0, 0, 0, x.regs 50, 0] ∧
      FrameWords x y (x.regs 11) 16 ∧
      (∀ i ∈ ([1, 6, 7, 8, 9, 10, 27, 28, 29, 30, 32, 34, 35, 55] : List (Fin 64)),
        y.regs i = x.regs i) := by
  let lo := x.set 16 (x.regs 19)
  let hi := lo.set 51 (lo.regs 52)
  let parent := hi.set 15 (hi.regs 27)
  have hlo : ExecBounded (B := Basis.standard) W L (.op (.copy 16 19)) x lo 1 := ExecBounded.copy
  have hhi : ExecBounded (B := Basis.standard) W L (.op (.copy 51 52)) lo hi 1 := ExecBounded.copy
  have hphase : ExecBounded (B := Basis.standard) W L (.op (.copy 15 27)) hi parent 1 := ExecBounded.copy
  have hParentFit : Fits W (x.regs 11 + 8) := hEndFit.of_le (by omega)
  have hParentBelow : x.regs 11 + 8 ≤ L := by omega
  obtain ⟨stored, hstore, hParent, hStoreFrame, hStoreKeep⟩ :=
    direct_write_frame_exec (x := parent) (L := L) hConsts.one hParentFit hParentBelow
  change directFieldsAt stored.mem (x.regs 11) (directFrameRegisterWords parent) at hParent
  change FrameWords x stored (x.regs 11) 8 at hStoreFrame
  change ∀ i : Fin 64, i ≠ 24 → stored.regs i = parent.regs i at hStoreKeep
  have hParentWords : directFrameRegisterWords parent =
      ![x.regs 12, x.regs 13, x.regs 14, 1, x.regs 19, x.regs 17, x.regs 50, x.regs 52] := by
    funext i
    fin_cases i <;> first | rfl | exact hConsts.one
  rw [hParentWords] at hParent
  let advanced := stored.set 14 (x.regs 14 + 1)
  have hAddEq : stored.regs 14 + stored.regs 27 = x.regs 14 + 1 := by
    rw [hStoreKeep 14 (by decide), hStoreKeep 27 (by decide)]
    exact congrArg (x.regs 14 + ·) hConsts.one
  have hAdd : ExecBounded W L (.op (.bin .add 14 14 27) : Code Basis.standard 64)
      stored advanced 1 := by
    simpa only [advanced, BinOp.eval, hAddEq] using
      (ExecBounded.bin (x := stored) (f := .add) (d := 14) (i := 14) (j := 27)
        (show Fits W (stored.regs 14 + stored.regs 27) by rw [hAddEq]; exact hCounterFit))
  have hAdvancedKeep (i : Fin 64) (hne : i ∉ ([14, 15, 16, 24, 51] : List (Fin 64))) :
      advanced.regs i = x.regs i := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hne
    rcases hne with ⟨h14, h15, h16, h24, h51⟩
    simp only [advanced, parent, hi, lo, Data.set_regs_of_ne h14, hStoreKeep i h24,
      Data.set_regs_of_ne h15, Data.set_regs_of_ne h51, Data.set_regs_of_ne h16]
  have hAdvancedFrame := hAdvancedKeep 11 (by decide)
  have hNext : directNextLevel advanced = directNextLevel x := by
    simp only [directNextLevel, hAdvancedKeep 12 (by decide), hAdvancedKeep 55 (by decide)]
  obtain ⟨y, hpush, hptr, hChild, hPushFrame, hPushKeep⟩ :=
    direct_push_frame_exec (x := advanced) (L := L)
      ((hAdvancedKeep 27 (by decide)).trans hConsts.one)
      ((hAdvancedKeep 28 (by decide)).trans hConsts.zero)
      ((hAdvancedKeep 32 (by decide)).trans hConsts.six)
      ((hAdvancedKeep 34 (by decide)).trans hConsts.eight)
      (hNext.symm ▸ hNextFit) (hAdvancedFrame.symm ▸ hEndFit) (hAdvancedFrame.symm ▸ hEndBelow)
  rw [hAdvancedFrame] at hptr hChild hPushFrame
  have hAdvancedDst : advanced.regs 14 = x.regs 14 + 1 := Data.set_regs_self ..
  rw [hNext, hAdvancedKeep 13 (by decide), hAdvancedDst, hAdvancedKeep 50 (by decide)] at hChild
  refine ⟨y, (hlo.seq (hhi.seq (hphase.seq (hstore.seq (hAdd.seq hpush))))).mono (by decide),
    hptr, ?_, hChild, ?_, ?_⟩
  · intro i
    have hOutside : OutsideWords (x.regs 11 + 8) 8 (x.regs 11 + i.val) :=
      Or.inl (Nat.add_lt_add_left i.isLt _)
    exact (hPushFrame _ hOutside).trans (hParent i)
  · intro p hp
    have hOutsideParent : OutsideWords (x.regs 11) 8 p := hp.imp id (fun h => by omega)
    have hOutsideChild : OutsideWords (x.regs 11 + 8) 8 p :=
      hp.imp (fun h => by omega) (fun h => by omega)
    exact (hPushFrame p hOutsideChild).trans (hStoreFrame p hOutsideParent)
  · intro i hi
    have hKeep : ∀ i ∈ ([1, 6, 7, 8, 9, 10, 27, 28, 29, 30, 32, 34, 35, 55] : List (Fin 64)),
        i ∉ ([11, 12, 15, 16, 17, 24, 51] : List (Fin 64)) ∧
        i ∉ ([14, 15, 16, 24, 51] : List (Fin 64)) := by decide
    obtain ⟨hPush, hAdvanced⟩ := hKeep i hi
    exact (hPushKeep i hPush).trans (hAdvancedKeep i hAdvanced)

end DesignPIR.Lib.RTwoTime
