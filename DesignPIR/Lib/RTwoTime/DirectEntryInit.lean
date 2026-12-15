import DesignPIR.Lib.RTwoTime.DirectEntryEmitStep

/-! Initialize the mixed-width entry traversal's stack and output cursor. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM RAddr RamKit SummariesAlt Tables

open private execBounded_append from DesignPIR.Lib.RTwoTime.DirectEntryEmitStep

private def directEntryInitCopies : List (Code Basis.standard 64) :=
  [.op (.copy 9 8), .op (.copy 11 7), .op (.copy 12 6), .op (.copy 13 3),
    .op (.copy 50 28), .op (.copy 14 28), .op (.copy 15 28), .op (.copy 16 28), .op (.copy 51 28)]

private def directEntryInitSetup : Code Basis.standard 64 :=
  directEntryInitCopies.foldr Code.seq (.op (.copy 17 28))

private theorem direct_entry_init_setup_execBounded {W L : ℕ} {x : Data 64} (hZero : x.regs 28 = 0) :
    ∃ y, ExecBounded W L directEntryInitSetup x y 10 ∧ y.mem = x.mem ∧
      y.regs 9 = x.regs 8 ∧ y.regs 11 = x.regs 7 ∧
      directFrameRegisterWords y = ![x.regs 6, x.regs 3, 0, 0, 0, 0, 0, 0] ∧
      (∀ i : Fin 64, i ∉ ([9, 11, 12, 13, 14, 15, 16, 17, 50, 51] : List (Fin 64)) →
        y.regs i = x.regs i) := by
  obtain ⟨y, hy, hyMem, hyStream, hyFrame, hyWords, hyKeep⟩ :
      ∃ y, Exec W directEntryInitSetup x y 10 ∧ y.mem = x.mem ∧ y.regs 9 = x.regs 8 ∧
        y.regs 11 = x.regs 7 ∧ directFrameRegisterWords y = ![x.regs 6, x.regs 3, 0, 0, 0, 0, 0, 0] ∧
        (∀ i : Fin 64, i ∉ ([9, 11, 12, 13, 14, 15, 16, 17, 50, 51] : List (Fin 64)) →
          y.regs i = x.regs i) := by
    simp only [directEntryInitSetup, directEntryInitCopies, List.foldr_cons, List.foldr_nil]
    wram_exec [hZero]
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · funext i
      fin_cases i <;> rfl
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
      simp only [Data.set_regs_of_ne hi.1, Data.set_regs_of_ne hi.2.1,
        Data.set_regs_of_ne hi.2.2.1, Data.set_regs_of_ne hi.2.2.2.1, Data.set_regs_of_ne hi.2.2.2.2.1,
        Data.set_regs_of_ne hi.2.2.2.2.2.1, Data.set_regs_of_ne hi.2.2.2.2.2.2.1,
        Data.set_regs_of_ne hi.2.2.2.2.2.2.2.1, Data.set_regs_of_ne hi.2.2.2.2.2.2.2.2.1,
        Data.set_regs_of_ne hi.2.2.2.2.2.2.2.2.2]
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by decide) hy.within, hyMem, hyStream, hyFrame, hyWords, hyKeep⟩

private theorem direct_entry_traversal_init_execBounded {W L : ℕ} {x : Data 64}
    (hOne : x.regs 27 = 1) (hZero : x.regs 28 = 0)
    (hFit : Fits W (x.regs 7 + 8)) (hBelow : x.regs 7 + 8 ≤ L) :
    ∃ y, ExecBounded W L directEntryTraversalInitCode x y 29 ∧
      y.regs 9 = x.regs 8 ∧ y.regs 11 = x.regs 7 ∧ y.regs 35 = 1 ∧
      directFieldsAt y.mem (x.regs 7) ![x.regs 6, x.regs 3, 0, 0, 0, 0, 0, 0] ∧
      FrameWords x y (x.regs 7) 8 ∧
      (∀ i : Fin 64, i ∉ ([9, 11, 12, 13, 14, 15, 16, 17, 24, 35, 50, 51] : List (Fin 64)) →
        y.regs i = x.regs i) := by
  obtain ⟨a, ha, haMem, haStream, haFrame, haWords, haKeep⟩ := direct_entry_init_setup_execBounded (L := L) hZero
  have haOne := (haKeep 27 (by decide)).trans hOne
  obtain ⟨b, hb, hbFields, hbFrame, hbKeep⟩ := direct_write_frame_exec (x := a)
    haOne (by change Fits W (a.regs 11 + 8); rwa [haFrame])
    (by change a.regs 11 + 8 ≤ L; rwa [haFrame])
  let y := b.set 35 (b.regs 27)
  have hy : ExecBounded (B := Basis.standard) W L (.op (.copy 35 27)) b y 1 := ExecBounded.copy
  have hRun : ExecBounded W L directEntryTraversalInitCode x y 29 :=
    execBounded_append (last := .op (.copy 17 28)) directEntryInitCopies ha (hb.seq hy)
  refine ⟨y, hRun, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Data.set_regs_of_ne (by decide) _).trans ((hbKeep 9 (by decide)).trans haStream)
  · exact (Data.set_regs_of_ne (by decide) _).trans ((hbKeep 11 (by decide)).trans haFrame)
  · exact (Data.set_regs_self ..).trans ((hbKeep 27 (by decide)).trans haOne)
  · change directFieldsAt b.mem (x.regs 7) _
    rwa [show a.regs (directReg EntryGeneratorRegs.frame) = x.regs 7 from haFrame, haWords] at hbFields
  · intro p hp
    change b.mem p = x.mem p
    exact (hbFrame p (by simpa only [show a.regs (directReg EntryGeneratorRegs.frame) = x.regs 7 from haFrame]
      using hp)).trans (congrFun haMem p)
  · intro i hi
    have hi' : i ∉ ([9, 11, 12, 13, 14, 15, 16, 17, 50, 51] : List (Fin 64)) ∧ i ≠ 24 ∧ i ≠ 35 := by
      simpa only [List.mem_cons, List.not_mem_nil, or_false, not_or, and_assoc, and_left_comm,
        and_comm] using hi
    exact (Data.set_regs_of_ne hi'.2.2 _).trans ((hbKeep i hi'.2.1).trans (haKeep i hi'.1))

/-- Write the first stack frame, reset the output cursor, and start the traversal. -/
theorem direct_entry_init_exec {W L : ℕ} {x : Data 64}
    (hc : DirectEntryConstants x) (hFit : Fits W (x.regs 7 + 8)) (hBelow : x.regs 7 + 8 ≤ L) :
    ∃ y, ExecBounded W L directEntryTraversalInitCode x y 32 ∧
      y.regs 9 = x.regs 8 ∧ y.regs 11 = x.regs 7 ∧ y.regs 35 = 1 ∧
      directFieldsAt y.mem (x.regs 7) ![x.regs 6, x.regs 3, 0, 0, 0, 0, 0, 0] ∧
      FrameWords x y (x.regs 7) 8 ∧
      (∀ i ∈ ([1, 6, 7, 8, 10, 27, 28, 29, 30, 32, 34, 55] : List (Fin 64)), y.regs i = x.regs i) := by
  obtain ⟨y, hy, hStream, hStack, hRunning, hWords, hFrame, hKeep⟩ :=
    direct_entry_traversal_init_execBounded hc.one hc.zero hFit hBelow
  have hStable : ∀ i : Fin 64, i ∈ ([1, 6, 7, 8, 10, 27, 28, 29, 30, 32, 34, 55] : List (Fin 64)) →
      i ∉ ([9, 11, 12, 13, 14, 15, 16, 17, 24, 35, 50, 51] : List (Fin 64)) := by decide
  exact ⟨y, hy.mono (by decide), hStream, hStack, hRunning, hWords, hFrame, fun i hi => hKeep i (hStable i hi)⟩

end DesignPIR.Lib.RTwoTime
