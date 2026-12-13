import DesignPIR.Lib.TreeServers.RecordShared
import DesignPIR.Lib.TreeMain.BoundedCalls

/-! Follow one fixed component step for a packed input record. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM

private def sharedBank : Fin 14 → Fin 24 := Fin.castAdd 10
private def projectBank : Fin 11 → Fin 24 := ![0, 14, 15, 4, 16, 17, 18, 19, 20, 21, 22]

private def forwardProjectCode : Code Basis.standard 24 :=
  .seq (projectRecordCode.rename projectBank) (.op (.copy 0 16))

/-- Test the shared restriction and project a compatible record to its terminal words.
Input slots 0–4 are the record, shared mask, shared word, record width, and letter width.
Slots 14 and 15 hold the terminal position base and count. Slot 5 returns the compatibility bit
and slot 0 the packed child record, with zero as a default on a mismatch. -/
def recordForwardCode : Code Basis.standard 24 :=
  .seq (recordSharedCode.rename sharedBank) <|
  .seq (.op (.const 23 1)) <|
       .branch (.eq 5 23) forwardProjectCode (.op (.const 0 0))

/-- Fitting and geometry for both subcalls of the record transition. -/
structure RecordForwardCall (W L record mask shared width letterBits geom count : ℕ)
    (positions : ℕ → ℕ) (x : Data 24) : Prop where
  sharedInput : RecordSharedCall W record mask shared width letterBits (x.comap sharedBank)
  projectInput : RecordProjectCall W L record geom count letterBits positions (x.comap projectBank)

/-- A forward transition in the fixed component scans the current record once and reads
its terminal position row only on a match. Every access stays below the supplied bound. -/
theorem record_forward_code_execBounded {W L record mask shared width letterBits geom count : ℕ}
    {positions : ℕ → ℕ} {x : Data 24}
    (call : RecordForwardCall W L record mask shared width letterBits geom count positions x) :
    ∃ y, ExecBounded W L recordForwardCode x y (17 * width + 11 * count + 20) ∧
      y.regs 5 < 2 ∧ (y.regs 5 = 1 ↔ recordSharedMatches record mask shared letterBits width) ∧
      (y.regs 5 = 1 → y.regs 0 = projectRecord record letterBits positions count) ∧ y.mem = x.mem := by
  have hb : Function.Injective sharedBank := Fin.castAdd_injective ..
  have hp : Function.Injective projectBank := by decide
  have hq :
      ∃ y, ExecBounded W L recordSharedCode (x.comap sharedBank) y (17 * width + 9) ∧
        y.regs 5 < 2 ∧ (y.regs 5 = 1 ↔ recordSharedMatches record mask shared letterBits width) ∧
        y.regs 0 = record ∧ y.regs 4 = letterBits ∧ y.mem = x.mem := by
    obtain ⟨y, he, hybit, hyflag, hm⟩ := record_shared_code_execBounded call.sharedInput
    exact ⟨y, he, hybit, hyflag, (he.regs_eq (by decide)).trans call.sharedInput.record_reg,
      (he.regs_eq (by decide)).trans call.sharedInput.letterBits_reg, hm⟩
  obtain ⟨a, ha, ⟨haBit, haFlag, ha0, ha4, haMem⟩, haFrame⟩ :=
    TreeMain.execBounded_rename_post hb hq
  change a.regs 5 < 2 at haBit
  change a.regs 5 = 1 ↔ _ at haFlag
  change a.regs 0 = record at ha0
  change a.regs 4 = letterBits at ha4
  change a.mem = x.mem at haMem
  have ha14 : a.regs 14 = geom :=
    (haFrame 14 (by decide)).trans call.projectInput.base_reg
  have ha15 : a.regs 15 = count :=
    (haFrame 15 (by decide)).trans call.projectInput.count_reg
  let b := a.set 23 1
  have hbRun : ExecBounded W L (.op (.const 23 1) : Code Basis.standard 24) a b 1 :=
    ExecBounded.const (call.sharedInput.digit_fits.of_le Nat.one_le_two_pow)
  have hb23 : b.regs 23 = 1 := by simp [b, Data.set]
  have hb5 : b.regs 5 = a.regs 5 := by simp [b, Data.set]
  have hbBit : b.regs 5 < 2 := hb5 ▸ haBit
  have hbFlag : b.regs 5 = 1 ↔ recordSharedMatches record mask shared letterBits width := by rwa [hb5]
  by_cases hmatch : recordSharedMatches record mask shared letterBits width
  · have hc : (Cond.eq 5 23).Holds b := by rw [Cond.holds_eq, hb23]; exact hbFlag.mpr hmatch
    have hcall : RecordProjectCall W L record geom count letterBits positions (b.comap projectBank) := {
      record_reg := by change b.regs 0 = _; simp [b, Data.set, ha0]
      base_reg := by change b.regs 14 = _; simp [b, Data.set, ha14]
      count_reg := by change b.regs 15 = _; simp [b, Data.set, ha15]
      width_reg := by change b.regs 4 = _; simp [b, Data.set, ha4]
      geometry := by
        intro i hi
        change a.mem _ = _
        rw [haMem]
        exact call.projectInput.geometry i hi
      record_fits := call.projectInput.record_fits
      cursor_fits := call.projectInput.cursor_fits
      address_fits := call.projectInput.address_fits
      address_bound := call.projectInput.address_bound
      mask_fits := call.projectInput.mask_fits
      shift_fits := call.projectInput.shift_fits
      word_width := call.projectInput.word_width }
    obtain ⟨q, hproj, ⟨hq, hMem⟩, hframe⟩ :=
      TreeMain.execBounded_rename_post hp (project_record_code_execBounded hcall)
    change q.regs 16 = _ at hq
    let y := q.set 0 (q.regs 16)
    have hcopy : ExecBounded W L (.op (.copy 0 16) : Code Basis.standard 24) q y 1 :=
      ExecBounded.copy
    have hy5 : y.regs 5 = b.regs 5 := by
      simp only [y, Data.set_regs, Function.update_of_ne (by decide : (5 : Fin 24) ≠ 0)]
      exact hframe 5 (by decide)
    refine ⟨y, ?_, hy5 ▸ hbBit, hy5 ▸ hbFlag, ?_, hMem.trans haMem⟩
    · exact (ha.seq (hbRun.seq ((hproj.seq hcopy).branch_pos hc))).mono (by omega)
    · intro _
      simpa [y, Data.set] using hq
  · have hc : ¬(Cond.eq 5 23).Holds b := by rw [Cond.holds_eq, hb23, hbFlag]; exact hmatch
    let y := b.set 0 0
    have hz : ExecBounded W L (.op (.const 0 0) : Code Basis.standard 24) b y 1 :=
      ExecBounded.const (fits_zero W)
    have hy5 : y.regs 5 = b.regs 5 := by simp [y, Data.set]
    refine ⟨y, (ha.seq (hbRun.seq (hz.branch_neg hc))).mono (by omega),
      hy5 ▸ hbBit, hy5 ▸ hbFlag, ?_, haMem⟩
    intro hy
    exact (hmatch (hbFlag.mp (hy5 ▸ hy))).elim

end DesignPIR.Lib.TreeServers
