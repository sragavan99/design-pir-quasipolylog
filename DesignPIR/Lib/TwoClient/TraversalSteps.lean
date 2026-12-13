import DesignPIR.Lib.TwoClient.Programs
import DesignPIR.Lib.TwoClient.TableOrder
import DesignPIR.Lib.TreeClient.ColexOrder

/-! Structured execution of the individual steps of the table traversal. -/

namespace DesignPIR.Lib.TwoClient

open Cslib.WordRAM

/-- Building the initial positional array writes its sentinel and starts both indices at zero. -/
theorem prepare_traversal_code_exec {W : ℕ} (x : Data 48) (h1 : Fits W 1) :
    ∃ y, Exec W prepareTraversalCode x y 5 ∧ y.regs 18 = 0 ∧ y.regs 20 = 0 ∧
      y.regs 19 = x.regs 2 ∧ y.regs 30 = 1 ∧
      y.mem = Function.update x.mem (x.regs 17) (x.regs 2) := by
  have h0 := fits_zero W
  unfold prepareTraversalCode
  wram_exec [h0, h1]
  wram_simp [Data.write_mem]

/-- Selecting the target bit takes one projection and one addition. -/
theorem select_table_bit_code_exec {W : ℕ} (x : Data 48)
    (haddr : Fits W (x.regs 17 + x.regs 18)) (htarget : Fits W (x.regs 16))
    (hcount : x.regs 18 < W)
    (hidx : Fits W (x.regs 20 + recordProjection (x.regs 16) (x.regs 17) x.mem (x.regs 18))) :
    ∃ y, ExecWithin W selectTableBitCode x y (9 * x.regs 18 + 6) ∧
      y.mem = x.mem ∧
      y.regs 22 = x.regs 20 + recordProjection (x.regs 16) (x.regs 17) x.mem (x.regs 18) := by
  have he := record_projection_code_exec (x.comap projectBank) rfl rfl rfl haddr htarget hcount
  obtain ⟨s, hs, ⟨hm, _, _, _, hprojection⟩, _⟩ :=
    ExecWithin.rename_post (show Function.Injective projectBank by decide) he
  change s.mem = x.mem at hm
  change s.regs 22 = recordProjection (x.regs 16) (x.regs 17) x.mem (x.regs 18) at hprojection
  have h20 : s.regs 20 = x.regs 20 := hs.regs_eq (by decide)
  let y := s.set 22 (s.regs 20 + s.regs 22)
  have hLast : Exec W (.op (.bin .add 22 20 22)) s y 1 :=
    Exec.bin (by simpa only [BinOp.eval, h20, hprojection] using hidx)
  exact ⟨y, hs.seq hLast.within, hm, by simp [y, Data.set, h20, hprojection]⟩

/-- Advance the logical bit offset by the width of the current table. -/
theorem advance_table_offset_code_exec {W : ℕ} (x : Data 48) (hone : x.regs 30 = 1)
    (hfit : Fits W (x.regs 20 + 2 ^ x.regs 18)) :
    ∃ y, Exec W advanceTableOffsetCode x y 2 ∧ y.mem = x.mem ∧
      y.regs 20 = x.regs 20 + 2 ^ x.regs 18 := by
  have hp : Fits W (1 <<< x.regs 18) := by
    rw [Nat.shiftLeft_eq, one_mul]
    exact hfit.of_le (Nat.le_add_left _ _)
  have hs : Fits W (x.regs 20 + 1 <<< x.regs 18) := by
    simpa only [Nat.shiftLeft_eq, one_mul] using hfit
  unfold advanceTableOffsetCode
  wram_exec [hp, hs, hone]
  wram_simp [Nat.shiftLeft_eq, one_mul]

/-- If there is a next set, the traversal advances the array by one colex rank. -/
theorem continue_tables_step_exec {W width cap : ℕ} (x : Data 48)
    (u : CappedPositions width cap) (hone : Fits W 1)
    (hwidth : x.regs 19 = width) (hwFit : Fits W width)
    (haddr : Fits W (x.regs 17 + x.regs 18 + 1)) (hMore : x.regs 20 < x.regs 21)
    (hArray : TreeClient.MaskInArray (x.regs 17) (x.regs 18) x.mem u)
    (hNext : (setRank width cap u).val + 1 < TreeClient.maskLength width (1 * cap)) :
    ∃ y v, ExecWithin W continueTablesCode x y (16 * x.regs 18 + 16) ∧
      (setRank width cap v).val = (setRank width cap u).val + 1 ∧
      y.regs 17 = x.regs 17 ∧ y.regs 19 = width ∧ y.regs 20 = x.regs 20 ∧
      TreeClient.MaskInArray (y.regs 17) (y.regs 18) y.mem v ∧
      ∀ a, a < x.regs 17 → y.mem a = x.mem a := by
  have he := TreeClient.nextColexCode_exec_mask (x.comap nextBank) u
    hone haddr hwFit hwidth hArray hNext
  have he' : ∃ s,
      ExecWithin W TreeClient.nextColexCode (x.comap nextBank) s (16 * x.regs 18 + 15) ∧
      ∃ v : CappedPositions width cap,
        (setRank width cap v).val = (setRank width cap u).val + 1 ∧
        s.regs 0 = x.regs 17 ∧ s.regs 2 = width ∧
        TreeClient.MaskInArray (s.regs 0) (s.regs 1) s.mem v ∧
        ∀ a, a < x.regs 17 → s.mem a = x.mem a := by
    obtain ⟨s, v, he, hv, hb, hw, hA, hm⟩ := he
    exact ⟨s, he, v, hv, hb, hw, hA, fun a ha => hm a (by
      change ¬ (x.regs 17 ≤ a ∧ a ≤ x.regs 17 + x.regs 18 + 1)
      omega)⟩
  obtain ⟨y, hy, ⟨v, hv, hb, hw, hA, hm⟩, _⟩ :=
    ExecWithin.rename_post (show Function.Injective nextBank by decide) he'
  refine ⟨y, v, ?_, hv, hb, hw, hy.regs_eq (by decide), hA, hm⟩
  exact (ExecWithin.branch_pos (show (Cond.lt 20 21).Holds x from hMore) hy).mono (by omega)

/-- On the final table the last branch only leaves the cursor unchanged. -/
theorem continue_tables_exit_exec {W : ℕ} (x : Data 48) (hdone : ¬ x.regs 20 < x.regs 21) :
    Exec W continueTablesCode x x 3 := by
  have h : Exec (B := Basis.standard) W (.op (.copy 20 20)) x x 1 := by
    have hEq : x.set 20 (x.regs 20) = x := by
      cases x
      simp [Data.set]
    simpa only [hEq] using (Exec.copy (B := Basis.standard) (x := x) (d := 20) (s := 20) (w := W))
  exact Exec.branch_neg (show ¬(Cond.lt 20 21).Holds x from hdone) h

end DesignPIR.Lib.TwoClient
