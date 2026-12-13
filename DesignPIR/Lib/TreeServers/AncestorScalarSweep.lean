import DesignPIR.Lib.Tables.TabulateLoops
import CslibFrontier.Computability.WordRAM.BoundedExec

/-! Store the terminal multiplier rows for the earlier ancestors of a selected leaf. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM Tables

set_option autoImplicit false

/-- Run one scalar call for each earlier ancestor in increasing depth order. -/
def ancestorScalarSweepCode {r : ℕ} (keep : Fin r) (stage : ℕ → Code Basis.standard r) :
    ℕ → Code Basis.standard r
  | 0 => .op (.copy keep keep)
  | k + 1 => .seq (ancestorScalarSweepCode keep stage k) (stage k)

/-- The already written portion of the scalar array, with one slot of width
`stride` for each row. -/
def AncestorScalarRowsAt (base stride done : ℕ) (size : ℕ → ℕ)
    (value : ℕ → ℕ → ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ k < done, ∀ ν < size k, mem (base + k * stride + ν) = value k ν

/-- A stage writes its row and reuses the same scratch interval. Earlier rows,
all words below the array, and protected registers survive the full sweep. -/
theorem ancestor_scalar_sweep_execBounded {r W L base stride count scratch scratchWords T : ℕ}
    (keep : Fin r) (stage : ℕ → Code Basis.standard r)
    (size : ℕ → ℕ) (value : ℕ → ℕ → ℕ) (protectedReg : Fin r → Prop) (x : Data r)
    (hSize : ∀ k < count, size k ≤ stride)
    (hScratch : base + count * stride ≤ scratch)
    (hStage : ∀ k < count, ∀ a : Data r,
      (∀ addr < base, a.mem addr = x.mem addr) →
      (∀ reg, protectedReg reg → a.regs reg = x.regs reg) →
      ∃ b, ExecBounded W L (stage k) a b T ∧
        (∀ ν < size k, b.mem (base + k * stride + ν) = value k ν) ∧
        (∀ addr, OutsideWords (base + k * stride) (size k) addr →
          OutsideWords scratch scratchWords addr → b.mem addr = a.mem addr) ∧
        (∀ reg, protectedReg reg → b.regs reg = a.regs reg)) :
    ∃ y, ExecBounded W L (ancestorScalarSweepCode keep stage count) x y (1 + count * T) ∧
      AncestorScalarRowsAt base stride count size value y.mem ∧
      (∀ addr, OutsideWords base (count * stride) addr →
        OutsideWords scratch scratchWords addr → y.mem addr = x.mem addr) ∧
      (∀ reg, protectedReg reg → y.regs reg = x.regs reg) := by
  have hSweep (done : ℕ) (hDone : done ≤ count) :
      ∃ y, ExecBounded W L (ancestorScalarSweepCode keep stage done) x y (1 + done * T) ∧
        AncestorScalarRowsAt base stride done size value y.mem ∧
        (∀ addr, OutsideWords base (done * stride) addr →
          OutsideWords scratch scratchWords addr → y.mem addr = x.mem addr) ∧
        (∀ reg, protectedReg reg → y.regs reg = x.regs reg) := by
    induction done with
    | zero =>
      let y := x.set keep (x.regs keep)
      have hy : ExecBounded W L (.op (.copy keep keep) : Code Basis.standard r) x y 1 :=
        ExecBounded.copy
      refine ⟨y, by simpa only [ancestorScalarSweepCode, Nat.zero_mul, Nat.add_zero] using hy,
        ?_, fun _ _ _ => rfl, ?_⟩
      · intro k hk
        exact (Nat.not_lt_zero _ hk).elim
      · intro reg _
        by_cases h : reg = keep
        · subst reg
          exact Data.set_regs_self ..
        · exact Data.set_regs_of_ne h _
    | succ k ih =>
      have hk : k < count := hDone
      have hKEnd : base + (k + 1) * stride ≤ scratch :=
        (Nat.add_le_add_left (Nat.mul_le_mul_right stride hDone) base).trans hScratch
      obtain ⟨a, ha, haRows, haMem, haRegs⟩ := ih hk.le
      have haBefore (addr : ℕ) (h : addr < base) : a.mem addr = x.mem addr :=
        haMem addr (Or.inl h) (Or.inl (h.trans_le ((Nat.le_add_right _ _).trans hScratch)))
      obtain ⟨b, hb, hbRow, hbMem, hbRegs⟩ := hStage k hk a haBefore haRegs
      have hRowEnd : base + k * stride + size k ≤ base + (k + 1) * stride := by
        rw [Nat.add_mul, Nat.one_mul]
        have := hSize k hk
        omega
      refine ⟨b, ?_, ?_, ?_, fun reg h => (hbRegs reg h).trans (haRegs reg h)⟩
      · simpa only [ancestorScalarSweepCode, Nat.succ_mul, ← Nat.add_assoc] using ha.seq hb
      · intro i hi ν hν
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | rfl
        · have hPrev : base + i * stride + ν < base + k * stride := by
            have h₀ := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt hi')
            have h₁ := (hν.trans_le (hSize i (hi'.trans hk)))
            rw [Nat.succ_mul] at h₀
            omega
          exact (hbMem _ (Or.inl hPrev) (Or.inl (hPrev.trans_le
            ((Nat.le_add_right _ _).trans (hRowEnd.trans hKEnd))))).trans (haRows i hi' ν hν)
        · exact hbRow ν hν
      · intro addr hRows hWork
        have hHere : OutsideWords (base + k * stride) (size k) addr :=
          hRows.imp (fun h => h.trans_le (Nat.le_add_right _ _)) (hRowEnd.trans ·)
        have hEarlier : OutsideWords base (k * stride) addr :=
          hRows.imp id (fun h => ((Nat.le_add_right _ _).trans hRowEnd).trans h)
        exact (hbMem addr hHere hWork).trans (haMem addr hEarlier hWork)
  exact hSweep count le_rfl

end DesignPIR.Lib.TreeServers
