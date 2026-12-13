import CslibFrontier.Computability.WordRAM.CountingLoop
import DesignPIR.Lib.TreeClient.Coordinates

/-! A register routine for the exact capped dictionary lengths used by the tree. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM Finset

private def chooseSumBody : Code Basis.standard 8 :=
  .seq (.op (.bin .sub 6 0 4))
    (.seq (.op (.bin .mul 6 5 6))
      (.seq (.op (.bin .add 4 4 7))
        (.seq (.op (.bin .div 5 6 4)) (.op (.bin .add 2 2 5)))))

/-- Read the ground-set size from register `0` and the cap from register `1`,
and write the exact capped dictionary length to register `2`. -/
def chooseSumCode : Code Basis.standard 8 :=
  .seq (.branch (.lt 0 1) (.op (.copy 3 0)) (.op (.copy 3 1)))
    (.seq (.op (.const 4 0))
      (.seq (.op (.const 7 1))
        (.seq (.op (.copy 2 7))
          (.seq (.op (.copy 5 7)) (.loop (.lt 4 3) chooseSumBody)))))

private theorem exec_bin {w r : ℕ} {x : Data r} {f : BinOp} {d a b : Fin r} {v : ℕ}
    (hv : f.eval (x.regs a) (x.regs b) = v) (hfit : Fits w v) :
    ExecWithin w (.op (.bin f d a b)) x (x.set d v) 1 := by
  rw [← hv] at hfit ⊢
  exact ExecWithin.bin hfit

private theorem choose_le_mask_length {N cap i : ℕ} (hi : i ≤ min N cap) :
    N.choose i ≤ TreeClient.maskLength N cap :=
  Finset.single_le_sum (f := N.choose) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))

private theorem partial_sum_le_mask_length {N cap i : ℕ} (hi : i ≤ min N cap) :
    (∑ j ∈ range (i + 1), N.choose j) ≤ TreeClient.maskLength N cap :=
  Finset.sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => Nat.zero_le _)

set_option maxHeartbeats 600000 in
/-- Iterative exact binomial arithmetic computes the length in linear time in the smaller
of the ground-set size and cap. The product bound covers each interim numerator. -/
theorem choose_sum_code_exec {w N cap : ℕ} {x : Data 8}
    (hN : x.regs 0 = N) (hcap : x.regs 1 = cap)
    (hfit : Fits w (TreeClient.maskLength N cap * (N + 1))) :
    ∃ y, ExecWithin w chooseSumCode x y (7 * min N cap + 9) ∧
      y.regs 2 = TreeClient.maskLength N cap ∧ y.regs 0 = N ∧ y.regs 1 = cap ∧ y.mem = x.mem := by
  let M := TreeClient.maskLength N cap
  let lim := min N cap
  let pref := fun i => ∑ j ∈ range (i + 1), N.choose j
  have hM : 1 ≤ M := by
    simpa only [Nat.choose_zero_right] using
      (choose_le_mask_length (N := N) (cap := cap) (i := 0) (Nat.zero_le _))
  have hfitM : Fits w M := hfit.of_le (Nat.le_mul_of_pos_right _ (by omega))
  have hfitN : Fits w N := hfit.of_le
    ((Nat.le_succ N).trans (Nat.le_mul_of_pos_left _ (by omega)))
  have hone : Fits w 1 := hfitM.of_le hM
  have hzero : Fits w 0 := hone.of_le zero_le_one
  let x₀ := x.set 3 lim
  let x₁ := x₀.set 4 0
  let x₂ := x₁.set 7 1
  let x₃ := x₂.set 2 1
  let x₄ := x₃.set 5 1
  have hmin : ExecWithin w (.branch (.lt 0 1) (.op (.copy 3 0)) (.op (.copy 3 1)) :
      Code Basis.standard 8) x x₀ 3 := by
    apply ExecWithin.branch
    · intro h
      simp only [Cond.holds_lt, hN, hcap] at h
      simpa only [x₀, lim, min_eq_left h.le, hN] using
        (ExecWithin.copy (w := w) (B := Basis.standard) (x := x) (d := 3) (s := 0))
    · intro h
      simp only [Cond.holds_lt, hN, hcap] at h
      simpa only [x₀, lim, min_eq_right (Nat.le_of_not_lt h), hcap] using
        (ExecWithin.copy (w := w) (B := Basis.standard) (x := x) (d := 3) (s := 1))
  have h₁ : ExecWithin w (.op (.const 4 0) : Code Basis.standard 8) x₀ x₁ 1 :=
    ExecWithin.const hzero
  have h₂ : ExecWithin w (.op (.const 7 1) : Code Basis.standard 8) x₁ x₂ 1 :=
    ExecWithin.const hone
  have h₃ : ExecWithin w (.op (.copy 2 7) : Code Basis.standard 8) x₂ x₃ 1 := by
    simpa [x₂, x₃, Data.set] using
      (ExecWithin.copy (w := w) (B := Basis.standard) (x := x₂) (d := 2) (s := 7))
  have h₄ : ExecWithin w (.op (.copy 5 7) : Code Basis.standard 8) x₃ x₄ 1 := by
    simpa +decide [x₂, x₃, x₄, Data.set] using
      (ExecWithin.copy (w := w) (B := Basis.standard) (x := x₃) (d := 5) (s := 7))
  let Inv := fun i (u : Data 8) => u.regs 0 = N ∧ u.regs 1 = cap ∧ u.regs 2 = pref i ∧
    u.regs 3 = lim ∧ u.regs 5 = N.choose i ∧ u.regs 7 = 1 ∧ u.mem = x.mem
  have hx4 : x₄.regs 4 = 0 := by simp +decide [x₀, x₁, x₂, x₃, x₄, Data.set]
  have hstart : Inv (x₄.regs 4) x₄ := by
    simp +decide [Inv, x₀, x₁, x₂, x₃, x₄, Data.set, pref, hN, hcap]
  have hstep (u : Data 8) (hu : Inv (u.regs 4) u) (hi : u.regs 4 < lim) :
      ∃ v, ExecWithin w chooseSumBody u v 5 ∧ Inv (u.regs 4 + 1) v ∧
        v.regs 4 = u.regs 4 + 1 := by
    obtain ⟨hu0, hu1, hu2, hu3, hu5, hu7, hum⟩ := hu
    let i := u.regs 4
    have hnext : i + 1 ≤ lim := by omega
    have hiN : i + 1 ≤ N := hnext.trans (min_le_left _ _)
    have hnum : Fits w (N.choose i * (N - i)) := hfit.of_le
      (Nat.mul_le_mul (choose_le_mask_length (Nat.le_of_lt hi)) (by omega))
    have hdiv : N.choose i * (N - i) / (i + 1) = N.choose (i + 1) := by
      rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega)]
    have hsum : pref i + N.choose (i + 1) = pref (i + 1) := by
      unfold pref
      exact (sum_range_succ (fun j => N.choose j) (i + 1)).symm
    let u₁ := u.set 6 (N - i)
    let u₂ := u₁.set 6 (N.choose i * (N - i))
    let u₃ := u₂.set 4 (i + 1)
    let u₄ := u₃.set 5 (N.choose (i + 1))
    let u₅ := u₄.set 2 (pref (i + 1))
    have hs₁ : ExecWithin w (.op (.bin .sub 6 0 4)) u u₁ 1 := by
      apply exec_bin _ (hfitN.of_le (Nat.sub_le _ _))
      change u.regs 0 - u.regs 4 = N - i
      rw [hu0]
    have hs₂ : ExecWithin w (.op (.bin .mul 6 5 6)) u₁ u₂ 1 := by
      apply exec_bin _ hnum
      simp +decide [u₁, hu5, i, Data.set, BinOp.eval]
    have hs₃ : ExecWithin w (.op (.bin .add 4 4 7)) u₂ u₃ 1 := by
      apply exec_bin _ (hfitN.of_le hiN)
      simp +decide [u₂, u₁, hu7, i, Data.set, BinOp.eval]
    have hs₄ : ExecWithin w (.op (.bin .div 5 6 4)) u₃ u₄ 1 := by
      apply exec_bin _ (hfitM.of_le (choose_le_mask_length hnext))
      simpa +decide [u₃, u₂, u₁, Data.set, BinOp.eval] using hdiv
    have hs₅ : ExecWithin w (.op (.bin .add 2 2 5)) u₄ u₅ 1 := by
      apply exec_bin _ (hfitM.of_le (partial_sum_le_mask_length hnext))
      simpa +decide [u₄, u₃, u₂, u₁, Data.set, BinOp.eval, hu2, i] using hsum
    refine ⟨u₅, hs₁.seq (hs₂.seq (hs₃.seq (hs₄.seq hs₅))), ?_, ?_⟩
    · simp +decide [Inv, u₅, u₄, u₃, u₂, u₁, Data.set, i, hu0, hu1, hu3, hu7, hum]
    · simp +decide [u₅, u₄, u₃, Data.set, i]
  obtain ⟨y, hy, ⟨hy0, hy1, hy2, -, -, -, hym⟩, -⟩ :=
    ExecWithin.loop_count (index := 4) (limit := 3) Inv (fun _ h => h.2.2.2.1) hstep
      (by rw [hx4]; exact Nat.zero_le _) hstart
  rw [hx4, Nat.sub_zero] at hy
  refine ⟨y, ?_, hy2, hy0, hy1, hym⟩
  exact (hmin.seq (h₁.seq (h₂.seq (h₃.seq (h₄.seq hy))))).mono (by dsimp only [lim]; omega)

end DesignPIR.Lib.TreeServers
