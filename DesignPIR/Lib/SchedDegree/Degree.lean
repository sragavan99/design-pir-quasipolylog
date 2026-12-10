import DesignPIR.Defs.Schedule

/-! The telescoping degree calculation in “A schedule for any slope”. -/

namespace DesignPIR.Lib.SchedDegree

open Finset

private theorem dbarEnd_pos (S : SchedParams) (j : ℕ) : 0 < S.dbarEnd j := by
  induction j with
  | zero => exact Nat.zero_lt_one
  | succ j ih =>
    rw [SchedParams.dbarEnd]
    omega

/-- The degree starts positive and stays positive under lifts and passes. -/
theorem dbar_pos (S : SchedParams) (j k : ℕ) : 0 < S.dbar j k := by
  have h := dbarEnd_pos S (j - 1)
  unfold SchedParams.dbar
  omega

private theorem dbar_add_stageCap_eq_lift (S : SchedParams) (j : ℕ)
    (hsteps : ∀ i < S.stagePasses (j + 1), S.stageCap (j + 1) (i + 1) ≤ S.stageCap (j + 1) i)
    {k : ℕ} (hk : k ≤ S.stagePasses (j + 1)) :
    S.dbar (j + 1) k + 8 * S.stageCap (j + 1) k =
      2 * S.dbarEnd j + 8 * (2 * S.midCap j + 1) := by
  induction k with
  | zero =>
    simp [SchedParams.dbar, SchedParams.stageCap, SchedParams.liftCap]
  | succ k ih =>
    have hcap := hsteps k (by omega)
    have hprev := ih (by omega)
    have hnext : S.dbar (j + 1) (k + 1) = S.dbar (j + 1) k +
        8 * (S.stageCap (j + 1) k - S.stageCap (j + 1) (k + 1)) := by
      simp only [SchedParams.dbar, sum_range_succ, Nat.add_assoc]
    omega

private theorem stageCap_stagePasses_of_lt (S : SchedParams) (j : ℕ) (hj : j + 1 < S.J) :
    S.stageCap (j + 1) (S.stagePasses (j + 1)) = S.midCap (j + 1) := by
  have hne := Nat.ne_of_lt hj
  simp only [SchedParams.stagePasses, ite_eq_right hne, Nat.add_zero, SchedParams.stageCap, le_refl,
    ite_eq_left]
  rfl

private theorem dbarEnd_add_midCap_add_eq (S : SchedParams)
    (hsteps : ∀ j ∈ Icc 1 S.J, ∀ i < S.stagePasses j, S.stageCap j (i + 1) ≤ S.stageCap j i)
    (j : ℕ) (hj : j < S.J) :
    S.dbarEnd j + 8 * S.midCap j + 8 = 9 * 2 ^ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hstage : j + 1 ∈ Icc 1 S.J := mem_Icc.mpr ⟨by omega, by omega⟩
    have hprefix := dbar_add_stageCap_eq_lift S j (hsteps _ hstage) (le_refl _)
    have hdegree : S.dbar (j + 1) (S.stagePasses (j + 1)) = S.dbarEnd (j + 1) := rfl
    rw [hdegree, stageCap_stagePasses_of_lt S j hj] at hprefix
    have hprev := ih (by omega)
    rw [pow_succ]
    omega

/-- Telescoping the cap drops exactly gives the degree plus eight times the current cap.
The offset of eight makes the resulting quantity double at every lift. -/
theorem dbar_add_stageCap_add_eq (S : SchedParams)
    (hsteps : ∀ j ∈ Icc 1 S.J, ∀ i < S.stagePasses j, S.stageCap j (i + 1) ≤ S.stageCap j i)
    {j k : ℕ} (hj : j ∈ Icc 1 S.J) (hk : k ≤ S.stagePasses j) :
    S.dbar j k + 8 * S.stageCap j k + 8 = 9 * 2 ^ j := by
  have hjbounds := mem_Icc.mp hj
  cases j with
  | zero => omega
  | succ j =>
    have hprev := dbarEnd_add_midCap_add_eq S hsteps j (by omega)
    have hprefix := dbar_add_stageCap_eq_lift S j (hsteps _ hj) hk
    rw [pow_succ]
    omega

end DesignPIR.Lib.SchedDegree
