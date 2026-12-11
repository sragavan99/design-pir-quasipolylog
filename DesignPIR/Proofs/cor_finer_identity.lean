import DesignPIR.Statements.Finer
import DesignPIR.Lib.FinerInterp.Admissibility
import DesignPIR.Proofs.lem_finer_interp

namespace DesignPIR

open Lib.FinerInterp

theorem cor_finer_identity : Statements.cor_finer_identity := by
  classical
  intro h D m hh hD
  dsimp only
  let a : ℤ := ⌈Real.logb 2 (36 * (D : ℝ) / 5)⌉
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  constructor
  · intro hm V _ _ _ hdim e φ hφ
    change 2 * a + 6 * (h : ℤ) - 13 ≤ (m : ℤ) at hm
    have hstart : (D : ℝ) ≤ admissibleBound (2 * a) := by
      have heven : Even (2 * a) := ⟨a, by omega⟩
      rw [admissibleBound, ite_eq_left heven, show 2 * a / 2 = a by omega]
      have hpow : 36 * (D : ℝ) / 5 ≤ (2 : ℝ) ^ a := by
        rw [← Real.rpow_intCast]
        exact (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mp (Int.le_ceil _)
      linarith only [hpow]
    obtain ⟨flag₀, hφ₁⟩ := Lib.RowPoly.exists_flag_mem_one e φ hφ
    let flag : DualFlag V := ⟨flag₀.subspace, flag₀.monotone_subspace, flag₀.finrank_subspace⟩
    let ρ : Fin D → Dual V := fun _ => φ
    have hadm : is_finer_admissible flag (2 * a) ρ := by
      intro j _
      cases j with
      | zero =>
        have hφ₀ : φ ≠ 0 := by
          intro hzero
          exact zero_ne_one (by simpa only [hzero, LinearMap.zero_apply] using hφ)
        have hbot : flag.subspace 0 = ⊥ := flag₀.subspace_zero
        have hφ₁' : φ ∈ flag.subspace 1 := hφ₁
        simpa [weightedCount, outsideCount, ρ, hbot, hφ₀, hφ₁'] using hstart
      | succ j =>
        have hj : φ ∈ flag.subspace (j + 1) :=
          flag.monotone_subspace (Nat.succ_le_succ (Nat.zero_le j)) hφ₁
        have hj' : φ ∈ flag.subspace (j + 1 + 1) :=
          flag.monotone_subspace (Nat.le_succ (j + 1)) hj
        simpa [weightedCount, outsideCount, ρ, hj, hj'] using
          (admissibleBound_pos (2 * a - ((j + 1 : ℕ) : ℤ))).le
    obtain ⟨L, hL⟩ := lem_finer_interp V (Fin D) flag (h - 1) (2 * a) ρ hadm
      (fun _ => by rw [hdim]; omega) e
    exact ⟨L, by omega, by simpa using hD, hφ, hL⟩
  · intro hm
    change (m : ℤ) = 2 * a + 6 * (h : ℤ) - 13 at hm
    have hdim : (m : ℝ) = 2 * (a : ℝ) + 6 * (h : ℝ) - 13 := by exact_mod_cast hm
    have hceil : (a : ℝ) < Real.logb 2 (36 * (D : ℝ) / 5) + 1 := Int.ceil_lt_add_one _
    have hlog : Real.logb 2 (36 * (D : ℝ) / 5) < 3 + Real.logb 2 D := by
      rw [show 36 * (D : ℝ) / 5 = (36 / 5) * (D : ℝ) by ring,
        Real.logb_mul (by norm_num) hDpos.ne']
      have h36 : Real.logb 2 ((36 : ℝ) / 5) < 3 :=
        (Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)).2 (by norm_num)
      linarith only [h36]
    linarith only [hdim, hceil, hlog]

end DesignPIR
