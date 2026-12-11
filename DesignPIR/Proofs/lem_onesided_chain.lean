import DesignPIR.Proofs.lem_elementary_onesided
import DesignPIR.Proofs.prop_onesided_78

namespace DesignPIR

private def HasOneSidedChain (w R : ℕ) : Prop :=
  ∃ T : Fin (R + 1) → ℕ, T 0 = w ∧ T (Fin.last R) = 0 ∧ StrictAnti T ∧
    ∀ j : Fin R, ∃ f : QuadraticTable (T j.castSucc) → F2, IsOneSidedStep f (T j.succ)

private theorem oneSidedChain_zero : HasOneSidedChain 0 0 := by
  refine ⟨fun _ => 0, rfl, rfl, ?_, fun j => j.elim0⟩
  intro i j h
  have hij : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
  exact (lt_irrefl _ (hij ▸ h)).elim

private theorem oneSidedChain_prepend {w t R : ℕ} {f : QuadraticTable w → F2}
    (hf : IsOneSidedStep f t) (hlt : t < w) (h : HasOneSidedChain t R) :
    HasOneSidedChain w (R + 1) := by
  obtain ⟨T, h0, hlast, hT, hstep⟩ := h
  refine ⟨Fin.cases w T, rfl, ?_, ?_, ?_⟩
  · rw [← Fin.succ_last]
    exact hlast
  · intro i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases ?_ (fun j' _ => ?_) j
      · exact fun hlt => (lt_irrefl _ hlt).elim
      · change T j' < w
        calc
          T j' ≤ T 0 := hT.antitone (Fin.zero_le _)
          _ = t := h0
          _ < w := hlt
    · refine Fin.cases ?_ (fun j' hij => ?_) j
      · exact fun hij => (Fin.not_lt_zero _ hij).elim
      · exact hT (Fin.succ_lt_succ_iff.mp hij)
  · intro j
    refine Fin.cases ?_ (fun j' => ?_) j
    · change ∃ f : QuadraticTable w → F2, IsOneSidedStep f (T 0)
      exact ⟨f, h0.symm ▸ hf⟩
    · simpa only [Fin.castSucc_succ, Fin.cases_succ] using hstep j'

private theorem exists_short_oneSidedChain_of_le_seven :
    ∀ w : ℕ, w ≤ 7 → ∃ R ≤ max 1 (w - 1), HasOneSidedChain w R := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases h0 : w = 0
    · exact ⟨0, Nat.zero_le _, h0.symm ▸ oneSidedChain_zero⟩
    have hwpos : 1 ≤ w := by omega
    by_cases h2 : w ≤ 2
    · exact ⟨1, le_max_left _ _,
        oneSidedChain_prepend (lem_elementary_onesided.2 w hwpos h2) (by omega)
          oneSidedChain_zero⟩
    obtain ⟨R, hR, hchain⟩ := ih (w - 1) (by omega) (by omega)
    exact ⟨R + 1, by omega,
      oneSidedChain_prepend (lem_elementary_onesided.1 w hwpos) (by omega) hchain⟩

private theorem exists_oneSidedChain_of_le_seven (k w : ℕ) (h : w ≤ 7) :
    ∃ R ≤ k + 6, HasOneSidedChain w R := by
  obtain ⟨R, hR, hchain⟩ := exists_short_oneSidedChain_of_le_seven w h
  exact ⟨R, by omega, hchain⟩

private theorem exists_oneSidedChain_of_lt_pow (k w : ℕ)
    (hw : (w : ℝ) < 7 + (8 / 7 : ℝ) ^ k) :
    ∃ R ≤ k + 6, HasOneSidedChain w R := by
  induction k generalizing w with
  | zero =>
    apply exists_oneSidedChain_of_le_seven
    norm_num at hw
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hw)
  | succ k ih =>
    by_cases hs : w ≤ 7
    · exact exists_oneSidedChain_of_le_seven _ _ hs
    let t := w - w / 8
    have hlt : t < w := by dsimp [t]; omega
    have ht₀ : 8 * t ≤ 7 * w + 7 := by dsimp [t]; omega
    have ht₁ : 8 * (t : ℝ) ≤ 7 * (w : ℝ) + 7 := by exact_mod_cast ht₀
    have ht : (t : ℝ) < 7 + (8 / 7 : ℝ) ^ k := by
      rw [pow_succ] at hw
      linarith only [hw, ht₁]
    obtain ⟨f, hf, _⟩ := prop_onesided_78 (w / 8) w (by omega) (by omega)
    obtain ⟨R, hR, hchain⟩ := ih t ht
    exact ⟨R + 1, by omega, oneSidedChain_prepend hf hlt hchain⟩

theorem lem_onesided_chain : Statements.lem_onesided_chain := by
  intro w hw
  let k := ⌈Real.logb (8 / 7) w⌉₊
  have hwpos : 0 < (w : ℝ) := by exact_mod_cast hw
  have hpow : (w : ℝ) ≤ (8 / 7 : ℝ) ^ k := by
    rw [← Real.rpow_natCast]
    exact (Real.logb_le_iff_le_rpow (by norm_num) hwpos).mp (Nat.le_ceil _)
  obtain ⟨R, hR, T, hT0, hTR, hanti, hstep⟩ :=
    exists_oneSidedChain_of_lt_pow k w (by linarith)
  refine ⟨R, ?_, hR, T, hT0, hTR, hanti, hstep⟩
  by_contra h
  have hzero : R = 0 := by omega
  subst R
  have heq : T 0 = T (Fin.last 0) := rfl
  omega

end DesignPIR
