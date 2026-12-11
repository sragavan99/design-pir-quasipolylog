import DesignPIR.Proofs.lem_Eh_designs
import DesignPIR.Proofs.lem_seed_design

/-! Proof of `lem:chain-x0` in the paper's answer-recursion section. -/

namespace DesignPIR

private def ExponentStep (k x y : ℕ) : Prop :=
  ∃ w' : ℕ, 2 ^ x - 1 ≤ w' ∧ ∃ F : MLPoly (Fin w'),
    IsDesign F ∧ F.HasQueryCap k ∧ F.HasAnswerCap (2 ^ y - 1)

private structure ExponentChain (k x R : ℕ) where
  levels : Fin (R + 1) → ℕ
  first : levels 0 = x
  last : levels (Fin.last R) = 0
  decreasing : StrictAnti levels
  steps : ∀ j : Fin R, ExponentStep k (levels j.castSucc) (levels j.succ)

private def ExponentChain.zero (k : ℕ) : ExponentChain k 0 0 where
  levels := fun _ => 0
  first := rfl
  last := rfl
  decreasing := by
    intro i j h
    change i.val < j.val at h
    have hj := j.isLt
    omega
  steps := Fin.elim0

private def ExponentChain.prepend {k x y R : ℕ} (chain : ExponentChain k y R)
    (hy : y < x) (hstep : ExponentStep k x y) : ExponentChain k x (R + 1) where
  levels := Fin.cons x chain.levels
  first := Fin.cons_zero _ _
  last := by rw [← Fin.succ_last, Fin.cons_succ, chain.last]
  decreasing := by
    have hfromFirst (i : Fin (R + 1)) : chain.levels i < x := by
      have hle : chain.levels i ≤ y := by
        exact (chain.decreasing.antitone (Fin.zero_le i)).trans_eq chain.first
      exact hle.trans_lt hy
    intro i j hij
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero i hij).elim
    | succ j =>
      cases i using Fin.cases with
      | zero => simpa only [Fin.cons_zero, Fin.cons_succ] using hfromFirst j
      | succ i =>
        simpa only [Fin.cons_succ] using chain.decreasing (Fin.succ_lt_succ_iff.mp hij)
  steps := by
    intro j
    cases j using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, chain.first]
      exact hstep
    | succ j =>
      rw [Fin.castSucc_succ, Fin.cons_succ, Fin.cons_succ]
      exact chain.steps j

theorem lem_chain_x0 : Statements.lem_chain_x0 := by
  intro c x₀ hc hx₀
  let k := 17 * c - 36
  let η := Nat.clog 2 c
  let B := 8 + η
  let X := c + B
  let e := Nat.log 2 (k + 1)
  have hηpos : 0 < η := Nat.clog_pos (by decide) (by omega)
  have hηc : η ≤ c := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := c)).le
  have hpowη : c ≤ 2 ^ η := Nat.le_pow_clog (by decide) c
  have hpowη' : 2 ^ η < 2 * c := by
    have h := Nat.pow_pred_clog_lt_self (b := 2) (x := c) (by decide) (by omega)
    rw [← Nat.sub_add_cancel (show 1 ≤ η by omega), pow_succ]
    change 2 ^ (η - 1) < c at h
    omega
  have he : η + 2 ≤ e := by
    apply Nat.le_log_of_pow_le (by decide)
    rw [pow_add]
    norm_num
    dsimp [k]
    omega
  have hePos : 0 < e := by omega
  have heWidth : 2 ^ e - 1 ≤ k := by
    have h := Nat.pow_log_le_self 2 (show k + 1 ≠ 0 by omega)
    change 2 ^ e ≤ k + 1 at h
    omega
  have hBe : B ≤ 3 * e := by dsimp [B]; omega
  have hbase : 3 * X + 25 ≤ 2 ^ (B - 1) := by
    have hE : B - 1 = η + 7 := by dsimp [B]; omega
    rw [hE, pow_add]
    norm_num
    dsimp [X, B]
    omega
  have hdom (q : ℕ) : 3 * (X + q) + 25 ≤ 2 ^ (B - 1 + q) := by
    induction q with
    | zero => simpa only [Nat.add_zero] using hbase
    | succ q ih =>
      rw [Nat.add_succ (B - 1) q, pow_succ]
      omega
  have high_step (x : ℕ) (hx : X ≤ x) : ExponentStep k x (x - c) := by
    have hx4 : 4 ≤ x := by dsimp [X, B] at hx; omega
    obtain ⟨F, T, hF, hQ, hT, hbound⟩ := lem_Eh_designs c x hc hx4
    have hcomp : 3 * x + 25 ≤ 2 ^ (x - c - 1) := by
      have h := hdom (x - X)
      have hsum : X + (x - X) = x := by omega
      have hexp : B - 1 + (x - X) = x - c - 1 := by dsimp [X] at *; omega
      rwa [hsum, hexp] at h
    have hcast : (x : ℤ) - c - 1 = ((x - c - 1 : ℕ) : ℤ) := by
      dsimp [X, B] at hx
      omega
    rw [hcast, zpow_natCast] at hbound
    have hpow : 2 ^ (x - c) = 2 ^ (x - c - 1) * 2 := by
      have hz : x - c = (x - c - 1) + 1 := by dsimp [X, B] at hx; omega
      conv_lhs => rw [hz, pow_succ]
    have hcompR : 3 * (x : ℝ) + 25 ≤ (2 : ℝ) ^ (x - c - 1) := by exact_mod_cast hcomp
    have hTR : (T : ℝ) + 1 ≤ (2 : ℝ) ^ (x - c - 1) * 2 := by linarith only [hcompR, hbound]
    have hTN : T + 1 ≤ 2 ^ (x - c - 1) * 2 := by exact_mod_cast hTR
    exact ⟨2 ^ x - 1, le_rfl, F, hF, hQ, fun a ha => (hT a ha).trans (by omega)⟩
  have middle_step (x : ℕ) (hx : B < x) (hX : x < X) : ExponentStep k x B := by
    have hx4 : 4 ≤ x := by dsimp [B] at hx; omega
    obtain ⟨F, T, hF, hQ, hT, hbound⟩ := lem_Eh_designs c x hc hx4
    have hcomp : 3 * x + 25 ≤ 2 ^ (B - 1) := by omega
    have hz : (2 : ℝ) ^ ((x : ℤ) - c - 1) ≤ (2 : ℝ) ^ (B - 1) := by
      rw [← Real.rpow_intCast, ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      have h : ((x : ℤ) - c - 1) ≤ ((B - 1 : ℕ) : ℤ) := by dsimp [X, B] at *; omega
      exact_mod_cast h
    have hpow : 2 ^ B = 2 ^ (B - 1) * 2 := by
      have hB : B = B - 1 + 1 := by dsimp [B]; omega
      conv_lhs => rw [hB, pow_succ]
    have hcompR : 3 * (x : ℝ) + 25 ≤ (2 : ℝ) ^ (B - 1) := by exact_mod_cast hcomp
    have hTR : (T : ℝ) + 1 ≤ (2 : ℝ) ^ (B - 1) * 2 := by linarith only [hcompR, hz, hbound]
    have hTN : T + 1 ≤ 2 ^ (B - 1) * 2 := by exact_mod_cast hTR
    exact ⟨2 ^ x - 1, le_rfl, F, hF, hQ, fun a ha => (hT a ha).trans (by omega)⟩
  have seed_step (x : ℕ) : ExponentStep k x (x - e) := by
    let K := 2 ^ e - 1
    have hK : 1 ≤ K := by
      have h : 2 ^ 1 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
      dsimp [K]
      omega
    by_cases hxe : x ≤ e
    · have hw : 2 ^ x - 1 ≤ K :=
        Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hxe) 1
      have hx' : x - e = 0 := Nat.sub_eq_zero_of_le hxe
      let F : MLPoly (Fin K) := fun _ y => y Finset.univ
      have hseed := lem_seed_design (Fin K) (by simpa only [Fintype.card_fin] using hK)
      refine ⟨K, hw, F, hseed.1, ?_, ?_⟩
      · intro a ha
        exact (hseed.2.1 a ha).trans (by simpa only [Fintype.card_fin] using heWidth)
      · simpa only [hx', pow_zero, Nat.sub_self] using hseed.2.2.1
    · let W := (K + 1) * 2 ^ (x - e) - 1
      have hW : 2 ^ x - 1 = W := by
        dsimp [W, K]
        rw [Nat.sub_add_cancel (show 1 ≤ 2 ^ e from Nat.succ_le_of_lt (pow_pos (by decide) _)), ← pow_add,
          Nat.add_sub_of_le (by omega : e ≤ x)]
      let F : MLPoly (Fin W) := iteratedLift (fun _ y => y Finset.univ) (x - e)
      have hlift := cor_lifted_seed K (x - e) hK
      exact ⟨W, hW.le, F, hlift.1, fun a ha => (hlift.2.1 a ha).trans heWidth, hlift.2.2.1⟩
  have near_end (m x : ℕ) (hx : x ≤ m * e) :
      ∃ R ≤ m, Nonempty (ExponentChain k x R) := by
    induction m generalizing x with
    | zero =>
      have hx0 : x = 0 := by simpa using hx
      subst x
      exact ⟨0, le_rfl, ⟨ExponentChain.zero k⟩⟩
    | succ m ih =>
      by_cases hx0 : x = 0
      · subst x
        exact ⟨0, Nat.zero_le _, ⟨ExponentChain.zero k⟩⟩
      · have hx' : x - e ≤ m * e := by rw [Nat.succ_mul] at hx; omega
        obtain ⟨R, hR, ⟨chain⟩⟩ := ih (x - e) hx'
        exact ⟨R + 1, Nat.succ_le_succ hR, ⟨chain.prepend (by omega) (seed_step x)⟩⟩
  have below_X (x : ℕ) (hx : x < X) : ∃ R ≤ 4, Nonempty (ExponentChain k x R) := by
    by_cases h : x ≤ B
    · obtain ⟨R, hR, chain⟩ := near_end 3 x (h.trans hBe)
      exact ⟨R, hR.trans (by decide), chain⟩
    · obtain ⟨R, hR, ⟨chain⟩⟩ := near_end 3 B hBe
      exact ⟨R + 1, Nat.succ_le_succ hR,
        ⟨chain.prepend (by omega) (middle_step x (by omega) hx)⟩⟩
  have hcR : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have above_X (x : ℕ) (hx : X ≤ x) :
      ∃ R : ℕ, (R : ℝ) ≤ ((x : ℝ) - X) / c + 5 ∧ Nonempty (ExponentChain k x R) := by
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      have hprev : x - c < x := by dsimp [X, B] at hx; omega
      have hsub : 0 ≤ ((x : ℝ) - X) / c := by
        exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hx)) hcR.le
      by_cases h : X ≤ x - c
      · obtain ⟨R, hR, ⟨chain⟩⟩ := ih _ hprev h
        refine ⟨R + 1, ?_, ⟨chain.prepend hprev (high_step x hx)⟩⟩
        rw [Nat.cast_add, Nat.cast_one]
        have hxc : c ≤ x := by dsimp [X] at hx; omega
        have he : (((x - c : ℕ) : ℝ) - X) / c =
            ((x : ℝ) - X) / c - 1 := by
          rw [Nat.cast_sub hxc]
          field_simp
          ring
        rw [he] at hR
        linarith only [hR]
      · obtain ⟨R, hR, ⟨chain⟩⟩ := below_X (x - c) (by omega)
        refine ⟨R + 1, ?_, ⟨chain.prepend hprev (high_step x hx)⟩⟩
        have hR' : ((R + 1 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast (by omega : R + 1 ≤ 5)
        linarith only [hR', hsub]
  have bound (x : ℕ) : ∃ R : ℕ, (R : ℝ) ≤ (x : ℝ) / c + 4 ∧
      Nonempty (ExponentChain k x R) := by
    by_cases hx : X ≤ x
    · obtain ⟨R, hR, chain⟩ := above_X x hx
      have hXc : 1 ≤ (X : ℝ) / c := by
        apply (le_div_iff₀ hcR).mpr
        rw [one_mul]
        exact_mod_cast (by dsimp [X]; omega : c ≤ X)
      rw [sub_div] at hR
      exact ⟨R, by linarith only [hR, hXc], chain⟩
    · obtain ⟨R, hR, chain⟩ := below_X x (by omega)
      have hR' : (R : ℝ) ≤ 4 := by exact_mod_cast hR
      have hxR : 0 ≤ (x : ℝ) / c := by positivity
      exact ⟨R, by linarith only [hR', hxR], chain⟩
  obtain ⟨R, hR, ⟨chain⟩⟩ := bound x₀
  have hRpos : 1 ≤ R := by
    by_contra hn
    have hz : R = 0 := by omega
    subst R
    have h := chain.first.symm.trans chain.last
    omega
  exact ⟨R, hRpos, hR, chain.levels, chain.first, chain.last, chain.decreasing, chain.steps⟩

end DesignPIR
