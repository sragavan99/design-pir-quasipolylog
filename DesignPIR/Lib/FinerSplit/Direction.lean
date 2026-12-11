import DesignPIR.Defs.Finer
import DesignPIR.Lib.BooleanCube.Coefficients

/-! Averaging over the directions transverse to the next flag level. -/

namespace DesignPIR.Lib.FinerSplit

open Finset

variable {V I : Type} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]

theorem f2_eq_zero_or_one (t : F2) : t = 0 ∨ t = 1 := BooleanCube.bit_eq_zero_or_one t

theorem f2_eq_one_of_ne_zero {t : F2} (h : t ≠ 0) : t = 1 :=
  (f2_eq_zero_or_one t).resolve_left h

private theorem flag_step_lt (flag : DualFlag V) {p : ℕ} (hp : p < Module.finrank F2 V) :
    flag.subspace p < flag.subspace (p + 1) := by
  apply Submodule.lt_of_le_of_finrank_lt_finrank (flag.monotone_subspace (Nat.le_succ p))
  rw [flag.finrank_subspace, flag.finrank_subspace, min_eq_left hp.le,
    min_eq_left (Nat.succ_le_of_lt hp)]
  exact Nat.lt_succ_self _

private theorem transverse_directions_nonempty (flag : DualFlag V) {p : ℕ}
    (hp : p < Module.finrank F2 V) :
    ∃ v ∈ (flag.subspace p).dualCoannihilator,
      v ∉ (flag.subspace (p + 1)).dualCoannihilator := by
  have h : (flag.subspace (p + 1)).dualCoannihilator <
      (flag.subspace p).dualCoannihilator := by
    apply lt_of_le_of_ne (Submodule.dualCoannihilator_anti (flag_step_lt flag hp).le)
    intro heq
    apply (flag_step_lt flag hp).ne
    simpa only [Subspace.dualCoannihilator_dualAnnihilator_eq] using
      (congrArg Submodule.dualAnnihilator heq).symm
  exact IsConcreteLE.not_le_iff_exists.mp (not_le_of_gt h)

private theorem transverse_eval_eq_one (flag : DualFlag V) {p : ℕ}
    (hp : p < Module.finrank F2 V) {v : V}
    (hv : v ∈ (flag.subspace p).dualCoannihilator)
    (hv' : v ∉ (flag.subspace (p + 1)).dualCoannihilator)
    {ξ : Dual V} (hξ : ξ ∈ flag.subspace (p + 1)) (hξ' : ξ ∉ flag.subspace p) :
    ξ v = 1 := by
  apply f2_eq_one_of_ne_zero
  intro hzero
  let K := (flag.subspace (p + 1)) ⊓ (Module.Dual.eval F2 V v).ker
  have hle : flag.subspace p ≤ K := by
    intro η hη
    refine ⟨flag.monotone_subspace (Nat.le_succ p) hη, ?_⟩
    exact LinearMap.mem_ker.mpr ((Submodule.mem_dualCoannihilator _).mp hv _ hη)
  have hK_lt : K < flag.subspace (p + 1) := by
    apply lt_of_le_of_ne inf_le_left
    intro heq
    apply hv'
    rw [Submodule.mem_dualCoannihilator]
    intro η hη
    have hηK : η ∈ K := by simpa only [K, heq] using hη
    exact LinearMap.mem_ker.mp hηK.2
  have hrank := Submodule.finrank_lt_finrank_of_lt hK_lt
  rw [flag.finrank_subspace, min_eq_left (Nat.succ_le_of_lt hp)] at hrank
  have heq : flag.subspace p = K := by
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [flag.finrank_subspace, min_eq_left hp.le]
    omega
  exact hξ' (heq.symm ▸ (show ξ ∈ K from ⟨hξ, LinearMap.mem_ker.mpr hzero⟩))

private theorem exists_coannihilator_eval_one (E : Submodule F2 (Dual V))
    {ξ : Dual V} (hξ : ξ ∉ E) :
    ∃ a ∈ E.dualCoannihilator, ξ a = 1 := by
  have hnot : ξ ∉ E.dualCoannihilator.dualAnnihilator := by
    rwa [Subspace.dualCoannihilator_dualAnnihilator_eq]
  simp only [Submodule.mem_dualAnnihilator, not_forall] at hnot
  obtain ⟨a, ha, hξa⟩ := hnot
  exact ⟨a, ha, f2_eq_one_of_ne_zero hξa⟩

private noncomputable def detects (ξ : Dual V) (v : V) : ℝ :=
  if ξ v = 1 then 1 else 0

omit [FiniteDimensional F2 V] in
private theorem detectionCount_eq_sum_detects [Fintype I] (σ : I → Dual V) (v : V) :
    (detectionCount (v, σ) : ℝ) = ∑ i : I, detects (σ i) v := by
  classical
  change ((univ.filter fun i => σ i v ≠ 0).card : ℝ) = ∑ i : I, detects (σ i) v
  unfold detects
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext i
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨f2_eq_one_of_ne_zero, fun h => h ▸ one_ne_zero⟩

/-- In the transverse coset, forms in consecutive flag layers detect zero, all, and half
of the directions, respectively. -/
theorem exists_direction_detectionCount_le [Fintype I] (flag : DualFlag V) {p : ℕ}
    (σ : I → Dual V) (hp : p < Module.finrank F2 V) :
    ∃ v ∈ (flag.subspace p).dualCoannihilator,
      v ∉ (flag.subspace (p + 1)).dualCoannihilator ∧
      (detectionCount (v, σ) : ℝ) ≤ weightedCount flag p σ := by
  classical
  let B := {v : V // v ∈ (flag.subspace p).dualCoannihilator ∧
    v ∉ (flag.subspace (p + 1)).dualCoannihilator}
  let : Finite V := Module.finite_of_finite F2
  let : Fintype B := Fintype.ofFinite B
  obtain ⟨b, hb, hb'⟩ := transverse_directions_nonempty flag hp
  let : Nonempty B := ⟨⟨b, hb, hb'⟩⟩
  have havg (ξ : Dual V) :
      ∑ v : B, detects ξ v = (Fintype.card B : ℝ) *
        ((if ξ ∉ flag.subspace p then 1 else 0) -
          (if ξ ∉ flag.subspace (p + 1) then 1 else 0) / 2) := by
    by_cases hξ : ξ ∈ flag.subspace p
    · have hξ' := flag.monotone_subspace (Nat.le_succ p) hξ
      have hzero (v : B) : ξ v = 0 :=
        (Submodule.mem_dualCoannihilator _).mp v.property.1 ξ hξ
      simp [detects, hzero, hξ, hξ']
    · by_cases hξ' : ξ ∈ flag.subspace (p + 1)
      · have hone (v : B) : ξ v = 1 :=
          transverse_eval_eq_one flag hp v.property.1 v.property.2 hξ' hξ
        simp [detects, hone, hξ, hξ']
      · obtain ⟨a, ha, hξa⟩ := exists_coannihilator_eval_one (flag.subspace (p + 1)) hξ'
        have hap := Submodule.dualCoannihilator_anti
          (flag.monotone_subspace (Nat.le_succ p)) ha
        let translate (v : B) : B := ⟨v.val + a,
          (flag.subspace p).dualCoannihilator.add_mem v.property.1 hap, fun hmem =>
            v.property.2 (by
              simpa using (flag.subspace (p + 1)).dualCoannihilator.sub_mem hmem ha)⟩
        have hinv : Function.Involutive translate := by
          intro v
          apply Subtype.ext
          change v.val + a + a = v.val
          simp [add_assoc, ZModModule.add_self]
        let e : B ≃ B := ⟨translate, translate, hinv.leftInverse, hinv.rightInverse⟩
        have hflip (v : B) : detects ξ (e v) = 1 - detects ξ v := by
          change detects ξ (v.val + a) = 1 - detects ξ v
          unfold detects
          rw [map_add, hξa]
          rcases f2_eq_zero_or_one (ξ v) with h | h
          · rw [h]
            norm_num
          · rw [h]
            have h11 : (1 : F2) + 1 = 0 := by decide
            simp [h11]
        have he : (∑ v : B, detects ξ v) = ∑ v : B, detects ξ (e v) :=
          (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
        simp_rw [hflip, sum_sub_distrib] at he
        simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at he
        simp only [hξ, hξ', not_false_eq_true, ite_true]
        linarith only [he]
  have hsum :
      (∑ v : B, (detectionCount (v.val, σ) : ℝ)) =
        ∑ _v : B, weightedCount flag p σ := by
    simp_rw [detectionCount_eq_sum_detects]
    rw [sum_comm]
    simp_rw [havg]
    rw [← mul_sum]
    simp only [weightedCount, sum_const, card_univ, nsmul_eq_mul]
    rw [sum_sub_distrib, ← sum_div]
    simp only [outsideCount, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  obtain ⟨v, _, hv⟩ := Finset.exists_le_of_sum_le
    (univ_nonempty (α := B)) hsum.le
  exact ⟨v.val, v.property.1, v.property.2, hv⟩

end DesignPIR.Lib.FinerSplit
