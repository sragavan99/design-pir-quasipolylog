import DesignPIR.Lib.TreeClient.Contract

namespace DesignPIR.Lib.TreeClient

open Cslib.WordRAM Finset

/-- The dictionary has enough entries to reserve one scratch word per indexed subset. -/
theorem min_le_maskLength (N K : ℕ) : min N K ≤ maskLength N K := by
  have hw : (∑ _ ∈ range (min N K + 1), (1 : ℕ)) ≤ maskLength N K := by
    unfold maskLength
    refine sum_le_sum fun i hi => ?_
    have hle : i ≤ N := (Nat.le_of_lt_succ (mem_range.mp hi)).trans (min_le_left ..)
    exact Nat.succ_le_of_lt (Nat.choose_pos hle)
  simp only [sum_const, card_range, Nat.nsmul_eq_mul, Nat.mul_one] at hw
  omega

private def prepareNodeBanks : Fin 17 → Fin 26 := ![4, 9, 0, 1, 6, 3, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
private def addMaskBank : Fin 10 → Fin 26 := ![2, 6, 5, 3, 9, 10, 11, 12, 13, 14]

private theorem prepareNodeBanks_injective : prepareNodeBanks.Injective := by decide
private theorem addMaskBank_injective : addMaskBank.Injective := by decide

private def prepareNodeAddresses : Code Basis.standard 26 :=
  .seq (.op (.const 8 2)) <|
    .seq (.op (.bin .add 6 4 3)) <|
    .seq (.op (.bin .add 6 6 8)) <|
    .seq (.op (.bin .add 5 6 3)) <|
    .op (.bin .add 7 5 3)

/-- Given the current target and the node's seed slice, form the right child's target.
Inputs 0 through 4 are the target base, target length, mask base, mask length and allocation
frontier. The left target is already the node's seed slice. Outputs 5 and 7 are the right
target base and the new allocation frontier. -/
def prepareNodeCode : Code Basis.standard 26 :=
  .seq prepareNodeAddresses <|
    .seq (monomialTableCode.rename prepareNodeBanks) (addBitsCode.rename addMaskBank)

private theorem prepareNodeAddresses_execWithin {W : ℕ} (x : Data 26)
    (hFit : Fits W (x.regs 4 + (3 * x.regs 3 + 2))) :
    ∃ y, ExecWithin W prepareNodeAddresses x y 5 ∧
      y.regs 6 = x.regs 4 + (x.regs 3 + 2) ∧ y.regs 5 = x.regs 4 + (2 * x.regs 3 + 2) ∧
      y.regs 7 = x.regs 4 + (3 * x.regs 3 + 2) ∧ y.mem = x.mem ∧
      ∀ i, i ≠ 5 → i ≠ 6 → i ≠ 7 → i ≠ 8 → y.regs i = x.regs i := by
  have h2 : Fits W 2 := hFit.of_le (by omega)
  have h₁ : Fits W (x.regs 4 + x.regs 3) := hFit.of_le (by omega)
  have h₂ : Fits W (x.regs 4 + x.regs 3 + 2) := hFit.of_le (by omega)
  have h₃ : Fits W (x.regs 4 + x.regs 3 + 2 + x.regs 3) := hFit.of_le (by omega)
  have h₄ : Fits W (x.regs 4 + x.regs 3 + 2 + x.regs 3 + x.regs 3) := hFit.of_le (by omega)
  apply WP.exists_execWithin
  unfold prepareNodeAddresses
  wram_exec [h2, h₁, h₂, h₃, h₄]
  wram_simp
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro i h5 h6 h7 h8
  wram_simp [h5, h6, h7, h8]

theorem prepareNodeCode_execWithin {W N e cap : ℕ}
    (target : Bits N) (mask : Bits (maskLength N (e * cap))) (x : Data 26) (hW : 0 < W)
    (hN : x.regs 1 = N) (hQ : x.regs 3 = maskLength N (e * cap))
    (hFit : Fits W (x.regs 4 + (3 * maskLength N (e * cap) + 2)))
    (hSepX : x.regs 0 + N ≤ x.regs 4) (hSepMask : x.regs 2 + maskLength N (e * cap) ≤ x.regs 4)
    (hTarget : BitsAt (x.regs 0) x.mem target) (hMask : BitsAt (x.regs 2) x.mem mask) :
    ∃ y, ExecWithin W prepareNodeCode x y ((24 * min N (e * cap) + 37) * maskLength N (e * cap) + 15) ∧
      y.regs 0 = x.regs 0 ∧ y.regs 1 = N ∧ y.regs 2 = x.regs 2 ∧ y.regs 3 = maskLength N (e * cap) ∧
      y.regs 5 = x.regs 4 + (2 * maskLength N (e * cap) + 2) ∧
      y.regs 7 = x.regs 4 + (3 * maskLength N (e * cap) + 2) ∧
      BitsAt (y.regs 5) y.mem (fun i => mask i + monomialTable e cap target i) ∧
      (∀ addr < x.regs 4, y.mem addr = x.mem addr) := by
  let Q := maskLength N (e * cap)
  let K := min N (e * cap)
  have hK : K ≤ Q := min_le_maskLength ..
  obtain ⟨u, hu, hu6, hu5, hu7, huMem, huFrame⟩ := prepareNodeAddresses_execWithin x (hQ.symm ▸ hFit)
  rw [hQ] at hu6 hu5 hu7
  have hu0 := huFrame 0 (by decide) (by decide) (by decide) (by decide)
  have hu1 := (huFrame 1 (by decide) (by decide) (by decide) (by decide)).trans hN
  have hu2 := huFrame 2 (by decide) (by decide) (by decide) (by decide)
  have hu3 := (huFrame 3 (by decide) (by decide) (by decide) (by decide)).trans hQ
  have hu4 := huFrame 4 (by decide) (by decide) (by decide) (by decide)
  have hOne : Fits W 1 := Nat.one_lt_two_pow (by omega)
  have hNF : Fits W N := hFit.of_le (by omega)
  have hScratchFit : Fits W (u.regs 4 + K + 2) := hFit.of_le (by omega)
  have hMonoFit : Fits W (u.regs 6 + Q) := hFit.of_le (by omega)
  obtain ⟨v, hv, hvP, hvFrame⟩ := ExecWithin.rename_post prepareNodeBanks_injective (x := u)
    (Q := fun v => v.regs 0 = x.regs 4 ∧ v.regs 2 = x.regs 0 ∧ v.regs 3 = N ∧
      v.regs 4 = u.regs 6 ∧ v.regs 5 = Q ∧ BitsAt (u.regs 6) v.mem (monomialTable e cap target) ∧
      ∀ addr < x.regs 4, v.mem addr = x.mem addr) (by
      obtain ⟨v, hv, hv0, hv2, hv3, hv4, hv5, hvBits, hvMem⟩ :=
        monomialTableCode_execWithin (e := e) (cap := cap) target (u.comap prepareNodeBanks) hOne hNF
          hScratchFit hMonoFit hu1 hu3 (by change u.regs 0 + N ≤ u.regs 4; omega)
          (by change u.regs 4 + K + 2 ≤ u.regs 6; omega)
          (by change BitsAt (u.regs 0) u.mem target; rwa [hu0, huMem])
      refine ⟨v, hv, hv0.trans hu4, hv2.trans hu0, hv3, hv4, hv5, hvBits, ?_⟩
      intro addr ha
      rw [hvMem _ (Or.inl (by change addr < u.regs 4; omega)) (Or.inl (by
        change addr < u.regs 6
        omega))]
      exact congrFun huMem addr)
  obtain ⟨hv4, hv0, hv1, hv6, hv3, hvBits, hvMem⟩ := hvP
  change v.regs 4 = x.regs 4 at hv4
  change v.regs 0 = x.regs 0 at hv0
  change v.regs 1 = N at hv1
  change v.regs 6 = u.regs 6 at hv6
  change v.regs 3 = Q at hv3
  change BitsAt (u.regs 6) v.mem (monomialTable e cap target) at hvBits
  change ∀ addr < x.regs 4, v.mem addr = x.mem addr at hvMem
  have hv2 := (hvFrame 2 (by decide)).trans hu2
  have hv5 := (hvFrame 5 (by decide)).trans hu5
  have hv7 := (hvFrame 7 (by decide)).trans hu7
  obtain ⟨y, hy, hyP, hyFrame⟩ := ExecWithin.rename_post addMaskBank_injective (x := v)
    (Q := fun y => y.regs 0 = x.regs 2 ∧ y.regs 3 = Q ∧
      y.regs 2 = x.regs 4 + (2 * Q + 2) ∧
      BitsAt (x.regs 4 + (2 * Q + 2)) y.mem (fun i => mask i + monomialTable e cap target i) ∧
      ∀ addr < x.regs 4, y.mem addr = x.mem addr) (by
      have hOutFit : Fits W (v.regs 5 + Q) := hFit.of_le (by omega)
      have hMask' : BitsAt (v.regs 2) v.mem mask := by
        intro i
        rw [hv2, hvMem _ (by have := i.isLt; omega)]
        exact hMask i
      obtain ⟨y, hy, hy0, _, hy2, hy3, hyBits, hyMem⟩ :=
        addBitsCode_execWithin mask (monomialTable e cap target) (v.comap addMaskBank) hW hv3 hOutFit
          (by change v.regs 2 + Q ≤ v.regs 5; omega)
          (by change v.regs 6 + Q ≤ v.regs 5; omega)
          hMask' (by change BitsAt (v.regs 6) v.mem _; rw [hv6]; exact hvBits)
      refine ⟨y, hy, hy0.trans hv2, hy3, hy2.trans hv5, hv5 ▸ hyBits, ?_⟩
      intro addr ha
      rw [hyMem _ (Or.inl (by change addr < v.regs 5; omega))]
      exact hvMem addr ha)
  obtain ⟨hy2, hy3, hy5, hyBits, hyMem⟩ := hyP
  have hy0 := (hyFrame 0 (by decide)).trans hv0
  have hy1 := (hyFrame 1 (by decide)).trans hv1
  have hy7 := (hyFrame 7 (by decide)).trans hv7
  change y.regs 5 = x.regs 4 + (2 * Q + 2) at hy5
  refine ⟨y, (hu.seq (hv.seq hy)).mono ?_, hy0, hy1, hy2, hy3, hy5, hy7, hy5.symm ▸ hyBits, hyMem⟩
  simp only [Nat.add_mul, Nat.mul_assoc]
  omega

end DesignPIR.Lib.TreeClient
