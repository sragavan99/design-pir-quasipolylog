import DesignPIR.Lib.TreeServers.ServerSetup

/-! Runtime dimensions for the canonical TREE coefficient row providers. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM Finset TreeBuild TreeClient TreeMain

private def rowProductLengthBank : Fin 8 → Fin 16 := ![1, 10, 4, 7, 9, 11, 12, 13]
private def rowFactorLengthBank : Fin 8 → Fin 16 := ![1, 2, 3, 7, 9, 11, 12, 13]

private def rowRootWidthCode : Code Basis.standard 16 :=
  .seq (.op (.const 2 1)) <|
  .seq (.op (.bin .add 3 0 2)) <|
  .seq (.op (.bin .shiftLeft 1 2 3)) (.op (.bin .sub 1 1 2))

private def rowAmbientStepCode (jStar level : ℕ) : Code Basis.standard 16 :=
  .seq (capsCode jStar level) <|
  .seq (chooseSumCode.rename rowProductLengthBank) (.op (.copy 1 4))

private def rowAmbientCode (jStar : ℕ) : ℕ → Code Basis.standard 16
  | 0 => rowRootWidthCode
  | level + 1 => .seq (rowAmbientCode jStar level) (rowAmbientStepCode jStar level)

private def rowAmbientTime (J jStar : ℕ) : ℕ → ℕ
  | 0 => 4
  | level + 1 => rowAmbientTime J jStar level +
    (7 * min (targetLength J jStar level) (queryCap J jStar level) + 23)

/-- Register 0 supplies the initial stage. Registers 1, 2, 3, 4 and 10
return the ambient length, factor cap, factor stride, padded row length and
padded query cap. The code depends only on cutoff and level. -/
def canonicalRowDimensionsCode (jStar level : ℕ) : Code Basis.standard 16 :=
  .seq (rowAmbientCode jStar level) <|
  .seq (capsCode jStar level) <|
  .seq (.op (.const 2 (selectorDegree jStar level))) <|
  .seq (chooseSumCode.rename rowFactorLengthBank) (chooseSumCode.rename rowProductLengthBank)

/-- Time for all preceding target lengths and the two current row lengths. -/
def canonicalRowDimensionsTime (J jStar level : ℕ) : ℕ :=
  rowAmbientTime J jStar level +
    (7 * min (targetLength J jStar level) (selectorDegree jStar level) +
      7 * min (targetLength J jStar level) (queryCap J jStar level) + 32)

private theorem row_ambient_time_le (J jStar level : ℕ) :
    rowAmbientTime J jStar (level + 1) ≤ 4 + serverDimensionTime J jStar level := by
  have hStep (i : ℕ) :
      7 * min (targetLength J jStar i) (queryCap J jStar i) + 23 ≤ lengthStepTime J jStar i := by
    unfold lengthStepTime
    omega
  induction level with
  | zero => exact Nat.add_le_add_left (hStep 0) 4
  | succ level ih =>
    rw [rowAmbientTime, serverDimensionTime, ← Nat.add_assoc 4]
    exact Nat.add_le_add ih (hStep (level + 1))

/-- A row provider's dimensions fit the server's existing dimension allowance
as long as the selected stage is positive. -/
theorem canonical_row_dimensions_time_le {J jStar level : ℕ} (hStage : level * jStar < J) :
    canonicalRowDimensionsTime J jStar level ≤ serverDimensionTime J jStar level := by
  have he : selectorDegree jStar level ≤ answerCap J jStar level :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hFactor := min_le_min_left (targetLength J jStar level) he
  have hTail :
      4 + (7 * min (targetLength J jStar level) (selectorDegree jStar level) +
          7 * min (targetLength J jStar level) (queryCap J jStar level) + 32) ≤
        lengthStepTime J jStar level := by
    unfold lengthStepTime
    omega
  unfold canonicalRowDimensionsTime
  cases level with
  | zero => exact hTail
  | succ level =>
    rw [serverDimensionTime]
    have hPrefix := row_ambient_time_le J jStar level
    omega

private theorem row_choose_exec {W N cap : ℕ} {bank : Fin 8 → Fin 16} {x : Data 16}
    (hBank : bank.Injective) (hN : x.regs (bank 0) = N) (hCap : x.regs (bank 1) = cap)
    (hFit : Fits W (maskLength N cap * (N + 1))) :
    ∃ y, ExecWithin W (chooseSumCode.rename bank) x y (7 * min N cap + 9) ∧
      y.regs (bank 2) = maskLength N cap ∧ y.regs (bank 0) = N ∧
      y.regs (bank 1) = cap ∧ y.mem = x.mem ∧
      ∀ i, (∀ j, bank j ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨hLength, hAmbient, hCap', hMem⟩, hFrame⟩ := ExecWithin.rename_post hBank
    (Q := fun y => y.regs 2 = maskLength N cap ∧ y.regs 0 = N ∧ y.regs 1 = cap ∧ y.mem = x.mem)
    (choose_sum_code_exec (x := x.comap bank) hN hCap hFit)
  exact ⟨y, hy, hLength, hAmbient, hCap', hMem, hFrame⟩

private theorem row_root_width_exec {W J : ℕ} {x : Data 16}
    (hJ : x.regs 0 = J) (hFit : Fits W (2 ^ (J + 1))) :
    ∃ y, ExecWithin W rowRootWidthCode x y 4 ∧
      y.regs 0 = J ∧ y.regs 1 = lagrangeWidth J ∧ y.mem = x.mem := by
  have hOne := hFit.of_le (Nat.one_le_two_pow (n := J + 1))
  have hAdd := hFit.of_le (show J + 1 ≤ 2 ^ (J + 1) from Nat.lt_two_pow_self.le)
  have hShift : Fits W (1 <<< (J + 1)) := by simpa only [Nat.shiftLeft_eq, one_mul] using hFit
  have hWidth := hFit.of_le (Nat.sub_le (2 ^ (J + 1)) 1)
  obtain ⟨y, hy, hPost⟩ : ∃ y, Exec W rowRootWidthCode x y 4 ∧
      y.regs 0 = J ∧ y.regs 1 = lagrangeWidth J ∧ y.mem = x.mem := by
    unfold rowRootWidthCode
    wram_exec (disch := assumption) [hJ, hOne, hAdd, hWidth, hShift, Nat.shiftLeft_eq, one_mul]
    wram_simp [hJ, lagrangeWidth, Nat.shiftLeft_eq, one_mul]
  exact ⟨y, hy.within, hPost⟩

private theorem row_ambient_step_exec {W J jStar level : ℕ} {x : Data 16}
    (hStage : level * jStar ≤ J) (hJ : x.regs 0 = J) (hN : x.regs 1 = targetLength J jStar level)
    (hCaps : Fits W ((selectorDegree jStar level + 2) * (J + 1) ^ 2))
    (hQuery : Fits W (targetLength J jStar (level + 1) * (targetLength J jStar level + 1))) :
    ∃ y, ExecWithin W (rowAmbientStepCode jStar level) x y
        (7 * min (targetLength J jStar level) (queryCap J jStar level) + 23) ∧
      y.regs 0 = J ∧ y.regs 1 = targetLength J jStar (level + 1) ∧ y.mem = x.mem := by
  obtain ⟨u, hu, _, huCap, huJ, huN, _, _, _, huMem⟩ := caps_code_exec hJ hStage hCaps
  obtain ⟨v, hv, hvQ, _, _, hvMem, hvFrame⟩ := row_choose_exec (bank := rowProductLengthBank)
    (N := targetLength J jStar level) (cap := queryCap J jStar level)
    (by decide) (huN.trans hN) huCap hQuery
  change v.regs 4 = targetLength J jStar (level + 1) at hvQ
  have hvJ := (hvFrame 0 (by decide)).trans huJ
  let y := v.set 1 (v.regs 4)
  have hy : ExecWithin W (.op (.copy 1 4) : Code Basis.standard 16) v y 1 := ExecWithin.copy
  refine ⟨y, (hu.within.seq (hv.seq hy)).mono (by omega), ?_, ?_, ?_⟩
  · simp [y, Data.set_regs, hvJ]
  · simp [y, Data.set_regs, hvQ]
  · exact hvMem.trans huMem

private theorem row_ambient_exec {W J jStar level : ℕ} {x : Data 16}
    (hStage : level * jStar ≤ J) (hJ : x.regs 0 = J) (hRoot : Fits W (2 ^ (J + 1)))
    (hCaps : ∀ i < level, Fits W ((selectorDegree jStar i + 2) * (J + 1) ^ 2))
    (hQuery : ∀ i < level, Fits W (targetLength J jStar (i + 1) * (targetLength J jStar i + 1))) :
    ∃ y, ExecWithin W (rowAmbientCode jStar level) x y (rowAmbientTime J jStar level) ∧
      y.regs 0 = J ∧ y.regs 1 = targetLength J jStar level ∧ y.mem = x.mem := by
  induction level with
  | zero => exact row_root_width_exec hJ hRoot
  | succ level ih =>
    have hStage' : level * jStar ≤ J :=
      (Nat.mul_le_mul_right jStar (Nat.le_succ level)).trans hStage
    obtain ⟨u, hu, huJ, huN, huMem⟩ := ih hStage'
      (fun i hi => hCaps i (by omega)) (fun i hi => hQuery i (by omega))
    obtain ⟨v, hv, hvJ, hvN, hvMem⟩ :=
      row_ambient_step_exec hStage' huJ huN (hCaps level (by omega)) (hQuery level (by omega))
    exact ⟨v, hu.seq hv, hvJ, hvN, hvMem.trans huMem⟩

private theorem row_ambient_regOnly (jStar level : ℕ) : IsRegOnlyCode (rowAmbientCode jStar level) := by
  induction level with
  | zero => repeat' constructor
  | succ level ih =>
    refine ⟨ih, ?_⟩
    repeat' constructor

private theorem canonical_row_dimensions_regOnly (jStar level : ℕ) :
    IsRegOnlyCode (canonicalRowDimensionsCode jStar level) := by
  refine ⟨row_ambient_regOnly jStar level, ?_⟩
  repeat' constructor

/-- Obtain the exact canonical dimensions from the runtime initial stage. The
binomial numerator bound for the padded row also covers the factor stride. -/
theorem canonical_row_dimensions_execBounded {W L J jStar level : ℕ} {x : Data 16}
    (hStage : level * jStar ≤ J) (hJ : x.regs 0 = J)
    (hCaps : ∀ i ≤ level, Fits W ((selectorDegree jStar i + 2) * (J + 1) ^ 2))
    (hQuery : ∀ i ≤ level, Fits W (targetLength J jStar (i + 1) * (targetLength J jStar i + 1))) :
    let N := targetLength J jStar level
    let e := selectorDegree jStar level
    let cap := queryCap J jStar level
    ∃ y, ExecBounded W L (canonicalRowDimensionsCode jStar level) x y
        (canonicalRowDimensionsTime J jStar level) ∧
      y.regs 0 = J ∧ y.regs 1 = N ∧ y.regs 2 = e ∧ y.regs 3 = maskLength N e ∧
      y.regs 4 = maskLength N cap ∧ y.regs 10 = cap ∧ y.mem = x.mem := by
  let N := targetLength J jStar level
  let e := selectorDegree jStar level
  let cap := queryCap J jStar level
  have hRootWidth : targetLength J jStar 0 + 1 = 2 ^ (J + 1) :=
    Nat.sub_add_cancel Nat.one_le_two_pow
  have hRootPos : 0 < targetLength J jStar 0 := by
    have := Nat.one_le_two_pow (n := J)
    simp only [targetLength, lagrangeWidth, pow_succ]
    omega
  have hRoot : Fits W (2 ^ (J + 1)) := (hQuery 0 (Nat.zero_le _)).of_le <| by
    rw [← hRootWidth]
    exact Nat.le_mul_of_pos_left _ (hRootPos.trans_le (target_length_mono J jStar (Nat.zero_le 1)))
  have hPadded : Fits W (maskLength N cap * (N + 1)) := hQuery level le_rfl
  have he : e ≤ cap := Nat.le_mul_of_pos_right _ (by simp [lagrangeQueryCap])
  have hMasks : maskLength N e ≤ maskLength N cap :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => Nat.zero_le _)
  have hStride := hPadded.of_le (Nat.mul_le_mul_right (N + 1) hMasks)
  have hFitE : Fits W e := (hCaps level le_rfl).of_le <|
    (Nat.le_add_right e 2).trans (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨u, hu, huJ, huN, huMem⟩ := row_ambient_exec hStage hJ hRoot
    (fun i hi => hCaps i hi.le) (fun i hi => hQuery i hi.le)
  obtain ⟨v, hv, _, hvCap, hvJ, hvN, _, _, _, hvMem⟩ :=
    caps_code_exec huJ hStage (hCaps level le_rfl)
  let z := v.set 2 e
  have hz : ExecWithin W (.op (.const 2 e) : Code Basis.standard 16) v z 1 :=
    ExecWithin.const hFitE
  have hzN : z.regs 1 = N := by simp [z, Data.set_regs, hvN.trans huN, N]
  have hzCap : z.regs 10 = cap := by simp [z, Data.set_regs, hvCap, cap]
  have hzJ : z.regs 0 = J := by simp [z, Data.set_regs, hvJ]
  obtain ⟨a, ha, haStride, haN, haE, haMem, haFrame⟩ :=
    row_choose_exec (bank := rowFactorLengthBank) (N := N) (cap := e) (by decide)
      hzN (Data.set_regs_self ..) hStride
  have haCap := (haFrame 10 (by decide)).trans hzCap
  have haJ := (haFrame 0 (by decide)).trans hzJ
  obtain ⟨y, hy, hyLength, hyN, hyCap, hyMem, hyFrame⟩ :=
    row_choose_exec (bank := rowProductLengthBank) (N := N) (cap := cap) (by decide)
      haN haCap hPadded
  refine ⟨y, ?_, (hyFrame 0 (by decide)).trans haJ, hyN,
    (hyFrame 2 (by decide)).trans haE, (hyFrame 3 (by decide)).trans haStride,
    hyLength, hyCap, hyMem.trans (haMem.trans (hvMem.trans huMem))⟩
  apply ExecBounded.of_execWithin_regOnly (canonical_row_dimensions_regOnly jStar level)
  exact (hu.seq (hv.within.seq (hz.seq (ha.seq hy)))).mono (by
    simp only [canonicalRowDimensionsTime, N, e, cap]
    omega)

/-- Run the dimensions code in the factor and prepared product input registers.
The other bank slots may be any distinct registers reserved by the caller. -/
theorem nonroot_table_product_dimensions_execBounded {W L J jStar level s r : ℕ} {x : Data r}
    (bank : Fin 16 → Fin r) (rowBank : Fin (s + 12) → Fin r) (productBank : Fin 64 → Fin r)
    (hBank : bank.Injective) (hAmbient : bank 1 = productBank 56)
    (hTarget : bank 10 = productBank 63)
    (hFactorCap : bank 2 = rowBank ⟨5, by omega⟩)
    (hStride : bank 3 = rowBank ⟨4, by omega⟩)
    (hStage : level * jStar ≤ J) (hJ : x.regs (bank 0) = J)
    (hCaps : ∀ i ≤ level, Fits W ((selectorDegree jStar i + 2) * (J + 1) ^ 2))
    (hQuery : ∀ i ≤ level, Fits W (targetLength J jStar (i + 1) * (targetLength J jStar i + 1))) :
    let N := targetLength J jStar level
    let e := selectorDegree jStar level
    let cap := queryCap J jStar level
    ∃ y, ExecBounded W L ((canonicalRowDimensionsCode jStar level).rename bank) x y
        (canonicalRowDimensionsTime J jStar level) ∧
      y.regs (bank 0) = J ∧ y.regs (productBank 56) = N ∧ y.regs (rowBank ⟨5, by omega⟩) = e ∧
      y.regs (rowBank ⟨4, by omega⟩) = maskLength N e ∧
      y.regs (bank 4) = maskLength N cap ∧ y.regs (productBank 63) = cap ∧ y.mem = x.mem ∧
      ∀ i, (∀ k, bank k ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, hPost, hFrame⟩ := execBounded_rename_post hBank
    (canonical_row_dimensions_execBounded (x := x.comap bank) (L := L) hStage hJ hCaps hQuery)
  simp only [Data.comap_regs, hAmbient, hTarget, hFactorCap, hStride] at hPost
  obtain ⟨hJ', hN, hE, hStride', hLength, hCap, hMem⟩ := hPost
  exact ⟨y, hy, hJ', hN, hE, hStride', hLength, hCap, hMem, hFrame⟩

end DesignPIR.Lib.TreeServers
