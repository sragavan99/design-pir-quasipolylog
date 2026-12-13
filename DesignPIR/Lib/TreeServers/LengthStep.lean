import DesignPIR.Lib.TreeBuild.Coordinates
import DesignPIR.Lib.TreeServers.Binomial
import DesignPIR.Lib.TreeServers.StoredLength

/-! Advance the target, output, and stored lengths through one level of the tree. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM

/-- The masked query cap at this level. -/
def queryCap (J jStar level : ℕ) : ℕ :=
  TreeBuild.selectorDegree jStar level * lagrangeQueryCap (J - level * jStar)

/-- The masked output cap at this level. -/
def answerCap (J jStar level : ℕ) : ℕ :=
  TreeBuild.selectorDegree jStar level * (J - level * jStar)

/-- Read the first stage from register `0` and write the two capped-subset limits to
registers `8` (answer) and `10` (query). Dimensions and memory are unchanged. -/
def capsCode (jStar level : ℕ) : Code Basis.standard 16 :=
  .seq (.op (.const 7 (level * jStar))) <|
  .seq (.op (.bin .sub 7 0 7)) <|
  .seq (.op (.const 8 (TreeBuild.selectorDegree jStar level))) <|
  .seq (.op (.bin .mul 11 8 7)) <|
  .seq (.op (.const 9 1)) <|
  .seq (.op (.bin .sub 9 7 9)) <|
  .seq (.op (.bin .mul 9 7 9)) <|
  .seq (.op (.const 10 2)) <|
  .seq (.op (.bin .div 9 9 10)) <|
  .seq (.op (.const 10 1)) <|
  .seq (.op (.bin .add 9 9 10)) <|
  .seq (.op (.bin .mul 10 8 9)) <|
       (.op (.copy 8 11))

/-- The two caps are computed in thirteen operations at every admitted word width. -/
theorem caps_code_exec {W J jStar level : ℕ} {x : Data 16}
    (hJ : x.regs 0 = J) (hlevel : level * jStar ≤ J)
    (hpoly : Fits W ((TreeBuild.selectorDegree jStar level + 2) * (J + 1) ^ 2)) :
    ∃ y, Exec W (capsCode jStar level) x y 13 ∧
      y.regs 8 = answerCap J jStar level ∧ y.regs 10 = queryCap J jStar level ∧
      y.regs 0 = J ∧ y.regs 1 = x.regs 1 ∧ y.regs 2 = x.regs 2 ∧ y.regs 3 = x.regs 3 ∧
      y.regs 6 = x.regs 6 ∧ y.mem = x.mem := by
  let j := J - level * jStar
  let e := TreeBuild.selectorDegree jStar level
  let B := (J + 1) ^ 2
  have hj : j ≤ J := Nat.sub_le ..
  have hB : J + 1 ≤ B := by
    simp only [B, pow_two]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hB₁ : 1 ≤ B := (Nat.succ_le_succ (Nat.zero_le _)).trans hB
  have hBfit : Fits W B := hpoly.of_le (Nat.le_mul_of_pos_left _ (by omega))
  have hfitJ : Fits W J := hBfit.of_le ((Nat.le_succ _).trans hB)
  have hfit2 : Fits W 2 := hpoly.of_le (by
    calc
      2 ≤ e + 2 := Nat.le_add_left _ _
      _ ≤ (e + 2) * B := Nat.le_mul_of_pos_right _ (by omega))
  have hfit1 : Fits W 1 := hfit2.of_le (by decide)
  have hfitE : Fits W e := hpoly.of_le (by
    calc
      e ≤ e + 2 := Nat.le_add_right _ _
      _ ≤ (e + 2) * B := Nat.le_mul_of_pos_right _ (by omega))
  have hmul : j * (j - 1) ≤ J * J := Nat.mul_le_mul hj ((Nat.sub_le ..).trans hj)
  have hsum : J * J + 1 ≤ B := by dsimp only [B]; rw [pow_two]; nlinarith only [Nat.zero_le J]
  have hfitProd : Fits W (j * (j - 1)) := hBfit.of_le (hmul.trans ((Nat.le_succ _).trans hsum))
  have hdiv : j * (j - 1) / 2 ≤ J * J := (Nat.div_le_self ..).trans hmul
  have hsum' : 1 + j * (j - 1) / 2 ≤ B := by omega
  have hfitDiv : Fits W (j * (j - 1) / 2) := hfitProd.of_le (Nat.div_le_self ..)
  have hfitSum : Fits W (1 + j * (j - 1) / 2) := hBfit.of_le hsum'
  have hfitA : Fits W (e * j) :=
    hpoly.of_le (Nat.mul_le_mul (Nat.le_add_right _ _) (hj.trans ((Nat.le_succ _).trans hB)))
  have hfitQ : Fits W (e * (1 + j * (j - 1) / 2)) :=
    hpoly.of_le (Nat.mul_le_mul (Nat.le_add_right _ _) hsum')
  have hfitLevel : Fits W (level * jStar) := hfitJ.of_le hlevel
  have hfitStage : Fits W j := hfitJ.of_le hj
  have hfitPred : Fits W (j - 1) := hfitStage.of_le (Nat.sub_le ..)
  unfold capsCode
  have hfitSum' : Fits W (j * (j - 1) / 2 + 1) := by rwa [Nat.add_comm _ 1]
  have hfitQ' : Fits W (e * (j * (j - 1) / 2 + 1)) := by rwa [Nat.add_comm _ 1]
  wram_exec (disch := assumption) [hJ]
  wram_simp [hJ, answerCap, queryCap, lagrangeQueryCap, Nat.choose_two_right, Nat.add_comm]

private def storedBank : Fin 8 → Fin 16 := ![0, 3, 6, 7, 8, 9, 10, 11]
private def queryBank : Fin 8 → Fin 16 := ![1, 10, 4, 7, 9, 11, 12, 13]
private def answerBank : Fin 8 → Fin 16 := ![1, 8, 5, 7, 9, 11, 12, 13]

/-- Main registers on input are the stage `0`, target length `1`, output length `2`,
and component code width `3`. Outputs are the next target in `1` and `4`, output
length in `2` and `5`, next component code width in `3`, and stored length in `6`. -/
def lengthStepCode (jStar level : ℕ) : Code Basis.standard 16 :=
  .seq ((storedLengthCode jStar level).rename storedBank) <|
  .seq (capsCode jStar level) <|
  .seq (chooseSumCode.rename queryBank) <|
  .seq (chooseSumCode.rename answerBank) <|
  .seq (.op (.bin .mul 5 2 5)) <|
  .seq (.op (.copy 1 4)) <|
       (.op (.copy 2 5))

/-- Exact bound on the two capped sums and the fixed overhead of one level. -/
def lengthStepTime (J jStar level : ℕ) : ℕ :=
  7 * min (TreeBuild.targetLength J jStar level) (queryCap J jStar level) +
  7 * min (TreeBuild.targetLength J jStar level) (answerCap J jStar level) + 45

set_option maxHeartbeats 900000 in
/-- Per-level arithmetic is independent of all field or design data. -/
theorem length_step_code_exec {W J jStar level : ℕ} {x : Data 16}
    (hstage : (level + 1) * jStar ≤ J)
    (hJ : x.regs 0 = J) (hN : x.regs 1 = TreeBuild.targetLength J jStar level)
    (hR : x.regs 2 = TreeBuild.outputCount J jStar level)
    (hC : x.regs 3 = componentBits J jStar level)
    (hfitJ : Fits W J)
    (hfitD : Fits W (2 ^ storageBits J jStar level))
    (hpoly : Fits W ((TreeBuild.selectorDegree jStar level + 2) * (J + 1) ^ 2))
    (hfitQ : Fits W (TreeBuild.targetLength J jStar (level + 1) *
      (TreeBuild.targetLength J jStar level + 1)))
    (hfitA : Fits W (TreeClient.maskLength (TreeBuild.targetLength J jStar level)
      (answerCap J jStar level) * (TreeBuild.targetLength J jStar level + 1)))
    (hfitR : Fits W (TreeBuild.outputCount J jStar (level + 1))) :
    ∃ y, ExecWithin W (lengthStepCode jStar level) x y (lengthStepTime J jStar level) ∧
      y.regs 0 = J ∧ y.regs 1 = TreeBuild.targetLength J jStar (level + 1) ∧
      y.regs 2 = TreeBuild.outputCount J jStar (level + 1) ∧
      y.regs 3 = componentBits J jStar (level + 1) ∧
      y.regs 4 = TreeBuild.targetLength J jStar (level + 1) ∧
      y.regs 5 = TreeBuild.outputCount J jStar (level + 1) ∧
      y.regs 6 = 2 ^ storageBits J jStar level ∧ y.mem = x.mem := by
  let N := TreeBuild.targetLength J jStar level
  let R := TreeBuild.outputCount J jStar level
  let Q := TreeBuild.targetLength J jStar (level + 1)
  let A := TreeClient.maskLength N (answerCap J jStar level)
  have bS : storedBank.Injective := by decide
  have bQ : queryBank.Injective := by decide
  have bA : answerBank.Injective := by decide
  obtain ⟨u, hu, hu0, hu1, hu2, hum⟩ := stored_length_code_exec
    (x := x.comap storedBank) (by change x.regs 0 = J; exact hJ)
    (by change x.regs 3 = _; exact hC) hstage hfitJ hfitD
  let x₁ := u.extend storedBank x
  have hs : ExecWithin W ((storedLengthCode jStar level).rename storedBank) x x₁ 11 :=
    hu.within.rename bS
  have hx₁J : x₁.regs 0 = J := by
    change Function.extend storedBank u.regs x.regs (storedBank 0) = J
    rwa [bS.extend_apply]
  have hx₁C : x₁.regs 3 = componentBits J jStar (level + 1) := by
    change Function.extend storedBank u.regs x.regs (storedBank 1) = _
    rwa [bS.extend_apply]
  have hx₁D : x₁.regs 6 = 2 ^ storageBits J jStar level := by
    change Function.extend storedBank u.regs x.regs (storedBank 2) = _
    rwa [bS.extend_apply]
  have hx₁N : x₁.regs 1 = N := by
    change Function.extend storedBank u.regs x.regs 1 = N
    rw [Function.extend_apply' _ _ _ (by decide)]
    exact hN
  have hx₁R : x₁.regs 2 = R := by
    change Function.extend storedBank u.regs x.regs 2 = R
    rw [Function.extend_apply' _ _ _ (by decide)]
    exact hR
  have hlev : level * jStar ≤ J := (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hstage
  obtain ⟨x₂, hc, hAc, hQc, hJ₂, hN₂, hR₂, hC₂, hD₂, hm₂⟩ :=
    caps_code_exec hx₁J hlev hpoly
  have hQfit : Fits W (TreeClient.maskLength N (queryCap J jStar level) * (N + 1)) := hfitQ
  obtain ⟨v, hv, hv2, hv0, _, hvm⟩ := choose_sum_code_exec (x := x₂.comap queryBank)
    (hN₂.trans hx₁N) hQc hQfit
  let x₃ := v.extend queryBank x₂
  have hq := hv.rename bQ
  have hx₃N : x₃.regs 1 = N := by
    change Function.extend queryBank v.regs x₂.regs (queryBank 0) = N
    rwa [bQ.extend_apply]
  have hx₃Q : x₃.regs 4 = Q := by
    change Function.extend queryBank v.regs x₂.regs (queryBank 2) = Q
    rwa [bQ.extend_apply]
  have hx₃Ac : x₃.regs 8 = answerCap J jStar level := by
    change Function.extend queryBank v.regs x₂.regs 8 = _
    rwa [Function.extend_apply' _ _ _ (by decide)]
  obtain ⟨z, hz, hz2, _, _, hzm⟩ := choose_sum_code_exec (x := x₃.comap answerBank) hx₃N hx₃Ac hfitA
  let x₄ := z.extend answerBank x₃
  have ha := hz.rename bA
  have hx₄A : x₄.regs 5 = A := by
    change Function.extend answerBank z.regs x₃.regs (answerBank 2) = A
    rwa [bA.extend_apply]
  have hx₄Q : x₄.regs 4 = Q := by
    change Function.extend answerBank z.regs x₃.regs 4 = Q
    rwa [Function.extend_apply' _ _ _ (by decide)]
  have hframe (i : Fin 16) (hq : ¬∃ j, queryBank j = i) (ha : ¬∃ j, answerBank j = i) :
      x₄.regs i = x₂.regs i := by
    change Function.extend answerBank z.regs (Function.extend queryBank v.regs x₂.regs) i = _
    rw [Function.extend_apply' _ _ _ ha, Function.extend_apply' _ _ _ hq]
  have hJ₄ : x₄.regs 0 = J := (hframe 0 (by decide) (by decide)).trans hJ₂
  have hR₄ : x₄.regs 2 = R := (hframe 2 (by decide) (by decide)).trans (hR₂.trans hx₁R)
  have hC₄ : x₄.regs 3 = componentBits J jStar (level + 1) :=
    (hframe 3 (by decide) (by decide)).trans (hC₂.trans hx₁C)
  have hD₄ : x₄.regs 6 = 2 ^ storageBits J jStar level :=
    (hframe 6 (by decide) (by decide)).trans (hD₂.trans hx₁D)
  have hm₄ : x₄.mem = x.mem := hzm.trans (hvm.trans (hm₂.trans hum))
  have hfitRA : Fits W (R * A) := hfitR
  obtain ⟨y, hfinish, hy⟩ : ∃ y,
      Exec W ((Code.op (.bin .mul 5 2 5) : Code Basis.standard 16).seq
        (.seq (.op (.copy 1 4)) (.op (.copy 2 5)))) x₄ y 3 ∧
      y.regs 0 = J ∧ y.regs 1 = Q ∧ y.regs 2 = R * A ∧
      y.regs 3 = componentBits J jStar (level + 1) ∧ y.regs 4 = Q ∧ y.regs 5 = R * A ∧
      y.regs 6 = 2 ^ storageBits J jStar level ∧ y.mem = x.mem := by
    wram_exec (disch := assumption) [hR₄, hx₄A, hx₄Q]
    wram_simp [hJ₄, hx₄Q, hC₄, hD₄, hm₄]
  refine ⟨y, ?_, hy⟩
  exact (hs.seq (hc.within.seq (hq.seq (ha.seq hfinish.within)))).mono (by
    unfold lengthStepTime; dsimp only [N]; omega)

end DesignPIR.Lib.TreeServers
