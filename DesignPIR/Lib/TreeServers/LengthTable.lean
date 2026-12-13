import DesignPIR.Lib.TreeServers.LengthStep

/-! A table of the exact lengths at every depth, and the total seed length. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM

/-- Values at leaf parent depth `level`, in the order query, answer, storage. -/
def levelValues (J jStar level : ℕ) : Fin 3 → ℕ :=
  ![TreeBuild.targetLength J jStar (level + 1), TreeBuild.outputCount J jStar (level + 1),
    2 ^ storageBits J jStar level]

/-- Add one mask for each internal node, grouping internal nodes by depth. -/
def weightedSeed (J jStar : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | count :: counts, level =>
    count * TreeBuild.targetLength J jStar (level + 1) + weightedSeed J jStar counts (level + 1)

/-- All intermediate arithmetic fits at this level. -/
structure LevelFits (W J jStar level : ℕ) : Prop where
  stored : Fits W (2 ^ storageBits J jStar level)
  caps : Fits W ((TreeBuild.selectorDegree jStar level + 2) * (J + 1) ^ 2)
  query : Fits W (TreeBuild.targetLength J jStar (level + 1) *
    (TreeBuild.targetLength J jStar level + 1))
  answer : Fits W (TreeClient.maskLength (TreeBuild.targetLength J jStar level)
    (answerCap J jStar level) * (TreeBuild.targetLength J jStar level + 1))
  output : Fits W (TreeBuild.outputCount J jStar (level + 1))

private def stepBank : Fin 16 → Fin 20 := Fin.castAdd 4

private def recordLevelCode (base level count : ℕ) : Code Basis.standard 20 :=
  .seq (.op (.const 17 (base + 3 * level))) <|
  .seq (.op (.store 17 4)) <|
  .seq (.op (.const 17 (base + 3 * level + 1))) <|
  .seq (.op (.store 17 5)) <|
  .seq (.op (.const 17 (base + 3 * level + 2))) <|
  .seq (.op (.store 17 6)) <|
  .seq (.op (.const 18 count)) <|
  .seq (.op (.bin .mul 19 18 4)) <|
       (.op (.bin .add 16 16 19))

private theorem record_level_code_exec {W J jStar base level count : ℕ} {x : Data 20}
    (h₄ : x.regs 4 = levelValues J jStar level 0)
    (h₅ : x.regs 5 = levelValues J jStar level 1)
    (h₆ : x.regs 6 = levelValues J jStar level 2)
    (hcount : Fits W count) (hfitAddr : Fits W (base + 3 * level + 2))
    (hfitSeed : Fits W (x.regs 16 + count * levelValues J jStar level 0)) :
    ∃ y, ExecWithin W (recordLevelCode base level count) x y 9 ∧
      (∀ tag : Fin 3, y.mem (base + 3 * level + tag.val) = levelValues J jStar level tag) ∧
      (∀ p, p < base + 3 * level ∨ base + 3 * level + 3 ≤ p → y.mem p = x.mem p) ∧
      y.regs 16 = x.regs 16 + count * levelValues J jStar level 0 ∧
      (∀ i : Fin 16, y.regs (stepBank i) = x.regs (stepBank i)) := by
  have hAddr0 : Fits W (base + 3 * level) := hfitAddr.of_le (by omega)
  have hAddr1 : Fits W (base + 3 * level + 1) := hfitAddr.of_le (by omega)
  have hfitProd : Fits W (count * levelValues J jStar level 0) :=
    hfitSeed.of_le (Nat.le_add_left _ _)
  obtain ⟨y, hy, hdata⟩ : ∃ y, Exec W (recordLevelCode base level count) x y 9 ∧
      (∀ tag : Fin 3, y.mem (base + 3 * level + tag.val) = levelValues J jStar level tag) ∧
      (∀ p, p < base + 3 * level ∨ base + 3 * level + 3 ≤ p → y.mem p = x.mem p) ∧
      y.regs 16 = x.regs 16 + count * levelValues J jStar level 0 ∧
      (∀ i : Fin 16, y.regs (stepBank i) = x.regs (stepBank i)) := by
    unfold recordLevelCode
    wram_exec (disch := assumption) [h₄]
    refine ⟨fun tag => ?_, fun p hp => ?_, ?_, fun i => ?_⟩
    · fin_cases tag <;> simp [Data.set, Data.write, h₅, h₆, Function.update]
    · simp [Data.set, Data.write, Function.update,
        show p ≠ base + 3 * level by omega, show p ≠ base + 3 * level + 1 by omega,
        show p ≠ base + 3 * level + 2 by omega]
    · wram_simp [h₄]
    · fin_cases i <;> rfl
  exact ⟨y, hy.within, hdata⟩

/-- At each level, advance the dimensions and then pay the seed bits for all nodes there.
The weights are constants of the tree. Every level row has three words. -/
def lengthTableCode (base jStar : ℕ) : List ℕ → ℕ → Code Basis.standard 20
  | [], _ => .op (.copy 0 0)
  | count :: counts, level =>
    .seq ((lengthStepCode jStar level).rename stepBank)
      (.seq (recordLevelCode base level count) (lengthTableCode base jStar counts (level + 1)))

/-- The charged time of all level steps including writes to the level table. -/
def lengthTableTime (J jStar : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 1
  | _ :: counts, level =>
    lengthStepTime J jStar level + 9 + lengthTableTime J jStar counts (level + 1)

set_option maxHeartbeats 950000 in
/-- Compute the exact level table, with the seed sum in register `16`. -/
theorem length_table_code_exec {W J jStar base level : ℕ} (counts : List ℕ) {x : Data 20}
    (hstage : (level + counts.length) * jStar ≤ J)
    (hJ : x.regs 0 = J) (hN : x.regs 1 = TreeBuild.targetLength J jStar level)
    (hR : x.regs 2 = TreeBuild.outputCount J jStar level)
    (hC : x.regs 3 = componentBits J jStar level)
    (hfitJ : Fits W J) (hfitAddr : Fits W (base + 3 * (level + counts.length)))
    (hfits : ∀ i < counts.length, LevelFits W J jStar (level + i))
    (hcounts : ∀ count ∈ counts, Fits W count)
    (hseed : Fits W (x.regs 16 + weightedSeed J jStar counts level)) :
    ∃ y, ExecWithin W (lengthTableCode base jStar counts level) x y
        (lengthTableTime J jStar counts level) ∧
      (∀ i < counts.length, ∀ tag : Fin 3,
        y.mem (base + 3 * (level + i) + tag.val) = levelValues J jStar (level + i) tag) ∧
      (∀ p, p < base + 3 * level ∨ base + 3 * (level + counts.length) ≤ p → y.mem p = x.mem p) ∧
      y.regs 16 = x.regs 16 + weightedSeed J jStar counts level := by
  induction counts generalizing level x with
  | nil =>
    refine ⟨x.set 0 (x.regs 0), ExecWithin.copy, ?_, ?_, ?_⟩
    · simp
    · intros; rfl
    · simp [weightedSeed, Data.set]
  | cons count counts ih =>
    have hstage₁ : (level + 1) * jStar ≤ J :=
      (Nat.mul_le_mul_right _ (by simp)).trans hstage
    have hfits₀ : LevelFits W J jStar level := by simpa only [Nat.add_zero] using hfits 0 (by simp)
    obtain ⟨u, hu, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hum⟩ :=
      length_step_code_exec (x := x.comap stepBank) hstage₁ hJ hN hR hC hfitJ
        hfits₀.stored hfits₀.caps hfits₀.query hfits₀.answer hfits₀.output
    have hb : stepBank.Injective := Fin.castAdd_injective 16 4
    let x₁ := u.extend stepBank x
    have h₁ := hu.rename hb
    have hx₁ (i : Fin 16) : x₁.regs (stepBank i) = u.regs i := hb.extend_apply ..
    have h₁seed : x₁.regs 16 = x.regs 16 := Function.extend_apply' _ _ _ (by decide)
    have haddr₁ : Fits W (base + 3 * level + 2) := hfitAddr.of_le (by simp; omega)
    have hseed₁ : Fits W (x₁.regs 16 + count * levelValues J jStar level 0) := by
      rw [h₁seed]
      refine hseed.of_le ?_
      simp only [weightedSeed, levelValues, Matrix.cons_val_zero]
      omega
    obtain ⟨x₂, hx₂, htable₂, hmem₂, hseed₂, hframe₂⟩ := record_level_code_exec
      ((hx₁ 4).trans hu4) ((hx₁ 5).trans hu5) ((hx₁ 6).trans hu6)
      (hcounts count (by simp)) haddr₁ hseed₁
    have htail : level + 1 + counts.length = level + (count :: counts).length := by simp; omega
    have h₃fit (i : ℕ) (hi : i < counts.length) : LevelFits W J jStar (level + 1 + i) := by
      rw [show level + 1 + i = level + (i + 1) by omega]
      apply hfits
      simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hi
    have h₂seed : x₂.regs 16 + weightedSeed J jStar counts (level + 1) =
        x.regs 16 + weightedSeed J jStar (count :: counts) level := by
      rw [hseed₂, h₁seed, weightedSeed, ← Nat.add_assoc]
      rfl
    obtain ⟨y, hy, htable, hmem, hseed'⟩ := ih (level := level + 1) (x := x₂)
      (by simpa only [htail] using hstage) ((hframe₂ 0).trans ((hx₁ 0).trans hu0))
      ((hframe₂ 1).trans ((hx₁ 1).trans hu1)) ((hframe₂ 2).trans ((hx₁ 2).trans hu2))
      ((hframe₂ 3).trans ((hx₁ 3).trans hu3)) (by simpa only [htail] using hfitAddr) h₃fit
      (fun a ha => hcounts a (List.mem_cons_of_mem _ ha)) (by rwa [h₂seed])
    refine ⟨y, (h₁.seq (hx₂.seq hy)).mono (by simp only [lengthTableTime]; omega),
      ?_, ?_, hseed'.trans h₂seed⟩
    · intro i hi tag
      cases i with
      | zero =>
        simp only [Nat.add_zero]
        rw [hmem _ (Or.inl (by have := tag.isLt; omega)), htable₂]
      | succ i =>
        rw [show level + (i + 1) = level + 1 + i by omega]
        exact htable i (Nat.lt_of_succ_lt_succ hi) tag
    · intro p hp
      exact (hmem p (hp.imp (by omega) (fun h => by simpa only [htail] using h))).trans
        ((hmem₂ p (hp.imp id (by simp; omega))).trans (congrFun hum p))

end DesignPIR.Lib.TreeServers
