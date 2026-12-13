import DesignPIR.Lib.TwoServers.AnswerCoordinate
import DesignPIR.Lib.TwoServers.SharedCode
import DesignPIR.Lib.TwoServers.CanonicalContributions
import CslibFrontier.Computability.WordRAM.BoundedExec

/-! # Rank the answer coordinate of a decoded path and shared word -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM RamKit

private def pairCoordinateBank : Fin 24 → Fin 64 :=
  fun i => ⟨32 + i.val, by have := i.isLt; omega⟩

private theorem pairCoordinateBank_inj : Function.Injective pairCoordinateBank := by decide

private def pairCoordinateSetup : Code Basis.standard 64 :=
  .seq (.op (.bin .add 32 11 5)) <|
  .seq (.op (.bin .shiftLeft 32 5 32)) <|
  .seq (.op (.bin .sub 32 32 5)) <|
  .seq (.op (.copy 33 26)) <|
  .seq (.op (.copy 34 28)) (.op (.copy 35 27))

private def pairCoordinateRankSetup : Code Basis.standard 64 :=
  .seq (.op (.copy 27 36)) <|
  .seq (.op (.copy 33 11)) (.op (.copy 35 37))

/-- Read the path's masks and shared word from r26–r28. On a valid pair, return the
frozen answer coordinate in r3 and the expanded shared word in r27. -/
def pairCoordinateCode : Code Basis.standard 64 :=
  .seq pairCoordinateSetup <|
  .seq (sharedCode.rename pairCoordinateBank) <|
  .seq pairCoordinateRankSetup <|
  .seq (answerCoordinateCode.rename pairCoordinateBank) (.op (.copy 3 36))

def pairCoordinateSteps (J : ℕ) : ℕ :=
  16 * lagrangeWidth J + 13 + (lagrangeWidth J * (6 * J + 14) + 9 * J + 23) + 10

private theorem pairWidth_succ_fits {W J : ℕ} (hJ : 1 ≤ J) (hW : lagrangeWidth J ≤ W) :
    Fits W (2 ^ (J + 1)) := by
  have hwidth : J + 1 < lagrangeWidth J := by
    have hpow := Nat.lt_two_pow_self (n := J)
    have htwo : 2 ≤ 2 ^ J := by
      simpa only [pow_one] using Nat.pow_le_pow_right two_pos hJ
    unfold lagrangeWidth
    rw [pow_succ]
    omega
  exact Nat.pow_lt_pow_right (by decide) (hwidth.trans_le hW)

private theorem pairCoordinateSetup_exec {W J : ℕ} {x : Data 64}
    (hJ : 1 ≤ J) (hx : x.regs 11 = J) (hone : x.regs 5 = 1) (hW : lagrangeWidth J ≤ W) :
    ∃ y, Exec W pairCoordinateSetup x y 6 ∧ y.regs 32 = lagrangeWidth J ∧
      y.regs 33 = x.regs 26 ∧ y.regs 34 = x.regs 28 ∧ y.regs 35 = x.regs 27 ∧
      y.mem = x.mem ∧ ∀ r : Fin 64, r.val < 32 → y.regs r = x.regs r := by
  have hPow := pairWidth_succ_fits hJ hW
  have hSum := hPow.of_le (Nat.lt_two_pow_self (n := J + 1)).le
  have hWidth := hPow.of_le (Nat.sub_le (2 ^ (J + 1)) 1)
  have h1 : 1 ≤ 2 ^ (J + 1) := Nat.one_le_two_pow
  unfold pairCoordinateSetup
  wram_exec [hx, hone, Nat.shiftLeft_eq, one_mul, hSum, hPow, hWidth, h1]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro r hr
  have hn (i : Fin 64) (hi : 32 ≤ i.val) : r ≠ i := by rintro rfl; omega
  simp [hn 32 (by decide), hn 33 (by decide), hn 34 (by decide), hn 35 (by decide)]

private theorem pairCoordinateRankSetup_exec {W : ℕ} (x : Data 64) :
    ∃ y, Exec W pairCoordinateRankSetup x y 3 ∧ y.regs 33 = x.regs 11 ∧
      y.regs 35 = x.regs 37 ∧ y.regs 27 = x.regs 36 ∧ y.mem = x.mem ∧
      ∀ r : Fin 64, r ≠ 27 → r ≠ 33 → r ≠ 35 → y.regs r = x.regs r := by
  unfold pairCoordinateRankSetup
  wram_exec
  exact ⟨rfl, rfl, rfl, rfl, fun r h₁ h₂ h₃ => by simp [h₁, h₂, h₃]⟩

/-- The fallback coordinate occupies the first bit of the capped answer table. -/
theorem emptyAnswerCoord_val (J : ℕ) : (emptyAnswerCoord J).val = 0 := by
  let c : TableCoordinate F2 (cappedDictionary (X := Fin (lagrangeWidth J)) J) :=
    ⟨⟨∅, by simp [cappedDictionary]⟩, fun i => False.elim (Finset.notMem_empty _ i.property)⟩
  change (TwoBuild.tableCoord _ TwoBuild.binaryLetter c).val = 0
  rw [TwoBuild.tableCoord_capped_val TwoBuild.binaryLetter c]
  have hword : (TwoBuild.wordCode TwoBuild.binaryLetter c.1.val c.2).val < 1 :=
    (TwoBuild.wordCode TwoBuild.binaryLetter c.1.val c.2).isLt
  have hzero : (TwoBuild.wordCode TwoBuild.binaryLetter c.1.val c.2).val = 0 := by omega
  rw [hzero, TwoBuild.sameSizeColexRank_eq_sum]
  simp [c]

set_option maxHeartbeats 650000 in
/-- The shared mask and compact word determine both the answer coordinate and the
ambient shared letters used to test a record in the direct scan. -/
theorem pairCoordinateCode_exec {W J jStar : ℕ} {labels : TruncationLabels J jStar}
    (hvalid : labels.Valid) (p : TabulationPair F2 labels) (x : Data 64)
    (hJ : 1 ≤ J) (hstage : x.regs 11 = J) (hone : x.regs 5 = 1)
    (hW : lagrangeWidth J ≤ W)
    (hfit : Fits W (2 * (lagrangeWidth J + 1) * TwoClient.tableLength (lagrangeWidth J) J))
    (hShared : IsPositionMask (x.regs 26) (labels.path p.1).sharedPositions)
    (hAnswer : IsPositionMask (x.regs 28) (labels.path p.1).answerSet)
    (hSharedFit : Fits W (x.regs 26)) (hAnswerFit : Fits W (x.regs 28)) (hGammaFit : Fits W (x.regs 27))
    (hGamma : x.regs 27 = TwoBuild.listCode (Summaries.sharedWordCode 1 TwoBuild.binaryLetter p)) :
    ∃ y, ExecWithin W pairCoordinateCode x y (pairCoordinateSteps J) ∧
      y.regs 3 = (TwoBuild.answerCoord J (tabulationCoordinate hvalid p)).val ∧
      y.regs 27 = expandedSharedWord (x.regs 26) (x.regs 27) (lagrangeWidth J) ∧
      y.mem = x.mem ∧ ∀ r : Fin 64, r.val < 32 → r ≠ 3 → r ≠ 27 → y.regs r = x.regs r := by
  let w := lagrangeWidth J
  let c := tabulationCoordinate hvalid p
  have hP := pairWidth_succ_fits hJ hW
  have h1 := hP.of_le (Nat.one_le_two_pow (n := J + 1))
  have hWidth := hP.of_le (Nat.sub_le (2 ^ (J + 1)) 1)
  have hStage := hP.of_le ((Nat.le_succ J).trans Nat.lt_two_pow_self.le)
  obtain ⟨s, hs, hs32, hs33, hs34, hs35, hsMem, hsFrame⟩ := pairCoordinateSetup_exec hJ hstage hone hW
  obtain ⟨a, ha, ⟨ha36, ha37, ham, ha32, ha34⟩, haFrame⟩ :=
    ExecWithin.rename_post pairCoordinateBank_inj (Q := fun z =>
      z.regs 4 = expandedSharedWord (x.regs 26) (x.regs 27) w ∧
      z.regs 5 = (TwoBuild.wordCode TwoBuild.binaryLetter c.1.val c.2).val ∧
      z.mem = x.mem ∧ z.regs 0 = w ∧ z.regs 2 = x.regs 28) (by
      obtain ⟨z, hz, he, hp, _, hm, hf⟩ := shared_code_exec (s.comap pairCoordinateBank)
        hs32 hW hWidth h1 (by change Fits W (s.regs 33); rwa [hs33])
        (by change Fits W (s.regs 34); rwa [hs34])
        (by change Fits W (s.regs 35); rwa [hs35])
      refine ⟨z, hz, ?_, ?_, hm.trans hsMem, (hf 0 (by decide)).trans hs32, (hf 2 (by decide)).trans hs34⟩
      · simpa only [show (s.comap pairCoordinateBank).regs 1 = x.regs 26 from hs33,
          show (s.comap pairCoordinateBank).regs 3 = x.regs 27 from hs35] using he
      · rw [hp]
        change projectedSharedWord (s.regs 33) (s.regs 34) (s.regs 35) w = _
        rw [hs33, hs34, hs35, hGamma, shared_pair_word_eq]
        exact projected_shared_word_of_word_code hShared hAnswer (hvalid.path_valid p.1).answer_subset p.2)
  have hOut (r : Fin 64) (hr : r.val < 32) : ∀ i, pairCoordinateBank i ≠ r := by
    intro i he
    have hv := congrArg Fin.val he
    change 32 + i.val = r.val at hv
    omega
  have haLow (r : Fin 64) (hr : r.val < 32) : a.regs r = x.regs r :=
    (haFrame r (hOut r hr)).trans (hsFrame r hr)
  obtain ⟨t, ht, ht33, ht35, ht27, htm, htFrame⟩ := pairCoordinateRankSetup_exec (W := W) a
  obtain ⟨z, hz, ⟨hz36, hzm⟩, hzFrame⟩ := ExecWithin.rename_post pairCoordinateBank_inj
    (Q := fun v => v.regs 4 = (TwoBuild.answerCoord J c).val ∧ v.mem = x.mem) (by
    have hr₀ : (t.comap pairCoordinateBank).regs 0 = w :=
      (htFrame 32 (by decide) (by decide) (by decide)).trans ha32
    have hr₁ : (t.comap pairCoordinateBank).regs 1 = J :=
      ht33.trans ((haLow 11 (by decide)).trans hstage)
    have hr₂ : (t.comap pairCoordinateBank).regs 2 = x.regs 28 :=
      (htFrame 34 (by decide) (by decide) (by decide)).trans ha34
    have hr₃ : (t.comap pairCoordinateBank).regs 3 = _ := ht35.trans ha37
    obtain ⟨v, he, hv, hm, _⟩ := answer_coordinate_code_exec (t.comap pairCoordinateBank) c
      hr₀ hr₁ hr₃ (by rw [hr₂]; exact hAnswer) hStage (by rwa [hr₂]) hfit
    exact ⟨v, he, hv, hm.trans (htm.trans ham)⟩)
  let y := z.set 3 (z.regs 36)
  have hy : Exec W (.op (.copy 3 36) : Code Basis.standard 64) z y 1 := Exec.copy
  refine ⟨y, ?_, hz36, ?_, hzm, ?_⟩
  · apply (hs.within.seq (ha.seq (ht.within.seq (hz.seq hy.within)))).mono
    unfold pairCoordinateSteps
    change 6 + (16 * w + 13 + (3 + (w * (6 * J + 14) + 9 * J + 23 + 1))) ≤
      16 * w + 13 + (w * (6 * J + 14) + 9 * J + 23) + 10
    omega
  · exact (hzFrame 27 (hOut 27 (by decide))).trans (ht27.trans ha36)
  · intro r hr h3 h27
    exact (Data.set_regs_of_ne h3 _).trans ((hzFrame r (hOut r hr)).trans
      ((htFrame r h27 (by rintro rfl; omega) (by rintro rfl; omega)).trans (haLow r hr)))

/-- Check the shared word's zero padding while retaining the compact word. -/
def pairSharedCheckCode : Code Basis.standard 64 :=
  .seq pairCoordinateSetup <|
    .seq (sharedCode.rename pairCoordinateBank) (.op (.copy 4 38))

def pairSharedCheckSteps (J : ℕ) : ℕ := 16 * lagrangeWidth J + 20

/-- The compact word is admitted exactly at the width of the selected positions. -/
theorem pairSharedCheckCode_exec {W J : ℕ} {x : Data 64}
    (hJ : 1 ≤ J) (hstage : x.regs 11 = J) (hOne : x.regs 5 = 1)
    (hW : lagrangeWidth J ≤ W)
    (hShared : Fits W (x.regs 26)) (hAnswer : Fits W (x.regs 28)) (hGamma : Fits W (x.regs 27)) :
    ∃ y, ExecWithin W pairSharedCheckCode x y (pairSharedCheckSteps J) ∧
      y.regs 4 = (if x.regs 27 < 2 ^ sharedPrefixCount (x.regs 26) (lagrangeWidth J) then 1 else 0) ∧
      y.mem = x.mem ∧ ∀ r : Fin 64, r.val < 32 → r ≠ 4 → y.regs r = x.regs r := by
  let w := lagrangeWidth J
  have hP := pairWidth_succ_fits hJ hW
  have h1 := hP.of_le (Nat.one_le_two_pow (n := J + 1))
  have hWidth := hP.of_le (Nat.sub_le (2 ^ (J + 1)) 1)
  obtain ⟨s, hs, hs32, hs33, hs34, hs35, hsMem, hsFrame⟩ := pairCoordinateSetup_exec hJ hstage hOne hW
  obtain ⟨a, ha, ⟨ha38, ham⟩, haFrame⟩ := ExecWithin.rename_post pairCoordinateBank_inj
    (Q := fun z => z.regs 6 =
      (if x.regs 27 < 2 ^ sharedPrefixCount (x.regs 26) w then 1 else 0) ∧ z.mem = x.mem) (by
      obtain ⟨z, hz, _, _, hFlag, hm, _⟩ :=
        shared_code_exec (s.comap pairCoordinateBank) hs32 hW hWidth h1
          (by change Fits W (s.regs 33); rwa [hs33])
          (by change Fits W (s.regs 34); rwa [hs34])
          (by change Fits W (s.regs 35); rwa [hs35])
      change z.regs 6 = (if s.regs 35 < 2 ^ sharedPrefixCount (s.regs 33) w then 1 else 0) at hFlag
      rw [hs33, hs35] at hFlag
      exact ⟨z, hz, hFlag, hm.trans hsMem⟩)
  let y := a.set 4 (a.regs 38)
  have hy : ExecWithin W (.op (.copy 4 38) : Code Basis.standard 64) a y 1 :=
    Exec.copy.within
  refine ⟨y, (hs.within.seq (ha.seq hy)).mono ?_, ha38, ham, ?_⟩
  · unfold pairSharedCheckSteps
    omega
  · intro r hr h4
    refine (Data.set_regs_of_ne h4 _).trans ((haFrame r ?_).trans (hsFrame r hr))
    intro i he
    have hv := congrArg Fin.val he
    change 32 + i.val = r.val at hv
    omega

end DesignPIR.Lib.TwoServers
