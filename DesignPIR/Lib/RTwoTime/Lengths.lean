import DesignPIR.Lib.RAddr.Core
import DesignPIR.Lib.RAddr.TwoClientWidths
import DesignPIR.Lib.RAddr.TwoClientLengths
import DesignPIR.Lib.TwoClient.Budget
import DesignPIR.Lib.RTimingFacts.Two
import DesignPIR.Lib.TwoServers.Lengths
import DesignPIR.Lib.TwoBuild.Storage
import DesignPIR.Lib.TwoMain.ClientInputs

/-! The complete lengths program for the dense and padded two-server layouts. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM DesignPIR.WordRAM
open TwoClient TwoServers

private def writeCommonLengthsCode : Code Basis.standard 16 :=
  .seq (.op (.const 12 8)) <|
  .seq (.op (.const 14 6)) <|
  .seq (.op (.store 12 14)) <|
  .seq (.op (.const 12 9)) <|
  .seq (.op (.store 12 10)) <|
  .seq (.op (.const 12 10)) <|
  .seq (.op (.store 12 10)) <|
  .seq (.op (.const 12 11)) <|
  .seq (.op (.store 12 10)) <|
  .seq (.op (.const 12 12)) <|
  .seq (.op (.store 12 11)) <|
  .seq (.op (.const 12 13)) <|
  .seq (.op (.store 12 11)) <|
  .seq (.op (.const 12 14)) <|
  .seq (.op (.store 12 13)) (.op (.const 12 8))

private theorem writeCommonLengthsCode_exec {W B : ℕ} {x : Data 16}
    (hW : Fits W 14) (hB : 14 < B) :
    ∃ y, ExecBounded W B writeCommonLengthsCode x y 16 ∧ y.regs 12 = 8 ∧
      outputList y.mem 8 = [x.regs 10, x.regs 10, x.regs 10, x.regs 11, x.regs 11, x.regs 13] := by
  have hf (u : ℕ) (hu : u ≤ 14) : Fits W u := hW.of_le hu
  have hb (u : ℕ) (hu : u ≤ 14) : u < B := hu.trans_lt hB
  have cons {m : ℕ} {c d : Code Basis.standard 16} {a b z : Data 16}
      (hc : ExecBounded W B c a b 1) (hd : ExecBounded W B d b z m) :
      ExecBounded W B (.seq c d) a z (m + 1) := by
    rw [Nat.add_comm]
    exact hc.seq hd
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_left
  · unfold writeCommonLengthsCode
    repeat' first
      | refine cons (ExecBounded.const (hf _ (by decide))) ?_
      | refine cons (ExecBounded.store ?_) ?_
      | refine ExecBounded.const ?_
    all_goals first
      | exact hf _ (by decide)
      | apply hb; simp [Data.set, Data.write]
  · rfl
  · simp [outputList, List.range_succ, Data.set, Data.write, Function.update]

private theorem storedLengthCode_exec {W J jStar : ℕ} {x : Data 16}
    (hstage : x.regs 1 = J) (hQ : x.regs 10 = queryLength J) (hA : x.regs 11 = answerLength J)
    (hJ : Fits W J) (hjStar : Fits W jStar) (hfit : Fits W (TwoBuild.storedLength J jStar)) :
    ∃ y, ExecWithin W (storedLengthCode jStar) x y 9 ∧
      y.regs 13 = TwoBuild.storedLength J jStar ∧
      y.regs 10 = queryLength J ∧ y.regs 11 = answerLength J := by
  let z := x.set 14 jStar
  have hconst : Exec (B := Basis.standard) W (.op (.const 14 jStar)) x z 1 := Exec.const hjStar
  have hz : z.regs 1 = J := by simp [z, Data.set, hstage]
  have hqz : z.regs 10 = queryLength J := by simp [z, Data.set, hQ]
  have haz : z.regs 11 = answerLength J := by simp [z, Data.set, hA]
  by_cases hj : jStar < J
  · have hcond : (Cond.lt (14 : Fin 16) 1).Holds z := by
      simpa [z, Cond.holds_lt, Data.set, hstage] using hj
    have hlen : TwoBuild.storedLength J jStar = 2 ^ (storageStride jStar * truncationBlocks J jStar) := by
      rw [TwoBuild.storedLength, ite_eq_right (Nat.not_le_of_gt hj), TwoBuild.paddedLength, padded_length_eq]
    obtain ⟨y, he, hd, hq, ha, _⟩ := paddedLengthCode_exec hz hj.le hJ (hlen ▸ hfit)
    exact ⟨y, (hconst.seq (.branch_pos hcond he)).within, hd.trans hlen.symm,
      hq.trans hqz, ha.trans haz⟩
  · have hcond : ¬(Cond.lt (14 : Fin 16) 1).Holds z := by
      simpa [z, Cond.holds_lt, Data.set, hstage] using hj
    have hlen : TwoBuild.storedLength J jStar = 2 ^ queryLength J * answerLength J := by
      rw [TwoBuild.storedLength, ite_eq_left (Nat.le_of_not_gt hj), TwoBuild.denseLength,
        query_length_eq_card, answer_length_eq_card]
    have hApos : 1 ≤ answerLength J := by
      rw [answer_length_eq_card]
      exact Nat.one_le_two_pow.trans (TwoMain.client_shift_bases_le J).2
    have hpower : Fits W (2 ^ queryLength J) := (hlen ▸ hfit).of_le (by
      simpa using Nat.mul_le_mul_left (2 ^ queryLength J) hApos)
    have hone := hpower.of_le Nat.one_le_two_pow
    let u := z.set 15 1
    let v := u.set 13 (2 ^ queryLength J)
    let y := v.set 13 (TwoBuild.storedLength J jStar)
    have hu : Exec (B := Basis.standard) W (.op (.const 15 1)) z u 1 := Exec.const hone
    have hshift : BinOp.shiftLeft.eval (u.regs 15) (u.regs 10) = 2 ^ queryLength J := by
      simp [u, Data.set, hqz, BinOp.eval, Nat.shiftLeft_eq]
    have hv : Exec W (.op (.bin .shiftLeft 13 15 10)) u v 1 := by
      simpa only [hshift] using
        (Exec.bin (w := W) (x := u) (d := 13) (i := 15) (j := 10) (f := .shiftLeft) (hshift ▸ hpower))
    have hmul : BinOp.mul.eval (v.regs 13) (v.regs 11) = TwoBuild.storedLength J jStar := by
      simp [v, u, Data.set, haz, BinOp.eval, hlen]
    have hy : Exec W (.op (.bin .mul 13 13 11)) v y 1 := by
      simpa only [hmul] using
        (Exec.bin (w := W) (x := v) (d := 13) (i := 13) (j := 11) (f := .mul) (hmul ▸ hfit))
    have he : Exec W denseLengthCode z y 3 := hu.seq (hv.seq hy)
    refine ⟨y, (hconst.seq (.branch_neg hcond he)).within.mono (by decide), ?_, ?_, ?_⟩
    · simp [y, Data.set]
    · simp [y, v, u, Data.set, hqz]
    · simp [y, v, u, Data.set, haz]

/-- Return the five client lengths followed by the one common stored length. -/
def commonLengthsCode (jStar : ℕ) : Code Basis.standard 16 :=
  .seq (.op (.const 0 1)) <|
  .seq (.op (.load 0 0)) <|
  .seq clientSizesCode <|
  .seq (storedLengthCode jStar) writeCommonLengthsCode

def commonLengthsProgram (jStar : ℕ) : Program Basis.standard 16 :=
  (commonLengthsCode jStar).program 12

private theorem commonLengthsCode_exec {W B n jStar : ℕ} (hn : 2 ≤ n)
    (hW : Fits W 14) (hB : 14 < B) (hjStar : Fits W jStar) (hsize : Fits W (clientSizesWordBound n))
    (hstorage : Fits W (TwoBuild.storedLength (firstTreeStage n) jStar)) :
    ∃ y, ExecBounded W B (commonLengthsCode jStar) (.init [n]) y (clientSizesSteps n + 27) ∧
      y.regs 12 = 8 ∧ outputList y.mem 8 =
        clientLengths (TwoBuild.directScheme n) ++ [TwoBuild.storedLength (firstTreeStage n) jStar] := by
  let x : Data 16 := .init [n]
  let u := x.set 0 1
  let v := u.set 0 n
  have hu : ExecBounded (B := Basis.standard) W B (.op (.const 0 1)) x u 1 :=
    ExecBounded.const (hW.of_le (by decide))
  have hload : u.mem (u.regs 0) = n := by simp [x, u, Data.set, Data.init]
  have hv : ExecBounded (B := Basis.standard) W B (.op (.load 0 0)) u v 1 := by
    simpa only [hload] using
      (ExecBounded.load (w := W) (x := u) (d := 0) (a := 0) (L := B)
        (by change 1 < B; omega))
  have hinput : v.regs 0 = n := by simp [v, Data.set]
  obtain ⟨s, hs, _, _, hJ, _, hQ, hA⟩ := client_sizes_code_exec v hn hinput hsize
  have hj : Fits W (firstTreeStage n) := by
    have h (i : ℕ) : i ≤ i * i + 2 := by
      cases i with
      | zero => decide
      | succ i => rw [Nat.succ_mul]; omega
    exact hsize.of_le ((h _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  obtain ⟨t, ht, hd, hq, ha⟩ := storedLengthCode_exec hJ hQ hA hj hjStar hstorage
  obtain ⟨y, hy, hyOut, hyList⟩ := writeCommonLengthsCode_exec (x := t) hW hB
  have hs' : ExecBounded W B clientSizesCode v s _ := .of_execWithin_regOnly (by decide) hs
  have ht' : ExecBounded W B (storedLengthCode jStar) s t 9 :=
    .of_execWithin_regOnly (by unfold storedLengthCode paddedLengthCode denseLengthCode; trivial) ht
  refine ⟨y, (hu.seq (hv.seq (hs'.seq (ht'.seq hy)))).mono (by omega), hyOut, ?_⟩
  rw [hyList, hq, ha, hd, client_lengths_direct]
  rfl

/-- At address-admitted widths it suffices for the dictionary arithmetic, the cutoff, and
the stored length to fit in a word. The program accesses only addresses 1 and 8 through 14. -/
theorem commonLengthsWithin_of_fits {n jStar B : ℕ} {P : CommonPreprocessedPIRScheme n 2}
    (hn : 2 ≤ n) (hB : 14 < B)
    (hfit : ∀ W, n + B ≤ 2 ^ W → Fits W jStar ∧ Fits W (clientSizesWordBound n))
    (hclient : clientLengths P.toPreprocessedPIRScheme = clientLengths (TwoBuild.directScheme n))
    (hstorage : P.dlen = TwoBuild.storedLength (firstTreeStage n) jStar) (hsize : P.dlen ≤ B)
    (hcomm : P.toPIRScheme.comm = (TwoBuild.directScheme n).toPIRScheme.comm) :
    LengthsWithinAddressBound (commonLengthsProgram jStar) P B
      ⌊100 * (P.toPIRScheme.comm : ℝ) * lagrangeQueryCap (firstTreeStage n)⌋₊ := by
  unfold LengthsWithinAddressBound commonLengthsProgram
  apply RAddr.runsWithinAddressBound_of_execBounded 12
  · intro W hW _
    have hnfit : Fits W n := RAddr.fits_of_address_admission hW (by omega)
    exact ⟨hnfit.of_le (by simp; omega), by simpa using hnfit⟩
  · intro W hW _
    obtain ⟨hjStar, hsizefit⟩ := hfit W hW
    have h14 : Fits W 14 := RAddr.fits_of_address_admission hW (by omega)
    have hdlen : Fits W (TwoBuild.storedLength (firstTreeStage n) jStar) :=
      RAddr.fits_of_address_admission hW (by omega)
    obtain ⟨y, ⟨t, ht, he⟩, hy, hl⟩ := commonLengthsCode_exec hn h14 hB hjStar hsizefit hdlen
    have hlist : outputList y.mem (y.regs 12) = commonSchemeLengths P := by
      rw [hy, hl, commonSchemeLengths, hclient, hstorage]
    refine ⟨y, t, he, ?_, hlist, ?_⟩
    · have htime := TwoMain.client_sizes_steps_le hn
      have hcast : ⌊(100 : ℝ) * (P.toPIRScheme.comm : ℝ) * lagrangeQueryCap (firstTreeStage n)⌋₊ =
          100 * (TwoBuild.directScheme n).toPIRScheme.comm * lagrangeQueryCap (firstTreeStage n) := by
        rw [hcomm, ← Nat.cast_ofNat (R := ℝ) (n := 100), ← Nat.cast_mul, ← Nat.cast_mul,
          Nat.floor_natCast]
      rw [hcast]
      unfold clientSizesSteps at ht
      omega
    · rw [hy, commonSchemeLengths, hclient, client_lengths_direct]
      simpa using hB

/-- One storage-scale allowance covers the cutoff, the client arithmetic, and the size of
the dense or padded table at every database length. -/
theorem commonLengthsWithin_on_scheme (jStar : ℕ) (hjStar : 1 ≤ jStar) :
    ∃ Kaddr : ℝ, ∀ n ≥ 2,
      let P := RTimingFacts.commonTwoScheme n jStar hjStar
      LengthsWithinAddressBound (commonLengthsProgram jStar) P (storedAddressBound n P.dlen Kaddr)
        ⌊100 * (P.toPIRScheme.comm : ℝ) * lagrangeQueryCap (firstTreeStage n)⌋₊ := by
  obtain ⟨Ksize, hsize⟩ := RAddr.exists_clientSizesWordBound_linear
  let K := max 16 (max jStar Ksize)
  use (K : ℝ)
  intro n hn
  dsimp only
  let P := RTimingFacts.commonTwoScheme n jStar hjStar
  have hbound : storedAddressBound n P.dlen (K : ℝ) = K * (n + P.dlen) := by
    unfold storedAddressBound
    rw [← Nat.cast_add, ← Nat.cast_mul, Nat.floor_natCast]
  have hK : 16 ≤ K := le_max_left _ _
  have hKj : jStar ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKs : Ksize ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hKle : K ≤ K * (n + P.dlen) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left K (show 1 ≤ n + P.dlen by omega)
  have hDle : P.dlen ≤ K * (n + P.dlen) := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul (show 1 ≤ K by omega)
      (show P.dlen ≤ n + P.dlen by omega)
  change LengthsWithinAddressBound _ P (storedAddressBound n P.dlen (K : ℝ)) _
  rw [hbound]
  refine commonLengthsWithin_of_fits (P := P) (jStar := jStar) hn (by omega) ?_
    ?_ (RTimingFacts.commonTwoScheme_dlen n jStar hjStar) hDle ?_
  · intro W hW
    have hboundSize : clientSizesWordBound n ≤ K * (n + P.dlen) :=
      (hsize n hn).trans (Nat.mul_le_mul hKs (Nat.le_add_right _ _))
    exact ⟨RAddr.fits_of_address_admission hW (by omega),
      RAddr.fits_of_address_admission hW (by omega)⟩
  · rfl
  · simp only [P, Scheme.comm, CommonPreprocessedPIRScheme.toPIRScheme, PreprocessedPIRScheme.toPIRScheme,
      CommonPreprocessedPIRScheme.toPreprocessedPIRScheme, RTimingFacts.commonTwoScheme,
      RTimingFacts.commonTwoStorageScheme, TwoBuild.directScheme]

set_option maxHeartbeats 1000000 in
/-- The fixed five-word client-lengths program works for every cutoff with the same
storage-scale coefficient and exact client time budget. -/
theorem clientLengthsWithin_on_scheme :
    ∃ Kaddr : ℝ, ∀ (jStar : ℕ) (hjStar : 1 ≤ jStar) n, 2 ≤ n →
      let P := RTimingFacts.commonTwoScheme n jStar hjStar
      ClientLengthsWithinAddressBound clientLengthsProgram P (storedAddressBound n P.dlen Kaddr)
        (clientBudget (firstTreeStage n) P.toPIRScheme.comm) := by
  obtain ⟨Ksize, hsize⟩ := RAddr.exists_clientSizesWordBound_linear
  let K := max 14 Ksize
  use (K : ℝ)
  intro jStar hjStar n hn
  let P := RTimingFacts.commonTwoScheme n jStar hjStar
  have hclient : clientLengths P.toPreprocessedPIRScheme = clientLengths (TwoBuild.directScheme n) := rfl
  have hcomm : P.toPIRScheme.comm = (TwoBuild.directScheme n).toPIRScheme.comm := by
    simp only [P, Scheme.comm, CommonPreprocessedPIRScheme.toPIRScheme, PreprocessedPIRScheme.toPIRScheme,
      CommonPreprocessedPIRScheme.toPreprocessedPIRScheme, RTimingFacts.commonTwoScheme,
      RTimingFacts.commonTwoStorageScheme, TwoBuild.directScheme]
  let B := storedAddressBound n P.dlen (K : ℝ)
  have hB : B = K * (n + P.dlen) := by
    unfold B storedAddressBound
    rw [← Nat.cast_add, ← Nat.cast_mul, Nat.floor_natCast]
  have hK : 14 ≤ K := le_max_left _ _
  have hKle : K ≤ K * (n + P.dlen) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left K (show 1 ≤ n + P.dlen by omega)
  have hboundSize : clientSizesWordBound n ≤ K * (n + P.dlen) :=
    (hsize n hn).trans (Nat.mul_le_mul (le_max_right _ _) (Nat.le_add_right _ _))
  have he := RAddr.client_lengths_program_runsWithinAddressBound (B := B) hn
    (by omega : 13 < B) (by omega : clientSizesWordBound n < n + B)
  have he' : ClientLengthsWithinAddressBound clientLengthsProgram P B (clientLengthsSteps n + 1) := by
    simpa only [ClientLengthsWithinAddressBound, hclient] using he
  have ht (t : ℕ) (ht : clientLengthsSteps n + 1 ≤ t) :
      ClientLengthsWithinAddressBound clientLengthsProgram P B t :=
    RAddr.runsWithinAddressBound_mono he' le_rfl ht
  change ClientLengthsWithinAddressBound clientLengthsProgram P B
    (clientBudget (firstTreeStage n) P.toPIRScheme.comm)
  apply ht
  rw [hcomm, client_budget_eq]
  calc
    clientLengthsSteps n + 1 ≤
        TwoClient.stageSteps n + 9 * (lagrangeQueryCap (firstTreeStage n) + firstTreeStage n) + 54 := by
          unfold clientLengthsSteps clientSizesSteps
          omega
    _ ≤ 100 * (TwoBuild.directScheme n).toPIRScheme.comm * lagrangeQueryCap (firstTreeStage n) :=
      TwoMain.client_sizes_steps_le hn
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 100 ≤ 1000))

theorem storedAddressBound_mono {n dlen : ℕ} {K₁ K₂ : ℝ} (h : K₁ ≤ K₂) :
    storedAddressBound n dlen K₁ ≤ storedAddressBound n dlen K₂ :=
  Nat.floor_le_floor (mul_le_mul_of_nonneg_right h (by positivity))

end DesignPIR.Lib.RTwoTime
