import DesignPIR.Lib.TwoServers.StoredLength
import DesignPIR.Lib.TwoClient.Sizes
import DesignPIR.Lib.TwoMain.ClientSizesBounds

/-! # Word-RAM program for the complete two-server scheme lengths -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM

/-- The dense representation stores all possible answers, with one block per query. -/
def denseLengthCode : Code Basis.standard 16 :=
  .seq (.op (.const 15 1)) <|
  .seq (.op (Op.bin .shiftLeft 13 15 10))
       (.op (Op.bin .mul 13 13 11))

/-- Choose the dense layout through the cutoff and the padded layout above it. -/
def storedLengthCode (jStar : ℕ) : Code Basis.standard 16 :=
  .seq (.op (.const 14 jStar)) <|
  .branch (.lt 14 1) (paddedLengthCode jStar) denseLengthCode

/-- The complete lengths program loads the record count, computes both client dictionary sizes,
and appends the storage lengths. The final list header is in register 12. -/
def fullLengthsCode (jStar : ℕ) : Code Basis.standard 16 :=
  .seq (.op (.const 0 1)) <|
  .seq (.op (.load 0 0)) <|
  .seq TwoClient.clientSizesCode <|
  .seq (storedLengthCode jStar) writeLengthsCode

/-- The compiled counterpart of `fullLengthsCode`. -/
def fullLengthsProgram (jStar : ℕ) : Program Basis.standard 16 :=
  (fullLengthsCode jStar).program 12

private theorem storedLengthCode_exec_large {W J jStar : ℕ} {x : Data 16}
    (hstage : x.regs 1 = J) (hj : jStar < J) (hJ : Fits W J)
    (hfit : Fits W (2 ^ (storageStride jStar * truncationBlocks J jStar))) :
    ∃ y, Exec W (storedLengthCode jStar) x y 9 ∧
      y.regs 13 = 2 ^ (storageStride jStar * truncationBlocks J jStar) ∧
      y.regs 10 = x.regs 10 ∧ y.regs 11 = x.regs 11 ∧ y.mem = x.mem := by
  let z := x.set 14 jStar
  have hconst : Exec (B := Basis.standard) W (.op (.const 14 jStar)) x z 1 := Exec.const (hJ.of_le hj.le)
  have hz : z.regs 1 = J := by simp [z, Data.set, hstage]
  have hcond : (Cond.lt (14 : Fin 16) 1).Holds z := by
    simpa [z, Cond.holds_lt, Data.set, hstage] using hj
  obtain ⟨y, he, hd, hq, ha, hm⟩ := paddedLengthCode_exec hz hj.le hJ hfit
  exact ⟨y, hconst.seq (.branch_pos hcond he), hd,
    hq.trans (by simp [z, Data.set]), ha.trans (by simp [z, Data.set]), hm.1⟩

/-- The full lengths code uses at most 29 instructions beyond the client-size computation on
the padded range. This does not count the final halt of the compiled program. -/
theorem fullLengthsCode_exec {W n jStar : ℕ} (hn : 2 ≤ n) (hj : jStar < firstTreeStage n)
    (hW : Fits W 15) (hsize : Fits W (TwoClient.clientSizesWordBound n))
    (hdlen : Fits W (2 ^ (storageStride jStar * truncationBlocks (firstTreeStage n) jStar))) :
    ∃ y, ExecWithin W (fullLengthsCode jStar) (.init [n]) y (TwoClient.clientSizesSteps n + 29) ∧
      y.regs 12 = 8 ∧ outputList y.mem 8 =
        [TwoClient.queryLength (firstTreeStage n), TwoClient.queryLength (firstTreeStage n),
          TwoClient.queryLength (firstTreeStage n), TwoClient.answerLength (firstTreeStage n),
          TwoClient.answerLength (firstTreeStage n),
          2 ^ (storageStride jStar * truncationBlocks (firstTreeStage n) jStar),
          2 ^ (storageStride jStar * truncationBlocks (firstTreeStage n) jStar)] := by
  let x : Data 16 := .init [n]
  let x' := x.set 0 1
  let x'' := x'.set 0 n
  have hx : Exec (B := Basis.standard) W (.op (.const 0 1)) x x' 1 := Exec.const (hW.of_le (by decide))
  have hload : x'.mem (x'.regs 0) = n := by simp [x', x, Data.set, Data.init]
  have hy : Exec (B := Basis.standard) W (.op (.load 0 0)) x' x'' 1 := by
    simpa only [hload] using (Exec.load (w := W) (x := x') (d := 0) (a := 0))
  have hx'' : x''.regs 0 = n := by simp [x'', Data.set]
  obtain ⟨s, ⟨t, ht, hs⟩, _, _, hJ, _, hq, ha⟩ :=
    TwoClient.client_sizes_code_exec x'' hn hx'' hsize
  have hjSmall : Fits W (firstTreeStage n) := by
    apply hsize.of_le
    unfold TwoClient.clientSizesWordBound
    have hle (u : ℕ) : u ≤ u * u + 2 := by
      cases u with
      | zero => decide
      | succ u => rw [Nat.succ_mul]; omega
    exact (hle _).trans ((le_max_left _ _).trans (le_max_right (2 * n) _))
  obtain ⟨s', hstored, hd, hq', ha', _⟩ := storedLengthCode_exec_large hJ hj hjSmall hdlen
  obtain ⟨s'', hw, hbase, hout⟩ := writeLengthsCode_exec (x := s') hW
  refine ⟨s'', ⟨_, ?_, hx.seq (hy.seq (hs.seq (hstored.seq hw)))⟩, hbase, ?_⟩
  · omega
  · rwa [hq', ha', hq, ha, hd] at hout

/-- Widths for the full lengths program cover both the client arithmetic and the padded size. -/
theorem eventually_fullLengths_fits (jStar : ℕ) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ {W : ℕ}, logWidth (max 4 (storageStride jStar + 1)) n ≤ W →
      Fits W 15 ∧ Fits W (TwoClient.clientSizesWordBound n) ∧
      Fits W (2 ^ (storageStride jStar * truncationBlocks (firstTreeStage n) jStar)) := by
  obtain ⟨n₀, hn₀, hc⟩ := TwoMain.eventually_client_sizes_fits
  refine ⟨n₀, hn₀, fun n hn W hW => ?_⟩
  have hwidth4 : logWidth 4 n ≤ W :=
    (logWidth_mono (le_max_left _ _) (Nat.le_refl n)).trans hW
  have h4 : 4 ≤ W := by unfold logWidth at hwidth4; omega
  refine ⟨(by decide : 15 < 2 ^ 4).trans_le (Nat.pow_le_pow_right Nat.zero_lt_two h4), ?_, ?_⟩
  · have hwidth3 : logWidth 3 n ≤ W :=
      (logWidth_mono (by decide : 3 ≤ 4) (Nat.le_refl n)).trans hwidth4
    simpa only [TwoClient.clientSizesWordBound, TwoClient.query_length_eq_card,
      TwoClient.answer_length_eq_card] using hc n hn hwidth3
  · exact padded_length_fits (hn₀.trans hn)
      ((logWidth_mono (le_max_right _ _) (Nat.le_refl n)).trans hW)

/-- Executing the full lengths code provides the frozen lengths predicate. The exact list is
stated as an input to account for the concrete scheme's coordinate encodings. -/
theorem lengthsWithin_fullLengthsProgram {n jStar : ℕ} {P : PreprocessedPIRScheme n 2}
    (hn : 2 ≤ n) (hj : jStar < firstTreeStage n)
    (hfit : ∀ W, logWidth (max 4 (storageStride jStar + 1)) n ≤ W →
      Fits W 15 ∧ Fits W (TwoClient.clientSizesWordBound n) ∧
      Fits W (2 ^ (storageStride jStar * truncationBlocks (firstTreeStage n) jStar)))
    (hclient : clientLengths P = clientLengths (TwoBuild.directScheme n))
    (hstore : ∀ b, P.dlen b = 2 ^ (storageStride jStar * truncationBlocks (firstTreeStage n) jStar)) :
    LengthsWithin (fullLengthsProgram jStar) (max 4 (storageStride jStar + 1)) P
      (100 * (TwoBuild.directScheme n).toPIRScheme.comm * lagrangeQueryCap (firstTreeStage n)) := by
  intro W hW
  obtain ⟨h15, hsize, hdlen⟩ := hfit W hW
  have hnFit : Fits W n :=
    hsize.of_le ((by omega : n ≤ 2 * n).trans (le_max_left _ _))
  have hInput : InputFits W [n] := by
    refine ⟨h15.of_le (by simp), ?_⟩
    intro a ha
    have heq : a = n := List.mem_singleton.mp ha
    simpa only [heq] using hnFit
  refine ⟨fun _ => hInput, ?_⟩
  intro _ w hw _
  subst w
  obtain ⟨y, ⟨t, ht, he⟩, hy, hout⟩ := fullLengthsCode_exec hn hj h15 hsize hdlen
  have hlist : outputList y.mem 8 = schemeLengths P := by
    rw [hout, schemeLengths, hclient, TwoClient.client_lengths_direct]
    simp [List.ofFn_succ, hstore]
  have hOutFit : Fits W (y.regs 12 + (outputList y.mem (y.regs 12)).length) := by
    rw [hy, hout]
    exact h15
  have hex := he.executesList 12 hOutFit
  rw [hy, hlist] at hex
  refine ⟨t + 1, hex, ?_⟩
  exact (show t + 1 ≤ TwoClient.stageSteps n + 9 *
    (lagrangeQueryCap (firstTreeStage n) + firstTreeStage n) + 54 by
      unfold TwoClient.clientSizesSteps at ht; omega).trans (TwoMain.client_sizes_steps_le hn)

end DesignPIR.Lib.TwoServers
