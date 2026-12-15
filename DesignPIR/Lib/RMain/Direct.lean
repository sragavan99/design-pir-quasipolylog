import DesignPIR.Lib.RAddr.TwoClientLengths
import DesignPIR.Lib.RAddr.TwoClientWidths
import DesignPIR.Lib.RTimingFacts.Two
import DesignPIR.Lib.TwoBuild.Properties
import DesignPIR.Lib.TwoMain.ClientSizesBounds
import DesignPIR.Lib.Legacy.Proofs.lem_block_summary
import DesignPIR.Lib.Legacy.Proofs.lem_tabulated_answer

/-! The fixed raw-storage two-server scheme and the lengths of its one stored string. -/

namespace DesignPIR.Lib.RMain

open Cslib.WordRAM DesignPIR.WordRAM RTimingFacts

/-- Use the ordered tower's composed answer on the database itself, for every cutoff. -/
noncomputable def commonDirectScheme (n : ℕ) : CommonPreprocessedPIRScheme n 2 :=
  commonTwoStorageScheme ⟨n, id, TwoBuild.directAnswer⟩

set_option maxHeartbeats 1200000 in
@[simp] theorem commonDirectScheme_toPreprocessedPIRScheme (n : ℕ) :
    (commonDirectScheme n).toPreprocessedPIRScheme = TwoBuild.directScheme n := by
  rw [commonDirectScheme, commonTwoStorageScheme_toPreprocessedPIRScheme]
  rfl

theorem commonDirectScheme_storesDatabase (n : ℕ) : (commonDirectScheme n).StoresDatabase :=
  ⟨rfl, fun _ => rfl⟩

theorem commonDirectScheme_hasSeed (n : ℕ) : (commonDirectScheme n).HasCanonicalLagrangeSeed := by
  refine ⟨rfl, fun i ω => ?_⟩
  funext j
  change TwoBuild.clientQuery i ω 0 j = ω j
  simp [TwoBuild.clientQuery]

theorem commonTwoScheme_toDirect (n jStar : ℕ) (hStar : 1 ≤ jStar) :
    (commonTwoScheme n jStar hStar).toPIRScheme = (commonDirectScheme n).toPIRScheme := by
  change (commonTwoScheme n jStar hStar).toPreprocessedPIRScheme.toPIRScheme =
    (commonDirectScheme n).toPreprocessedPIRScheme.toPIRScheme
  rw [commonTwoScheme_toPreprocessedPIRScheme, commonDirectScheme_toPreprocessedPIRScheme]
  exact TwoBuild.scheme_toPIRScheme Legacy.prop_truncation Legacy.lem_block_summary
    Legacy.lem_tabulated_answer n jStar hStar

/-- Append one stored length to the output starting at address 8. -/
private def appendCommonDirectLength : Code Basis.standard 16 :=
  .seq (.op (.const 0 1)) <|
  .seq (.op (.load 1 0)) <|
  .seq (.op (.const 0 14)) <|
  .seq (.op (.store 0 1)) <|
  .seq (.op (.const 0 8)) <|
  .seq (.op (.const 1 6)) <|
  .op (.store 0 1)

/-- Compute all lengths of the fixed common raw-storage scheme, from `n` alone. -/
def commonDirectLengthsProgram : Program Basis.standard 16 :=
  (Code.seq TwoClient.clientLengthsCode appendCommonDirectLength).program 0

private theorem appendCommonDirectLength_exec {W B n Q A : ℕ} {x : Data 16}
    (hfit : Fits W 14) (hB : 14 < B) (hn : x.mem 1 = n)
    (hclient : outputList x.mem 8 = [Q, Q, Q, A, A]) :
    ∃ y m, ExecBoundedExact W B appendCommonDirectLength x y m ∧ m ≤ 7 ∧
      y.regs 0 = 8 ∧ outputList y.mem 8 = [Q, Q, Q, A, A, n] := by
  have hconst (k : ℕ) (hk : k ≤ 14) : Fits W k := hfit.of_le hk
  let y := (((((x.set 0 1).set 1 (x.mem 1)).set 0 14).write 14 (x.mem 1)).set 0 8).set 1 6
  have hrun : ExecBounded W B appendCommonDirectLength x (y.write 8 6) 7 := by
    unfold appendCommonDirectLength
    have hload : (x.set (0 : Fin 16) 1).regs 0 < B := by simp [Data.set]; omega
    have hstore₁ : (((x.set (0 : Fin 16) 1).set 1 (x.mem 1)).set 0 14).regs 0 < B := by
      simpa [Data.set] using hB
    have hstore₂ : ((((((x.set (0 : Fin 16) 1).set 1 (x.mem 1)).set 0 14).write 14 (x.mem 1)).set 0 8).set 1 6).regs 0 < B := by
      simp [Data.set, Data.write]
      omega
    exact (ExecBounded.const (hconst 1 (by decide))).seq
      ((ExecBounded.load hload).seq
      ((ExecBounded.const hfit).seq
      ((ExecBounded.store hstore₁).seq
      ((ExecBounded.const (hconst 8 (by decide))).seq
      ((ExecBounded.const (hconst 6 (by decide))).seq
        (ExecBounded.store hstore₂))))))
  obtain ⟨m, hm, he⟩ := hrun
  obtain ⟨_, hold⟩ := outputList_eq_iff.1 hclient
  have h9 : x.mem 9 = Q := hold ⟨0, show 0 < 5 by decide⟩
  have h10 : x.mem 10 = Q := hold ⟨1, show 1 < 5 by decide⟩
  have h11 : x.mem 11 = Q := hold ⟨2, show 2 < 5 by decide⟩
  have h12 : x.mem 12 = A := hold ⟨3, show 3 < 5 by decide⟩
  have h13 : x.mem 13 = A := hold ⟨4, show 4 < 5 by decide⟩
  refine ⟨_, m, he, hm, by simp [y, Data.set, Data.write], ?_⟩
  apply outputList_eq_iff.2
  constructor
  · simp [y, Data.set, Data.write]
  · intro i
    fin_cases i <;> simp [y, Block.read, Data.set, Data.write, h9, h10, h11, h12, h13, hn]

set_option maxHeartbeats 1200000 in
/-- The raw-storage lengths routine has one linear address allowance for every size. -/
theorem commonDirectLengthsWithin :
    ∃ Kaddr : ℝ, ∀ n ≥ 2,
      let P := commonDirectScheme n
      LengthsWithinAddressBound commonDirectLengthsProgram P ⌊Kaddr * (n : ℝ)⌋₊
        ⌊100 * (P.toPIRScheme.comm : ℝ) * lagrangeQueryCap (firstTreeStage n)⌋₊ := by
  obtain ⟨Ksize, hSize⟩ := RAddr.exists_clientSizesWordBound_linear
  let K := max 16 Ksize
  refine ⟨(K : ℝ), fun n hn₂ => ?_⟩
  have hK := le_max_left 16 Ksize
  have hKSize := le_max_right 16 Ksize
  have hKn : K ≤ K * n := Nat.le_mul_of_pos_right K (by omega)
  have hB : 14 < K * n := by omega
  have hnSize : TwoClient.clientSizesWordBound n ≤ K * n :=
    (hSize n hn₂).trans (Nat.mul_le_mul_right n hKSize)
  have hBound : ⌊(K : ℝ) * (n : ℝ)⌋₊ = K * n := by
    rw [← Nat.cast_mul, Nat.floor_natCast]
  change RunsWithinAddressBound commonDirectLengthsProgram n _
    (fun _ (_ : Unit) => [n]) (fun _ _ => commonSchemeLengths (commonDirectScheme n)) _
  rw [hBound]
  apply RAddr.runsWithinAddressBound_of_execBounded 0
  · intro W hW _
    have h := RAddr.fits_of_address_admission hW (v := n) (by omega)
    change Fits W 1 ∧ _
    exact ⟨h.of_le (by omega), by simpa using h⟩
  · intro W hW _
    have hFit : Fits W 14 := RAddr.fits_of_address_admission hW (by omega)
    obtain ⟨x, m, hexec, hm, hOutput, _, hReg, hMem⟩ :=
      RAddr.client_lengths_code_execBounded (B := K * n) hn₂
        (RAddr.fits_of_address_admission hW (hnSize.trans_lt (by omega)))
        (hFit.of_le (show 13 ≤ 14 by decide)) (by omega)
    rw [hReg, TwoClient.client_lengths_direct] at hOutput
    obtain ⟨y, k, hAppend, hk, hRegY, hOutY⟩ :=
      appendCommonDirectLength_exec hFit hB hMem hOutput
    have hFinal : outputList y.mem 8 = commonSchemeLengths (commonDirectScheme n) := by
      rw [hOutY, commonSchemeLengths, commonDirectScheme_toPreprocessedPIRScheme,
        TwoClient.client_lengths_direct]
      rfl
    refine ⟨y, m + k, hexec.seq hAppend, ?_, ?_, ?_⟩
    · have hs := TwoMain.client_sizes_steps_le hn₂
      have hNat : m + k + 1 ≤ 100 * (TwoBuild.directScheme n).toPIRScheme.comm *
          lagrangeQueryCap (firstTreeStage n) := by
        dsimp only [TwoClient.clientLengthsSteps, TwoClient.clientSizesSteps] at hm
        omega
      change _ ≤ ⌊(100 : ℝ) * ((TwoBuild.directScheme n).toPIRScheme.comm : ℝ) *
        lagrangeQueryCap (firstTreeStage n)⌋₊
      simpa only [← Nat.cast_ofNat (R := ℝ) (n := 100), ← Nat.cast_mul, Nat.floor_natCast] using hNat
    · simpa only [hRegY] using hFinal
    · rw [hRegY, ← hFinal, hOutY]
      simpa only [List.length_cons, List.length_nil] using hB

end DesignPIR.Lib.RMain
