import DesignPIR.Defs.WordRAM
import DesignPIR.Lib.TwoBuild.Client
import DesignPIR.Lib.TwoClient.Lengths
import DesignPIR.Lib.TwoMain.Bounds
import DesignPIR.Lib.TwoMain.ClientSizesBounds
import CslibFrontier.Computability.WordRAM.Structured

/-! Append the two raw database lengths to the two-server client lengths. -/

namespace DesignPIR.Lib.TreeMain

open Cslib.WordRAM DesignPIR.WordRAM

/-- The direct two-server scheme stores the input database at both servers. The client lengths
are already at address 8, and the input database length is still at address 1. -/
def appendDirectLengthsCode : Code Basis.standard 16 :=
  .seq (.op (.const 0 1)) <|
  .seq (.op (.load 1 0)) <|
  .seq (.op (.const 0 14)) <|
  .seq (.op (.store 0 1)) <|
  .seq (.op (.const 0 15)) <|
  .seq (.op (.store 0 1)) <|
  .seq (.op (.const 0 8)) <|
  .seq (.op (.const 1 7)) <|
  .op (.store 0 1)

/-- Extending the output by the two raw database lengths takes nine steps. -/
theorem appendDirectLengthsCode_exec {W n Q A : ℕ} {x : Data 16}
    (hfit : Fits W 15) (hn : x.mem 1 = n)
    (hclient : outputList x.mem 8 = [Q, Q, Q, A, A]) :
    ∃ y, Exec W appendDirectLengthsCode x y 9 ∧ y.regs 0 = 8 ∧
      outputList y.mem 8 = [Q, Q, Q, A, A, n, n] := by
  have hconst (m : ℕ) (hm : m ≤ 15) : Fits W m := hm.trans_lt hfit
  have hrun := Exec.seq (B := Basis.standard) (Exec.const (d := (0 : Fin 16)) (hconst 1 (by decide)) (x := x)) <|
    Exec.seq (Exec.load (d := 1) (a := 0)) <|
    Exec.seq (Exec.const (d := 0) (hconst 14 (by decide))) <|
    Exec.seq (Exec.store (a := 0) (s := 1)) <|
    Exec.seq (Exec.const (d := 0) hfit) <|
    Exec.seq (Exec.store (a := 0) (s := 1)) <|
    Exec.seq (Exec.const (d := 0) (hconst 8 (by decide))) <|
    Exec.seq (Exec.const (d := 1) (hconst 7 (by decide))) <|
    Exec.store (a := 0) (s := 1)
  obtain ⟨_, hold⟩ := outputList_eq_iff.1 hclient
  have h9 : x.mem 9 = Q := hold ⟨0, by exact (show 0 < 5 by decide)⟩
  have h10 : x.mem 10 = Q := hold ⟨1, by exact (show 1 < 5 by decide)⟩
  have h11 : x.mem 11 = Q := hold ⟨2, by exact (show 2 < 5 by decide)⟩
  have h12 : x.mem 12 = A := hold ⟨3, by exact (show 3 < 5 by decide)⟩
  have h13 : x.mem 13 = A := hold ⟨4, by exact (show 4 < 5 by decide)⟩
  refine ⟨_, hrun, by simp [Data.set, Data.write], ?_⟩
  apply outputList_eq_iff.2
  constructor
  · simp [Data.set, Data.write]
  · intro i
    fin_cases i <;> simp [Block.read, Data.set, Data.write, hn, h9, h10, h11, h12, h13]

/-- Run the two-server client lengths routine, then append the stored lengths for raw storage. -/
def directLengthsCode (clientCode : Code Basis.standard 16) : Code Basis.standard 16 :=
  .seq clientCode appendDirectLengthsCode

/-- A client lengths routine using the fixed output layout gives full lengths for the direct
scheme, with nine steps for the append and one for the final halt. -/
theorem directLengthsWithin_of_client_code (clientCode : Code Basis.standard 16) {n k T : ℕ}
    (hn : 4 ≤ n) (hk : 2 ≤ k)
    (hclient : ∀ W, logWidth k n ≤ W →
      ∃ (x : Data 16) (m : ℕ), Exec W clientCode (.init [n]) x m ∧ m ≤ T ∧
        x.mem 1 = n ∧ outputList x.mem 8 = clientLengths (TwoBuild.directScheme n)) :
    LengthsWithin ((directLengthsCode clientCode).program 0) k (TwoBuild.directScheme n)
      (T + 10) := by
  intro W hW
  have hfit₁₅ : Fits W 15 := (show Fits (logWidth 2 4) 15 by decide).mono
    ((logWidth_mono hk hn).trans hW)
  have hfit : InputFits W [n] := by
    have hfitN : Fits W n := (fits_of_lt_pow (k := 1) (n := n) (v := n)
      (by simp)).mono ((logWidth_mono (by omega : 1 ≤ k) le_rfl).trans hW)
    exact ⟨(show Fits W 1 from (show 1 ≤ n by omega).trans_lt hfitN), by simpa⟩
  refine ⟨fun _ => hfit, fun _ W' heq _ => ?_⟩
  subst W'
  obtain ⟨x, m, hrun, hm, hmem, hout⟩ := hclient W hW
  have hout' : outputList x.mem 8 =
      [Fintype.card (TwoBuild.QueryCoord (firstTreeStage n)),
        Fintype.card (TwoBuild.QueryCoord (firstTreeStage n)),
        Fintype.card (TwoBuild.QueryCoord (firstTreeStage n)),
        Fintype.card (TwoBuild.AnswerCoord (firstTreeStage n)),
        Fintype.card (TwoBuild.AnswerCoord (firstTreeStage n))] := by
    simpa only [clientLengths, TwoBuild.directScheme, List.ofFn_succ, List.ofFn_zero,
      List.nil_append, List.cons_append] using hout
  obtain ⟨y, happend, hreg, hresult⟩ := appendDirectLengthsCode_exec hfit₁₅ hmem hout'
  have hout' : outputList y.mem (y.regs 0) = schemeLengths (TwoBuild.directScheme n) := by
    rw [hreg]
    simpa only [schemeLengths, clientLengths, TwoBuild.directScheme, List.ofFn_succ,
      List.ofFn_zero, List.nil_append, List.cons_append] using hresult
  have hf : Fits W (y.regs 0 + (outputList y.mem (y.regs 0)).length) := by
    rw [hreg, hresult]
    exact hfit₁₅
  have he := (Exec.seq hrun happend).executesList 0 hf
  exact ⟨m + 10, hout' ▸ he, Nat.add_le_add_right hm 10⟩

/-- The direct lengths routine is uniform in the database size and the server's exponent. -/
def directLengthsProgram : Program Basis.standard 16 :=
  (directLengthsCode TwoClient.clientLengthsCode).program 0

/-- The fixed full lengths program costs at most one hundred times the communication times
the tower's query cap, at width constant three. -/
theorem eventually_directLengthsWithin :
    ∃ n₀ : ℕ, 4 ≤ n₀ ∧ ∀ n ≥ n₀,
      let P := TwoBuild.directScheme n
      LengthsWithin directLengthsProgram 3 P
        ⌊100 * (P.toPIRScheme.comm : ℝ) * lagrangeQueryCap (firstTreeStage n)⌋₊ := by
  obtain ⟨N, _, hwidth⟩ := TwoMain.eventually_client_sizes_fits
  refine ⟨max N 4, le_max_right _ _, fun n hn => ?_⟩
  have hn₄ : 4 ≤ n := le_of_max_le_right hn
  have hn₂ : 2 ≤ n := by omega
  have hN : N ≤ n := le_of_max_le_left hn
  have hrun := directLengthsWithin_of_client_code TwoClient.clientLengthsCode (T := TwoClient.clientLengthsSteps n)
    hn₄ (show 2 ≤ 3 by decide) (fun W hW => by
      have hfit : Fits W (TwoClient.clientSizesWordBound n) := by
        simpa only [TwoClient.clientSizesWordBound, TwoClient.query_length_eq_card,
          TwoClient.answer_length_eq_card] using hwidth n hN hW
      have hfit₁₃ : Fits W 13 := (show Fits (logWidth 3 4) 13 by decide).mono
        ((logWidth_mono le_rfl hn₄).trans hW)
      obtain ⟨y, ⟨m, hm, he⟩, -, hi, ho⟩ := TwoClient.client_lengths_code_exec hn₂ hfit hfit₁₃
      exact ⟨y, m, he, hm, hi, ho⟩)
  apply TwoMain.runsWithin_mono hrun le_rfl
  have hsteps := TwoMain.client_sizes_steps_le hn₂
  have hnum : TwoClient.clientLengthsSteps n + 10 ≤
      100 * (TwoBuild.directScheme n).toPIRScheme.comm * lagrangeQueryCap (firstTreeStage n) := by
    dsimp only [TwoClient.clientLengthsSteps, TwoClient.clientSizesSteps] at *
    omega
  simpa only [← Nat.cast_ofNat (R := ℝ) (n := 100), ← Nat.cast_mul, Nat.floor_natCast] using hnum

end DesignPIR.Lib.TreeMain
