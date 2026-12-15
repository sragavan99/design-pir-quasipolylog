import DesignPIR.Lib.RAddr.Core
import DesignPIR.Lib.TwoClient.Lengths

/-! The uniform client lengths routine only reads address 1 and writes addresses 8–13. -/

namespace DesignPIR.Lib.RAddr

open Cslib.WordRAM DesignPIR.WordRAM TwoClient

private def clientLengthsRead : Code Basis.standard 16 :=
  .seq (.op (.const 12 1)) (.op (.load 0 12))

private def clientLengthsWrite : Code Basis.standard 16 :=
  .seq (.op (.const 12 8)) <|
  .seq (.op (.const 13 5)) <|
  .seq (.op (.store 12 13)) <|
  .seq (.op (.const 13 9)) <|
  .seq (.op (.store 13 10)) <|
  .seq (.op (.const 13 10)) <|
  .seq (.op (.store 13 10)) <|
  .seq (.op (.const 13 11)) <|
  .seq (.op (.store 13 10)) <|
  .seq (.op (.const 13 12)) <|
  .seq (.op (.store 13 11)) <|
  .seq (.op (.const 13 13)) (.op (.store 13 11))

private theorem client_lengths_write_execBounded {W B : ℕ} (x : Data 16)
    (hfit : Fits W 13) (hB : 13 < B) :
    ∃ y, ExecBounded W B clientLengthsWrite x y 13 := by
  have hc (a : ℕ) (ha : a ≤ 13) : Fits W a := hfit.of_le ha
  unfold clientLengthsWrite
  refine ⟨_, (ExecBounded.const (hc 8 (by decide))).seq
    ((ExecBounded.const (hc 5 (by decide))).seq
    ((ExecBounded.store ?_).seq
    ((ExecBounded.const (hc 9 (by decide))).seq
    ((ExecBounded.store ?_).seq
    ((ExecBounded.const (hc 10 (by decide))).seq
    ((ExecBounded.store ?_).seq
    ((ExecBounded.const (hc 11 (by decide))).seq
    ((ExecBounded.store ?_).seq
    ((ExecBounded.const (hc 12 (by decide))).seq
    ((ExecBounded.store ?_).seq
    ((ExecBounded.const hfit).seq (ExecBounded.store ?_))))))))))))⟩ <;>
    simp [Data.set] <;> omega

/-- The existing read, register arithmetic and fixed writes certify the original compiled
client-lengths routine. The returned list starts at address 8 and ends at 13. -/
theorem client_lengths_code_execBounded {W B n : ℕ} (hn : 2 ≤ n)
    (hfit : Fits W (clientSizesWordBound n)) (haddr : Fits W 13) (hB : 13 < B) :
    ∃ y m, ExecBoundedExact W B clientLengthsCode (.init [n]) y m ∧
      m + 1 ≤ clientLengthsSteps n + 1 ∧
      outputList y.mem (y.regs 12) = clientLengths (TwoBuild.directScheme n) ∧
      y.regs 12 + (clientLengths (TwoBuild.directScheme n)).length < B ∧
      y.regs 12 = 8 ∧ y.mem 1 = n := by
  obtain ⟨y, ⟨m, hm, he⟩, hout, hinput, hlist⟩ := client_lengths_code_exec hn hfit haddr
  let x : Data 16 := .init [n]
  let readAddr := x.set 12 1
  let readInput := readAddr.set 0 n
  have hread : ExecBounded W B clientLengthsRead x readInput 2 := by
    unfold clientLengthsRead
    have hload : readAddr.regs 12 < B := by
      change 1 < B
      omega
    exact (ExecBounded.const (haddr.of_le (by decide : 1 ≤ 13))).seq (ExecBounded.load hload)
  have hreadN : readInput.regs 0 = n := rfl
  obtain ⟨z, hz, _⟩ := client_sizes_code_exec readInput hn hreadN hfit
  have hsizes := ExecBounded.of_execWithin_regOnly (L := B) (by decide) hz
  obtain ⟨u, hu⟩ := client_lengths_write_execBounded z haddr hB
  have hBound : ExecBounded W B clientLengthsCode (.init [n]) u (clientLengthsSteps n) :=
    (hread.seq (hsizes.seq hu)).mono (by unfold clientLengthsSteps; omega)
  obtain ⟨k, hk, hExact⟩ := hBound
  have hEq := (he.unique hExact.toExec).1
  subst u
  exact ⟨y, k, hExact, by omega, by rwa [hout],
    by simpa [hout, client_lengths_direct] using hB, hout, hinput⟩

/-- The original client lengths program works with the unfolded address admission rule. -/
theorem client_lengths_program_runsWithinAddressBound {n B : ℕ} (hn : 2 ≤ n)
    (hB : 13 < B) (hsize : clientSizesWordBound n < n + B) :
    RunsWithinAddressBound clientLengthsProgram n B (fun _ (_ : Unit) => [n])
      (fun _ _ => clientLengths (TwoBuild.directScheme n)) (clientLengthsSteps n + 1) := by
  unfold clientLengthsProgram
  apply runsWithinAddressBound_of_execBounded 12
  · intro W hW _
    have h := fits_of_address_admission hW (v := n) (by omega)
    change Fits W 1 ∧ _
    exact ⟨h.of_le (by omega), by simpa using h⟩
  · intro W hW _
    obtain ⟨y, m, he, ht, hl, hb, _, _⟩ := client_lengths_code_execBounded hn
      (fits_of_address_admission hW hsize) (fits_of_address_admission hW (by omega)) hB
    exact ⟨y, m, he, ht, hl, hb⟩

end DesignPIR.Lib.RAddr
