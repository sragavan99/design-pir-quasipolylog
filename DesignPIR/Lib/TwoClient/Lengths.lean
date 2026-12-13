import DesignPIR.Lib.TwoClient.Sizes

/-! The client lengths returned as a fixed five-word list. -/

namespace DesignPIR.Lib.TwoClient

open Cslib.WordRAM DesignPIR.WordRAM

private def readDatabaseLengthCode : Code Basis.standard 16 :=
  .seq (.op (.const 12 1)) (.op (.load 0 12))

private def writeClientLengthsCode : Code Basis.standard 16 :=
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

/-- The client lengths routine returns through register 12. The list header is at address 8. -/
def clientLengthsCode : Code Basis.standard 16 :=
  .seq readDatabaseLengthCode (.seq clientSizesCode writeClientLengthsCode)

/-- The compiled client lengths program, uniform in the storage cutoff. -/
def clientLengthsProgram : Program Basis.standard 16 := clientLengthsCode.program 12

/-- The cost of preparing the five lengths, excluding the final halt. -/
def clientLengthsSteps (n : ℕ) : ℕ := clientSizesSteps n + 15

private theorem write_client_lengths_code_exec {W Q A : ℕ} (x : Data 16)
    (hfit : Fits W 13) (hQ : x.regs 10 = Q) (hA : x.regs 11 = A) :
    ∃ y, Exec W writeClientLengthsCode x y 13 ∧ y.regs 12 = 8 ∧
      y.mem 1 = x.mem 1 ∧ outputList y.mem 8 = [Q, Q, Q, A, A] := by
  have hf (i : ℕ) (hi : i ≤ 13) : Fits W i := hi.trans_lt hfit
  have h5 := hf 5 (by decide)
  have h8 := hf 8 (by decide)
  have h9 := hf 9 (by decide)
  have h10 := hf 10 (by decide)
  have h11 := hf 11 (by decide)
  have h12 := hf 12 (by decide)
  unfold writeClientLengthsCode
  wram_exec [h5, h8, h9, h10, h11, h12, hfit]
  wram_simp [hQ, hA, outputList_eq_iff]
  norm_num [Data.write_mem, Function.update_apply, Block.HoldsList]
  intro i
  fin_cases i <;> norm_num [Block.read, Function.update_apply]

/-- The structured routine computes the lengths of the direct scheme and preserves the input
length, so a caller can append its own two storage lengths separately. -/
theorem client_lengths_code_exec {W n : ℕ} (hn : 2 ≤ n)
    (hfit : Fits W (clientSizesWordBound n)) (haddr : Fits W 13) :
    ∃ y, ExecWithin W clientLengthsCode (.init [n]) y (clientLengthsSteps n) ∧
      y.regs 12 = 8 ∧ y.mem 1 = n ∧ outputList y.mem 8 = clientLengths (TwoBuild.directScheme n) := by
  let x : Data 16 := .init [n]
  let x1 := x.set 12 1
  let x2 := x1.set 0 n
  have hx : x.mem 1 = n := rfl
  have h1 : Exec (B := Basis.standard) W (.op (.const 12 1)) x x1 1 :=
    Exec.const ((show 1 ≤ 13 by decide).trans_lt haddr)
  have h2 : Exec (B := Basis.standard) W (.op (.load 0 12)) x1 x2 1 := by
    have hh : x1.mem (x1.regs 12) = n := by simp [x1, Data.set, hx]
    simpa only [x2, hh] using (Exec.load (B := Basis.standard) (x := x1) (d := 0) (a := 12) (w := W))
  have hinit : x2.regs 0 = n := by simp [x2, Data.set]
  obtain ⟨x3, h3, hmem, _, _, _, hQ, hA⟩ := client_sizes_code_exec x2 hn hinit hfit
  obtain ⟨x4, h4, hout, hinput, hlist⟩ := write_client_lengths_code_exec x3 haddr hQ hA
  refine ⟨x4, ?_, hout, ?_, ?_⟩
  · exact ((h1.seq h2).within.seq (h3.seq h4.within)).mono (by unfold clientLengthsSteps; omega)
  · rw [hinput, hmem]
    exact hx
  · rwa [client_lengths_direct]

/-- The client lengths program satisfies the frozen time predicate whenever the size and list
addresses fit every admitted word width. -/
theorem client_lengths_within_of_fits {n k : ℕ} (hn : 2 ≤ n)
    (hfit : ∀ W, logWidth k n ≤ W → Fits W (clientSizesWordBound n) ∧ Fits W 13) :
    ClientLengthsWithin clientLengthsProgram k (TwoBuild.directScheme n) (clientLengthsSteps n + 1) := by
  unfold ClientLengthsWithin clientLengthsProgram
  refine RamKit.runs_within_of_exec ?_ ?_
  · intro W hW a
    have hh := (hfit W hW).1
    have hnfit : Fits W n := (show n ≤ 2 * n by omega).trans_lt ((le_max_left _ _).trans_lt hh)
    change Fits W 1 ∧ ∀ v ∈ [n], Fits W v
    exact ⟨(show 1 ≤ n by omega).trans_lt hnfit, by simpa only [List.mem_singleton] using
      (fun v (hv : v = n) => hv ▸ hnfit)⟩
  · intro W hW a
    have hh := hfit W hW
    obtain ⟨y, hy, hout, _, hl⟩ := client_lengths_code_exec hn hh.1 hh.2
    obtain ⟨hhdr, hlist⟩ := outputList_eq_iff.1 hl
    refine ⟨y, hy, ?_, ?_, ?_⟩
    · simpa only [hout] using hhdr
    · simpa only [hout] using hlist
    · simpa only [hout, client_lengths_direct, List.length_cons, List.length_nil] using hh.2

end DesignPIR.Lib.TwoClient
