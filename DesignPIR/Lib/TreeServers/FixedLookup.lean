import CslibFrontier.Computability.WordRAM.BoundedExec
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-! A fixed finite lookup compiled into a binary decision tree. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM

private def fixedLookupAtCode {r : ℕ} (key scratch result : Fin r) (value : ℕ → ℕ) :
    ℕ → ℕ → Code Basis.standard r
  | 0, start => .op (.const result (value start))
  | depth + 1, start =>
    let middle := start + 2 ^ depth
    .seq (.op (.const scratch middle))
      (.branch (.lt key scratch)
        (fixedLookupAtCode key scratch result value depth start)
        (fixedLookupAtCode key scratch result value depth middle))

/-- A word can select one entry of a fixed table. The code contains the constants of
the table itself and requires neither setup time nor memory accesses. -/
def fixedLookupCode {r : ℕ} (key scratch result : Fin r) (value : ℕ → ℕ) (depth : ℕ) :
    Code Basis.standard r :=
  fixedLookupAtCode key scratch result value depth 0

private theorem fixedLookupAtCode_regOnly {r : ℕ} (key scratch result : Fin r)
    (value : ℕ → ℕ) (depth start : ℕ) :
    IsRegOnlyCode (fixedLookupAtCode key scratch result value depth start) := by
  induction depth generalizing start with
  | zero => exact trivial
  | succ depth ih => exact ⟨trivial, ih _, ih _⟩

/-- Fixed-table selection accesses no memory. -/
theorem fixedLookupCode_regOnly {r : ℕ} (key scratch result : Fin r)
    (value : ℕ → ℕ) (depth : ℕ) :
    IsRegOnlyCode (fixedLookupCode key scratch result value depth) :=
  fixedLookupAtCode_regOnly key scratch result value depth 0

private theorem fixedLookupAtCode_preserves {r : ℕ} {key scratch result reg : Fin r}
    (hs : scratch ≠ reg) (hr : result ≠ reg) (value : ℕ → ℕ) (depth start : ℕ) :
    (fixedLookupAtCode key scratch result value depth start).Preserves reg := by
  induction depth generalizing start with
  | zero => simpa [fixedLookupAtCode, Code.Preserves, Op.dest] using hr
  | succ depth ih =>
    refine ⟨?_, ih _, ih _⟩
    simpa [Code.Preserves, Op.dest] using hs

/-- The lookup writes only its result and comparison registers. -/
theorem fixedLookupCode_preserves {r : ℕ} {key scratch result reg : Fin r}
    (hs : scratch ≠ reg) (hr : result ≠ reg) (value : ℕ → ℕ) (depth : ℕ) :
    (fixedLookupCode key scratch result value depth).Preserves reg :=
  fixedLookupAtCode_preserves hs hr value depth 0

private theorem fixedLookupAtCode_execBounded {r W L : ℕ} {key scratch result : Fin r}
    (hks : key ≠ scratch) (value : ℕ → ℕ) (depth start : ℕ) {x : Data r} {i : ℕ}
    (hkey : x.regs key = i) (hstart : start ≤ i) (hend : i < start + 2 ^ depth)
    (hfit : Fits W (start + 2 ^ depth)) (hvalue : Fits W (value i)) :
    ∃ y, ExecBounded W L (fixedLookupAtCode key scratch result value depth start)
      x y (3 * depth + 1) ∧ y.regs result = value i ∧ y.mem = x.mem := by
  induction depth generalizing start x with
  | zero =>
    have h : i = start := by simp at hend; omega
    rw [h] at hvalue ⊢
    exact ⟨x.set result (value start), ExecBounded.const hvalue, by simp [Data.set], rfl⟩
  | succ depth ih =>
    let middle := start + 2 ^ depth
    let a := x.set scratch middle
    have he : start + 2 ^ (depth + 1) = middle + 2 ^ depth := by
      simp only [middle, pow_succ]
      omega
    rw [he] at hend hfit
    have ham : a.regs scratch = middle := by simp [a, Data.set]
    have hak : a.regs key = i := by simp [a, Data.set, hks, hkey]
    have ha : ExecBounded W L (.op (.const scratch middle) : Code Basis.standard r) x a 1 :=
      ExecBounded.const (hfit.of_le (by omega))
    by_cases hi : i < middle
    · have hc : (Cond.lt key scratch).Holds a := by simpa only [Cond.holds_lt, hak, ham] using hi
      obtain ⟨y, hy, hres, hm⟩ := ih start hak hstart hi (hfit.of_le (by omega))
      exact ⟨y, (ha.seq (hy.branch_pos hc)).mono (by omega), hres, hm⟩
    · have hc : ¬(Cond.lt key scratch).Holds a := by simpa only [Cond.holds_lt, hak, ham] using hi
      obtain ⟨y, hy, hres, hm⟩ := ih middle hak (by omega) hend hfit
      exact ⟨y, (ha.seq (hy.branch_neg hc)).mono (by omega), hres, hm⟩

/-- Select a precomputed value with a logarithmic number of comparisons. -/
theorem fixed_lookup_code_execBounded {r W L : ℕ} {key scratch result : Fin r}
    (hks : key ≠ scratch) (value : ℕ → ℕ) (depth : ℕ) {x : Data r} {i : ℕ}
    (hkey : x.regs key = i) (hi : i < 2 ^ depth)
    (hfit : Fits W (2 ^ depth)) (hvalue : Fits W (value i)) :
    ∃ y, ExecBounded W L (fixedLookupCode key scratch result value depth)
      x y (3 * depth + 1) ∧ y.regs result = value i ∧ y.mem = x.mem :=
  fixedLookupAtCode_execBounded hks value depth 0 hkey (Nat.zero_le _) (by simpa using hi)
    (by simpa using hfit) hvalue

end DesignPIR.Lib.TreeServers
