import DesignPIR.Defs.Probes

/-!
# Doubly-efficient PIR in the probe models
-/

namespace DesignPIR.Statements

/-- `thm:depir-two`. For every `0 < ε ≤ 1` there is a storage exponent bounded by
`2^{O(log₂³(2/ε))}` and, for every sufficiently large `n`, a correct and private preprocessed
two-server scheme. The communication at each server is `2^{O((log₂ log₂ n)³)}` with an absolute
constant. Each server stores `O_ε(n^α)` bits and uses `O_ε(n^ε)` probes and XOR gates. -/
def thm_depir_two_probes : Prop :=
  ∃ Cα Ccomm : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ (α Kstorage Kanswer : ℝ) (n₀ : ℕ),
      α ≤ (2 : ℝ) ^ (Cα * Real.logb 2 (2 / ε) ^ 3) ∧ 2 ≤ n₀ ∧
      ∀ n ≥ n₀, ∃ P : PreprocessedPIRScheme n 2,
        P.DepirTwoConclusion α ε Ccomm Kstorage Kanswer

/-- `thm:depir-t`. For `t ≥ 1` and `ε > 0`, every sufficiently large `n` has a correct,
`t`-private preprocessed scheme with `t + 1` servers. With `r = ⌈log₂(t + 1)⌉`, total
communication is `2^{O_{t,ε}((log₂ log₂ n)^{2r+1})}`, storage is `O_{t,ε}(n^α)`, and
each server uses `O_{t,ε}(n^ε)` probes and XOR gates. The exponent `α` depends on `t` and `ε`. -/
def thm_depir_t_probes : Prop :=
  ∀ t : ℕ, 1 ≤ t → ∀ ε : ℝ, 0 < ε →
    ∃ (α Ccomm Kstorage Kanswer : ℝ) (n₀ : ℕ), 2 ≤ n₀ ∧
      ∀ n ≥ n₀, ∃ P : PreprocessedPIRScheme n (t + 1),
        P.DepirTConclusion α ε Ccomm Kstorage Kanswer

/-- `thm:intro-depir`. For every `0 < ε ≤ 1` there is a storage exponent bounded by
`2^{O(log₂³(2/ε))}` and, for every sufficiently large `n`, a correct and private preprocessed
two-server scheme with `O_ε(n^α)` bits of storage at each server and total communication
`2^{O((log₂ log₂ n)³)}` with an absolute constant. -/
def thm_intro_depir_probes : Prop :=
  ∃ Cα Ccomm : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ (α Kstorage : ℝ) (n₀ : ℕ),
      α ≤ (2 : ℝ) ^ (Cα * Real.logb 2 (2 / ε) ^ 3) ∧ 2 ≤ n₀ ∧
      ∀ n ≥ n₀, ∃ P : PreprocessedPIRScheme n 2,
        P.IntroDepirConclusion α Ccomm Kstorage

/-- `cor:probe-only`. For `t ≥ 1`, `ε > 0` and every `n ≥ 2`, there is a correct, `t`-private
scheme with `t + 1` servers that only read from their preprocessed strings. The probe count at
each server and the total communication are `O_{t,ε}(n^ε)`, and storage is `O_{t,ε}(n^α)` with
`α` depending on `t` and `ε`. -/
def cor_probe_only : Prop :=
  ∀ t : ℕ, 1 ≤ t → ∀ ε : ℝ, 0 < ε →
    ∃ α Kstorage Kprobes Kcomm : ℝ, ∀ n : ℕ, 2 ≤ n → ∃ P : PreprocessedPIRScheme n (t + 1),
      P.toPIRScheme.Correct (pirTask n) ∧ P.toPIRScheme.TPrivate t ∧
      (P.toPIRScheme.comm : ℝ) ≤ Kcomm * (n : ℝ) ^ ε ∧
      ∀ b : Fin (t + 1),
        (P.dlen b : ℝ) ≤ Kstorage * (n : ℝ) ^ α ∧
        (P.alen b : ℝ) ≤ Kprobes * (n : ℝ) ^ ε ∧
        ReadsOnly (P.prep b) (P.toPIRScheme.answer b)

end DesignPIR.Statements
