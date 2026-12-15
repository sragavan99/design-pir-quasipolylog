import DesignPIR.Defs.Tower
import DesignPIR.Defs.WordRAM

/-!
# Doubly-efficient PIR with running times
-/

/-!
Earlier forms of some statements, kept with their proofs so that later proofs can reuse
them. The current statements are in `DesignPIR/Statements/`.
-/

namespace DesignPIR.Legacy.Statements

open Cslib.WordRAM DesignPIR.WordRAM

/-- `thm:depir-two`. The same correct, private two-server scheme meets the communication,
storage, probe and XOR-gate bounds and the word-RAM bounds for the client, servers and
preprocessing. The communication and client time have absolute exponent constants, and the
client runs at every word length of at least `kC (⌊log₂ n⌋ + 1)`, with `kC` absolute as well
(the client programs may depend on `ε`). For each `ε`, the
programs, the servers' word-length constant `k` and the remaining bounds are fixed for all
sufficiently large databases. The scheme's lengths are computed within the client time bound,
at word-length constant `k`. -/
def thm_depir_two : Prop :=
  ∃ (Cα Ccomm Cclient : ℝ) (kC : ℕ), ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ (α Kstorage Kanswer Kserver Kprep : ℝ) (rQ rR rS rP rL : ℕ)
      (pQ : Program Basis.standard rQ) (pR : Program Basis.standard rR)
      (pS : Program Basis.standard rS) (pP : Program Basis.standard rP)
      (pL : Program Basis.standard rL) (k n₀ : ℕ),
      α ≤ (2 : ℝ) ^ (Cα * Real.logb 2 (2 / ε) ^ 3) ∧ 2 ≤ n₀ ∧
      ∀ n ≥ n₀, ∃ P : PreprocessedPIRScheme n 2,
        let clientTime := ⌊(2 : ℝ) ^ (Cclient * loglog n ^ 3)⌋₊
        P.DepirTwoConclusion α ε Ccomm Kstorage Kanswer ∧
        ClientQueryWithin pQ kC P clientTime ∧
        ClientReconstructWithin pR kC P clientTime ∧
        ServerWithin pS k P ⌊Kserver * (n : ℝ) ^ ε⌋₊ ∧
        PrepWithin pP k P ⌊Kprep * (n : ℝ) ^ α * Real.logb 2 n⌋₊ ∧
        LengthsWithin pL k P clientTime

/-- `thm:depir-t`. For fixed `t ≥ 1` and `ε > 0`, the programs and bounds apply to the same
correct, perfectly `t`-private scheme with `t + 1` servers at each sufficiently large `n`.
With `r = ⌈log₂(t + 1)⌉`, the client and the lengths program each run in
`2^{O_{t,ε}((log₂ log₂ n)^{2r+1})}` steps. Server and preprocessing times are per server. The
client has its own word-length constant `kC`; the servers, the preprocessing and the lengths
program share `k`. -/
def thm_depir_t : Prop :=
  ∀ t : ℕ, 1 ≤ t → ∀ ε : ℝ, 0 < ε →
    ∃ (α Ccomm Kstorage Kanswer Cclient Kserver Kprep : ℝ) (rQ rR rS rP rL : ℕ)
      (pQ : Program Basis.standard rQ) (pR : Program Basis.standard rR)
      (pS : Program Basis.standard rS) (pP : Program Basis.standard rP)
      (pL : Program Basis.standard rL) (k kC n₀ : ℕ), 2 ≤ n₀ ∧
      ∀ n ≥ n₀, ∃ P : PreprocessedPIRScheme n (t + 1),
        let depth := Nat.clog 2 (t + 1)
        let clientTime := ⌊(2 : ℝ) ^ (Cclient * loglog n ^ (2 * depth + 1))⌋₊
        P.DepirTConclusion α ε Ccomm Kstorage Kanswer ∧
        ClientQueryWithin pQ kC P clientTime ∧
        ClientReconstructWithin pR kC P clientTime ∧
        ServerWithin pS k P ⌊Kserver * (n : ℝ) ^ ε⌋₊ ∧
        PrepWithin pP k P ⌊Kprep * (n : ℝ) ^ α * Real.logb 2 n⌋₊ ∧
        LengthsWithin pL k P clientTime

/-- `thm:intro-depir`. A correct, private two-server scheme with the introductory theorem's
total communication and storage bounds also meets its word-RAM bounds. The exponent constants
for communication and client time are absolute, and so is the client's word-length constant
`kC`. The servers, the preprocessing and the lengths program share `k`. The lengths program has
the client time bound. -/
def thm_intro_depir : Prop :=
  ∃ (Cα Ccomm Cclient : ℝ) (kC : ℕ), ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ (α Kstorage Kserver Kprep : ℝ) (rQ rR rS rP rL : ℕ)
      (pQ : Program Basis.standard rQ) (pR : Program Basis.standard rR)
      (pS : Program Basis.standard rS) (pP : Program Basis.standard rP)
      (pL : Program Basis.standard rL) (k n₀ : ℕ),
      α ≤ (2 : ℝ) ^ (Cα * Real.logb 2 (2 / ε) ^ 3) ∧ 2 ≤ n₀ ∧
      ∀ n ≥ n₀, ∃ P : PreprocessedPIRScheme n 2,
        let clientTime := ⌊(2 : ℝ) ^ (Cclient * loglog n ^ 3)⌋₊
        P.IntroDepirConclusion α Ccomm Kstorage ∧
        ClientQueryWithin pQ kC P clientTime ∧
        ClientReconstructWithin pR kC P clientTime ∧
        ServerWithin pS k P ⌊Kserver * (n : ℝ) ^ ε⌋₊ ∧
        PrepWithin pP k P ⌊Kprep * (n : ℝ) ^ α * Real.logb 2 n⌋₊ ∧
        LengthsWithin pL k P clientTime

/-- `cor:depir-no-prep`. For two servers the scheme family and the client and lengths programs
are fixed before `ε`. The stored string is the database itself, and the queries and answers
are those of the scheme of `H_J`. For `t + 1` servers the scheme of `thm:depir-t` also admits
a server program that takes the database directly and computes the same answer; there, as in
`thm:depir-t`, the client has its own word-length constant `kC`. Each direct server uses time
`O(n^{1+ε})` and addresses `O(n)`, with constants allowed to depend on the fixed parameters of
that server. -/
def cor_depir_no_prep : Prop :=
  (∃ (Ccomm Cclient : ℝ) (rQ rR rL : ℕ)
      (pQ : Program Basis.standard rQ) (pR : Program Basis.standard rR)
      (pL : Program Basis.standard rL) (k n₀ : ℕ) (F : (n : ℕ) → PreprocessedPIRScheme n 2),
      2 ≤ n₀ ∧
      (∀ n, ∃ hlen : ∀ b, (F n).dlen b = n,
        ∀ b x, (F n).prep b x = x ∘ Fin.cast (hlen b)) ∧
      (∀ n ≥ n₀,
        let P := F n
        let clientTime := ⌊(2 : ℝ) ^ (Cclient * loglog n ^ 3)⌋₊
        IsLagrangePIRScheme (firstTreeStage n) P.toPIRScheme ∧
        P.toPIRScheme.Correct (pirTask n) ∧ P.toPIRScheme.TPrivate 1 ∧
        (∀ b : Fin 2, ((P.qlen b + P.alen b : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Ccomm * loglog n ^ 3)) ∧
        ClientQueryWithin pQ k P clientTime ∧
        ClientReconstructWithin pR k P clientTime ∧
        LengthsWithin pL k P clientTime) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ (Kserver Kaddr : ℝ) (rS : ℕ) (pS : Program Basis.standard rS) (kS n₁ : ℕ),
          n₀ ≤ n₁ ∧ ∀ n ≥ n₁,
            ServerFromDBWithin pS kS (F n) ⌊Kserver * (n : ℝ) ^ (1 + ε)⌋₊ ⌊Kaddr * n⌋₊) ∧
  (∀ t : ℕ, 1 ≤ t → ∀ ε : ℝ, 0 < ε →
    ∃ (α Ccomm Kstorage Kanswer Cclient Kserver Kprep Kdirect Kaddr : ℝ) (rQ rR rS rP rL rD : ℕ)
      (pQ : Program Basis.standard rQ) (pR : Program Basis.standard rR)
      (pS : Program Basis.standard rS) (pP : Program Basis.standard rP)
      (pL : Program Basis.standard rL) (pD : Program Basis.standard rD) (k kC n₀ : ℕ),
      2 ≤ n₀ ∧
      ∀ n ≥ n₀, ∃ P : PreprocessedPIRScheme n (t + 1),
        let depth := Nat.clog 2 (t + 1)
        let clientTime := ⌊(2 : ℝ) ^ (Cclient * loglog n ^ (2 * depth + 1))⌋₊
        P.DepirTConclusion α ε Ccomm Kstorage Kanswer ∧
        ClientQueryWithin pQ kC P clientTime ∧
        ClientReconstructWithin pR kC P clientTime ∧
        ServerWithin pS k P ⌊Kserver * (n : ℝ) ^ ε⌋₊ ∧
        PrepWithin pP k P ⌊Kprep * (n : ℝ) ^ α * Real.logb 2 n⌋₊ ∧
        LengthsWithin pL k P clientTime ∧
        ServerFromDBWithin pD k P ⌊Kdirect * (n : ℝ) ^ (1 + ε)⌋₊ ⌊Kaddr * n⌋₊)

end DesignPIR.Legacy.Statements
