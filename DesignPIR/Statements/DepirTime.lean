import DesignPIR.Defs.AddressBoundedRAM
import DesignPIR.Defs.TimingConstruction

/-!
# Doubly-efficient PIR with running times
-/

namespace DesignPIR.Statements

open Cslib.WordRAM DesignPIR.WordRAM

/-- `thm:depir-two`. The scheme with the conventions of “Running times” meets the
communication, common storage, probe and XOR-gate bounds. A single program computes `DB'`.
The communication and client time exponent constants and the polynomial client address
allowance are independent of `ε`. For each `ε` the programs and the other bounds apply for
all sufficiently large `n`. The lengths program has the client time allowance and the same
address allowance as the preprocessing and servers. -/
def thm_depir_two : Prop :=
  ∃ (Cα Ccomm Cclient KclientAddr : ℝ) (clientAddrDegree : ℕ),
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ (α Kstorage Kanswer Kserver Kprep KstoredAddr : ℝ) (rQ rR rS rP rL : ℕ)
        (pQ : Program Basis.standard rQ) (pR : Program Basis.standard rR)
        (pS : Program Basis.standard rS) (pP : Program Basis.standard rP)
        (pL : Program Basis.standard rL) (n₀ : ℕ),
        α ≤ (2 : ℝ) ^ (Cα * Real.logb 2 (2 / ε) ^ 3) ∧ 2 ≤ n₀ ∧
        ∀ n ≥ n₀, ∃ P : CommonPreprocessedPIRScheme n 2,
          let clientTime := ⌊(2 : ℝ) ^ (Cclient * loglog n ^ 3)⌋₊
          let clientAddr := clientAddressBound P.toPIRScheme.comm KclientAddr clientAddrDegree
          let storedAddr := storedAddressBound n P.dlen KstoredAddr
          P.DepirTwoConclusion α ε Ccomm Kstorage Kanswer ∧
          P.FollowsCanonicalTwo ε ∧
          ClientQueryWithinAddressBound pQ P clientAddr clientTime ∧
          ClientReconstructWithinAddressBound pR P clientAddr clientTime ∧
          ServerWithinAddressBound pS P storedAddr ⌊Kserver * (n : ℝ) ^ ε⌋₊ ∧
          PrepWithinAddressBound pP P storedAddr ⌊Kprep * (P.dlen : ℝ) * Real.logb 2 n⌋₊ ∧
          LengthsWithinAddressBound pL P storedAddr clientTime

/-- `thm:depir-t`. For fixed `t ≥ 1` and `ε > 0`, the programs and bounds apply to the
same correct, perfectly `t`-private scheme at each sufficiently large `n`. At `t = 1`
the construction is that of `thm:depir-two` at `min 1 ε`. For `t ≥ 2` each server probes its
own block of the common string, the ordered concatenation of the leaves' tables. The client
and lengths time bounds use `r = ⌈log₂(t + 1)⌉`. -/
def thm_depir_t : Prop :=
  ∀ t : ℕ, 1 ≤ t → ∀ ε : ℝ, 0 < ε →
    ∃ (α Ccomm Kstorage Kanswer Cclient Kserver Kprep KclientAddr KstoredAddr : ℝ)
      (clientAddrDegree rQ rR rS rP rL : ℕ)
      (pQ : Program Basis.standard rQ) (pR : Program Basis.standard rR)
      (pS : Program Basis.standard rS) (pP : Program Basis.standard rP)
      (pL : Program Basis.standard rL) (n₀ : ℕ), 2 ≤ n₀ ∧
      ∀ n ≥ n₀, ∃ P : CommonPreprocessedPIRScheme n (t + 1),
        let depth := Nat.clog 2 (t + 1)
        let clientTime := ⌊(2 : ℝ) ^ (Cclient * loglog n ^ (2 * depth + 1))⌋₊
        let clientAddr := clientAddressBound P.toPIRScheme.comm KclientAddr clientAddrDegree
        let storedAddr := storedAddressBound n P.dlen KstoredAddr
        P.DepirTConclusion α ε Ccomm Kstorage Kanswer ∧
        (∀ ht : t = 1, CommonPreprocessedPIRScheme.FollowsCanonicalTwo (ht ▸ P) (min 1 ε)) ∧
        (2 ≤ t → ∃ L : LeafTableLayout n (t + 1),
          P.FollowsCanonicalTree L ε ∧ P.LeafProbeBounds L ε Kanswer) ∧
        ClientQueryWithinAddressBound pQ P clientAddr clientTime ∧
        ClientReconstructWithinAddressBound pR P clientAddr clientTime ∧
        ServerWithinAddressBound pS P storedAddr ⌊Kserver * (n : ℝ) ^ ε⌋₊ ∧
        PrepWithinAddressBound pP P storedAddr ⌊Kprep * (P.dlen : ℝ) * Real.logb 2 n⌋₊ ∧
        LengthsWithinAddressBound pL P storedAddr clientTime

/-- `thm:intro-depir`. The two-server scheme with the conventions of “Running times”
meets the introductory theorem's total communication, storage and time bounds. The exponent
constants for communication and client time and the polynomial client address allowance are
independent of `ε`. The lengths program has the client time allowance and the same address
allowance as the servers and preprocessing. -/
def thm_intro_depir : Prop :=
  ∃ (Cα Ccomm Cclient KclientAddr : ℝ) (clientAddrDegree : ℕ),
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ (α Kstorage Kserver Kprep KstoredAddr : ℝ) (rQ rR rS rP rL : ℕ)
        (pQ : Program Basis.standard rQ) (pR : Program Basis.standard rR)
        (pS : Program Basis.standard rS) (pP : Program Basis.standard rP)
        (pL : Program Basis.standard rL) (n₀ : ℕ),
        α ≤ (2 : ℝ) ^ (Cα * Real.logb 2 (2 / ε) ^ 3) ∧ 2 ≤ n₀ ∧
        ∀ n ≥ n₀, ∃ P : CommonPreprocessedPIRScheme n 2,
          let clientTime := ⌊(2 : ℝ) ^ (Cclient * loglog n ^ 3)⌋₊
          let clientAddr := clientAddressBound P.toPIRScheme.comm KclientAddr clientAddrDegree
          let storedAddr := storedAddressBound n P.dlen KstoredAddr
          P.IntroDepirConclusion α Ccomm Kstorage ∧
          P.FollowsCanonicalTwo ε ∧
          ClientQueryWithinAddressBound pQ P clientAddr clientTime ∧
          ClientReconstructWithinAddressBound pR P clientAddr clientTime ∧
          ServerWithinAddressBound pS P storedAddr ⌊Kserver * (n : ℝ) ^ ε⌋₊ ∧
          PrepWithinAddressBound pP P storedAddr ⌊Kprep * (P.dlen : ℝ) * Real.logb 2 n⌋₊ ∧
          LengthsWithinAddressBound pL P storedAddr clientTime

/-- `cor:depir-no-prep`. The two-server family uses the queries and composed answers of
`H_J` with the conventions of “Running times”. The family, client and lengths programs and
client constants are fixed before `ε`. The stored input is `DB` itself. The client and all
direct server programs use the same sufficiently large range of `n`. For `t + 1` servers
there is also a server program that receives `DB` and returns the same answers as the scheme
of `thm:depir-t` with its fixed conventions. In both claims the direct server uses time
`O(n^{1+ε})` and addresses `O(n)`. -/
def cor_depir_no_prep : Prop :=
  (∃ (Ccomm Cclient KclientAddr KlengthsAddr : ℝ) (clientAddrDegree rQ rR rL : ℕ)
      (pQ : Program Basis.standard rQ) (pR : Program Basis.standard rR)
      (pL : Program Basis.standard rL) (n₀ : ℕ) (F : (n : ℕ) → CommonPreprocessedPIRScheme n 2),
      2 ≤ n₀ ∧ (∀ n, (F n).StoresDatabase) ∧
      (∀ n ≥ n₀,
        let P := F n
        let clientTime := ⌊(2 : ℝ) ^ (Cclient * loglog n ^ 3)⌋₊
        let clientAddr := clientAddressBound P.toPIRScheme.comm KclientAddr clientAddrDegree
        IsCanonicalLagrangePIRScheme (firstTreeStage n) P.toPIRScheme ∧
        P.HasCanonicalLagrangeSeed ∧
        P.toPIRScheme.Correct (pirTask n) ∧ P.toPIRScheme.TPrivate 1 ∧
        (∀ b : Fin 2, ((P.qlen b + P.alen b : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Ccomm * loglog n ^ 3)) ∧
        ClientQueryWithinAddressBound pQ P clientAddr clientTime ∧
        ClientReconstructWithinAddressBound pR P clientAddr clientTime ∧
        LengthsWithinAddressBound pL P ⌊KlengthsAddr * (n : ℝ)⌋₊ clientTime) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ (Kserver Kaddr : ℝ) (rS : ℕ) (pS : Program Basis.standard rS),
          ∀ n ≥ n₀,
            ServerFromDBWithinAddressBound pS (F n) ⌊Kaddr * (n : ℝ)⌋₊
              ⌊Kserver * (n : ℝ) ^ (1 + ε)⌋₊) ∧
  (∀ t : ℕ, 1 ≤ t → ∀ ε : ℝ, 0 < ε →
    ∃ (α Ccomm Kstorage Kanswer Cclient Kserver Kprep KclientAddr KstoredAddr Kdirect Kaddr : ℝ)
      (clientAddrDegree rQ rR rS rP rL rD : ℕ)
      (pQ : Program Basis.standard rQ) (pR : Program Basis.standard rR)
      (pS : Program Basis.standard rS) (pP : Program Basis.standard rP)
      (pL : Program Basis.standard rL) (pD : Program Basis.standard rD) (n₀ : ℕ), 2 ≤ n₀ ∧
      ∀ n ≥ n₀, ∃ P : CommonPreprocessedPIRScheme n (t + 1),
        let depth := Nat.clog 2 (t + 1)
        let clientTime := ⌊(2 : ℝ) ^ (Cclient * loglog n ^ (2 * depth + 1))⌋₊
        let clientAddr := clientAddressBound P.toPIRScheme.comm KclientAddr clientAddrDegree
        let storedAddr := storedAddressBound n P.dlen KstoredAddr
        P.DepirTConclusion α ε Ccomm Kstorage Kanswer ∧
        (∀ ht : t = 1, CommonPreprocessedPIRScheme.FollowsCanonicalTwo (ht ▸ P) (min 1 ε)) ∧
        (2 ≤ t → ∃ L : LeafTableLayout n (t + 1),
          P.FollowsCanonicalTree L ε ∧ P.LeafProbeBounds L ε Kanswer) ∧
        ClientQueryWithinAddressBound pQ P clientAddr clientTime ∧
        ClientReconstructWithinAddressBound pR P clientAddr clientTime ∧
        ServerWithinAddressBound pS P storedAddr ⌊Kserver * (n : ℝ) ^ ε⌋₊ ∧
        PrepWithinAddressBound pP P storedAddr ⌊Kprep * (P.dlen : ℝ) * Real.logb 2 n⌋₊ ∧
        LengthsWithinAddressBound pL P storedAddr clientTime ∧
        ServerFromDBWithinAddressBound pD P ⌊Kaddr * (n : ℝ)⌋₊
          ⌊Kdirect * (n : ℝ) ^ (1 + ε)⌋₊)

end DesignPIR.Statements
