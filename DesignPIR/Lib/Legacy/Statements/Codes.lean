import DesignPIR.Defs.Codes
import DesignPIR.Defs.MultiServer
import DesignPIR.Defs.RowPoly
import DesignPIR.Defs.Tasks

/-!
# Compilers, codes and distributed point functions

From “Codes, distributed point functions and CDS” in the paper.
-/

/-!
Earlier forms of some statements, kept with their proofs so that later proofs can reuse
them. The current statements are in `DesignPIR/Statements/`.
-/

namespace DesignPIR.Legacy.Statements

open Finset

/-- `lem:doubling-compile`. A correct, private two-server PIR scheme with linear
reconstruction gives a correct, private four-server scheme with XOR reconstruction. The
two servers above `b` receive `|qu_b| + |ans_b|` bits each. Linearity of answers is
preserved. With equal answer lengths and a common reconstruction vector in each state,
the query algorithm can use one shared mask independent of the original seed. The new
answer algorithm pairs the mask from its query with the original server's answer. -/
def lem_doubling_compile : Prop :=
  ∀ (n : ℕ) (P : PIRScheme n 2), 2 ≤ n → P.Correct (pirTask n) → P.TPrivate 1 →
    (P.LinearReconstruction →
      ∃ (Q : PIRScheme n 4) (party : Fin 2 × F2 ≃ Fin 4),
        Q.Correct (pirTask n) ∧ Q.TPrivate 1 ∧ Q.XorReconstruction ∧
        (P.LinearAnswers → Q.LinearAnswers) ∧
        ∀ b e, Q.qlen (party (b, e)) = P.qlen b + P.alen b) ∧
    ∀ (A : ℕ) (hA : ∀ b, P.alen b = A) (c : P.State → Bits A),
      (∀ (st : P.State) (x : (b : Fin 2) → Bits (P.alen b)),
        P.reconstruct st x = ∑ b, ∑ j, c st (Fin.cast (hA b) j) * x b j) →
      ∃ (Q : PIRScheme n 4) (party : Fin 2 × F2 ≃ Fin 4)
        (hQ : ∀ b e, Q.qlen (party (b, e)) = P.qlen b + A)
        (seed : Q.Seed ≃ P.Seed × Bits A),
        Q.Correct (pirTask n) ∧ Q.TPrivate 1 ∧ Q.XorReconstruction ∧
        (P.LinearAnswers → Q.LinearAnswers) ∧
        (∀ i ω b e,
          let (st, q) := P.query i (seed ω).1
          (Q.query i ω).2 (party (b, e)) ∘ Fin.cast (hQ b e).symm =
            Fin.append (q b) ((seed ω).2 + e • c st)) ∧
        ∀ b e (db : Bits n) (qu : Bits (P.qlen b)) (mask : Bits A),
          (∑ j, Q.answer (party (b, e)) db (Fin.append qu mask ∘ Fin.cast (hQ b e)) j) =
            ∑ j : Fin A, mask j * P.answer b db qu (Fin.cast (hA b).symm j)

/-- `lem:cyclic-compile`. A correct, `2`-private three-server PIR scheme with linear
reconstruction gives a correct, private three-server scheme with XOR reconstruction and
the given combined query and answer lengths. Its seed type is in bijection with pairs of an
original seed and three masks, one of each server's answer length; nothing more about how the
seed produces the queries is stated. Linearity of answers is preserved. -/
def lem_cyclic_compile : Prop :=
  ∀ (n : ℕ) (P : PIRScheme n 3), 2 ≤ n → P.Correct (pirTask n) → P.TPrivate 2 →
    P.LinearReconstruction →
    ∃ Q : PIRScheme n 3, Q.Correct (pirTask n) ∧ Q.TPrivate 1 ∧ Q.XorReconstruction ∧
      Nonempty (Q.Seed ≃ P.Seed × ((b : Fin 3) → Bits (P.alen b))) ∧
      (P.LinearAnswers → Q.LinearAnswers) ∧
      ∀ b : Fin 3, Q.qlen b = P.qlen b + P.qlen (b + 1) + P.alen b + P.alen (b + 1)

open Classical in
/-- `lem:smooth-code-compile`. A correct, private, linear PIR scheme with XOR
reconstruction gives an exact smooth linear code of length `sK`. If its queries are
uniform on the `M`-bit strings and the servers use a common answer algorithm, that
algorithm gives the code indexed by those strings, and the decoder reads the queries
drawn by the scheme. -/
def lem_smooth_code_compile : Prop :=
  ∀ (n s : ℕ) (P : PIRScheme n s) (hn : 2 ≤ n) (hs : 1 ≤ s), P.Correct (pirTask n) →
    P.TPrivate 1 → P.LinearAnswers → P.XorReconstruction →
    let hn' : 1 ≤ n := le_trans (by decide) hn
    (∃ (C : Bits n →ₗ[F2] Bits (s * Fintype.card P.Seed))
      (d : XorDecoder C s hn' hs (Fin.pos_iff_nonempty.mp (Nat.mul_pos hs Fintype.card_pos))),
      d.Exact ∧ d.PerfectlySmooth) ∧
    ∀ (M : ℕ) (answer : Bits n → Bits M → F2),
      P.HasCommonBitAnswer M answer → P.UniformQueries →
      IsLinearMap F2 answer ∧
      ∃ (hQ : ∀ b, P.qlen b = M) (d : XorDecoder answer s hn' hs inferInstance),
        d.Exact ∧ d.PerfectlySmooth ∧
        ∀ (i : Fin n) (ν : Fin s → Bits M),
          d.dist i ν =
            ((univ.filter fun ω =>
              (fun b => (P.query i ω).2 b ∘ Fin.cast (hQ b).symm) = ν).card : ENNReal) /
              Fintype.card P.Seed

/-- `cor:4ldc-doubling`. For all sufficiently large `n` there are an `M` with
`M ≤ 2^(K (log₂ log₂ n)²)` and a four-server scheme with XOR reconstruction, one common answer
algorithm and uniformly distributed `M`-bit queries. There is a linear code indexed by the
`2^M` strings of length `M` with an exact, perfectly smooth decoder. For each target its four
positions form a coset of a fixed two-dimensional subspace. -/
def cor_4ldc_doubling : Prop :=
  ∃ (K : ℝ) (n₀ : ℕ), 0 < K ∧ ∀ (n : ℕ) (hn : n₀ + 2 ≤ n), ∃ M : ℕ,
    (M : ℝ) ≤ (2 : ℝ) ^ (K * loglog n ^ 2) ∧
    (∃ (P : PIRScheme n 4) (answer : Bits n → Bits M → F2),
      P.Correct (pirTask n) ∧ P.TPrivate 1 ∧ P.LinearAnswers ∧ P.XorReconstruction ∧
        P.HasCommonBitAnswer M answer ∧ P.UniformQueries) ∧
    ∃ (C : Bits n →ₗ[F2] (Bits M → F2)) (d : XorDecoder C 4 (by omega) (by decide) inferInstance),
      d.Exact ∧ d.PerfectlySmooth ∧
      ∀ i, ∃ V : Submodule F2 (Bits M), Module.finrank F2 V = 2 ∧
        ∀ ν ∈ (d.dist i).support, ∃ u : Bits M, Set.range ν = {v | v - u ∈ V}

/-- `cor:4dpf`. For sufficiently large `n` one can choose `Q, A` with
`Q + A = 2^{O((log log n)²)}`. For every positive output dimension `ℓ` there is a
correct and perfectly secure four-party DPF with keys of `Q + ℓ A` bits. -/
def cor_4dpf : Prop :=
  ∃ (K : ℝ) (n₀ : ℕ), 0 < K ∧ ∀ (n : ℕ) (hn : n₀ + 2 ≤ n), ∃ Q A : ℕ,
    ((Q + A : ℕ) : ℝ) ≤ (2 : ℝ) ^ (K * loglog n ^ 2) ∧
    ∀ ℓ : ℕ, 1 ≤ ℓ → ∃ D : DPF n 4 (Bits ℓ) (by omega) (by decide),
      D.Correct ∧ D.PerfectlySecure ∧
      ∀ b i g ω, (D.gen i g ω b).val.length = Q + ℓ * A

/-- `cor:4ldc-2step`. The four-server scheme and the four-query code with affine
two-plane queries exist with the stated bound on `M`. There is also a correct,
perfectly secure four-party DPF over `F₂` with keys of that same length. -/
def cor_4ldc_2step : Prop :=
  ∃ (K : ℝ) (n₀ : ℕ), 0 < K ∧ ∀ (n : ℕ) (hn : n₀ + 2 ≤ n), ∃ M : ℕ,
    (M : ℝ) ≤ (2 : ℝ) ^ (K * loglog n ^ 2) ∧
    (∃ (P : PIRScheme n 4) (answer : Bits n → Bits M → F2),
      P.Correct (pirTask n) ∧ P.TPrivate 1 ∧ P.LinearAnswers ∧ P.XorReconstruction ∧
        P.HasCommonBitAnswer M answer ∧ P.UniformQueries) ∧
    (∃ (C : Bits n →ₗ[F2] (Bits M → F2)) (d : XorDecoder C 4 (by omega) (by decide) inferInstance),
      d.Exact ∧ d.PerfectlySmooth ∧
      ∀ i, ∃ V : Submodule F2 (Bits M), Module.finrank F2 V = 2 ∧
        ∀ ν ∈ (d.dist i).support, ∃ u : Bits M, Set.range ν = {v | v - u ∈ V}) ∧
    ∃ D : DPF n 4 F2 (by omega) (by decide), D.Correct ∧ D.PerfectlySecure ∧
      ∀ b i g ω, (D.gen i g ω b).val.length = M

/-- `cor:3ldc`. There is a linear binary code with an exact, perfectly smooth
three-query XOR decoder and `log N = 2^{O((log log n)³)}`. -/
def cor_3ldc : Prop :=
  ∃ (K : ℝ) (n₀ : ℕ), 0 < K ∧ ∀ (n : ℕ) (hn : n₀ + 2 ≤ n), ∃ (N : ℕ) (hN : 1 ≤ N),
    Real.logb 2 N ≤ (2 : ℝ) ^ (K * loglog n ^ 3) ∧
    ∃ (C : Bits n →ₗ[F2] Bits N)
      (d : XorDecoder C 3 (by omega) (by decide) (Fin.pos_iff_nonempty.mp hN)),
      d.Exact ∧ d.PerfectlySmooth

/-- `cor:3dpf`. There is a correct and perfectly secure three-party DPF with keys
of at most `ℓ · 2^{O((log log n)³)}` bits for positive output dimension `ℓ`.
The bound is uniform in `ℓ`. -/
def cor_3dpf : Prop :=
  ∃ (K : ℝ) (n₀ : ℕ), 0 < K ∧ ∀ (n : ℕ) (hn : n₀ + 2 ≤ n), ∀ ℓ : ℕ, 1 ≤ ℓ →
    ∃ D : DPF n 3 (Bits ℓ) (by omega) (by decide), D.Correct ∧ D.PerfectlySecure ∧
      (D.keySize : ℝ) ≤ ℓ * (2 : ℝ) ^ (K * loglog n ^ 3)

/-- `cor:many-party-dpf`. The three tradeoffs for perfectly secure DPFs over `F₂`
bound party count and individual key length in (a) and (c), and party count and total
key length in (b). The constant in (a)'s key bound can depend on `c`. -/
def cor_many_party_dpf : Prop :=
  (∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ ∀ c : ℕ, 4 ≤ c →
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (hn : n₀ + 2 ≤ n), ∃ (s : ℕ) (hs : 1 ≤ s),
      ∃ D : DPF n s F2 (by omega) hs, D.Correct ∧ D.PerfectlySecure ∧
        (s : ℝ) ≤ C * (Real.logb 2 n) ^ (1 / (c : ℝ)) ∧
        (D.keySize : ℝ) ≤ K * (Real.logb 2 n) ^ (17 * c - 36 : ℕ) * loglog n) ∧
  (∃ (K : ℝ) (n₀ : ℕ), 0 < K ∧ ∀ (n : ℕ) (hn : n₀ + 2 ≤ n),
    ∀ R₀ : ℕ, 8 ≤ R₀ → R₀ ≤ binaryRecursionStart n →
      ∃ (s : ℕ) (hs : 1 ≤ s), s ≤ 2 ^ R₀ ∧
        ∃ D : DPF n s F2 (by omega) hs, D.Correct ∧ D.PerfectlySecure ∧
          ∀ i g ω, ((∑ b, (D.gen i g ω b).val.length : ℕ) : ℝ) ≤
            (2 : ℝ) ^ (K * loglog n ^ 2 / (R₀ : ℝ))) ∧
  (∃ (C K : ℝ) (n₀ : ℕ), 0 < C ∧ 0 < K ∧ ∀ (n : ℕ) (hn : n₀ + 2 ≤ n),
    ∃ (s : ℕ) (hs : 1 ≤ s), ∃ D : DPF n s F2 (by omega) hs, D.Correct ∧ D.PerfectlySecure ∧
      (s : ℝ) ≤ C * loglog n ∧
      (D.keySize : ℝ) ≤ K * (Real.logb 2 n) ^ 2 * loglog n)

/-- `cor:loglog-query-code`. There is a linear binary code with an exact, perfectly
smooth `s`-query XOR decoder, where `s = O(log log n)` and
`log N = O((log n)² log log n)`. -/
def cor_loglog_query_code : Prop :=
  ∃ (C K : ℝ) (n₀ : ℕ), 0 < C ∧ 0 < K ∧ ∀ (n : ℕ) (hn : n₀ + 2 ≤ n),
    ∃ (s N : ℕ) (hs : 1 ≤ s) (hN : 1 ≤ N), (s : ℝ) ≤ C * loglog n ∧
      Real.logb 2 N ≤ K * (Real.logb 2 n) ^ 2 * loglog n ∧
      ∃ (code : Bits n →ₗ[F2] Bits N)
        (d : XorDecoder code s (by omega) hs (Fin.pos_iff_nonempty.mp hN)),
        d.Exact ∧ d.PerfectlySmooth

end DesignPIR.Legacy.Statements
