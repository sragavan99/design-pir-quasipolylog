import DesignPIR.Defs.Codes
import DesignPIR.Defs.MultiServer
import DesignPIR.Defs.RowPoly
import DesignPIR.Defs.Tasks
import DesignPIR.Defs.TPrivate
import DesignPIR.Defs.TwoStepRecursion

/-!
# Compilers, codes and distributed point functions

From “Codes, distributed point functions and CDS” in the paper.
-/

namespace DesignPIR.Statements

open Finset

/-- `lem:doubling-compile`. A correct, private two-server PIR scheme with linear
reconstruction gives a correct, private four-server scheme with XOR reconstruction. The
two servers above `b` receive the original query and the independent mask for `b`,
translated by `e` times its reconstruction vector. Each answers with the inner product
of the supplied mask and the original answer. Linearity of answers is preserved. With
equal answer lengths and a common reconstruction vector in each state, one shared mask
independent of the original seed suffices. -/
def lem_doubling_compile : Prop :=
  ∀ (n : ℕ) (P : PIRScheme n 2), 2 ≤ n → P.Correct (pirTask n) → P.TPrivate 1 →
    (P.LinearReconstruction →
      ∃ (Q : PIRScheme n 4) (party : Fin 2 × F2 ≃ Fin 4)
        (c : P.State → (b : Fin 2) → Bits (P.alen b))
        (hQ : ∀ b e, Q.qlen (party (b, e)) = P.qlen b + P.alen b)
        (seed : Q.Seed ≃ P.Seed × ((b : Fin 2) → Bits (P.alen b))),
        Q.Correct (pirTask n) ∧ Q.TPrivate 1 ∧ Q.XorReconstruction ∧
        (P.LinearAnswers → Q.LinearAnswers) ∧
        (∀ st x, P.reconstruct st x = ∑ b, dotProduct (c st b) (x b)) ∧
        (∀ i ω b e,
          let (st, q) := P.query i (seed ω).1
          (Q.query i ω).2 (party (b, e)) ∘ Fin.cast (hQ b e).symm =
            Fin.append (q b) ((seed ω).2 b + e • c st b)) ∧
        ∀ b e (db : Bits n) (qu : Bits (P.qlen b)) (mask : Bits (P.alen b)),
          (∑ j, Q.answer (party (b, e)) db (Fin.append qu mask ∘ Fin.cast (hQ b e)) j) =
            dotProduct mask (P.answer b db qu)) ∧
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
the given combined query and answer lengths. Server `b` receives the queries for `b` and
`b + 1`, then the mask for `b` translated by its reconstruction vector and the mask for
`b + 1`. The masks are uniform and independent of each other and the original seed. The
answer sums the two inner products with the corresponding original answers. Linearity of
answers is preserved. -/
def lem_cyclic_compile : Prop :=
  ∀ (n : ℕ) (P : PIRScheme n 3), 2 ≤ n → P.Correct (pirTask n) → P.TPrivate 2 →
    P.LinearReconstruction →
    ∃ (Q : PIRScheme n 3) (c : P.State → (b : Fin 3) → Bits (P.alen b))
      (hQ : ∀ b : Fin 3, Q.qlen b = P.qlen b + P.qlen (b + 1) + P.alen b + P.alen (b + 1))
      (seed : Q.Seed ≃ P.Seed × ((b : Fin 3) → Bits (P.alen b))),
      Q.Correct (pirTask n) ∧ Q.TPrivate 1 ∧ Q.XorReconstruction ∧
      (P.LinearAnswers → Q.LinearAnswers) ∧
      (∀ st x, P.reconstruct st x = ∑ b, dotProduct (c st b) (x b)) ∧
      (∀ i ω b,
        let (st, q) := P.query i (seed ω).1
        (Q.query i ω).2 b ∘ Fin.cast (hQ b).symm =
          Fin.append (Fin.append (Fin.append (q b) (q (b + 1))) (c st b + (seed ω).2 b))
            ((seed ω).2 (b + 1))) ∧
      ∀ b (db : Bits n) (qu : Bits (P.qlen b)) (qu' : Bits (P.qlen (b + 1)))
        (mask : Bits (P.alen b)) (mask' : Bits (P.alen (b + 1))),
        (∑ j, Q.answer b db
          (Fin.append (Fin.append (Fin.append qu qu') mask) mask' ∘ Fin.cast (hQ b)) j) =
          dotProduct mask (P.answer b db qu) + dotProduct mask' (P.answer (b + 1) db qu')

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

open Classical in
/-- `cor:4ldc-2step`. Answer recursion uses a stage design at the least adequate stage and
then the seed design on its answer cap. Each query consists of two tables on `𝒫_k`, the subsets
of `[w]` of size at most `k = 64 (j + 1)`, so it has `M = 2 |𝒫_k|` bits, and
`M ≤ 2^{K (log log n)²}`. With the servers labelled by `b ∈ F₂²`, server `b` receives two
uniform tables, the `r`-th translated by `b_r · μ(i)` for the monomial table `μ(i)` of the
target's record, and returns the constant obtained by the two answer steps. The code uses the
same answer map and query distribution, with affine two-plane queries. The binary DPF uses the
same query shifts scaled by the point value and evaluates the common answer on a unit
database. -/
def cor_4ldc_2step : Prop :=
  ∃ (K : ℝ) (n₀ : ℕ), 0 < K ∧ ∀ (n : ℕ) (hn : n₀ + 2 ≤ n),
    let w := Nat.clog 2 n
    let j := firstTreeStage n
    let width := 2 ^ (j + 1) - 1
    let k := 64 * (j + 1)
    let M := 2 * Fintype.card (BoundedSubset w k)
    (M : ℝ) ≤ (2 : ℝ) ^ (K * loglog n ^ 2) ∧
    ∃ (G : MLPoly (Fin width)) (record : Fin n ↪ Bits w)
      (place₁ : (a : BoundedSubset w width) → a.val ↪ Fin width)
      (place₂ : (a : BoundedSubset w k) → a.val ↪ Fin k)
      (P : PIRScheme n 4) (answer : Bits n → Bits M → F2)
      (server : Fin 4 ≃ Bits 2) (seed : P.Seed ≃ (Fin 2 → RecursionTable w k))
      (coord : Fin M ≃ Fin 2 × BoundedSubset w k) (hQ : ∀ b, P.qlen b = M),
      IsStageDesign j G ∧
      P.Correct (pirTask n) ∧ P.TPrivate 1 ∧ P.LinearAnswers ∧ P.XorReconstruction ∧
      P.HasCommonBitAnswer M answer ∧ P.UniformQueries ∧
      (∀ i ω b h, (P.query i ω).2 b (Fin.cast (hQ b).symm h) =
        seed ω (coord h).1 (coord h).2 + server b (coord h).1 * monomialTable (record i) (coord h).2) ∧
      (∀ db q, answer db q = twoStepRecursionAnswer record G place₁ place₂ db
        (fun r a => q (coord.symm (r, a)))) ∧
      (∃ (C : Bits n →ₗ[F2] (Bits M → F2))
        (d : XorDecoder C 4 (by omega) (by decide) inferInstance),
        (∀ db q, C db q = answer db q) ∧ d.Exact ∧ d.PerfectlySmooth ∧
        (∀ i ν, d.dist i ν = ((univ.filter fun ω =>
          (fun b => (P.query i ω).2 b ∘ Fin.cast (hQ b).symm) = ν).card : ENNReal) /
            Fintype.card P.Seed) ∧
        ∀ i, ∃ V : Submodule F2 (Bits M), Module.finrank F2 V = 2 ∧
          ∀ ν ∈ (d.dist i).support, ∃ u : Bits M, Set.range ν = {v | v - u ∈ V}) ∧
      ∃ (D : DPF n 4 F2 (by omega) (by decide))
        (dpfSeed : D.Seed ≃ (Fin 2 → RecursionTable w k))
        (key : (b : Fin 4) → D.keys b ≃ Bits M),
        D.Correct ∧ D.PerfectlySecure ∧
        (∀ b x, x.val = List.ofFn (key b x)) ∧
        (∀ i g ω b h, key b (D.gen i g ω b) h = dpfSeed ω (coord h).1 (coord h).2 +
          g * (server b (coord h).1 * monomialTable (record i) (coord h).2)) ∧
        ∀ b x z, D.eval b x z = answer (Pi.single z 1) (key b x)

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

end DesignPIR.Statements
