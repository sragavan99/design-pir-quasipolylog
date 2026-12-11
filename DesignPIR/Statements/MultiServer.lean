import DesignPIR.Defs.MultiServer
import DesignPIR.Defs.RowPoly

/-! # Statements of “More servers” -/

namespace DesignPIR.Statements

open Finset

open Classical in
/-- `lem:one-step-deg`. For a design with query cap `k` and answer cap `T`, the polynomial
`g_Y` has degree at most `T` and its coefficients are linear in those of `g`. The two tables
`Y` and `Y + μ(x)` give the sum `g(x)` at `x`. Consequently, all stages obtained from the
zero-extended database by recursion with fixed designs and tables have coefficients linear
in the database. The input coefficient vector is indexed by subsets of size at most `w'`.
In the iteration, each stage uses the coefficients of the preceding cube polynomial. -/
def lem_one_step_deg : Prop :=
  ∀ w : ℕ, 1 ≤ w →
    (∀ (w' k T : ℕ) (F : MLPoly (Fin w')), 1 ≤ w' → 1 ≤ k →
      IsDesign F → F.HasQueryCap k → F.HasAnswerCap T →
      ∀ (place : (a : BoundedSubset w w') → a.val ↪ Fin w') (Y : RecursionTable w k),
        IsLinearMap F2 (fun c : RecursionTable w w' =>
          fun a : Finset (Fin w) => cubeCoeff (answerRecursionStep F place Y c) a) ∧
        ∀ c : RecursionTable w w',
          cubeDeg (answerRecursionStep F place Y c) ≤ (T : WithBot ℕ) ∧
          ∀ x : Bits w,
            answerRecursionStep F place Y c x +
              answerRecursionStep F place (Y + monomialTable x) c x =
              ∑ a, c a * cubeMono a.val x) ∧
    (∀ (n R : ℕ), 2 ≤ n → ∀ (record : Fin n ↪ Bits w) (width k : Fin R → ℕ)
      (F : (j : Fin R) → MLPoly (Fin (width j)))
      (place : (j : Fin R) → (a : BoundedSubset w (width j)) → a.val ↪ Fin (width j))
      (Y : (j : Fin R) → RecursionTable w (k j)),
      (∀ j, 1 ≤ width j ∧ 1 ≤ k j ∧ IsDesign (F j) ∧ (F j).HasQueryCap (k j)) →
      ∀ g : Fin (R + 1) → Bits n → Bits w → F2,
        (∀ db x, g 0 db x = ∑ i : Fin n, if record i = x then db i else 0) →
        (∀ (j : Fin R) (db : Bits n),
          cubeDeg (g j.castSucc db) ≤ (width j : WithBot ℕ) ∧
          g j.succ db = answerRecursionStep (F j) (place j) (Y j)
            (fun a => cubeCoeff (g j.castSucc db) a.val)) →
        ∀ j, IsLinearMap F2 (fun db : Bits n =>
          fun a : Finset (Fin w) => cubeCoeff (g j db) a))

/-- `prop:binary-recursion`. A chain of designs of common query cap `k` takes degree `w`
to degree zero in `R` levels. It yields a correct, private and linear `2^R`-server PIR scheme
with XOR reconstruction and a common one-bit answer algorithm. The seed is a uniform tuple
of `R` tables. At level `ℓ`, server `b` receives `Y_ℓ + b_ℓ μ(i)` as part of its uniform
`R |𝒫_k|`-bit query. -/
def prop_binary_recursion : Prop :=
  ∀ w k R : ℕ, 1 ≤ w → 1 ≤ k → 1 ≤ R →
    ∀ T : Fin (R + 1) → ℕ, T 0 = w → T (Fin.last R) = 0 →
      (∀ j : Fin R, ∃ w' : ℕ, T j.castSucc ≤ w' ∧ ∃ F : MLPoly (Fin w'),
        IsDesign F ∧ F.HasQueryCap k ∧ F.HasAnswerCap (T j.succ)) →
      ∀ n : ℕ, 2 ≤ n → n ≤ 2 ^ w → ∃ P : PIRScheme n (2 ^ R),
        P.Correct (pirTask n) ∧ P.TPrivate 1 ∧ P.LinearAnswers ∧ P.XorReconstruction ∧
        P.UniformQueries ∧
        let M := R * Fintype.card (BoundedSubset w k)
        M ≤ R * (w + 1) ^ k ∧
        ∃ answer : Bits n → Bits M → F2, P.HasCommonBitAnswer M answer ∧
          ∃ (record : Fin n ↪ Bits w) (server : Fin (2 ^ R) ≃ Bits R)
            (seed : P.Seed ≃ (Fin R → RecursionTable w k))
            (coord : Fin M ≃ Fin R × BoundedSubset w k) (hQ : ∀ b, P.qlen b = M),
            ∀ (i : Fin n) (ω : P.Seed) (b : Fin (2 ^ R)) (j : Fin M),
              (P.query i ω).2 b (Fin.cast (hQ b).symm j) =
                seed ω (coord j).1 (coord j).2 +
                  server b (coord j).1 * monomialTable (record i) (coord j).2

/-- `lem:Eh-designs`. For `c, x ≥ 4`, there is a design on `2^x - 1` positions with
query cap `17c - 36` and answer cap `T` satisfying `T + 1 ≤ 3x + 25 + 2^(x-c-1)`.
The exponent `x - c - 1` is signed. -/
def lem_Eh_designs : Prop :=
  ∀ c x : ℕ, 4 ≤ c → 4 ≤ x → ∃ (F : MLPoly (Fin (2 ^ x - 1))) (T : ℕ),
    IsDesign F ∧ F.HasQueryCap (17 * c - 36) ∧ F.HasAnswerCap T ∧
    (T : ℝ) + 1 ≤ 3 * (x : ℝ) + 25 + (2 : ℝ) ^ ((x : ℤ) - c - 1)

/-- `lem:chain-x0`. For `c ≥ 4` and `x₀ ≥ 1`, there is a strictly decreasing chain from
`x₀` to zero in `1 ≤ R ≤ x₀/c + 4` steps. Step `ℓ` has a design on at least
`2^{x_{ℓ-1}} - 1` positions with query cap `17c - 36` and answer cap `2^{x_ℓ} - 1`. -/
def lem_chain_x0 : Prop :=
  ∀ c x₀ : ℕ, 4 ≤ c → 1 ≤ x₀ → ∃ R : ℕ, 1 ≤ R ∧ (R : ℝ) ≤ (x₀ : ℝ) / c + 4 ∧
    ∃ x : Fin (R + 1) → ℕ, x 0 = x₀ ∧ x (Fin.last R) = 0 ∧ StrictAnti x ∧
      ∀ j : Fin R, ∃ w' : ℕ, 2 ^ x j.castSucc - 1 ≤ w' ∧ ∃ F : MLPoly (Fin w'),
        IsDesign F ∧ F.HasQueryCap (17 * c - 36) ∧ F.HasAnswerCap (2 ^ x j.succ - 1)

/-- `thm:s-servers`. For `n ≥ 2` and `c ≥ 4`, the starting exponent satisfies
`log₂ log₂ n < x₀ ≤ log₂ log₂ n + 2`. There is a correct, private and linear `2^R`-server
scheme with XOR reconstruction, `1 ≤ R ≤ x₀/c + 4` and per-server upload at most
`R · 2^((17c - 36)x₀)`. Eventually its server bound has an absolute constant and its
communication bound has a constant depending only on `c`. -/
def thm_s_servers : Prop :=
  ∃ (Kservers : ℝ) (n₀ : ℕ), 0 < Kservers ∧
    ∀ c : ℕ, 4 ≤ c → ∃ Kcomm : ℝ, 0 < Kcomm ∧
      ∀ n : ℕ, 2 ≤ n →
        let x₀ := binaryRecursionStart n
        loglog n < (x₀ : ℝ) ∧ (x₀ : ℝ) ≤ loglog n + 2 ∧
        ∃ R : ℕ, 1 ≤ R ∧ (R : ℝ) ≤ (x₀ : ℝ) / c + 4 ∧
          ∃ P : PIRScheme n (2 ^ R),
            P.Correct (pirTask n) ∧ P.TPrivate 1 ∧ P.LinearAnswers ∧ P.XorReconstruction ∧
            (∀ b, P.qlen b ≤ R * 2 ^ ((17 * c - 36) * x₀)) ∧
            (n₀ ≤ n →
              (2 : ℝ) ^ R ≤ Kservers * (Real.logb 2 n) ^ (1 / (c : ℝ)) ∧
              (P.comm : ℝ) ≤
                Kcomm * (Real.logb 2 n) ^ (17 * (c : ℝ) - 36 + 1 / (c : ℝ)) * loglog n)

/-- `cor:s-servers-tradeoff`. For `8 ≤ R₀ ≤ x₀`, there is a correct, private and linear scheme
with at most `2^R₀` servers and `log₂ C ≤ 70 x₀²/R₀`. Eventually the same scheme has
`log₂ C = O((log₂ log₂ n)²/R₀)` with a constant uniform in `R₀`. Beyond the paper's wording,
its reconstruction is XOR, as for the scheme of `thm:s-servers` it comes from; the
distributed point functions (`cor:many-party-dpf`) use this. -/
def cor_s_servers_tradeoff : Prop :=
  ∃ (K : ℝ) (n₀ : ℕ), 0 < K ∧
    ∀ n : ℕ, 2 ≤ n → ∀ R₀ : ℕ, 8 ≤ R₀ → R₀ ≤ binaryRecursionStart n →
      ∃ s ≤ 2 ^ R₀, ∃ P : PIRScheme n s,
        P.Correct (pirTask n) ∧ P.TPrivate 1 ∧ P.LinearAnswers ∧ P.LinearReconstruction ∧
        P.XorReconstruction ∧ Real.logb 2 P.comm ≤ 70 * (binaryRecursionStart n : ℝ) ^ 2 / R₀ ∧
        (n₀ ≤ n → Real.logb 2 P.comm ≤ K * loglog n ^ 2 / R₀)

/-- `cor:s-servers-all`. For every sufficiently large `n` and every `s ≥ 2`, there is a
correct, private and linear `s`-server PIR scheme with communication at most
`2^{K (log₂ log₂ n)²/log₂(min(s, log₂ n))}`, for an absolute `K`. -/
def cor_s_servers_all : Prop :=
  ∃ (K : ℝ) (n₀ : ℕ), 0 < K ∧ 2 ≤ n₀ ∧
    ∀ n ≥ n₀, ∀ s : ℕ, 2 ≤ s → ∃ P : PIRScheme n s,
      P.Correct (pirTask n) ∧ P.TPrivate 1 ∧ P.LinearAnswers ∧ P.LinearReconstruction ∧
      (P.comm : ℝ) ≤ (2 : ℝ) ^ (K * loglog n ^ 2 / Real.logb 2 (min (s : ℝ) (Real.logb 2 n)))

/-- `lem:elementary-onesided`. The product of the singleton entries gives a one-sided step
on `w' ≥ 1` positions with answer cap `w' - 1`. On one or two positions, the full-set entry
gives a step with answer cap zero. -/
def lem_elementary_onesided : Prop :=
  (∀ w' : ℕ, 1 ≤ w' →
    IsOneSidedStep (fun y : QuadraticTable w' => ∏ p, y ⟨{p}, by simp⟩) (w' - 1)) ∧
  (∀ (w' : ℕ) (hw : 1 ≤ w') (h₂ : w' ≤ 2),
    IsOneSidedStep (fun y : QuadraticTable w' => y ⟨univ, by simpa using And.intro hw h₂⟩) 0)

/-- `prop:onesided-78`. For `h ≥ 1` and `w' ≥ 8h`, there is a one-sided step with answer
cap `w' - h` whose value is determined by the entries at two-element subsets. -/
def prop_onesided_78 : Prop :=
  ∀ h w' : ℕ, 1 ≤ h → 8 * h ≤ w' → ∃ f : QuadraticTable w' → F2,
    IsOneSidedStep f (w' - h) ∧
    ∀ y y' : QuadraticTable w', (∀ u, u.val.card = 2 → y u = y' u) → f y = f y'

/-- `lem:onesided-chain`. For `w ≥ 1`, one-sided steps take the degree from `w` strictly
down to zero in `1 ≤ R ≤ ⌈log_{8/7} w⌉ + 6` steps. Step `ℓ` acts on `T_{ℓ-1}` positions
with answer cap `T_ℓ`. -/
def lem_onesided_chain : Prop :=
  ∀ w : ℕ, 1 ≤ w → ∃ R : ℕ, 1 ≤ R ∧ R ≤ ⌈Real.logb (8 / 7) w⌉₊ + 6 ∧
    ∃ T : Fin (R + 1) → ℕ, T 0 = w ∧ T (Fin.last R) = 0 ∧ StrictAnti T ∧
      ∀ j : Fin R, ∃ f : QuadraticTable (T j.castSucc) → F2, IsOneSidedStep f (T j.succ)

/-- `thm:loglog-servers`. For `n ≥ 2`, put `w = ⌈log₂ n⌉` and `N_w = 1 + w + (w choose 2)`.
There is a correct, private and linear scheme with XOR reconstruction on `R + 1` servers,
with `1 ≤ R ≤ ⌈log_{8/7} w⌉ + 6`. Server `ℓ ∈ [R]` receives `ℓ N_w` bits and the last
server receives `R N_w` bits. The seed consists of `R` independent uniform tables of `N_w` bits
each, giving the seed count used in `cor:loglog-query-code`. The communication is eventually
`O((log₂ n)^2 (log₂ log₂ n)^2)`.
-/
def thm_loglog_servers : Prop :=
  ∃ (K : ℝ) (n₀ : ℕ), 0 < K ∧
    ∀ n : ℕ, 2 ≤ n →
      let w := ⌈Real.logb 2 n⌉₊
      let N := 1 + w + w.choose 2
      ∃ R : ℕ, 1 ≤ R ∧ R ≤ ⌈Real.logb (8 / 7) w⌉₊ + 6 ∧ ∃ P : PIRScheme n (R + 1),
        P.Correct (pirTask n) ∧ P.TPrivate 1 ∧ P.LinearAnswers ∧ P.XorReconstruction ∧
        (∀ j : Fin R, P.qlen j.castSucc = (j.val + 1) * N) ∧
        P.qlen (Fin.last R) = R * N ∧
        Fintype.card P.Seed = 2 ^ (R * N) ∧
        (n₀ ≤ n → (P.comm : ℝ) ≤ K * (Real.logb 2 n) ^ 2 * loglog n ^ 2)

end DesignPIR.Statements
