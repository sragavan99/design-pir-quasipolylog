import DesignPIR.Defs.RowPolyMore

/-! Binary codes, word families and interpolation identities of the section “Row polynomials”. -/

namespace DesignPIR.Statements

open Finset

/-- `lem:code-poly`. A binary code of minimum distance at least `2h - 1` gives a row
polynomial with gap `h`, degree at most `2^ℓ - 1`, and entry degree at most `ℓ`. -/
def lem_code_poly : Prop :=
  ∀ h D ℓ : ℕ, 1 ≤ h → 1 ≤ D → 1 ≤ ℓ →
    ∀ A : Matrix (Fin ℓ) (Fin D) F2,
      (∀ b : Fin D → F2, b ≠ 0 → 2 * h - 1 ≤ hammingWeight (A.mulVec b)) →
      ∃ P : MvPolynomial (Fin D) F2,
        IsRowPoly h P ∧ P.totalDegree ≤ 2 ^ ℓ - 1 ∧ entryDeg P ≤ ℓ

/-- `lem:code-matrix`. If `h ≥ 2` and `1 ≤ D ≤ h - 1`, an `8h` by `D` binary matrix can
send every nonzero vector to one of weight at least `2h - 1`. -/
def lem_code_matrix : Prop :=
  ∀ h D : ℕ, 2 ≤ h → 1 ≤ D → D ≤ h - 1 →
    ∃ A : Matrix (Fin (8 * h)) (Fin D) F2,
      ∀ b : Fin D → F2, b ≠ 0 → 2 * h - 1 ≤ hammingWeight (A.mulVec b)

/-- `lem:words-parity`. The sum of shifted word monomials weighted by the product on their
blank rows has the prescribed constant coefficient and no positive weight below the gap. -/
def lem_words_parity : Prop :=
  ∀ h D m ℓ : ℕ, 1 ≤ h → 1 ≤ D → 1 ≤ m →
    ∀ W : Finset (Word D m), is_word_family h W → ∀ b : Fin D → F2,
      let Q : MvPolynomial (Fin D) F2 :=
        ∑ θ ∈ W, MvPolynomial.C (∏ i ∈ blankRows θ, b i) *
          ∏ i ∈ univ \ blankRows θ,
            ((MvPolynomial.X i) ^ (2 ^ ℓ * letterExponent (θ i)) + MvPolynomial.C (b i))
      Q.coeff 0 = ∏ i, b i ∧
        ∀ β ∈ Q.support, ¬ (0 < wt (∑ i, β i) ∧ wt (∑ i, β i) < h)

/-- `prop:table-to-row`. A word family and row polynomials for small sets of blanks give a
row polynomial with the stated degree and entry degree bounds. -/
def prop_table_to_row : Prop :=
  ∀ h D m ℓ : ℕ, 1 ≤ h → 1 ≤ D → 1 ≤ m →
    ∀ W : Finset (Word D m), is_word_family h W →
      (∀ D' : ℕ, 1 ≤ D' → D' ≤ min (h - 1) D →
        ∃ M : MvPolynomial (Fin D') F2,
          IsRowPoly h M ∧ M.totalDegree ≤ 2 ^ ℓ - 1 ∧ entryDeg M ≤ ℓ) →
      ∃ P : MvPolynomial (Fin D) F2,
        IsRowPoly h P ∧ P.totalDegree ≤ 2 ^ ℓ * D * 2 ^ (m - 1) ∧ entryDeg P ≤ D + ℓ

/-- `lem:word-weights`. The weight sum over words matching prescribed letters factors into
specified powers and evaluations at `1`. This sum is a point function of degree at most the
binary weight of the sum of the prescribed exponents. -/
def lem_word_weights : Prop :=
  ∀ (m D : ℕ) (hm : 1 ≤ m) (S : Finset (Fin D)) (c : Fin D → Fin m),
    let s := ∑ i ∈ S, letterExponent (some (c i))
    ∃ g : PointFunction (GaloisField 2 m) (Fin D) (GaloisField 2 m),
      (∀ (t : GaloisField 2 m) (σ : Fin D → Dual (GaloisField 2 m)),
        (∑ θ : Word D m with ∀ i ∈ S, θ i = some (c i), wordWeight hm (t, σ) θ) = g t σ ∧
        g t σ = (1 + t) ^ s * (∏ i ∈ S, (traceDual m hm (σ i)) ^ letterExponent (some (c i))) *
          ∏ i ∈ univ \ S, algebraMap F2 (GaloisField 2 m) (σ i 1)) ∧
      point_degree_at_most (wt s) g

/-- `lem:id-to-table`. An interpolation identity on `𝔽_{2^m}` at `1` and a form taking
value `1` there gives a word family of the same gap. -/
def lem_id_to_table : Prop :=
  ∀ h D m : ℕ, 1 ≤ h → 1 ≤ D → 1 ≤ m →
    ∀ φ : Dual (GaloisField 2 m), φ 1 = 1 →
      (∃ L : List (Evaluation (GaloisField 2 m) (Fin D)), is_interpolation_identity h 1 φ L) →
      ∃ W : Finset (Word D m), is_word_family h W

/-- `lem:layer-interp`. The value at zero of a multilinear polynomial is a sum of values on
`d` consecutive Hamming layers and of coefficients of degree at least `d`. Both summation
sets depend only on the layer parameters. -/
def lem_layer_interp : Prop :=
  ∀ r d u : ℕ, 1 ≤ r → 1 ≤ d → u + d - 1 ≤ r →
    ∃ (Z : Finset (Fin r → F2)) (C : Finset (Finset (Fin r))),
      (∀ z ∈ Z, u ≤ hammingWeight z ∧ hammingWeight z ≤ u + d - 1) ∧
      (∀ S ∈ C, d ≤ S.card) ∧
      ∀ (X : Type) [AddCommGroup X] [Module F2 X] (coefficients : Finset (Fin r) → X),
        let f (z : Fin r → F2) : X := ∑ S : Finset (Fin r), cubeMono S z • coefficients S
        f 0 = (∑ z ∈ Z, f z) + ∑ S ∈ C, coefficients S

/-- `lem:split-arith`. The bound `U'`, allowance `a` and width `d` of a split of count `U ≥ 2`
satisfy the arithmetic inequalities for consecutive-layer interpolation and decreasing counts. -/
def lem_split_arith : Prop :=
  ∀ (U : ℕ) (hU : 2 ≤ U),
    let U' := splitCount U hU
    let a := splitAllowance U hU
    let d := splitWidth U hU
    1 ≤ U' ∧ U' ≤ U - 1 ∧ 1 ≤ d ∧
      ((U' - 1 : ℕ) : ℝ) ≤ ((U - 1 : ℕ) : ℝ) / Real.sqrt 2 ∧
      a < U ∧ 3 * U' ≥ 2 * U + 2 * a - 1 ∧
      (d + a) + d - 1 ≤ U' - a ∧ U' - a ≤ U

/-- `lem:split-direction`. If more forms detect `w` than lie outside `E_p`, there are a
point `v` and a form `μ ∈ E_{p+1}` detecting `v` and vanishing at `w`. Every form that
detects `v` is outside `E_p`. -/
def lem_split_direction : Prop :=
  ∀ (V I : Type) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V] [Fintype I],
    ∀ (flag : DualFlag V) (σ : I → Dual V) (w : V) (p : ℕ),
      p < Module.finrank F2 V → outsideCount flag p σ < detectionCount (w, σ) →
      ∃ (v : V) (μ : Dual V),
        μ ∈ flag.subspace (p + 1) ∧ μ v = 1 ∧ μ w = 0 ∧
        (∀ i, σ i v = 1 → σ i ∉ flag.subspace p) ∧
        detectionCount (v, σ) ≤ outsideCount flag p σ

/-- `lem:one-split`. A difference of count at least two and sufficiently few forms outside
`E_p` is a sum of differences of count at most `U'`, with the forms changed only at slots
detecting the parent direction and only by the stated operations with `μ ∈ E_{p+1}`. -/
def lem_one_split : Prop :=
  ∀ (V I : Type) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V] [Fintype I],
    1 ≤ Module.finrank F2 V → ∀ (flag : DualFlag V) (δ : Difference V I) (p : ℕ),
      ∀ hU : 2 ≤ δ.count, p < Module.finrank F2 V →
      outsideCount flag p δ.forms ≤ splitAllowance δ.count hU →
      ∃ μ ∈ flag.subspace (p + 1), ∃ children : List (Difference V I),
        is_split_sum δ hU μ children

/-- `lem:chain-inv`. At each chain node that can still be split, its level is in range and
larger than all earlier levels. Every form lies in the flag space there or agrees with its
root form modulo that space, so the outside count is within the allowance. -/
def lem_chain_inv : Prop :=
  ∀ (V I : Type) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V] [Fintype I],
    ∀ (k : ℕ), 1 ≤ k → ∀ (flag : DualFlag V) (ρ : I → Dual V) (x : V),
      let L := flagProfile flag ρ
      ∀ hL : 0 < L, (256 : ℝ) ^ k * L ≤ (Real.sqrt 2) ^ Module.finrank F2 V →
      ∀ (r : ℕ) (chain : Fin (r + 1) → Difference V I),
        is_split_chain flag x ρ hL chain →
        ∀ (s : Fin (r + 1)) (hU : 2 ≤ (chain s).count),
          let p := splitLevel L (chain s).count hL hU
          1 ≤ p ∧ p ≤ (Module.finrank F2 V : ℤ) - 7 ∧
          (∀ s' : Fin (r + 1), s' < s → ∃ hU' : 2 ≤ (chain s').count,
            splitLevel L (chain s').count hL hU' < p) ∧
          (∀ i, (chain s).forms i ∈ flag.subspace p.toNat ∨
            (chain s).forms i - ρ i ∈ flag.subspace p.toNat) ∧
          outsideCount flag p.toNat (chain s).forms ≤ splitAllowance (chain s).count hU

/-- `lem:leaf-bound`. A chain ending at count at most one has fewer than
`166 L · 2^(-j/2)` forms outside each `E_j` at its last node. -/
def lem_leaf_bound : Prop :=
  ∀ (V I : Type) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V] [Fintype I],
    ∀ (k : ℕ), 1 ≤ k → ∀ (flag : DualFlag V) (ρ : I → Dual V) (x : V),
      let L := flagProfile flag ρ
      ∀ hL : 0 < L, (256 : ℝ) ^ k * L ≤ (Real.sqrt 2) ^ Module.finrank F2 V →
      ∀ (r : ℕ) (chain : Fin (r + 1) → Difference V I),
        is_split_chain flag x ρ hL chain → (chain (Fin.last r)).count ≤ 1 →
        ∀ j ≤ Module.finrank F2 V,
          (outsideCount flag j (chain (Fin.last r)).forms : ℝ) < 166 * L / (Real.sqrt 2) ^ j

/-- `lem:split-tree`. A root difference with the stated profile budget equals, on `𝓕_k` for
every `k`, a finite sum of differences of count at most one, with the strict outside-count
bound at every flag index. -/
def lem_split_tree : Prop :=
  ∀ (V I : Type) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V] [Fintype I],
    ∀ (flag : DualFlag V) (ρ : I → Dual V) (x : V),
      let L := flagProfile flag ρ
      0 < L → 256 * L ≤ (Real.sqrt 2) ^ Module.finrank F2 V →
      ∃ leaves : List (Difference V I),
        (∀ δ ∈ leaves, δ.count ≤ 1 ∧ ∀ j ≤ Module.finrank F2 V,
          (outsideCount flag j δ.forms : ℝ) < 166 * L / (Real.sqrt 2) ^ j) ∧
        ∀ k (X : Type) [AddCommGroup X] [Module F2 X] (g : PointFunction V I X),
          point_degree_at_most k g → (Difference.mk x 0 ρ).apply g = Difference.listSum leaves g

/-- `lem:flag-restrict`. The prescribed subspaces form a complete flag on the annihilator of
`w ≠ 0`, identified with the dual of the quotient. They contain the intersections of the
original flag with that annihilator and give outside counts bounded by the original counts. -/
def lem_flag_restrict : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V],
    1 ≤ Module.finrank F2 V → ∀ (flag : DualFlag V) (w : V), w ≠ 0 →
      let W : Submodule F2 V := F2 ∙ w
      ∃ flag' : DualFlag (V ⧸ W), quotientFlagMatches flag w flag' ∧
        (∀ j < Module.finrank F2 V,
          (¬ flag.subspace (j + 1) ≤ W.dualAnnihilator →
            restrictFlagSpace flag w j = flag.subspace (j + 1) ⊓ W.dualAnnihilator) ∧
          flag.subspace j ⊓ W.dualAnnihilator ≤ restrictFlagSpace flag w j) ∧
        ∀ (I : Type) [Fintype I] (τ : I → Dual (V ⧸ W)), ∀ j < Module.finrank F2 V,
          outsideCount flag' j τ ≤ outsideCount flag j (fun i => W.mkQ.dualMap (τ i))

/-- `lem:quotient-step`. A difference of nonzero direction and count at most one admits
an expansion on `𝓕_k` with at most `k` detecting forms per evaluation, given a corresponding
expansion on `𝓕_{k-1}` of the evaluation on its point quotient. -/
def lem_quotient_step : Prop :=
  ∀ (V I : Type) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V] [Fintype I],
    ∀ k : ℕ, 1 ≤ k → ∀ δ : Difference V I, δ.direction ≠ 0 → δ.count ≤ 1 →
      (∃ Lq : List (Evaluation δ.PointQuotient δ.QuotientIndex),
        is_evaluation_expansion (k - 1) δ.quotientEvaluation Lq) →
      ∃ L : List (Evaluation V I),
        (∀ t ∈ L, detectionCount t ≤ k) ∧
        ∀ (X : Type) [AddCommGroup X] [Module F2 X] (g : PointFunction V I X),
          point_degree_at_most k g → δ.apply g = evaluationSum L g

/-- `lem:general-interp`. If the flag profile times `256^k` is at most `2^(m/2)`, every
evaluation admits an expansion on `𝓕_k` with at most `k` detecting forms per evaluation. -/
def lem_general_interp : Prop :=
  ∀ (V I : Type) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V] [Fintype I],
    ∀ (k : ℕ) (flag : DualFlag V) (ρ : I → Dual V),
      (256 : ℝ) ^ k * flagProfile flag ρ ≤ (Real.sqrt 2) ^ Module.finrank F2 V →
      ∀ x : V, ∃ L : List (Evaluation V I), is_evaluation_expansion k (x, ρ) L

/-- `cor:hd-exists`. If `2^(m/2) ≥ 256^(h-1) D`, every `m`-dimensional binary vector space
and every distinguished point and form satisfying `φ(e) = 1` admit an interpolation identity. -/
def cor_hd_exists : Prop :=
  ∀ h D m : ℕ, 1 ≤ h → 1 ≤ D → 1 ≤ m →
    (256 : ℝ) ^ (h - 1) * D ≤ (Real.sqrt 2) ^ m →
    ∀ (V : Type) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V],
      Module.finrank F2 V = m → ∀ (e : V) (φ : Dual V), φ e = 1 →
      ∃ L : List (Evaluation V (Fin D)), is_interpolation_identity h e φ L

end DesignPIR.Statements
