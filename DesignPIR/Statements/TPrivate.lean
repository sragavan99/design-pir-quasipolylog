import DesignPIR.Defs.TPrivate

/-! # Statements of “Privacy against t servers” -/

namespace DesignPIR.Statements

/-- `prop:fork`. A private two-server scheme with child schemes for its two answer tasks
gives an `(s₁+s₂−1)`-private scheme on the `s₁+s₂` child servers, with their lengths and
answer algorithms. Its seed is uniform on the product of the three input seed sets, as in
the fork composition. The combined scheme is correct if all three input schemes are correct. -/
def prop_fork : Prop :=
  ∀ (DB Tgt Val : Type) [Finite DB] [Finite Tgt] [Finite Val]
    (f : DB → Tgt → Val) (s₁ s₂ : ℕ), 1 ≤ s₁ → 1 ≤ s₂ →
    ∀ (P : Scheme DB Tgt Val 2)
      (P₁ : Scheme DB (Bits (P.qlen 0)) (Bits (P.alen 0)) s₁)
      (P₂ : Scheme DB (Bits (P.qlen 1)) (Bits (P.alen 1)) s₂),
      P.TPrivate 1 → P₁.TPrivate (s₁ - 1) → P₂.TPrivate (s₂ - 1) →
      ∃ Q : Scheme DB Tgt Val (s₁ + s₂),
        Q.TPrivate (s₁ + s₂ - 1) ∧ Q.InheritsAnswers P₁ (Fin.castAddEmb s₂) ∧
        Q.InheritsAnswers P₂ (Fin.natAddEmb s₁) ∧
        Nonempty (Q.Seed ≃ P.Seed × P₁.Seed × P₂.Seed) ∧
        (P.Correct f → P₁.Correct (P.answer 0) → P₂.Correct (P.answer 1) → Q.Correct f)

/-- `def:tree-data`. For each `s ≥ 2` there is a binary tree with `s` leaves, a non-leaf
root and depth at most `⌈log₂ s⌉`. -/
def def_tree_data_claim : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∃ T : ServerTree, T ≠ .nil ∧ T.numLeaves = s ∧ T.height ≤ Nat.clog 2 s

/-- `prop:tree-scheme`. For level data of depth `r` and a binary tree of height at most
`r` with a non-leaf root, a one-component product task of arity at most the root width has a
correct scheme on the leaves, with privacy against every coalition missing a leaf and linear
reconstruction. A leaf at depth `ℓ+1` has lengths `M_ℓ U_ℓ` and `M_ℓ V_ℓ` and answers as a
server of the level design with `M_ℓ` components and arrays linear in the original array.

Beyond the paper's wording, the last conjunct records the seed of the paper's construction, which
the three-query code `cor:3ldc` uses: it is uniform on bit strings of length
`L.treeSeedBits T 0 = ∑ M_ℓ U_ℓ` over the internal nodes, `ℓ` being the node's depth. -/
def prop_tree_scheme : Prop :=
  ∀ (r : ℕ) (L : LevelData r) (hL : L.Valid) (T : ServerTree),
    T ≠ .nil → T.height ≤ r →
    ∀ (DB : Type) [Finite DB] (D : ℕ) (hD : 1 ≤ D), D ≤ L.width ⟨0, hL.1⟩ →
    ∀ ξ : DB → (Fin D → L.RootAlphabet) → F2,
      letI := L.rootFintype
      ∃ P : Scheme DB (Fin D → L.RootAlphabet → F2) F2 T.numLeaves,
        P.Correct (fun db τ => productTask L.RootAlphabet D Unit hD (fun _ => ξ) db (fun _ => τ) ()) ∧
        P.TPrivate (T.numLeaves - 1) ∧ P.LinearReconstruction ∧
        (∀ b : Fin T.numLeaves, ∃ ℓ : Fin r,
          T.leafDepth b = ℓ.val + 1 ∧ L.LeafAnswers ξ P b ℓ) ∧
        Nonempty (P.Seed ≃ Bits (L.treeSeedBits T 0))

/-- `lem:stage-level-data`. For `n ≥ 2` and `t ≥ 1`, use `r = ⌈log₂(t+1)⌉` levels,
with starting stage `J` the least whose width is at least `log₂ n`. Any choice of stage
designs at `J+10ℓ` gives valid level data and the bound
`log₂(M_ℓ(U_ℓ+V_ℓ)) ≤ (θ+1)(64θ+1)^(ℓ+1)`, where `θ = J+10(r−1)+1`. -/
def lem_stage_level_data : Prop :=
  ∀ n t : ℕ, 2 ≤ n → 1 ≤ t →
    let r := Nat.clog 2 (t + 1)
    let J := firstTreeStage n
    let θ := J + 10 * (r - 1) + 1
    ∀ G : (ℓ : Fin r) → MLPoly (Fin (2 ^ (J + 10 * ℓ.val + 1) - 1)),
      (∀ ℓ, IsStageDesign (J + 10 * ℓ.val) (G ℓ)) →
      let L := stageLevelData J r G
      L.Valid ∧
        ∀ ℓ : Fin r,
          Real.logb 2 (L.componentCount ℓ (Nat.le_of_lt ℓ.isLt) *
            (L.queryCount ℓ + L.answerCount ℓ)) ≤ ((θ : ℝ) + 1) * (64 * (θ : ℝ) + 1) ^ (ℓ.val + 1)

/-- `thm:t-private`. For each `t ≥ 1`, a tree of the stage level data with `t+1` leaves gives
a correct, `t`-private and linear PIR scheme for every `n ≥ 2`. The tree has depth at most
`r = ⌈log₂(t+1)⌉` and the scheme has the per-leaf parameters of the server tree. For `t = 2`
its seed is uniform on strings of length at most the total query length, as used for the
three-query code `cor:3ldc`. For all sufficiently large `n` the same scheme has communication
at most `2^(K_t (log₂ log₂ n)^(r+1))`. -/
def thm_t_private : Prop :=
  ∀ t : ℕ, 1 ≤ t → ∃ (K : ℝ) (n₀ : ℕ), ∀ n : ℕ, 2 ≤ n →
    let r := Nat.clog 2 (t + 1)
    let J := firstTreeStage n
    let w := 2 ^ (J + 1) - 1
    ∃ G : (ℓ : Fin r) → MLPoly (Fin (2 ^ (J + 10 * ℓ.val + 1) - 1)),
      (∀ ℓ, IsStageDesign (J + 10 * ℓ.val) (G ℓ)) ∧
      let L := stageLevelData J r G
      L.Valid ∧ ∃ T : ServerTree, T ≠ .nil ∧ T.height ≤ r ∧
        ∃ (leaves : Fin (t + 1) ≃ Fin T.numLeaves) (e : Fin n ↪ (Fin w → F2)),
          let ξ : Bits n → (Fin w → F2) → F2 := fun db z => ∑ i, if e i = z then db i else 0
          ∃ P : PIRScheme n (t + 1),
            P.Correct (pirTask n) ∧ P.TPrivate t ∧ P.LinearAnswers ∧ P.LinearReconstruction ∧
            (∀ b : Fin (t + 1), ∃ ℓ : Fin r,
              T.leafDepth (leaves b) = ℓ.val + 1 ∧ L.LeafAnswers ξ P b ℓ) ∧
            (t = 2 → ∃ m : ℕ, m ≤ (∑ b, P.qlen b) ∧ Nonempty (P.Seed ≃ Bits m)) ∧
            (n₀ ≤ n → (P.comm : ℝ) ≤ (2 : ℝ) ^ (K * loglog n ^ (r + 1)))

end DesignPIR.Statements
