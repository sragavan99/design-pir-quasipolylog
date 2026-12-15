import DesignPIR.Defs.DesignsMore

/-! # The query, answer and reconstruction maps of a design -/

namespace DesignPIR

/-- The query maps in “The scheme of a design.” The first query is the uniform seed
read as table coordinates and the second is its translate by the target's shift. -/
def Scheme.ShiftedTableQueries {DB Tgt Val Coord : Type} (P : Scheme DB Tgt Val 2)
    (seed : P.Seed ≃ (Coord → F2)) (queryCoord : (b : Fin 2) → Coord ≃ Fin (P.qlen b))
    (shiftAt : Tgt → Coord → F2) : Prop :=
  (∀ target ω c, (P.query target ω).2 0 (queryCoord 0 c) = seed ω c) ∧
  ∀ target ω c, (P.query target ω).2 1 (queryCoord 1 c) = seed ω c + shiftAt target c

/-- The maps of the padded product scheme in “The scheme of a design.” The seed is
one independent uniform table family per component, indexed jointly by component and
table coordinate. Each server uses its own query-coordinate bijection in both Query
and Answer. Reconstruction reads the encoded components of any two answer strings. -/
def Scheme.IsDesignProductScheme {DB Alphabet I : Type} [Fintype Alphabet] [DecidableEq Alphabet]
    {D w : ℕ} (P : Scheme DB (ProductSelectors Alphabet D I) (I → F2) 2)
    (F : MLPoly (Fin w)) (U A : Finset (Finset (Fin w))) (h : D ≤ w) (diamond : Alphabet)
    (ξ : I → DB → (Fin D → Alphabet) → F2) : Prop :=
  ∃ (state : ProductSelectors Alphabet D I → P.State)
    (seed : P.Seed ≃ ((I × TableCoordinate Alphabet U) → F2))
    (queryCoord : (b : Fin 2) → (I × TableCoordinate Alphabet U) ≃ Fin (P.qlen b))
    (answerCoord : (b : Fin 2) → (I × TableCoordinate Alphabet A) ≃ Fin (P.alen b)),
    (∀ τ ω, (P.query τ ω).1 = state τ) ∧
    P.ShiftedTableQueries seed queryCoord
      (fun τ (κ, c) => selectorVector (padSelectors h diamond (τ κ)) c) ∧
    (∀ (b : Fin 2) db (q : Bits (P.qlen b)) κ c,
      P.answer b db q (answerCoord b (κ, c)) =
        designAnswer F (padArray h diamond (ξ κ db)) (fun u => q (queryCoord b (κ, u))) c) ∧
    ∀ τ (x : (b : Fin 2) → Bits (P.alen b)) κ,
      P.reconstruct (state τ) x κ = ∑ b : Fin 2, ∑ c : TableCoordinate Alphabet A,
        x b (answerCoord b (κ, c)) * selectorVector (padSelectors h diamond (τ κ)) c

end DesignPIR
