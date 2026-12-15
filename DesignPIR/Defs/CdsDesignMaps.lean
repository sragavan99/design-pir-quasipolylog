import DesignPIR.Defs.Cds
import DesignPIR.Defs.DesignsMore

/-! # The messages and referee of the design-based CDS protocols -/

namespace DesignPIR

variable {Alphabet : Type} [Fintype Alphabet] [DecidableEq Alphabet]
variable {w p : ℕ}

/-- The protocol preceding `thm:cds-2party`. The uniform seed consists of independent
query and answer masks. Alice sends the masked answer, and Bob sends the secret-scaled
shift of the query mask followed by the inner product of the answer mask and his selector.
Bob's first part is thus the query mask translated by the secret `σ` times the shift of his
index.
The referee's equation applies to every database, index and pair of messages. -/
def IsDesignTwoPartyCDS (hw : 1 ≤ w) (F : MLPoly (Fin w))
    (U A : Finset (Finset (Fin w)))
    (P : SplitIndexCDS Alphabet hw le_rfl (fun _ => 0)) : Prop :=
  let Query := TableCoordinate Alphabet U
  let Answer := TableCoordinate Alphabet A
  let Q := cost (Fintype.card Alphabet) U
  ∃ (seed : P.Seed ≃ (Query → F2) × (Answer → F2))
    (alice : Answer ≃ Fin (P.len none)) (bob : Query ≃ Fin Q)
    (hBob : P.len (some 0) = Q + 1),
    (∀ db σ ρ c, P.send none db σ ρ (alice c) =
      designAnswer F db (seed ρ).1 c + (seed ρ).2 c) ∧
    (∀ word σ ρ,
      let τ := pointSelectors (fun k => word ⟨k, rfl⟩)
      P.send (some 0) word σ ρ ∘ Fin.cast hBob.symm =
        Fin.snoc (fun k => (seed ρ).1 (bob.symm k) + σ * selectorVector τ (bob.symm k))
          (dotProduct (seed ρ).2 (selectorVector τ))) ∧
    ∀ x m,
      let τ := pointSelectors (fun k => x (some 0) ⟨k, rfl⟩)
      let v (c : Answer) := m none (alice c)
      let Y' (c : Query) := m (some 0) (Fin.cast hBob.symm (bob c).castSucc)
      P.referee x m = dotProduct (v + designAnswer F (x none) Y') (selectorVector τ) +
        m (some 0) (Fin.cast hBob.symm (Fin.last Q))

/-- The factor of a shift or selector coordinate known to one index holder. An empty
intersection with the holder's part has product one. -/
def splitIndexShare (part : Fin w → Fin p) (j : Fin p)
    (word : {k : Fin w // part k = j} → Alphabet) {S : Finset (Finset (Fin w))}
    (c : TableCoordinate Alphabet S) : F2 :=
  ∏ k : (c.1 : Finset (Fin w)),
    if h : part k = j then (if c.2 k = word ⟨k, h⟩ then 1 else 0) else 1

/-- The protocol preceding `thm:cds-split`. The seed consists of two independent uniform
masks, a uniform mask with coordinate sum zero, and independent private-product seeds
one per query or answer coordinate. The same coordinate bijections pack the holders'
messages and let the referee unpack and run the private-product referee at each coordinate. -/
def IsDesignSplitIndexCDS (G : PrivateProductProtocol p) (hw : 1 ≤ w) (hp : 1 ≤ p)
    (part : Fin w → Fin p) (F : MLPoly (Fin w)) (U A : Finset (Finset (Fin w)))
    (P : SplitIndexCDS Alphabet hw hp part) : Prop :=
  let Query := TableCoordinate Alphabet U
  let Answer := TableCoordinate Alphabet A
  let Coord := Query ⊕ Answer
  ∃ (seed : P.Seed ≃
    (((Query → F2) × (Answer → F2)) × {η : Answer → F2 // ∑ c, η c = 0}) × (Coord → G.Seed))
    (alice : Answer ≃ Fin (P.len none))
    (holder : (j : Fin p) → (Coord × Fin (G.len j)) ≃ Fin (P.len (some j))),
    (∀ db σ ρ c, P.send none db σ ρ (alice c) =
      designAnswer F db (seed ρ).1.1.1 c + (seed ρ).1.1.2 c) ∧
    (∀ j word σ ρ (c : Query) h, P.send (some j) word σ ρ (holder j (.inl c, h)) =
      G.send j (splitIndexShare part j word c) σ ((seed ρ).1.1.1 c) ((seed ρ).2 (.inl c)) h) ∧
    (∀ j word σ ρ (c : Answer) h, P.send (some j) word σ ρ (holder j (.inr c, h)) =
      G.send j (splitIndexShare part j word c) ((seed ρ).1.1.2 c) ((seed ρ).1.2.val c)
        ((seed ρ).2 (.inr c)) h) ∧
    ∀ x m,
      let τ := pointSelectors (fun k => x (some (part k)) ⟨k, rfl⟩)
      let runs (c : Coord) := G.referee (fun j h => m (some j) (holder j (c, h)))
      let Y' (c : Query) := runs (.inl c)
      let v (c : Answer) := m none (alice c)
      P.referee x m = dotProduct (v + designAnswer F (x none) Y') (selectorVector τ) +
        ∑ c : Answer, runs (.inr c)

end DesignPIR
