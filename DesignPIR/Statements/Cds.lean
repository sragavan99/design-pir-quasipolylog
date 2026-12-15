import DesignPIR.Defs.Cds
import DesignPIR.Defs.CdsDesignMaps
import DesignPIR.Defs.Designs
import DesignPIR.Defs.RowPoly

/-!
# Conditional disclosure and secret sharing

From “Preliminaries” and “Codes, distributed point functions and CDS” in the paper.
-/

namespace DesignPIR.Statements

open Classical in
/-- `def:cds` (1), zero-padding claim. Embed the retained records into the words of length `w`
and pad the database by zeros. A one-holder protocol extends to the retained records by using
the same seeds, messages and referee on the mapped inputs. Correctness and privacy are each
inherited from the original protocol. -/
def def_cds_claim : Prop :=
  ∀ (Alphabet : Type) [Fintype Alphabet] (w n : ℕ) (hw : 1 ≤ w), n ≤ Fintype.card Alphabet ^ w →
    ∃ embed : Fin n ↪ (Fin w → Alphabet),
      let part : Fin w → Fin 1 := fun _ => 0
      let f := splitIndexPredicate (Alphabet := Alphabet) hw le_rfl part
      let paddedInput (x : (j : Option (Fin 1)) → TwoPartyInputs (Bits n) (Fin n) j) :
          (j : Option (Fin 1)) → SplitIndexInputs Alphabet hw le_rfl part j :=
        fun
        | none => fun word => ∑ i : Fin n, if embed i = word then x none i else 0
        | some j => fun k => embed (x (some j)) k.1
      ∀ P : SplitIndexCDS Alphabet hw le_rfl part,
        ∃ (R : IndexCDS n) (seeds : R.Seed ≃ P.Seed) (hLength : R.len = P.len),
          (∀ x σ ρ j k, R.transcript x σ ρ j k =
            P.transcript (paddedInput x) σ (seeds ρ) j (Fin.cast (congrFun hLength j) k)) ∧
          (∀ x m, R.referee x m =
            P.referee (paddedInput x) (fun j k => m j (Fin.cast (congrFun hLength j).symm k))) ∧
          (P.Correct f → R.Correct (indexPredicate n)) ∧
          (P.Private f → R.Private (indexPredicate n))

open Classical in
/-- `thm:cds-2party`. The masked-answer protocol of a design is correct and private for
the index predicate on alphabet words. Alice sends `A` bits and Bob sends `Q + 1` bits.
The independent seed masks, messages and referee are as in the protocol, on all inputs. -/
def thm_cds_2party : Prop :=
  ∀ (w : ℕ) (hw : 1 ≤ w), ∀ (F : MLPoly (Fin w)) (Us As : Finset (Finset (Fin w))),
    IsDesign F → F.querySets ⊆ Us → F.answerSets ⊆ As →
      ∀ (Alphabet : Type) [Fintype Alphabet], 2 ≤ Fintype.card Alphabet →
        let part : Fin w → Fin 1 := fun _ => 0
        let f := splitIndexPredicate (Alphabet := Alphabet) hw le_rfl part
        ∃ P : SplitIndexCDS Alphabet hw le_rfl part,
          P.Correct f ∧ P.Private f ∧
          P.len none = cost (Fintype.card Alphabet) As ∧
          P.len (some 0) = cost (Fintype.card Alphabet) Us + 1 ∧
          IsDesignTwoPartyCDS hw F Us As P

/-- `lem:private-product`. For each positive number of parties there is a correct private
product protocol of total length at most `6p³` bits. -/
def lem_private_product : Prop :=
  ∀ p ≥ 1, ∃ P : PrivateProductProtocol p, P.Correct ∧ P.Private ∧ P.comm ≤ 6 * p ^ 3

open Classical in
/-- `thm:cds-split`. For each number of holders one private-product protocol supplies the
independent runs at all query and answer coordinates, with the zero-sum answer mask.
The resulting protocol is correct and private for every partition. Alice sends `A` bits,
the holders send `K_p(Q + A)` bits together, and the total is at most `7p³(Q + A)`, where
`K_p` is the total message length of the chosen private-product protocol. -/
def thm_cds_split : Prop :=
  ∀ (p : ℕ) (hp : 1 ≤ p),
    ∃ G : PrivateProductProtocol p, G.Correct ∧ G.Private ∧ G.comm ≤ 6 * p ^ 3 ∧
      ∀ (w : ℕ) (hw : 1 ≤ w), ∀ (F : MLPoly (Fin w)) (Us As : Finset (Finset (Fin w))),
        IsDesign F → F.querySets ⊆ Us → F.answerSets ⊆ As →
          ∀ (Alphabet : Type) [Fintype Alphabet], 2 ≤ Fintype.card Alphabet →
            ∀ part : Fin w → Fin p,
              let Q := cost (Fintype.card Alphabet) Us
              let A := cost (Fintype.card Alphabet) As
              let f := splitIndexPredicate (Alphabet := Alphabet) hw hp part
              ∃ P : SplitIndexCDS Alphabet hw hp part,
                P.Correct f ∧ P.Private f ∧ P.len none = A ∧
                (∑ j : Fin p, P.len (some j)) = G.comm * (Q + A) ∧
                P.comm ≤ 7 * p ^ 3 * (Q + A) ∧
                IsDesignSplitIndexCDS G hw hp part F Us As P

/-- `lem:graph-from-cds`. If an index CDS protocol on `v + 1` records uses at most `B` bits
per message, every forbidden graph on `v` vertices admits sharing with share size at most
`⌈log v⌉ (B + ⌈log(v + 1)⌉)` bits. -/
def lem_graph_from_cds : Prop :=
  ∀ v ≥ 2, ∀ (Γ : SimpleGraph (Fin v)) (B : ℕ),
    (∃ P : IndexCDS (v + 1),
      P.Correct (indexPredicate (v + 1)) ∧ P.Private (indexPredicate (v + 1)) ∧
      P.len none ≤ B ∧ P.len (some 0) ≤ B) →
      ∃ S : ForbiddenGraphSS v, S.Valid Γ ∧ S.shareSize ≤ Nat.clog 2 v * (B + Nat.clog 2 (v + 1))

/-- `cor:cds-index`. For all sufficiently large `n`, index CDS on `n` records has a correct
private protocol of communication `2^{O((log log n)²)}`. -/
def cor_cds_index : Prop :=
  ∃ (K : ℝ) (n₀ : ℕ), 0 < K ∧ 2 ≤ n₀ ∧ ∀ n ≥ n₀,
    ∃ P : IndexCDS n, P.Correct (indexPredicate n) ∧ P.Private (indexPredicate n) ∧
      (P.comm : ℝ) ≤ (2 : ℝ) ^ (K * loglog n ^ 2)

/-- `cor:cds-pred`. Every two-input predicate on at most `v` bits per input has a correct
private CDS protocol of communication `v^{O(log v)}`, uniformly in the predicate and `v`. -/
def cor_cds_pred : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ v ≥ 2, ∀ (v₁ v₂ : ℕ), v₁ ≤ v → v₂ ≤ v →
    ∀ f : Bits v₁ × Bits v₂ → F2,
      let predicate := fun x : (j : Option (Fin 1)) → TwoPartyInputs (Bits v₁) (Bits v₂) j =>
        f (x none, x (some 0))
      ∃ P : CDSProtocol (TwoPartyInputs (Bits v₁) (Bits v₂)),
        P.Correct predicate ∧ P.Private predicate ∧ (P.comm : ℝ) ≤ (v : ℝ) ^ (K * Real.logb 2 v)

/-- `cor:cds-pparty`. Part (a) gives split-index CDS with `p` holders on words of length `ℓ`
at communication `O(p³) * 2^{O((log ℓ)²)}`. Part (b) gives `p`-party CDS for arbitrary
predicates on `v` bits per party at communication `O(p³) * 2^{O((log(pv))²)}`. -/
def cor_cds_pparty : Prop :=
  (∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (p : ℕ) (hp : 1 ≤ p),
    ∀ part : Fin ℓ → Fin p,
      let f := splitIndexPredicate (Alphabet := F2) hℓ hp part
      ∃ P : SplitIndexCDS F2 hℓ hp part, P.Correct f ∧ P.Private f ∧
        (P.comm : ℝ) ≤ C * (p : ℝ) ^ 3 * (2 : ℝ) ^ (K * (Real.logb 2 ℓ) ^ 2)) ∧
  (∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ p ≥ 2, ∀ v ≥ 1, ∀ f : (Fin p → Bits v) → F2,
    ∃ P : CDSProtocol (fun _ : Fin p => Bits v),
      P.Correct f ∧ P.Private f ∧
      (P.comm : ℝ) ≤ C * (p : ℝ) ^ 3 * (2 : ℝ) ^ (K * (Real.logb 2 (p * v)) ^ 2))

/-- `cor:cds-graph`. For all sufficiently large `v`, every forbidden graph on `v` vertices
admits secret sharing of share size `2^{O((log log v)²)}`, with a uniform constant. -/
def cor_cds_graph : Prop :=
  ∃ (K : ℝ) (v₀ : ℕ), 0 < K ∧ 2 ≤ v₀ ∧ ∀ v ≥ v₀, ∀ Γ : SimpleGraph (Fin v),
    ∃ S : ForbiddenGraphSS v, S.Valid Γ ∧ (S.shareSize : ℝ) ≤ (2 : ℝ) ^ (K * loglog v ^ 2)

end DesignPIR.Statements
