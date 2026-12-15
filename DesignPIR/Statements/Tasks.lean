import DesignPIR.Defs.DesignsMore
import DesignPIR.Defs.DesignSchemeMaps

/-!
# PIR as a product task and the two-server product scheme

From “Preliminaries” and “The scheme of a design” in the paper.
-/

namespace DesignPIR.Statements

/-- `def:product-task`. Embedding records as words, extending the database by zeros and using
point selectors gives PIR from a private one-component product scheme. Correctness carries over
when the product scheme is correct. Query and answer lengths, the seed and the answer algorithms
are preserved, and linearity carries over when the answers are linear in the array and
reconstruction is linear. -/
def def_product_task_claim : Prop :=
  ∀ (Alphabet : Type) [Fintype Alphabet] [DecidableEq Alphabet] (n D s t : ℕ), ∀ hD : 1 ≤ D,
    ∀ e : Fin n ↪ (Fin D → Alphabet),
    let ξ : Unit → Bits n → (Fin D → Alphabet) → F2 :=
      fun _ db z => ∑ i : Fin n, if e i = z then db i else 0
    ∀ P : ProductScheme (Bits n) Alphabet D Unit hD s, P.TPrivate t →
      ∃ Q : PIRScheme n s,
        Q.TPrivate t ∧
        (P.Correct (productTask Alphabet D Unit hD ξ) → Q.Correct (pirTask n)) ∧
        (P.AnswersLinearIn (fun db => (fun κ => ξ κ db : ProductArrays Alphabet D Unit)) → P.LinearReconstructionVector →
          Q.LinearAnswers ∧ Q.LinearReconstruction) ∧
        ∃ (hqlen : Q.qlen = P.qlen) (halen : Q.alen = P.alen) (seed : Q.Seed ≃ P.Seed),
          (∀ (i : Fin n) (ω : Q.Seed) (b : Fin s) (j : Fin (Q.qlen b)),
            (Q.query i ω).2 b j =
              (P.query (fun _ => pointSelectors (e i)) (seed ω)).2 b (Fin.cast (congrFun hqlen b) j)) ∧
          ∀ (b : Fin s) (db : Bits n) (q : Bits (Q.qlen b)),
            Q.answer b db q =
              P.answer b db (q ∘ Fin.cast (congrFun hqlen b).symm) ∘ Fin.cast (congrFun halen b)

open Classical in
/-- `thm:design-to-pir`(1). Every product task of arity at most `w`, with a fixed padding
letter, has the correct private two-server scheme of the design on `w` positions. The
client draws an independent uniform table family for each component and sends the tuple
to the first server and its selector shift to the second. Each marginal is uniform. Each
server receives `|I| cost_q(U)` bits and sends `|I| cost_q(A)` bits. -/
def thm_design_to_pir_1 : Prop :=
  ∀ (w : ℕ) (F : MLPoly (Fin w)), IsDesign F →
    ∀ U A : Finset (Finset (Fin w)), F.querySets ⊆ U → F.answerSets ⊆ A →
    ∀ (Alphabet : Type) [Fintype Alphabet] (diamond : Alphabet) (DB I : Type) [Finite DB] [Fintype I]
      (D : ℕ), ∀ (hD : 1 ≤ D) (h : D ≤ w),
    ∀ ξ : I → DB → (Fin D → Alphabet) → F2,
      ∃ P : ProductScheme DB Alphabet D I hD 2,
        P.Correct (productTask Alphabet D I hD ξ) ∧ P.UniformQueries ∧ P.TPrivate 1 ∧
        (∀ b, P.qlen b = Fintype.card I * cost (Fintype.card Alphabet) U ∧
          P.alen b = Fintype.card I * cost (Fintype.card Alphabet) A) ∧
        P.IsDesignProductScheme F U A h diamond ξ

/-- `thm:design-to-pir`(2). The scheme of part (1) has answers linear in the arrays and
linear reconstruction. Its seed is in bijection with tuples of query table families. The two
query maps use the table tuple and its selector shift. Each server applies the design answer
to each padded array, using the same coordinates to read the query. Reconstruction pairs
the sum of the two component answers with the padded selector vector on any answer strings. -/
def thm_design_to_pir_2 : Prop :=
  ∀ (w : ℕ) (F : MLPoly (Fin w)), IsDesign F →
    ∀ U A : Finset (Finset (Fin w)), F.querySets ⊆ U → F.answerSets ⊆ A →
    ∀ (Alphabet : Type) [Fintype Alphabet] [DecidableEq Alphabet] (diamond : Alphabet)
      (DB I : Type) [Finite DB] [Fintype I] (D : ℕ), ∀ (hD : 1 ≤ D) (h : D ≤ w),
    ∀ ξ : I → DB → (Fin D → Alphabet) → F2,
      ∃ P : ProductScheme DB Alphabet D I hD 2,
        P.Correct (productTask Alphabet D I hD ξ) ∧ P.UniformQueries ∧ P.TPrivate 1 ∧
        (∀ b, P.qlen b = Fintype.card I * cost (Fintype.card Alphabet) U ∧
          P.alen b = Fintype.card I * cost (Fintype.card Alphabet) A) ∧
        P.AnswersLinearIn (fun db => (fun κ => ξ κ db : ProductArrays Alphabet D I)) ∧
        P.LinearReconstructionVector ∧
        Fintype.card P.Seed = 2 ^ (Fintype.card I * cost (Fintype.card Alphabet) U) ∧
        P.IsDesignProductScheme F U A h diamond ξ

end DesignPIR.Statements
