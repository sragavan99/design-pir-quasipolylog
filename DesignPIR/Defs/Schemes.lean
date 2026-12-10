import Mathlib

/-!
# Multi-server schemes (`def:pir`)

This file states `def:pir` of the paper: `s`-server schemes for a task, perfect correctness,
`t`-privacy, communication in bits, linear answers and `F_2`-linear reconstruction, and PIR as
the task `f(DB, i) = DB_i`.

## Correspondence with the paper

* The seed `ω` is drawn uniformly from a finite nonempty set `Ω` (`Scheme.Seed`).
* `Query(i; ω) = (st, qu_1, …, qu_s)` is `P.query i ω`. The query and answer of server `b` are
  bit strings whose lengths `|qu_b| = P.qlen b` and `|ans_b| = P.alen b` depend only on the
  scheme, one length per server, as in the paper.
* `Answer_b^DB(qu_b)` is `P.answer b DB qu_b`: deterministic, and it may depend on `b`.
* `Reconstruct(st, ans_1, …, ans_s)` is `P.reconstruct st ans`. It sees the state, not the target;
  the state may contain the target.
* `t`-privacy says that for every set `K` of at most `t` servers the joint distribution of
  `(qu_b)_{b ∈ K}` is the same for all targets. With a uniform seed this is the statement that
  every value of `(qu_b)_{b ∈ K}` is produced by the same number of seeds for every target, which
  is how `Scheme.TPrivate` is written (`Sanity/Schemes.lean` checks the equivalence).
* Bits are elements of `𝔽₂ = ZMod 2`, so linearity is linearity over `ZMod 2`.
-/

namespace DesignPIR

/-- The field with two elements. Bits are its elements. -/
abbrev F2 := ZMod 2

/-- Bit strings of length `ℓ`. -/
abbrev Bits (ℓ : ℕ) := Fin ℓ → F2

/-- `def:pir`. An `s`-server scheme for a task with databases `DB`, targets `Tgt` and values
`Val`: a randomized query algorithm with a uniform seed from the finite nonempty set `Seed`,
deterministic answers, and a deterministic reconstruction from the client's state and the answers.
-/
structure Scheme (DB Tgt Val : Type) (s : ℕ) where
  /-- The set `Ω` of seeds; the seed is uniform on it. -/
  Seed : Type
  [seedFintype : Fintype Seed]
  [seedNonempty : Nonempty Seed]
  /-- The states the client keeps. -/
  State : Type
  /-- `|qu_b|`: the length of the query to server `b`. -/
  qlen : Fin s → ℕ
  /-- `|ans_b|`: the length of the answer of server `b`. -/
  alen : Fin s → ℕ
  /-- `Query(i; ω) = (st, qu_1, …, qu_s)`. -/
  query : Tgt → Seed → State × ((b : Fin s) → Bits (qlen b))
  /-- `Answer_b^DB(qu)`. -/
  answer : (b : Fin s) → DB → Bits (qlen b) → Bits (alen b)
  /-- `Reconstruct(st, ans_1, …, ans_s)`. -/
  reconstruct : State → ((b : Fin s) → Bits (alen b)) → Val

attribute [instance] Scheme.seedFintype Scheme.seedNonempty

namespace Scheme

variable {DB Tgt Val : Type} {s : ℕ}

/-- `def:pir`, correctness: for every database, target and seed, the client outputs the value of
the task. -/
def Correct (P : Scheme DB Tgt Val s) (f : DB → Tgt → Val) : Prop :=
  ∀ (x : DB) (i : Tgt) (ω : P.Seed),
    P.reconstruct (P.query i ω).1 (fun b => P.answer b x ((P.query i ω).2 b)) = f x i

/-- The queries received by the servers in `K`, on target `i` and seed `ω`. -/
def coalitionQuery (P : Scheme DB Tgt Val s) (K : Finset (Fin s)) (i : Tgt) (ω : P.Seed) :
    (b : K) → Bits (P.qlen b) :=
  fun b => (P.query i ω).2 b

open Classical in
/-- `def:pir`, `t`-privacy: for every set `K` of at most `t` servers, the joint distribution of
the queries `(qu_b)_{b ∈ K}` is the same for all targets. The seed is uniform, so this says that
every value `v` of the queries is produced by equally many seeds for any two targets. -/
def TPrivate (P : Scheme DB Tgt Val s) (t : ℕ) : Prop :=
  ∀ K : Finset (Fin s), K.card ≤ t → ∀ (i i' : Tgt) (v : (b : K) → Bits (P.qlen b)),
    (Finset.univ.filter fun ω => P.coalitionQuery K i ω = v).card =
      (Finset.univ.filter fun ω => P.coalitionQuery K i' ω = v).card

/-- `def:pir`, communication: `∑_b (|qu_b| + |ans_b|)`. -/
def comm (P : Scheme DB Tgt Val s) : ℕ :=
  ∑ b, (P.qlen b + P.alen b)

/-- `def:pir`, linear answers: for every server and query, the answer is `F_2`-linear in the
database. -/
def LinearAnswers [AddCommGroup DB] [Module F2 DB] (P : Scheme DB Tgt Val s) : Prop :=
  ∀ (b : Fin s) (q : Bits (P.qlen b)), IsLinearMap F2 fun x : DB => P.answer b x q

/-- `def:pir`, `F_2`-linear reconstruction: for every state there are vectors `c_b` such that the
output is `∑_b ⟨c_b, x_b⟩` for **all** strings `x_b`, not only for answers that occur. -/
def LinearReconstruction (P : Scheme DB Tgt F2 s) : Prop :=
  ∀ st : P.State, ∃ c : (b : Fin s) → Bits (P.alen b),
    ∀ x : (b : Fin s) → Bits (P.alen b), P.reconstruct st x = ∑ b, ∑ j, c b j * x b j

end Scheme

/-- `def:pir`: the PIR task for `n` records, `f(DB, i) = DB_i`, with databases `{0,1}^n`. -/
def pirTask (n : ℕ) : Bits n → Fin n → F2 :=
  fun x i => x i

/-- `def:pir`: an `s`-server PIR scheme for `n` records. -/
abbrev PIRScheme (n s : ℕ) := Scheme (Bits n) (Fin n) F2 s

end DesignPIR
