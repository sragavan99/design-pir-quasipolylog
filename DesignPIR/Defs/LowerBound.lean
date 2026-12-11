import DesignPIR.Defs.Schemes

/-!
# Two-server schemes with affine reconstruction

The model of `def:lb-model`. The query types are indexed by server and countable. For each target
there is an arbitrary probability distribution on query pairs (a Mathlib `PMF`, so any real
weights and finite or countably infinite support), and the answer functions are arbitrary.
Expected lengths, entropies, upload and communication take values in `ℝ≥0∞`, so that an
infinite expectation or an unbounded query length is `⊤`, never a junk value.
-/

namespace DesignPIR

open scoped ENNReal

/-- `def:lb-model`: the data for a two-server scheme over a field `F` on `n` bits. The query
types are indexed by server, so queries in different servers' sets are distinguished by their
server. For each target `i`, `law i` is the distribution `μ_i` of the query pair. -/
structure LowerBoundScheme (F : Type) (n : ℕ) where
  /-- The countable query set `𝒬_b` of server `b`. -/
  Query : Fin 2 → Type
  [queryCountable : ∀ b, Countable (Query b)]
  /-- The number `ℓ_b` of field elements in each answer of server `b`. -/
  alen : Fin 2 → ℕ
  /-- The distribution `μ_i` of the query pair for target `i`. -/
  law : Fin n → PMF ((b : Fin 2) → Query b)
  /-- The answer of server `b` on a binary database and a query. -/
  answer : (b : Fin 2) → Bits n → Query b → Fin (alen b) → F

attribute [instance] LowerBoundScheme.queryCountable

namespace LowerBoundScheme

variable {F : Type} {n : ℕ}

/-- `def:lb-model`: the distribution `π_b` of the query to server `b` when the target is `i`,
the marginal of `μ_i`. -/
noncomputable def marginal (P : LowerBoundScheme F n) (i : Fin n) (b : Fin 2) :
    PMF (P.Query b) :=
  (P.law i).map fun q => q b

/-- `def:lb-model`, privacy: for each server, the distribution of its query is the same for
every target. -/
def Private (P : LowerBoundScheme F n) : Prop :=
  ∀ (b : Fin 2) (i i' : Fin n), P.marginal i b = P.marginal i' b

/-- `def:lb-model`, the affine reconstruction identity for a specified target, query pair,
coefficient vectors and offset. A binary database bit is read as `0` or `1` in `F`. -/
def Reconstructs [Field F] (P : LowerBoundScheme F n) (i : Fin n) (q : (b : Fin 2) → P.Query b)
    (v : (b : Fin 2) → Fin (P.alen b) → F) (θ : F) : Prop :=
  ∀ DB : Bits n,
    (∑ b, v b ⬝ᵥ P.answer b DB (q b)) + θ = if DB i = 1 then 1 else 0

/-- `def:lb-model`, linear reconstruction: every query pair for a target (a pair of positive
probability under `μ_i`) admits affine reconstruction of that record for all databases. -/
def LinearReconstruction [Field F] (P : LowerBoundScheme F n) : Prop :=
  ∀ (i : Fin n) (q : (b : Fin 2) → P.Query b), q ∈ (P.law i).support →
    ∃ v θ, P.Reconstructs i q v θ

/-- `lem:unit-linearize`: column `j` of the answer matrix is the difference between the
answer on the unit database `e_j` and the answer on the zero database. -/
def answerMatrix [Field F] (P : LowerBoundScheme F n) (b : Fin 2) (q : P.Query b) :
    Matrix (Fin (P.alen b)) (Fin n) F :=
  fun r j => P.answer b (Pi.single j 1) q r - P.answer b 0 q r

/-- The parameter `ℓ = max{1, ℓ₁, ℓ₂}` of `lem:transcendence-bound` and `thm:linear-lb`. -/
def answerCap (P : LowerBoundScheme F n) : ℕ :=
  max 1 (max (P.alen 0) (P.alen 1))

/-- `lem:transcendence-bound`: the probability `π_b(H)` of the finite query set `H` at server
`b`, read off target `i`. Under privacy it is the same for every target. -/
noncomputable def queryMass (P : LowerBoundScheme F n) (i : Fin n) (b : Fin 2)
    (H : Finset (P.Query b)) : ℝ :=
  ((P.marginal i b).toOuterMeasure (H : Set (P.Query b))).toReal

/-- `def:lb-model`, upload: the largest total length of the two encoded queries over all
targets and their query pairs, `⊤` if the lengths are unbounded. Each server has its own
injective binary encoding. -/
noncomputable def upload (P : LowerBoundScheme F n)
    (code : (b : Fin 2) → P.Query b ↪ List Bool) : ℝ≥0∞ :=
  ⨆ (i : Fin n) (q : (b : Fin 2) → P.Query b) (_ : q ∈ (P.law i).support),
    ((∑ b, (code b (q b)).length : ℕ) : ℝ≥0∞)

/-- `def:lb-model`, communication: the upload plus the fixed total answer length in bits.
Each field symbol is encoded with `⌈log₂ |F|⌉` bits. -/
noncomputable def comm [Finite F] (P : LowerBoundScheme F n)
    (code : (b : Fin 2) → P.Query b ↪ List Bool) : ℝ≥0∞ :=
  P.upload code + ((∑ b, P.alen b * ⌈Real.logb 2 (Nat.card F)⌉₊ : ℕ) : ℝ≥0∞)

/-- `thm:linear-lb`: `a = log₂(|𝒬₁| + |𝒬₂|)` for finite query types. -/
noncomputable def queryLogCard (P : LowerBoundScheme F n) [Finite (P.Query 0)]
    [Finite (P.Query 1)] : ℝ :=
  Real.logb 2 (Nat.card (P.Query 0) + Nat.card (P.Query 1) : ℕ)

/-- `thm:linear-lb`(3): the expected encoded length of the query to server `b` when the target
is `i`, `⊤` if it is infinite. -/
noncomputable def expectedLength (P : LowerBoundScheme F n)
    (code : (b : Fin 2) → P.Query b ↪ List Bool) (i : Fin n) (b : Fin 2) : ℝ≥0∞ :=
  ∑' q, P.marginal i b q * ((code b q).length : ℝ≥0∞)

/-- `thm:linear-lb`(3): the Shannon entropy in bits of the query to server `b` when the target
is `i`, the expectation of `-log₂ π_b(q)`; `⊤` if it is infinite. -/
noncomputable def entropy (P : LowerBoundScheme F n) (i : Fin n) (b : Fin 2) : ℝ≥0∞ :=
  ∑' q, P.marginal i b q * ENNReal.ofReal (-Real.logb 2 (P.marginal i b q).toReal)

end LowerBoundScheme

end DesignPIR
