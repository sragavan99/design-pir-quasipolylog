import DesignPIR.Defs.Schemes

/-! # Conditional disclosure, private products and forbidden-graph secret sharing -/

namespace DesignPIR

open Classical in
/-- The probability mass of a value under a uniform seed in `def:cds`, `def:ss` and
`def:private-product`: the number of seeds giving the value divided by the number of seeds. -/
noncomputable def uniformFiberProb {Seed Out : Type} [Fintype Seed] [Nonempty Seed]
    (sample : Seed → Out) (value : Out) : ENNReal :=
  ((Finset.univ.filter fun ρ => sample ρ = value).card : ENNReal) / Fintype.card Seed

/-- `def:cds`. Each sender sees its own input, the secret bit and a uniform seed shared by all
senders. The referee knows all inputs and receives the string of fixed length from each sender. -/
structure CDSProtocol {Party : Type} [Fintype Party] (Input : Party → Type) where
  /-- Common seeds, sampled uniformly. -/
  Seed : Type
  [seedFintype : Fintype Seed]
  [seedNonempty : Nonempty Seed]
  /-- The length of each sender's message. -/
  len : Party → ℕ
  /-- The message depends only on the local input, the secret and the seed. -/
  send : (j : Party) → Input j → F2 → Seed → Bits (len j)
  /-- The referee's output from the full input and the messages. -/
  referee : ((j : Party) → Input j) → ((j : Party) → Bits (len j)) → F2

attribute [instance] CDSProtocol.seedFintype CDSProtocol.seedNonempty

namespace CDSProtocol

variable {Party : Type} [Fintype Party] {Input : Party → Type}

/-- `def:cds`. The messages received by the referee under the given input, secret and seed. -/
def transcript (P : CDSProtocol Input) (x : (j : Party) → Input j) (σ : F2) (ρ : P.Seed) :
    (j : Party) → Bits (P.len j) :=
  fun j => P.send j (x j) σ ρ

/-- `def:cds`. For every seed the referee recovers the secret whenever the predicate is one. -/
def Correct (P : CDSProtocol Input) (f : ((j : Party) → Input j) → F2) : Prop :=
  ∀ x, f x = 1 → ∀ σ ρ, P.referee x (P.transcript x σ ρ) = σ

/-- `def:cds`. At each input on which the predicate is zero, every joint message value has the
same probability under both secrets. -/
def Private (P : CDSProtocol Input) (f : ((j : Party) → Input j) → F2) : Prop :=
  ∀ x, f x = 0 → ∀ m : (j : Party) → Bits (P.len j),
    uniformFiberProb (P.transcript x 0) m = uniformFiberProb (P.transcript x 1) m

/-- `def:cds`. Communication is the total length of the messages. -/
def comm (P : CDSProtocol Input) : ℕ :=
  ∑ j, P.len j

end CDSProtocol

/-- `def:cds`. Two input types indexed by party: `none` is Alice and `some 0` is Bob. -/
abbrev TwoPartyInputs (X Y : Type) : Option (Fin 1) → Type
  | none => X
  | some _ => Y

/-- `def:cds`. Two-party index CDS on `n` records, with the database held by Alice and the
index held by Bob. -/
abbrev IndexCDS (n : ℕ) := CDSProtocol (TwoPartyInputs (Bits n) (Fin n))

/-- `def:cds`. The index predicate is the record of Alice's database at Bob's index. -/
def indexPredicate (n : ℕ) (x : (j : Option (Fin 1)) → TwoPartyInputs (Bits n) (Fin n) j) : F2 :=
  pirTask n (x none) (x (some 0))

/-- `def:cds`. A partition is represented by the map assigning each position to its holder.
Alice (`none`) holds the database. Holder `some j` holds a word on its part of the partition. -/
abbrev SplitIndexInputs (Alphabet : Type) [Fintype Alphabet] {w p : ℕ}
    (_hw : 1 ≤ w) (_hp : 1 ≤ p) (part : Fin w → Fin p) : Option (Fin p) → Type
  | none => (Fin w → Alphabet) → F2
  | some j => {k : Fin w // part k = j} → Alphabet

/-- `def:cds`. The predicate for split-index disclosure reads the record at the word assembled
from the holders' input restrictions. -/
def splitIndexPredicate {Alphabet : Type} [Fintype Alphabet] {w p : ℕ}
    (hw : 1 ≤ w) (hp : 1 ≤ p) (part : Fin w → Fin p)
    (x : (j : Option (Fin p)) → SplitIndexInputs Alphabet hw hp part j) : F2 :=
  x none (fun k => x (some (part k)) ⟨k, rfl⟩)

/-- `def:cds`. A protocol for split-index disclosure with Alice and `p ≥ 1` holders
on words of length `w ≥ 1` over a finite alphabet. -/
abbrev SplitIndexCDS (Alphabet : Type) [Fintype Alphabet] {w p : ℕ}
    (hw : 1 ≤ w) (hp : 1 ≤ p) (part : Fin w → Fin p) :=
  CDSProtocol (SplitIndexInputs Alphabet hw hp part)

/-- `def:private-product`. Each of the `p ≥ 1` senders holds a bit and knows the two
common bits and the uniform shared seed. The referee only sees the messages. -/
structure PrivateProductProtocol (p : ℕ) where
  /-- At least one party is required. -/
  parties_pos : 1 ≤ p
  /-- Common seeds, sampled uniformly. -/
  Seed : Type
  [seedFintype : Fintype Seed]
  [seedNonempty : Nonempty Seed]
  /-- The length of each sender's message. -/
  len : Fin p → ℕ
  /-- The message as a function of the local bit, α, μ, and the seed. -/
  send : (j : Fin p) → F2 → F2 → F2 → Seed → Bits (len j)
  /-- The referee's output depends only on the messages. -/
  referee : ((j : Fin p) → Bits (len j)) → F2

attribute [instance] PrivateProductProtocol.seedFintype PrivateProductProtocol.seedNonempty

namespace PrivateProductProtocol

variable {p : ℕ}

/-- `def:private-product`. The messages for local bits `x`, common bits `α, μ` and seed `ρ`. -/
def transcript (P : PrivateProductProtocol p) (x : Bits p) (α μ : F2) (ρ : P.Seed) :
    (j : Fin p) → Bits (P.len j) :=
  fun j => P.send j (x j) α μ ρ

/-- `def:private-product`. The bit to be computed is `μ + α * ∏ j, x j`. -/
def output (x : Bits p) (α μ : F2) : F2 :=
  μ + α * ∏ j, x j

/-- `def:private-product`. The referee computes the required bit for every input and seed. -/
def Correct (P : PrivateProductProtocol p) : Prop :=
  ∀ x α μ ρ, P.referee (P.transcript x α μ ρ) = output x α μ

/-- `def:private-product`. A simulator given only the output bit reproduces the law of the
message tuple. The simulator can reuse the protocol's uniform seed space because every bit
is the output on some fixed input, by taking `α = 0` and `μ` equal to that bit. -/
def Private (P : PrivateProductProtocol p) : Prop :=
  ∃ sim : F2 → P.Seed → (j : Fin p) → Bits (P.len j), ∀ x α μ m,
    uniformFiberProb (P.transcript x α μ) m =
      uniformFiberProb (sim (output x α μ)) m

/-- `def:private-product`. Communication is the total length of the messages, denoted `K_p`. -/
def comm (P : PrivateProductProtocol p) : ℕ :=
  ∑ j, P.len j

end PrivateProductProtocol

/-- `def:ss`. A dealer uses a uniform common seed to give one bit string to each vertex.
The recovery and hiding requirements for a graph are expressed by `ForbiddenGraphSS.Valid`. -/
structure ForbiddenGraphSS (v : ℕ) where
  /-- The dealer's uniformly sampled seed. -/
  Seed : Type
  [seedFintype : Fintype Seed]
  [seedNonempty : Nonempty Seed]
  /-- The share of each vertex as a function of the secret bit and seed. -/
  share : F2 → Seed → Fin v → List F2

attribute [instance] ForbiddenGraphSS.seedFintype ForbiddenGraphSS.seedNonempty

namespace ForbiddenGraphSS

variable {v : ℕ}

/-- `def:ss`. The shares received by the vertices in `K`. -/
def view (S : ForbiddenGraphSS v) (K : Finset (Fin v)) (σ : F2) (ρ : S.Seed) : K → List F2 :=
  fun x => S.share σ ρ x

/-- `def:ss`. A set recovers the secret if a fixed function of its shares outputs the secret
for both secrets and every seed. -/
def Recovers (S : ForbiddenGraphSS v) (K : Finset (Fin v)) : Prop :=
  ∃ recover : (K → List F2) → F2, ∀ σ ρ, recover (S.view K σ ρ) = σ

/-- `def:ss`. A set hides the secret if its joint share probabilities agree for both secrets. -/
def Hides (S : ForbiddenGraphSS v) (K : Finset (Fin v)) : Prop :=
  ∀ m : K → List F2, uniformFiberProb (S.view K 0) m = uniformFiberProb (S.view K 1) m

/-- `def:ss`. Valid sharing requires at least two vertices. Distinct nonadjacent
pairs and sets of at least three vertices recover. Singletons and edges hide. -/
def Valid (S : ForbiddenGraphSS v) (Γ : SimpleGraph (Fin v)) : Prop :=
  2 ≤ v ∧
  (∀ x y, x ≠ y → ¬ Γ.Adj x y → S.Recovers {x, y}) ∧
  (∀ K : Finset (Fin v), 3 ≤ K.card → S.Recovers K) ∧
  (∀ x, S.Hides {x}) ∧
  (∀ x y, Γ.Adj x y → S.Hides {x, y})

/-- `def:ss`. Share size is the maximum bit length over the shares that can be sent. -/
def shareSize (S : ForbiddenGraphSS v) : ℕ :=
  (Finset.univ : Finset (F2 × S.Seed × Fin v)).sup fun (σ, ρ, x) => (S.share σ ρ x).length

end ForbiddenGraphSS

end DesignPIR
