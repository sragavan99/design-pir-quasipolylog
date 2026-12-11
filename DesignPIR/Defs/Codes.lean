import DesignPIR.Defs.Schemes

/-!
# XOR decoders and distributed point functions

From “Codes, distributed point functions and secret sharing” in the paper.
-/

namespace DesignPIR

/-- `def:ldc`. On each target an `s`-query XOR decoder samples a tuple of codeword
positions and sums the selected bits in `F₂`. The number of message bits, the number of
queries and the code length are positive. The position type can be `Fin N` or any other
finite indexing of the same length. -/
structure XorDecoder {n : ℕ} {Pos : Type} [Fintype Pos]
    (C : Bits n → Pos → F2) (s : ℕ)
    (_records : 1 ≤ n) (_queries : 1 ≤ s) (_positions : Nonempty Pos) where
  /-- The distribution on query tuples for the target. -/
  dist : Fin n → PMF (Fin s → Pos)

namespace XorDecoder

variable {n s : ℕ} {Pos : Type} [Fintype Pos] {C : Bits n → Pos → F2}
variable {hn : 1 ≤ n} {hs : 1 ≤ s} {hPos : Nonempty Pos}

/-- `def:ldc`. The XOR decoder is exact when it recovers the target bit on every tuple in
the support of the decoder's distribution. -/
def Exact (D : XorDecoder C s hn hs hPos) : Prop :=
  ∀ (x : Bits n) (i : Fin n) (ν : Fin s → Pos), ν ∈ (D.dist i).support →
    (∑ b, C x (ν b)) = x i

/-- `def:ldc`. The XOR decoder is perfectly smooth when every coordinate of the query
tuple is uniform on the entire set of positions, for every target. -/
def PerfectlySmooth (D : XorDecoder C s hn hs hPos) : Prop :=
  ∀ (i : Fin n) (b : Fin s) (p : Pos),
    (D.dist i).map (fun ν => ν b) p = (Fintype.card Pos : ENNReal)⁻¹

end XorDecoder

/-- `def:dpf`. The point function with value `g` at `i` and zero elsewhere. -/
def pointFunction {n : ℕ} {G : Type} [Zero G] (i : Fin n) (g : G) (z : Fin n) : G :=
  if z = i then g else 0

/-- `def:dpf`. An `s`-party distributed point function has a generator using a uniform
seed from a finite nonempty set and a deterministic evaluator for each party. The numbers of
records and parties are positive, and each party's keys belong to a fixed finite set of bit
strings. -/
structure DPF (n s : ℕ) (G : Type) [AddCommGroup G] [Fintype G]
    (_records : 1 ≤ n) (_parties : 1 ≤ s) where
  /-- The finite nonempty carrier of the uniform seed. -/
  Seed : Type
  [seedFintype : Fintype Seed]
  [seedNonempty : Nonempty Seed]
  /-- The admissible bit strings for each key. -/
  keys : Fin s → Finset (List F2)
  /-- The generator on a target, point value and seed. -/
  gen : Fin n → G → Seed → (b : Fin s) → keys b
  /-- Each party's deterministic evaluator on its key and a position. -/
  eval : (b : Fin s) → keys b → Fin n → G

attribute [instance] DPF.seedFintype DPF.seedNonempty

namespace DPF

variable {n s : ℕ} {G : Type} [AddCommGroup G] [Fintype G] {hn : 1 ≤ n} {hs : 1 ≤ s}

/-- `def:dpf`. The sum of the evaluations is the point function on every seed. -/
def Correct (D : DPF n s G hn hs) : Prop :=
  ∀ (i : Fin n) (g : G) (ω : D.Seed) (z : Fin n),
    (∑ b, D.eval b (D.gen i g ω b) z) = pointFunction i g z

open Classical in
/-- `def:dpf`. Each key has the same marginal law at all pairs of target and point value.
With a uniform seed this is equality of the sizes of the corresponding fibers. -/
def PerfectlySecure (D : DPF n s G hn hs) : Prop :=
  ∀ (b : Fin s) (i i' : Fin n) (g g' : G) (k : D.keys b),
    (Finset.univ.filter fun ω => D.gen i g ω b = k).card =
      (Finset.univ.filter fun ω => D.gen i' g' ω b = k).card

/-- `def:dpf`. The largest length of a key the generator outputs, over all parties. -/
def keySize (D : DPF n s G hn hs) : ℕ :=
  (Finset.univ : Finset (Fin n × G × D.Seed)).sup fun ⟨i, g, ω⟩ =>
    Finset.univ.sup fun b => (D.gen i g ω b).val.length

end DPF

end DesignPIR
