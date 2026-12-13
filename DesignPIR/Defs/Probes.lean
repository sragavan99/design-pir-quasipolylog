import DesignPIR.Defs.RowPoly
import DesignPIR.Defs.Schemes

/-!
# PIR with preprocessing and the two probe models
-/

namespace DesignPIR

/-- `def:raw-probe` and `def:xor-probe`. Each server stores a fixed-length bit string computed
from the database alone. The client draws a uniform `slen`-bit seed, sends every query in one
round, and reconstructs from the target, the seed, and the answers. -/
structure PreprocessedPIRScheme (n s : ℕ) where
  /-- The length of the uniform seed. -/
  slen : ℕ
  /-- The number of stored bits at server `b`. -/
  dlen : Fin s → ℕ
  /-- The number of query bits sent to server `b`. -/
  qlen : Fin s → ℕ
  /-- The number of answer bits returned by server `b`. -/
  alen : Fin s → ℕ
  /-- Each server's deterministic preprocessing of the database. -/
  prep : (b : Fin s) → Bits n → Bits (dlen b)
  /-- The queries determined by the target and seed. -/
  query : Fin n → Bits slen → (b : Fin s) → Bits (qlen b)
  /-- An answer computed from the stored string and the query. -/
  answer : (b : Fin s) → Bits (dlen b) → Bits (qlen b) → Bits (alen b)
  /-- Reconstruction with client state given by the target and the seed. -/
  reconstruct : Fin n → Bits slen → ((b : Fin s) → Bits (alen b)) → F2

/-- `def:pir` for preprocessing as in `def:raw-probe` and `def:xor-probe`. Use the composed
answer `answer b (prep b x) q` and store `(i, ω)` as the client state. -/
def PreprocessedPIRScheme.toPIRScheme {n s : ℕ} (P : PreprocessedPIRScheme n s) : PIRScheme n s where
  Seed := Bits P.slen
  State := Fin n × Bits P.slen
  qlen := P.qlen
  alen := P.alen
  query i ω := ((i, ω), P.query i ω)
  answer b x q := P.answer b (P.prep b x) q
  reconstruct st answers := P.reconstruct st.1 st.2 answers

/-- `def:raw-probe`. For each query, a tuple of positions gives the entire answer by reading
the stored bits in tuple order, for every database. The tuple has one position per answer bit,
so the answer length is also the number of probes. Positions may repeat. -/
def ReadsOnly {DB : Type} {d q a : ℕ} (prep : DB → Bits d) (answer : DB → Bits q → Bits a) : Prop :=
  ∃ addr : Bits q → Fin a → Fin d, ∀ x query, answer x query = fun i => prep x (addr query i)

/-- `def:xor-probe`. A circuit with `p` input bits, `g` fan-in-two XOR gates and `a` output bits.
The gates are in topological order. Each operand is an input or an earlier gate, and each
output is zero (`none`), an input or a gate. -/
structure XorCircuit (p g a : ℕ) where
  /-- The two operands of each gate, in the order of the gates. -/
  gateInputs : (i : Fin g) → (Fin p ⊕ Fin i.val) × (Fin p ⊕ Fin i.val)
  /-- The source of each output bit. -/
  outputs : Fin a → Option (Fin p ⊕ Fin g)

/-- `def:xor-probe`. The bit at a gate is the sum in `F₂` of the bits at its two operands. -/
def XorCircuit.gateValue {p g a : ℕ} (C : XorCircuit p g a) (input : Bits p) (i : Fin g) : F2 :=
  let value : Fin p ⊕ Fin i.val → F2
    | .inl j => input j
    | .inr j => C.gateValue input ⟨j.val, j.isLt.trans i.isLt⟩
  value (C.gateInputs i).1 + value (C.gateInputs i).2
termination_by i.val

/-- `def:xor-probe`. Evaluate the circuit on the tuple of bits read in the probe order. -/
def XorCircuit.eval {p g a : ℕ} (C : XorCircuit p g a) (input : Bits p) : Bits a := fun i =>
  match C.outputs i with
  | none => 0
  | some (.inl j) => input j
  | some (.inr j) => C.gateValue input j

/-- `def:xor-probe`. A query determines `p` addresses. One circuit with `g` XOR gates computes
the answer from the bits at those addresses for every database and query. -/
def ReadsWithXor {DB : Type} {d q a : ℕ} (prep : DB → Bits d) (answer : DB → Bits q → Bits a)
    (p g : ℕ) : Prop :=
  ∃ (addr : Bits q → Fin p → Fin d) (C : XorCircuit p g a),
    ∀ x query, answer x query = C.eval (fun i => prep x (addr query i))

/-- `thm:depir-two`. The two-server conclusion for a given scheme, with correctness, privacy,
a communication bound at each server, and bounds on stored bits, probes and XOR gates. -/
def PreprocessedPIRScheme.DepirTwoConclusion {n : ℕ} (P : PreprocessedPIRScheme n 2)
    (α ε C Kstorage Kanswer : ℝ) : Prop :=
  P.toPIRScheme.Correct (pirTask n) ∧ P.toPIRScheme.TPrivate 1 ∧
    ∀ b : Fin 2,
      ((P.qlen b + P.alen b : ℕ) : ℝ) ≤ (2 : ℝ) ^ (C * loglog n ^ 3) ∧
      (P.dlen b : ℝ) ≤ Kstorage * (n : ℝ) ^ α ∧
      ∃ p g : ℕ, (p : ℝ) ≤ Kanswer * (n : ℝ) ^ ε ∧ (g : ℝ) ≤ Kanswer * (n : ℝ) ^ ε ∧
        ReadsWithXor (P.prep b) (P.toPIRScheme.answer b) p g

/-- `thm:depir-t`. The conclusion for a given scheme with `t + 1` servers. Communication is
total, with `r = ⌈log₂(t + 1)⌉` in its exponent. Storage, probes and gates are bounded at each
server. -/
def PreprocessedPIRScheme.DepirTConclusion {n t : ℕ} (P : PreprocessedPIRScheme n (t + 1))
    (α ε C Kstorage Kanswer : ℝ) : Prop :=
  P.toPIRScheme.Correct (pirTask n) ∧ P.toPIRScheme.TPrivate t ∧
    (P.toPIRScheme.comm : ℝ) ≤ (2 : ℝ) ^ (C * loglog n ^ (2 * Nat.clog 2 (t + 1) + 1)) ∧
    ∀ b : Fin (t + 1), (P.dlen b : ℝ) ≤ Kstorage * (n : ℝ) ^ α ∧
      ∃ p g : ℕ, (p : ℝ) ≤ Kanswer * (n : ℝ) ^ ε ∧ (g : ℝ) ≤ Kanswer * (n : ℝ) ^ ε ∧
        ReadsWithXor (P.prep b) (P.toPIRScheme.answer b) p g

/-- `thm:intro-depir`. The introductory two-server conclusion on correctness, privacy, total
communication, and the length of the string stored by each server. -/
def PreprocessedPIRScheme.IntroDepirConclusion {n : ℕ} (P : PreprocessedPIRScheme n 2)
    (α C Kstorage : ℝ) : Prop :=
  P.toPIRScheme.Correct (pirTask n) ∧ P.toPIRScheme.TPrivate 1 ∧
    (P.toPIRScheme.comm : ℝ) ≤ (2 : ℝ) ^ (C * loglog n ^ 3) ∧
    ∀ b : Fin 2, (P.dlen b : ℝ) ≤ Kstorage * (n : ℝ) ^ α

end DesignPIR
