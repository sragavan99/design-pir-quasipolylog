import DesignPIR.Defs.CommonPreprocessing
import DesignPIR.Defs.WordRAM

/-!
# Address-bounded running time on a word RAM

The admission condition of `def:word-ram` is `n + B ≤ 2^W`, where `B` bounds every
executed load and store. The program is fixed across all admitted word lengths. Its inputs
and outputs use the packed bit strings of `WordRAM.pack` and the list representation of
`Program.ComputesListInTime`.

The instruction-level differences from `def:word-ram` are as follows. In `Basis.standard`,
addition, multiplication and left shift fault on overflow, and subtraction below zero gives
zero. Division by zero gives zero, and remainder by zero gives the dividend. A right shift
by at least `W` positions gives zero, and a left shift by at least `W` positions faults unless
the operand is zero. There is no instruction returning the high word of a product. The
`width` instruction reads the supplied word length. Each such operation can be simulated
in a constant number of steps on the paper's word RAM.

The packed list interface starts its input at address `1`, with a length at address `0`.
The client receives its uniform seed as packed input and can instead draw words when
first accessed. Halting returns the address of a length-prefixed output list that fits
in memory. The address check counts the program's explicit loads and stores and the returned
list. Materializing
the returned list costs a constant number of steps per word, including drawing unread seed
words returned as output. The simulation can reserve space for the packed seed and output
within the stated address orders of the PIR schemes. Reconstruction receives the target and
seed so it can recompute the client's state. Separate time bounds for query and reconstruction
give a joint bound up to a factor of two.

Besides the explicit loads and stores, the address bound covers the returned output list,
from its length header at the returned address to its last entry.
-/

namespace DesignPIR.WordRAM

open Cslib.WordRAM

/-- `def:word-ram`, the returned output: whenever `p` halts on `input` at word length `W`,
returning address `v`, the length-prefixed list stored at `v` occupies addresses below
`bound`. These are `v` for its length and `v + 1, …, v + ℓ` for its `ℓ` entries, so the
condition is `v + ℓ < bound`. -/
def ReturnsBelow {r : ℕ} (W : ℕ) (p : Program Basis.standard r) (input : List ℕ)
    (bound : ℕ) : Prop :=
  ∀ (t : State r) (m v : ℕ), Runs W p (.init input) t m → step W p t = .halt v →
    v + (outputList t.data.mem v).length < bound

/-- The program runs within `T` steps using addresses strictly below `B`. At every word
length allowed by `def:word-ram`, all encoded inputs must fit, the program must return
the output within the time budget, and every executed load and store must respect `B`.
So must the returned list, from its length header at the returned address to its last
entry (`ReturnsBelow`).
This replaces `RunsWithin` in the paper's running-time statements. -/
def RunsWithinAddressBound {α : Type} {r : ℕ} (p : Program Basis.standard r) (n B : ℕ)
    (enc : ℕ → α → List ℕ) (f : ℕ → α → List ℕ) (T : ℕ) : Prop :=
  ∀ W : ℕ, n + B ≤ 2 ^ W →
    (∀ a : α, InputFits W (enc W a)) ∧
      p.ComputesListInTime enc (fun _ _ => T) (fun _ w => w = W) (f W) ∧
      ∀ a : α, AddressesBelow W p (enc W a) B
        ∧ ReturnsBelow W p (enc W a) B

variable {n s r : ℕ}

/-- The polynomial address allowance in the total communication `C` from
the paragraph “Memory and addresses” in “Running times”. -/
noncomputable def clientAddressBound (C : ℕ) (K : ℝ) (degree : ℕ) : ℕ :=
  ⌊K * ((C : ℝ) + 1) ^ degree⌋₊

/-- The address allowance in `n` and the common storage length `dlen` from
the paragraph “Memory and addresses” in “Running times”. -/
noncomputable def storedAddressBound (n dlen : ℕ) (K : ℝ) : ℕ :=
  ⌊K * ((n : ℝ) + dlen)⌋₊

/-- The address-bounded replacement for `ClientQueryWithin`, with the packed queries
for every target and every seed. -/
def ClientQueryWithinAddressBound (p : Program Basis.standard r)
    (P : CommonPreprocessedPIRScheme n s) (B T : ℕ) : Prop :=
  RunsWithinAddressBound p n B (queryInput P.toPreprocessedPIRScheme)
    (fun W a => packAll W (P.query a.1 a.2)) T

/-- The address-bounded replacement for `ClientReconstructWithin`, with reconstruction
on every packed tuple of answers. -/
def ClientReconstructWithinAddressBound (p : Program Basis.standard r)
    (P : CommonPreprocessedPIRScheme n s) (B T : ℕ) : Prop :=
  RunsWithinAddressBound p n B (reconstructInput P.toPreprocessedPIRScheme)
    (fun _ a => [(P.reconstruct a.1 a.2.1 a.2.2).val]) T

/-- The address-bounded server computation at `b`, from the common packed `DB'`, for
every database and query. A bound may depend on the depth of this server's leaf. -/
def ServerAtWithinAddressBound (p : Program Basis.standard r)
    (P : CommonPreprocessedPIRScheme n s) (b : Fin s) (B T : ℕ) : Prop :=
  RunsWithinAddressBound p n B (serverInput P.toPreprocessedPIRScheme b)
    (fun W a => pack W (P.answer b (P.prep a.1) a.2)) T

/-- The address-bounded replacement for `ServerWithin`, with a common time allowance
for every server. -/
def ServerWithinAddressBound (p : Program Basis.standard r)
    (P : CommonPreprocessedPIRScheme n s) (B T : ℕ) : Prop :=
  ∀ b : Fin s, ServerAtWithinAddressBound p P b B T

/-- The replacement for `ServerFromDBWithin` with the word-length admission rule of
`def:word-ram`. The input contains the packed database in place of `DB'`, and the output
is the composed answer from that database. -/
def ServerFromDBWithinAddressBound (p : Program Basis.standard r)
    (P : CommonPreprocessedPIRScheme n s) (B T : ℕ) : Prop :=
  ∀ b : Fin s, RunsWithinAddressBound p n B (serverDBInput P.toPreprocessedPIRScheme b)
    (fun W a => pack W (P.answer b (P.prep a.1) a.2)) T

/-- The address-bounded replacement for `PrepWithin`. One computation from `n` and
the packed database returns the common packed `DB'`. -/
def PrepWithinAddressBound (p : Program Basis.standard r)
    (P : CommonPreprocessedPIRScheme n s) (B T : ℕ) : Prop :=
  RunsWithinAddressBound p n B (fun W x => [n] ++ pack W x) (fun W x => pack W (P.prep x)) T

/-- The scheme's lengths, with one stored length after the seed, query and answer
lengths. This replaces `schemeLengths` for common preprocessing. -/
def commonSchemeLengths (P : CommonPreprocessedPIRScheme n s) : List ℕ :=
  clientLengths P.toPreprocessedPIRScheme ++ [P.dlen]

/-- The address-bounded replacement for `LengthsWithin`; the program obtains the scheme's
lengths from `n` alone. -/
def LengthsWithinAddressBound (p : Program Basis.standard r)
    (P : CommonPreprocessedPIRScheme n s) (B T : ℕ) : Prop :=
  RunsWithinAddressBound p n B (fun _ (_ : Unit) => [n]) (fun _ _ => commonSchemeLengths P) T

/-- The address-bounded replacement for `ClientLengthsWithin`; the program obtains the seed,
query and answer lengths from `n` alone. -/
def ClientLengthsWithinAddressBound (p : Program Basis.standard r)
    (P : CommonPreprocessedPIRScheme n s) (B T : ℕ) : Prop :=
  RunsWithinAddressBound p n B (fun _ (_ : Unit) => [n])
    (fun _ _ => clientLengths P.toPreprocessedPIRScheme) T

end DesignPIR.WordRAM
