import Mathlib
import CslibFrontier.Computability.WordRAM.ListOutput
import CslibFrontier.Computability.WordRAM.Time
import DesignPIR.Defs.Probes

/-!
# Running times on a word RAM (`def:word-ram`)

This file states what it means for a party of a scheme with preprocessing
(`PreprocessedPIRScheme`) to run within a number of steps on a word RAM. It uses the word RAM of
cslib-frontier (`Cslib.WordRAM`) with its standard basis.

## Correspondence with the paper

* **The machine.** `Program Basis.standard r` is a program with `r` registers and a memory of
  words. Its instructions are those of `def:word-ram` with these differences: an addition,
  multiplication or left shift whose result does not fit a word faults instead of wrapping; a
  subtraction below zero gives `0`; division by zero gives `0`, and the remainder of a division
  by zero is the dividend (`x mod 0 = x`); a right shift by at least `W` places gives `0`, and a
  left shift by at least `W` places faults unless the shifted word is `0` (the paper shifts only
  by fewer than `W` places); there is no instruction for the high word of a product; and a
  program may read the word length `W` (the paper gives `W` to every party as input). Each
  instruction of this machine is simulated by `O(1)` steps of the machine of `def:word-ram`, so
  a running time proved here gives the paper's bound up to a constant factor, and the number of
  output words (see "Outputs") (`CORRESPONDENCE.md`: Stronger, up to constant factors).
* **Packing.** A bit string is stored packed in consecutive words, as in `def:word-ram`:
  `pack W x` puts bit `kW + j` of `x` into word `k` as the coefficient of `2 ^ j`, and pads the
  last word with zeros.
* **Inputs.** A party's input is a list of words, placed at addresses `1, 2, …` with its length
  at address `0` (cslib-frontier's `State.init`). Each party receives `n`, and: the client the
  target `i` and its packed seed (`Query`), and also the packed answers (`Reconstruct`); server
  `b` the number `b`, its packed query and its packed stored string `DB'_b`; the preprocessing
  of server `b` the number `b` and the packed database. Nothing else is given: every object the
  party uses is computed within its time. Placing the input is free, as in cslib-frontier: a
  program pays one instruction for each word it loads (the length at address `0` included) and
  nothing for a word it never reads.
* **Randomness.** The client's seed is part of its input; the schemes' seeds are uniform bit
  strings (`PreprocessedPIRScheme.slen`). The paper's client draws a uniform random word in one
  step; here the seed is in memory from the start and the client pays one step for each seed
  word it loads. A client bound `T` proved here gives the paper's client a bound
  `O(T + q)`, where `q` is the number of words of its queries: the paper's client can draw each
  seed word when it first reads it, which leaves the distribution of everything the parties see
  unchanged, at a constant cost per access; the term `q` is there because a program here may
  return seed words as part of its queries without loading them (see "Outputs"). The paper's
  client bounds exceed its communication, so they are unaffected.
* **The client's state.** `Reconstruct` receives the target and the seed, and recomputes the
  state that `Query` kept; this at most doubles the client's time. The paper bounds `Query` and
  `Reconstruct` together; here each is bounded separately, which is the same up to a factor 2.
* **Outputs.** A party returns a list of words by its address in memory (`ExecutesList`, as in
  cslib-frontier): the client's `Query` the packed queries, server by server; `Reconstruct` the
  output bit as one word; a server its packed answer; the preprocessing the packed `DB'_b`.
  Returning by an address costs nothing, and the returned words may be part of the input: a
  party of the paper that writes its output out pays at most one more step per output word,
  which the bounds of the paper's schemes exceed.
* **Uniformity.** A statement quantifies one program per role before `n` (after the fixed
  parameters such as `t` and `ε`), so each party runs one algorithm for all `n`. Together with the
  lengths (below), the programs fix the scheme's maps on the inputs of their roles: the queries on
  every target and seed, the reconstruction on every target, seed and answers, the stored strings
  on every database, and each answer on every query and every stored string that the preprocessing
  produces from some database. An answer on a stored string that no database produces is never
  observed by a program, and the running-time predicates do not depend on it (other statements
  may). The lengths of the scheme (seed, queries, answers, stored strings) are computed too: one
  more program, also fixed before `n`, computes all of them from `n` (`LengthsWithin`), with the
  client's time bound as its allowance, so that no length chosen for one `n` carries information
  that no algorithm computes. It is a separate program, not the paper's client: the client
  computes the lengths it uses (`ClientLengthsWithin`), while the stored lengths may depend on
  parameters, such as `ε`, on which the client does not. Where the paper says that the client does
  not depend on such a parameter, a statement fixes the client's programs, their word-length
  constant and a program for the client's lengths before it.
* **cslib-frontier's notion.** `RunsWithin` is cslib-frontier's `Program.ComputesListInTime`
  at each admitted word length, together with the requirement that every input fits there.
* **Word length.** At every word length `W ≥ k (⌊log₂ n⌋ + 1)` (`logWidth k n`), every input of
  the party must fit words of `W` bits, and the program must be correct and meet its bound there,
  for a constant `k`. Each predicate takes its own `k`; a statement quantifies each `k` with its
  program, before `n` and after the parameters on which the program may depend (before `ε`, for a
  client that the paper says does not depend on `ε`). The paper asks for every `W` with `2 ^ W ≥ n
  + B(n)`, where `B(n)` bounds the addresses used. Addresses are not bounded here except where a
  statement claims it (`AddressesBelow`); the time bounds do not depend on it.
* **What is timed.** Every execution is counted instruction by instruction, the final `halt`
  included, for every input of the role: every target, seed and answers for the client, every
  database and query for a server, every database for the preprocessing.
-/

namespace DesignPIR

namespace WordRAM

open Cslib.WordRAM

/-- `def:word-ram`: a bit string packed in consecutive `W`-bit words. Word `k` holds the bits
`kW, …, kW + W - 1`, bit `kW + j` as the coefficient of `2 ^ j`; the last word is padded with
zeros. -/
def pack (W : ℕ) {ℓ : ℕ} (x : Bits ℓ) : List ℕ :=
  List.ofFn fun k : Fin ((ℓ + W - 1) / W) =>
    ∑ j ∈ Finset.range W, if h : k.val * W + j < ℓ then (x ⟨k.val * W + j, h⟩).val * 2 ^ j else 0

/-- Several bit strings packed one after another, in the order of their index, each starting a
new word. -/
def packAll (W : ℕ) {s : ℕ} {len : Fin s → ℕ} (x : (b : Fin s) → Bits (len b)) : List ℕ :=
  (List.finRange s).flatMap fun b => pack W (x b)

/-- `def:word-ram`, one algorithm and its running time. The program `p` computes `f` within `T`
steps: at every word length `W ≥ k (⌊log₂ n⌋ + 1)`, every input `a`, given as the words
`enc W a`, fits words of `W` bits (each word is below `2 ^ W`, and so is their number), and `p`
computes `f W` in cslib-frontier's sense (`Program.ComputesListInTime` at the word length `W`):
on every input it halts after at most `T` instructions, the final `halt` included, returning the
list of words `f W a`. The output depends on `W` because bit strings are packed into words of
`W` bits. The fit is required, not assumed: a party whose inputs are too long for words of
`k (⌊log₂ n⌋ + 1)` bits, for instance because its seed is padded, does not run within any
bound. -/
def RunsWithin {α : Type} {r : ℕ} (p : Program Basis.standard r) (k n : ℕ)
    (enc : ℕ → α → List ℕ) (f : ℕ → α → List ℕ) (T : ℕ) : Prop :=
  ∀ W : ℕ, logWidth k n ≤ W →
    (∀ a : α, InputFits W (enc W a)) ∧
      p.ComputesListInTime enc (fun _ _ => T) (fun _ w => w = W) (f W)

/-- `def:word-ram`, addresses: every `load` and `store` that `p` executes on `input` at word
length `W` uses an address below `bound`. -/
def AddressesBelow {r : ℕ} (W : ℕ) (p : Program Basis.standard r) (input : List ℕ)
    (bound : ℕ) : Prop :=
  ∀ (t : State r) (m : ℕ), Runs W p (.init input) t m →
    (∀ d a : Fin r, p[t.pc]? = some (.op (.load d a)) → t.data.regs a < bound) ∧
    (∀ a v : Fin r, p[t.pc]? = some (.op (.store a v)) → t.data.regs a < bound)

variable {n s : ℕ}

/-- The input of the client's `Query`: `n`, the target and the packed seed. -/
def queryInput (P : PreprocessedPIRScheme n s) (W : ℕ) (a : Fin n × Bits P.slen) : List ℕ :=
  [n, a.1.val] ++ pack W a.2

/-- `def:word-ram`: the client's `Query` runs within `T` steps. On the target and the seed it
returns the packed queries, server by server. -/
def ClientQueryWithin {r : ℕ} (p : Program Basis.standard r) (k : ℕ)
    (P : PreprocessedPIRScheme n s) (T : ℕ) : Prop :=
  RunsWithin p k n (queryInput P) (fun W a => packAll W (P.query a.1 a.2)) T

/-- The input of the client's `Reconstruct`: `n`, the target, the packed seed and the packed
answers, server by server. -/
def reconstructInput (P : PreprocessedPIRScheme n s) (W : ℕ)
    (a : Fin n × Bits P.slen × ((b : Fin s) → Bits (P.alen b))) : List ℕ :=
  [n, a.1.val] ++ pack W a.2.1 ++ packAll W a.2.2

/-- `def:word-ram`: the client's `Reconstruct` runs within `T` steps. On the target, the seed
and every answers, not only answers that occur, it returns the output bit as one word. -/
def ClientReconstructWithin {r : ℕ} (p : Program Basis.standard r) (k : ℕ)
    (P : PreprocessedPIRScheme n s) (T : ℕ) : Prop :=
  RunsWithin p k n (reconstructInput P) (fun _ a => [(P.reconstruct a.1 a.2.1 a.2.2).val]) T

/-- The input of server `b`: `n`, `b`, the packed query and the packed stored string
`DB'_b = prep b x`. -/
def serverInput (P : PreprocessedPIRScheme n s) (b : Fin s) (W : ℕ)
    (a : Bits n × Bits (P.qlen b)) : List ℕ :=
  [n, b.val] ++ pack W a.2 ++ pack W (P.prep b a.1)

/-- `def:word-ram`: each server answers within `T` steps from its stored string. For every
server `b`, every database `x` and every query `q`, not only queries that occur, the program
returns the packed answer `answer b (prep b x) q`. -/
def ServerWithin {r : ℕ} (p : Program Basis.standard r) (k : ℕ)
    (P : PreprocessedPIRScheme n s) (T : ℕ) : Prop :=
  ∀ b : Fin s, RunsWithin p k n (serverInput P b)
    (fun W a => pack W (P.answer b (P.prep b a.1) a.2)) T

/-- The input of server `b` without preprocessing: `n`, `b`, the packed query and the packed
database. -/
def serverDBInput (P : PreprocessedPIRScheme n s) (b : Fin s) (W : ℕ)
    (a : Bits n × Bits (P.qlen b)) : List ℕ :=
  [n, b.val] ++ pack W a.2 ++ pack W a.1

/-- `def:word-ram`: each server answers within `T` steps from the database itself, in place of
its stored string, using only addresses below `A`. For every server `b`, every database `x`
and every query `q`, the program returns the packed answer `answer b (prep b x) q`. -/
def ServerFromDBWithin {r : ℕ} (p : Program Basis.standard r) (k : ℕ)
    (P : PreprocessedPIRScheme n s) (T A : ℕ) : Prop :=
  ∀ b : Fin s,
    RunsWithin p k n (serverDBInput P b) (fun W a => pack W (P.answer b (P.prep b a.1) a.2)) T ∧
    ∀ (a : Bits n × Bits (P.qlen b)) (W : ℕ), logWidth k n ≤ W →
      InputFits W (serverDBInput P b W a) → AddressesBelow W p (serverDBInput P b W a) A

/-- The input of the preprocessing of server `b`: `n`, `b` and the packed database. -/
def prepInput (P : PreprocessedPIRScheme n s) (b : Fin s) (W : ℕ) (x : Bits n) : List ℕ :=
  [n, b.val] ++ pack W x

/-- `def:word-ram`: the preprocessing takes `T` steps. For every server `b` and every database
`x`, the program returns the packed stored string `prep b x`. -/
def PrepWithin {r : ℕ} (p : Program Basis.standard r) (k : ℕ)
    (P : PreprocessedPIRScheme n s) (T : ℕ) : Prop :=
  ∀ b : Fin s, RunsWithin p k n (prepInput P b) (fun W x => pack W (P.prep b x)) T

/-- The lengths the client uses, in one list: the seed length, then the query lengths and the
answer lengths, each server by server. -/
def clientLengths (P : PreprocessedPIRScheme n s) : List ℕ :=
  P.slen :: (List.ofFn P.qlen ++ List.ofFn P.alen)

/-- Every length of the scheme, in one list: the client's lengths (`clientLengths`), then the
lengths of the stored strings, server by server. -/
def schemeLengths (P : PreprocessedPIRScheme n s) : List ℕ :=
  clientLengths P ++ List.ofFn P.dlen

/-- `def:word-ram`, uniformity of the client's lengths: from `n` alone, the program `p` computes
the lengths the client uses (`clientLengths`: the seed's, the queries' and the answers') within
`T` steps. The client's programs alone do not fix these lengths, since packed messages carry no
boundaries: a client program fixed before a parameter such as `ε` could still send bits that
depend on it through how many bits each server receives. Where the paper says that the client
does not depend on such a parameter, a statement fixes this program, with the client's programs
and their word-length constant, before it, with the client's time bound. -/
def ClientLengthsWithin {r : ℕ} (p : Program Basis.standard r) (k : ℕ)
    (P : PreprocessedPIRScheme n s) (T : ℕ) : Prop :=
  RunsWithin p k n (fun _ (_ : Unit) => [n]) (fun _ _ => clientLengths P) T

/-- `def:word-ram`, uniformity of the lengths: from `n` alone, the program `p` computes every
length of the scheme (`schemeLengths`) within `T` steps. A statement chooses a scheme for each
`n`, and the party predicates above fix its maps by programs chosen before `n`; but they do not
fix its lengths, which a program can still observe: the length of an input is placed at address
`0` free of charge, and packed messages carry no boundaries. Without this predicate, lengths
chosen separately for each `n` could carry information that no algorithm computes, for example
a bit coded in the length of the seed or in which server receives a one-bit query. Every
running-time statement therefore also requires `LengthsWithin`, with a program fixed before `n`
and the client's time bound as its allowance: the lengths of the scheme for `n` are those that
one fixed program computes from `n`. This program is not the paper's client: the client computes
the lengths it uses (`ClientLengthsWithin`), while the stored lengths may depend on parameters,
such as `ε`, on which the client does not. -/
def LengthsWithin {r : ℕ} (p : Program Basis.standard r) (k : ℕ)
    (P : PreprocessedPIRScheme n s) (T : ℕ) : Prop :=
  RunsWithin p k n (fun _ (_ : Unit) => [n]) (fun _ _ => schemeLengths P) T

end WordRAM

end DesignPIR
