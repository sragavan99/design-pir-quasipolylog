# Doubly-Efficient 2-Server PIR with Quasi-Polylogarithmic Communication, in Lean

A Lean 4 formalisation of the paper *Doubly-Efficient 2-Server PIR with Quasi-Polylogarithmic Communication* by Seyoon Ragavan, which is included here as
[`paper/design-pir-quasipolylog.pdf`](paper/design-pir-quasipolylog.pdf).

The formalisation covers Theorem 5.1 and the definitions and results its proof uses.
Theorem 5.1 gives a two-server private information retrieval scheme for `n`-bit databases with
communication `2^((γ/2 + o(1)) (log log n)²)`, where `γ/2 < 8.144`, with answers and
reconstruction linear over `𝔽₂`. It is stated in Lean as `DesignPIR.Statements.thm_main` and
proved as `DesignPIR.thm_main`. The paper's Theorem 1.1 is the same result with the
smaller constant `c* < 3.777` (Theorem 5.23). That theorem and the paper's other results,
among them the doubly-efficient scheme of its Theorem 1.2, are not formalised yet.

## The paper and this repository

`paper/labels.json` lists every labelled result of the PDF with the number, title and page the
PDF prints, and its Lean name.

- **From the paper to Lean.** Each formalised result and definition in the PDF has a green tag
  after its heading, such as `Lean: lem_pass ↗ · proof ↗`. The first link opens the Lean
  statement, the second its proof. `Lean, partial` marks a result of which Lean states only a
  part; [`CORRESPONDENCE.md`](CORRESPONDENCE.md) says which. The links go to a fixed commit of
  this repository (`lean_commit` in `labels.json`), so they keep working as the repository
  changes.
- **From Lean to the paper.** The table below, [`STATUS.md`](STATUS.md) and
  [`CORRESPONDENCE.md`](CORRESPONDENCE.md) give results by their numbers and pages in the PDF.
  Comments in the Lean files cite the paper's sections by their titles, as in the PDF's table of
  contents.

## What is proved

17 results of the paper are stated and proved:

| Paper | Title | Page | Lean name |
|---|---|---|---|
| Lemma 3.1 | Polynomials on the Boolean cube [Juk12, Section 2.1] | 17 | `lem_boolean_cube` |
| Lemma 4.2 | Monomials and renaming (partial) | 22 | `lem_diff_basic` |
| Theorem 4.5 | The scheme of a design (partial) | 25 | `thm_design_to_pir` |
| Lemma 4.6 | Seed design | 26 | `lem_seed_design` |
| Lemma 4.7 | Cycle lift | 26 | `lem_cycle_lift` |
| Theorem 5.1 | Two-server PIR | 33 | `thm_main` |
| Theorem 5.3 | Row polynomials of every gap | 33 | `thm_row_poly` |
| Proposition 5.7 | Lowering an answer set | 35 | `prop_lowering` |
| Lemma 5.10 | One pass | 37 | `lem_pass` |
| Lemma 5.12 | — | 38 | `lem_cost_cap` |
| Lemma 5.16 | — | 39 | `lem_cap_steps` |
| Lemma 5.17 | — | 39 | `lem_pass_count` |
| Lemma 5.18 | — | 40 | `lem_sched_degree` |
| Lemma 5.19 | — | 41 | `lem_rotation` |
| Lemma 5.20 | — | 41 | `lem_schedule_designs` |
| Proposition 5.21 | A schedule for any slope | 41 | `prop_general_schedule` |
| Theorem 5.22 | Designs for two-server PIR | 42 | `thm_main_design` |

Each proof uses only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and
this repository contains no `sorry`. The other results of the paper are being formalised and will
be added here as they are completed.

## Names

Each result of the paper has a label, and its Lean name is that label with `:` and `-` replaced
by `_`. The PDF's tags print the Lean name. For example, `lem_pass` (Lemma 5.10) is stated as
`DesignPIR.Statements.lem_pass` and proved as `DesignPIR.lem_pass`. The docstring of each
statement begins with the label as the paper's source writes it, such as lem:pass.

## What to read to trust it

A machine-checked proof is only as good as its statement. To check that the theorems above say
what the paper says, read:

1. `DesignPIR/Defs/`: the definitions the statements use (PIR schemes, correctness, privacy,
   communication and linearity; designs over `𝔽₂`; row polynomials; the communication schedule).
2. `DesignPIR/Statements/`: one `def <label> : Prop` per result. The proof of a result is
   `theorem <label> : Statements.<label>`, so a proof cannot change what it proves.
3. [`CORRESPONDENCE.md`](CORRESPONDENCE.md): result by result, every place where the Lean
   statement reads the paper in a way a reader should confirm.

`DesignPIR/Sanity/` holds proved checks that the definitions behave as the paper intends (small
examples, and negative controls that a definition rejects what it should). `DesignPIR/Proofs/` and
`DesignPIR/Lib/` hold the proofs; their details do not need to be trusted, since Lean checks them.

## Building and checking

You need [elan](https://github.com/leanprover/elan); it installs the Lean version named in
`lean-toolchain` (`v4.36.0-rc2`). Mathlib is the only dependency.

```sh
lake exe cache get        # download Mathlib's compiled files
lake build                # build and check everything
python3 scripts/audit.py  # every result proved, with exactly its stated type and only standard axioms
```

`scripts/audit.py` also rewrites `STATUS.md`, naming results by label; the copy in this
repository names them by their numbers in the PDF.

To have the kernel re-check every declaration independently of the elaborator:

```sh
for m in $(find DesignPIR -name '*.lean' | sed 's/\.lean$//; s#/#.#g' | sort); do lake env leanchecker "$m"; done
```

CI runs all three on every push.

## Credits

Seyoon Ragavan directed the formalisation. The Lean code was written by Claude Opus 5.5 (Anthropic) and GPT-6.2 Sol (OpenAI).

## Licence

MIT; see [`LICENSE`](LICENSE).
