# Two-server PIR with quasi-polylogarithmic communication, in Lean

A Lean 4 formalisation of the paper *Two-Server Private Information Retrieval with
Quasi-Polylogarithmic Communication*.

The headline theorem (`thm:main`) gives a two-server private information retrieval scheme for
`n`-bit databases with communication `2^((γ/2 + o(1)) (log log n)²)`, where `γ/2 < 8.144`, with
answers and reconstruction linear over `𝔽₂`. It is stated in Lean as
`DesignPIR.Statements.thm_main` and proved as `DesignPIR.thm_main`.

## What is proved

17 results of the paper are stated and proved. They are listed in paper order, by their labels in the paper's LaTeX source:

- `lem:boolean-cube`: `DesignPIR.lem_boolean_cube`
- `lem:diff-basic`: `DesignPIR.lem_diff_basic`
- `thm:design-to-pir`: `DesignPIR.thm_design_to_pir`
- `lem:seed-design`: `DesignPIR.lem_seed_design`
- `lem:cycle-lift`: `DesignPIR.lem_cycle_lift`
- `thm:row-poly`: `DesignPIR.thm_row_poly`
- `prop:lowering`: `DesignPIR.prop_lowering`
- `lem:pass`: `DesignPIR.lem_pass`
- `lem:cost-cap`: `DesignPIR.lem_cost_cap`
- `lem:cap-steps`: `DesignPIR.lem_cap_steps`
- `lem:pass-count`: `DesignPIR.lem_pass_count`
- `lem:sched-degree`: `DesignPIR.lem_sched_degree`
- `lem:rotation`: `DesignPIR.lem_rotation`
- `lem:schedule-designs`: `DesignPIR.lem_schedule_designs`
- `prop:general-schedule`: `DesignPIR.prop_general_schedule`
- `thm:main-design`: `DesignPIR.thm_main_design`
- `thm:main`: `DesignPIR.thm_main`

Every label is listed with its status in [`STATUS.md`](STATUS.md). Each proof uses only Lean's
standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and this repository contains no
`sorry`. The other results of the paper are being formalised and will be added here as they are
completed.

## What to read to trust it

A machine-checked proof is only as good as its statement. To check that the theorems above say
what the paper says, read:

1. `DesignPIR/Defs/`: the definitions the statements use (PIR schemes, correctness, privacy,
   communication and linearity; designs over `𝔽₂`; row polynomials; the communication schedule).
2. `DesignPIR/Statements/`: one `def <label> : Prop` per paper result. The proof of a label is
   `theorem <label> : Statements.<label>`, so a proof cannot change what it proves.
3. [`CORRESPONDENCE.md`](CORRESPONDENCE.md): label by label, every place where the Lean statement
   reads the paper in a way a reader should confirm.

`DesignPIR/Sanity/` holds proved checks that the definitions behave as the paper intends (small
examples, and negative controls that a definition rejects what it should). `DesignPIR/Proofs/` and
`DesignPIR/Lib/` hold the proofs; their details do not need to be trusted, since Lean checks them.

## Names

A paper label `kind:name-with-dashes` is the Lean name `kind_name_with_dashes`:
`thm:main-design` is `DesignPIR.Statements.thm_main_design` (statement) and
`DesignPIR.thm_main_design` (proof).

## Building and checking

You need [elan](https://github.com/leanprover/elan); it installs the Lean version named in
`lean-toolchain` (`v4.36.0-rc2`). Mathlib is the only dependency.

```sh
lake exe cache get        # download Mathlib's compiled files
lake build                # build and check everything
python3 scripts/audit.py  # every label proved, with exactly its stated type and only standard axioms; writes STATUS.md
```

To have the kernel re-check every declaration independently of the elaborator:

```sh
for m in $(find DesignPIR -name '*.lean' | sed 's/\.lean$//; s#/#.#g' | sort); do lake env leanchecker "$m"; done
```

CI runs all three on every push.

## Credits

Seyoon Ragavan directed the formalisation. The Lean code was written by Claude Opus 5.5 (Anthropic) and GPT-6.2 Sol (OpenAI).

## Licence

MIT; see [`LICENSE`](LICENSE).
