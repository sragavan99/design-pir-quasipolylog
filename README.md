# Doubly-Efficient 2-Server PIR with Quasi-Polylogarithmic Communication, in Lean

A Lean 4 formalisation of the paper *Doubly-Efficient 2-Server PIR with Quasi-Polylogarithmic Communication* by Seyoon Ragavan, which is included here as
[`paper/design-pir-quasipolylog.pdf`](paper/design-pir-quasipolylog.pdf).

The formalisation covers the paper's main theorem, Theorem 1.1: a two-server private
information retrieval scheme for `n`-bit databases with communication
`2^((c* + o(1)) (log log n)²)`, where `c* < 3.777`, with answers and reconstruction linear over
`𝔽₂`. It is stated in Lean as `DesignPIR.Statements.thm_intro_main` and proved as
`DesignPIR.thm_intro_main`. It covers every numbered theorem, lemma, proposition, corollary and
definition of the paper outside the section “Designs and group algebras”, which is not
formalised. This includes the schemes with more servers and with privacy against `t` servers;
the codes, distributed point functions and CDS protocols obtained from them; the lower bound for
linear reconstruction; and the doubly-efficient schemes of Theorem 1.2 and the section
“Doubly-efficient PIR”, with their running times on a word RAM.

Three qualifications:

- Eleven lemmas that the paper states inside proofs have no Lean statement of their own. The
  Lean proofs that use them prove what they need, and [`CORRESPONDENCE.md`](CORRESPONDENCE.md)
  lists them.
- Lean states only part of Lemma 4.2; [`CORRESPONDENCE.md`](CORRESPONDENCE.md) says
  which part.
- The remarks are not formalised.

## The paper and this repository

`paper/labels.json` lists every labelled result of the PDF with the number, title and page the
PDF prints, and its Lean name.

- **From the paper to Lean.** Each formalised result and definition in the PDF has a green tag
  after its heading, such as `Lean: lem_pass ↗ · proof ↗`. The first link opens the Lean
  statement, the second its proof. `Lean, partial` marks a result of which Lean states only a
  part; [`CORRESPONDENCE.md`](CORRESPONDENCE.md) says which. The links go to a fixed commit of
  this repository (`lean_commit` in `labels.json`), so they keep working as the repository
  changes. A result stated in Lean in several parts, in different files, has a link for each
  part (Theorem 4.5, Lemma 9.31). The doubly-efficient theorems
  (Theorem 1.2, Theorem 9.1, Theorem 9.16) link the statement with the running
  times; it contains the separate statement without them (`…_probes`), which the table below
  lists.
- **From Lean to the paper.** The table below, [`STATUS.md`](STATUS.md) and
  [`CORRESPONDENCE.md`](CORRESPONDENCE.md) give results by their numbers and pages in the PDF.
  Comments in the Lean files cite the paper's sections by their titles, as in the PDF's table of
  contents.

## What is proved

144 results of the paper are stated and proved:

| Paper | Title | Page | Lean name |
|---|---|---|---|
| Theorem 1.1 | Two-server PIR; Theorem 5.23 | 1 | `thm_intro_main` |
| Theorem 1.2 | Two-server doubly-efficient PIR; Theorem 9.1 | 2 | `thm_intro_depir` |
| Theorem 1.2 | Two-server doubly-efficient PIR; Theorem 9.1 | 2 | `thm_intro_depir_probes` |
| Lemma 3.1 | Polynomials on the Boolean cube [Juk12, Section 2.1] | 18 | `lem_boolean_cube` |
| Lemma 3.2 | Fields of characteristic two [LN97] | 18 | `lem_char2_fields` |
| Lemma 3.4 | Too few servers | 20 | `lem_min_servers` |
| Definition 3.5 | Product task | 20 | `def_product_task_claim` |
| Definition 3.11 | Conditional disclosure of secrets [GIKM00, LVW17, LVW18] | 22 | `def_cds_claim` |
| Lemma 4.2 | Monomials and renaming (partial) | 23 | `lem_diff_basic` |
| Lemma 4.3 | — | 24 | `lem_normalise` |
| Lemma 4.4 | Shift identity | 25 | `lem_shift_identity` |
| Theorem 4.5 | The scheme of a design | 26 | `thm_design_to_pir` |
| Theorem 4.5 | The scheme of a design | 26 | `thm_design_to_pir_1` |
| Theorem 4.5 | The scheme of a design | 26 | `thm_design_to_pir_2` |
| Lemma 4.6 | Seed design | 27 | `lem_seed_design` |
| Lemma 4.7 | Cycle lift | 27 | `lem_cycle_lift` |
| Corollary 4.8 | Lifted seed designs | 28 | `cor_lifted_seed` |
| Proposition 4.9 | Lifting alone | 28 | `prop_lifted_sqrt` |
| Theorem 5.1 | Two-server PIR | 34 | `thm_main` |
| Theorem 5.3 | Row polynomials of every gap | 35 | `thm_row_poly` |
| Lemma 5.5 | — | 35 | `lem_row_forms` |
| Lemma 5.6 | — | 36 | `lem_homogeneous` |
| Proposition 5.7 | Lowering an answer set | 36 | `prop_lowering` |
| Lemma 5.8 | — | 37 | `lem_one_per_row` |
| Theorem 5.9 | The row-splitting barrier | 38 | `thm_row_barrier` |
| Lemma 5.10 | One pass | 38 | `lem_pass` |
| Theorem 5.11 | Stage designs | 39 | `thm_stages` |
| Lemma 5.12 | — | 39 | `lem_cost_cap` |
| Lemma 5.16 | — | 40 | `lem_cap_steps` |
| Lemma 5.17 | — | 41 | `lem_pass_count` |
| Lemma 5.18 | — | 41 | `lem_sched_degree` |
| Lemma 5.19 | — | 42 | `lem_rotation` |
| Lemma 5.20 | — | 42 | `lem_schedule_designs` |
| Proposition 5.21 | A schedule for any slope | 43 | `prop_general_schedule` |
| Theorem 5.22 | Designs for two-server PIR | 44 | `thm_main_design` |
| Theorem 5.23 | A smaller constant | 44 | `thm_main_sharp` |
| Lemma 6.1 | Row polynomials from codes | 46 | `lem_code_poly` |
| Lemma 6.2 | — | 46 | `lem_code_matrix` |
| Lemma 6.4 | — | 47 | `lem_words_parity` |
| Proposition 6.5 | Row polynomials from word families | 48 | `prop_table_to_row` |
| Lemma 6.8 | — | 49 | `lem_word_weights` |
| Lemma 6.9 | Word families from interpolation identities | 50 | `lem_id_to_table` |
| Lemma 6.10 | — | 51 | `lem_layer_interp` |
| Lemma 6.12 | — | 52 | `lem_split_arith` |
| Lemma 6.13 | — | 52 | `lem_split_direction` |
| Lemma 6.14 | — | 52 | `lem_one_split` |
| Lemma 6.15 | — | 53 | `lem_chain_inv` |
| Lemma 6.16 | — | 54 | `lem_leaf_bound` |
| Lemma 6.17 | — | 54 | `lem_split_tree` |
| Lemma 6.18 | — | 55 | `lem_flag_restrict` |
| Lemma 6.19 | — | 55 | `lem_quotient_step` |
| Lemma 6.20 | Interpolation identities from flags | 55 | `lem_general_interp` |
| Corollary 6.21 | — | 56 | `cor_hd_exists` |
| Theorem 6.22 | — | 57 | `thm_row_poly_finer` |
| Lemma 6.23 | — | 57 | `lem_copies_to_row` |
| Lemma 6.24 | — | 58 | `lem_adaptive_tree` |
| Lemma 6.25 | — | 59 | `lem_distance_matrix` |
| Lemma 6.26 | — | 59 | `lem_small_rows` |
| Lemma 6.28 | — | 60 | `lem_admissible_counts` |
| Lemma 6.29 | — | 60 | `lem_shell` |
| Lemma 6.30 | — | 61 | `lem_finer_direction` |
| Lemma 6.31 | — | 61 | `lem_finer_split` |
| Lemma 6.32 | — | 62 | `lem_finer_leaf` |
| Lemma 6.33 | — | 63 | `lem_finer_chain` |
| Lemma 6.34 | — | 64 | `lem_finer_tree` |
| Lemma 6.35 | — | 64 | `lem_finer_quotient` |
| Lemma 6.36 | — | 64 | `lem_finer_interp` |
| Corollary 6.37 | — | 65 | `cor_finer_identity` |
| Lemma 7.2 | One level of answer recursion | 67 | `lem_one_step_deg` |
| Proposition 7.3 | Answer recursion | 67 | `prop_binary_recursion` |
| Lemma 7.4 | — | 68 | `lem_Eh_designs` |
| Lemma 7.5 | — | 69 | `lem_chain_x0` |
| Theorem 7.6 | More servers, less communication | 69 | `thm_s_servers` |
| Corollary 7.7 | Communication for a given number of servers | 69 | `cor_s_servers_tradeoff` |
| Corollary 7.8 | Any number of servers | 70 | `cor_s_servers_all` |
| Lemma 7.11 | Elementary one-sided steps | 71 | `lem_elementary_onesided` |
| Proposition 7.14 | One-sided step removing one eighth of the degree | 72 | `prop_onesided_78` |
| Lemma 7.16 | — | 73 | `lem_onesided_chain` |
| Theorem 7.17 | O(log log n) servers | 73 | `thm_loglog_servers` |
| Proposition 8.1 | Fork composition; cf. [BIW10] | 74 | `prop_fork` |
| Definition 8.2 | Server trees and level data | 75 | `def_tree_data_claim` |
| Lemma 8.3 | Padding by repetition | 75 | `lem_rep_ordering` |
| Lemma 8.4 | — | 76 | `lem_subtree_scheme` |
| Proposition 8.5 | Server tree | 77 | `prop_tree_scheme` |
| Lemma 8.7 | — | 78 | `lem_stage_level_data` |
| Theorem 8.8 | Privacy against t servers | 78 | `thm_t_private` |
| Theorem 9.1 | Two-server doubly-efficient PIR | 79 | `thm_depir_two` |
| Theorem 9.1 | Two-server doubly-efficient PIR | 79 | `thm_depir_two_probes` |
| Lemma 9.2 | — | 80 | `lem_gap_one` |
| Lemma 9.4 | — | 81 | `lem_tower` |
| Corollary 9.5 | Communication of the Lagrange tower | 81 | `cor_lagrange_tower` |
| Lemma 9.7 | — | 82 | `lem_interp_functional` |
| Lemma 9.8 | — | 82 | `lem_lowering_interp` |
| Lemma 9.9 | — | 84 | `lem_stage_expansion` |
| Lemma 9.10 | — | 84 | `lem_two_children` |
| Proposition 9.11 | — | 85 | `prop_truncation` |
| Lemma 9.12 | — | 86 | `lem_block_summary` |
| Lemma 9.13 | — | 87 | `lem_tabulated_answer` |
| Theorem 9.16 | t-private doubly-efficient PIR | 89 | `thm_depir_t` |
| Theorem 9.16 | t-private doubly-efficient PIR | 89 | `thm_depir_t_probes` |
| Lemma 9.18 | — | 90 | `lem_joint_mask` |
| Lemma 9.19 | — | 91 | `lem_child_task` |
| Lemma 9.20 | — | 92 | `lem_leaf_table` |
| Lemma 9.21 | — | 92 | `lem_depir_tree` |
| Lemma 9.22 | — | 93 | `lem_depir_counts` |
| Corollary 9.23 | Servers that only read | 94 | `cor_probe_only` |
| Lemma 9.29 | — | 99 | `lem_depir_two_time` |
| Lemma 9.30 | — | 100 | `lem_depir_t_time` |
| Lemma 9.31 | — | 100 | `lem_client_time_1` |
| Lemma 9.31 | — | 100 | `lem_client_time_2` |
| Lemma 9.32 | — | 101 | `lem_tabulate` |
| Lemma 9.33 | — | 101 | `lem_preprocess_time` |
| Lemma 9.34 | — | 102 | `lem_depir_no_prep_time` |
| Lemma 9.35 | — | 103 | `lem_tree_arrays` |
| Lemma 9.36 | — | 103 | `lem_depir_no_prep_t_time` |
| Corollary 9.37 | Schemes without preprocessing | 104 | `cor_depir_no_prep` |
| Lemma 10.1 | — | 105 | `lem_doubling_compile` |
| Lemma 10.2 | Cyclic compiler | 105 | `lem_cyclic_compile` |
| Lemma 10.3 | Codes from one-bit answers; cf. [KT00, Section 4] and [GKST06, Lemma 7.1] | 106 | `lem_smooth_code_compile` |
| Corollary 10.4 | Four-query codes | 107 | `cor_4ldc_doubling` |
| Corollary 10.5 | Four-party distributed point functions | 107 | `cor_4dpf` |
| Corollary 10.6 | Four queries by answer recursion | 108 | `cor_4ldc_2step` |
| Corollary 10.7 | Three-query codes | 108 | `cor_3ldc` |
| Corollary 10.8 | Three-party distributed point functions | 108 | `cor_3dpf` |
| Corollary 10.9 | Distributed point functions for many parties | 109 | `cor_many_party_dpf` |
| Corollary 10.10 | Codes with O(log log n) queries | 110 | `cor_loglog_query_code` |
| Theorem 10.11 | Two-party CDS from a design; cf. [LVW17] | 110 | `thm_cds_2party` |
| Lemma 10.13 | — | 111 | `lem_private_product` |
| Theorem 10.15 | — | 112 | `thm_cds_split` |
| Lemma 10.16 | — | 112 | `lem_graph_from_cds` |
| Corollary 10.17 | CDS for the index function | 113 | `cor_cds_index` |
| Corollary 10.18 | CDS for every predicate | 113 | `cor_cds_pred` |
| Corollary 10.19 | CDS with many parties | 113 | `cor_cds_pparty` |
| Corollary 10.20 | Secret sharing for forbidden graphs | 113 | `cor_cds_graph` |
| Lemma 11.2 | Linear answers | 115 | `lem_unit_linearize` |
| Lemma 11.3 | A bound on the number of records | 115 | `lem_transcendence_bound` |
| Lemma 11.4 | Algebraic independence [Lan02, Chapter VIII, Section 1] | 116 | `lem_exchange` |
| Corollary 11.7 | — | 118 | `cor_lb_log_form` |
| Lemma 11.8 | — | 118 | `lem_lb_choice_of_k` |
| Theorem 11.9 | A lower bound for linear reconstruction | 119 | `thm_linear_lb` |
| Theorem 11.9 | A lower bound for linear reconstruction | 119 | `thm_linear_lb_1` |
| Theorem 11.9 | A lower bound for linear reconstruction | 119 | `thm_linear_lb_2` |
| Theorem 11.9 | A lower bound for linear reconstruction | 119 | `thm_linear_lb_3` |
| Theorem 11.9 | A lower bound for linear reconstruction | 119 | `thm_linear_lb_4` |

Each proof uses only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and
this repository contains no `sorry`.

## Names

Each result of the paper has a label, and its Lean name is that label with `:` and `-` replaced
by `_`. A result in several parts proved separately has one name per part, such as
`thm_linear_lb_1`, and a claim made inside a definition is named after the definition with
`_claim` added, such as `def_cds_claim`. The PDF's tags print the Lean name. For example, `lem_pass` (Lemma 5.10) is stated as
`DesignPIR.Statements.lem_pass` and proved as `DesignPIR.lem_pass`. The docstring of each
statement begins with the label as the paper's source writes it, such as lem:pass.

## What to read to trust it

A machine-checked proof is only as good as its statement. To check that the theorems above say
what the paper says, read:

1. `DesignPIR/Defs/`: the definitions the statements use (PIR schemes, correctness, privacy,
   communication and linearity; designs over `𝔽₂`; row polynomials; the communication schedule;
   codes, distributed point functions, secret sharing and CDS; the model of the lower bound;
   servers that only read or apply a fixed XOR circuit; the Lagrange tower; and the word RAM
   with its running times).
2. `DesignPIR/Statements/`: one `def <label> : Prop` per result. The proof of a result is
   `theorem <label> : Statements.<label>`, so a proof cannot change what it proves.
3. [`CORRESPONDENCE.md`](CORRESPONDENCE.md): result by result, every place where the Lean
   statement reads the paper in a way a reader should confirm.

`DesignPIR/Sanity/` holds proved checks that the definitions behave as the paper intends (small
examples, and negative controls that a definition rejects what it should). `DesignPIR/Proofs/` and
`DesignPIR/Lib/` hold the proofs; their details do not need to be trusted, since Lean checks them.

## Building and checking

You need [elan](https://github.com/leanprover/elan); it installs the Lean version named in
`lean-toolchain` (`v4.36.0-rc2`). The dependencies are Mathlib and, for the running times on a
word RAM, [cslib-frontier](https://github.com/cslib-community/cslib-frontier), both pinned in
`lake-manifest.json`.

```sh
lake exe cache get        # download Mathlib's compiled files
lake build                # build and check everything (cslib-frontier is built from source once)
python3 scripts/audit.py  # every result proved, with exactly its stated type and only standard axioms
```

`scripts/audit.py` also rewrites `STATUS.md`, naming results by label; the copy in this
repository names them by their numbers in the PDF.

To have the kernel re-check every declaration independently of the elaborator:

```sh
python3 scripts/replay.py --jobs 4   # one leanchecker per module, four at a time
```

CI runs all three on every push.

## Credits

Seyoon Ragavan directed the formalisation. The Lean code was written by Claude Opus 5.5 (Anthropic) and GPT-6.2 Sol (OpenAI).

## Licence

MIT; see [`LICENSE`](LICENSE).
