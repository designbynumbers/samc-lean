# Connectivity of the SAMC state space

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-11-000013.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-11-000013)

Lean 4 formalization accompanying Jason Cantarella and Seth Nelson,
*Ergodicity of the SAMC Sampler for Fully Packed Chain-Ring Polymer Melts*.
The manuscript's public preprint identifier will be added when available.

For a finite, simple, connected, bipartite graph `G` and an integer `k ≥ 1`,
suppose `G` has a spanning 2-factor whose cycles all have more than `2k`
vertices. The main theorem proves that any two fully packed configurations
with exactly `k` nontrivial paths and any number of cycles are joined by a
finite sequence of legal endpoint edge swaps.

The principal declaration is
[`Samc.thm_samc_connected`](Samc/Connected.lean). Its conclusion is
`Relation.ReflTransGen (Swap G k) Γ Γ'`. Probabilistic irreducibility,
aperiodicity, stationary distributions, and the paper's numerical experiments
are outside the formalization's scope.

## Read and build

Start with [the independent main statement](Challenge.lean) for a short account
of the hypotheses, states, and swaps. The proof uses the definitions in
[`Samc/Defs.lean`](Samc/Defs.lean); [`Samc/Connected.lean`](Samc/Connected.lean)
derives connectivity from the unique maximal neighborhood theorem in
[`Samc/Main.lean`](Samc/Main.lean).

Run these commands from this directory, with Lean's `elan` toolchain manager
available:

```sh
lake exe cache get
lake build
lake env lean Review.lean
```

`lean-toolchain` pins Lean 4.36.0. `lakefile.toml` selects Mathlib v4.36.0,
and `lake-manifest.json` records its exact revision and transitive dependencies.
The cache command downloads Mathlib's precompiled dependencies. The default
build target is `Samc`; it does not build the deliberately incomplete Challenge.
`Review.lean` prints the principal statements and their axiom dependencies.

## Correspondence with the paper

| Paper result | Lean declaration | Module |
| --- | --- | --- |
| Theorem 1.1: connectivity | `Samc.thm_samc_connected` | `Samc.Connected` |
| Theorem 2.4: unique maximal neighborhood | `Samc.thm_main` | `Samc.Main` |
| Theorem 2.4, for every admissible gap set | `Samc.thm_main_for_gapSet` | `Samc.Main` |
| Lemma 2.5: completion | `Samc.lem_completion` | `Samc.Completion` |
| Lemma 2.6: gap transport | `Samc.gap_transport_general` | `Samc.GapTransport` |
| Lemma 2.7: edge replacement | `Samc.lem_edge_swaps` | `Samc.EdgeSwaps` |
| Lemma 2.8: the completed factor is the target factor | `Samc.lem_F_is_T` | `Samc.FIsT` |
| Lemma 2.9: connectivity of gap states | `Samc.lem_gap_states_connected` | `Samc.GapStates` |

The proof follows the paper's completion, gap transport, edge replacement,
factor identification, and gap-state connectivity argument. Lean adds details
for edge counts, legal swaps, parity, and passage to a smaller host graph.
Supporting lemmas appear before the theorems that use them. The current
manuscript incorporates the clarifications adopted during review.

`Samc.lem_gap_transport` is a more restrictive corollary of
`Samc.gap_transport_general`; the latter matches the corrected Lemma 2.6.
Some comments quote earlier manuscript wording. `BRIEFING.md`, `PROGRESS.md`,
and `DEVIATIONS.md` are historical development records, including findings
that were subsequently resolved. Their checkpoint status and worker
instructions do not describe the current package.

## Verification and Palomar registration

The proof development has no unresolved `sorry`, custom axiom, or
`native_decide`. The main theorem depends only on `propext`,
`Classical.choice`, and `Quot.sound`.

The files prepared for an independent statement comparison are:

- [`Challenge.lean`](Challenge.lean): definitions and the main theorem stated
  independently, importing only Mathlib. Its single deliberate `sorry` is the
  theorem placeholder required for comparison, not a missing proof in `Samc`.
- [`Solution.lean`](Solution.lean): imports the proved theorem and does not
  import Challenge. Challenge and Solution must be checked separately because
  they intentionally declare the same names.
- [`comparator.json`](comparator.json): compares `Samc.thm_samc_connected` and
  restricts proof axioms to the three listed above.
- [`formalization.yaml`](formalization.yaml): authorship, mathematical source,
  AI assistance, scope, review status, and statement alignment in format v0.4.

Build the two comparison targets with:

```sh
lake build Challenge Solution
```

The Challenge build emits an expected warning for its deliberate placeholder.
Two unused-hypothesis warnings in `Samc/GapTransport.lean` are also known;
they do not represent missing proofs or additional axioms.

Local native verification on 2026-12-09 passed the build, Comparator's
statement and definition comparison, its axiom checks and Lean kernel replay,
con-ron in verified mode (11,933 declarations), and NanoDa. These
diagnostics ran without Palomar's Linux sandbox.

Palomar registered this package on 2026-12-11 as
[PALOMAR-2026-12-11-000013 v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-11-000013&version=1),
pinned to commit
[`9d483f1`](https://github.com/designbynumbers/samc-lean/tree/9d483f18ec6df1595962c852909d56b33903a0d9).
Palomar's verification checked with Comparator that `Solution.lean` proves the
statement in `Challenge.lean` using only the three axioms above, and checked
the exported proof with Lean's kernel, con-ron, and NanoDa. Its automated
review, an AI comparison of the formal statement with the informal theorem,
identified no problems; it is not human peer review. The entry covers the
pinned commit only, not later commits to this repository.

The separate Lean-only repository is
[`designbynumbers/samc-lean`](https://github.com/designbynumbers/samc-lean).
It is public. The
[Palomar preflight workflow](https://github.com/designbynumbers/samc-lean/actions/workflows/palomar-preflight.yml)
runs Palomar's complete mechanical verification against the selected commit,
using an explicitly pinned verification pipeline. It can be started manually
from GitHub Actions. A passing preflight is advisory and does not constitute
Palomar registration or editorial acceptance. The ordinary
[Palomar submission route](https://palomar-registry.org/how-to-submit)
requires a public GitHub repository. Keeping this package separate allows
the paper's working repository to remain private.

## Authorship and licence

Project authors: **Jason Cantarella and Seth Nelson**.
Responsible maintainer: **Jason Cantarella**.

The initial formalization used **Claude Fable 5.2**, as identified by the
maintainer. Subsequent completion, review, author-directed corrections, and
verification used **OpenAI Codex**. Exact Codex model identifiers are not
recorded. Jason reviewed and accepted the main formal statement and its
definitions. The metadata distinguishes this author review from the agent's
proof review and the mechanical checks; no external human peer review is
claimed.

The original code and accompanying documentation in this Lean package are
licensed under [MIT](LICENSE), copyright 2026 Jason Cantarella and Seth Nelson.
This licence is scoped to this package. It does not license the separate paper
repository, the manuscript, or the separate replication bundle. Lean, Mathlib,
and other downloaded dependencies retain their own licences.
