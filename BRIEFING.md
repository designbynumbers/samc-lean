# Briefing: Lean verification of `samc_connected.tex`

Written by the supervising manager for whichever agent is doing the Lean work. Read this whole file, then
`../samc_connected.tex` Section 2 ("Proof", lines 85-336) in full, before writing anything. If a `PROGRESS.md`
exists beside this file, read it too: it is the previous worker's handover.

## Goal

A Lean 4 + Mathlib project in this directory (`lean/`) that formally verifies the proof in the paper
`../samc_connected.tex`: Theorem 1.1 (`thm:samc-connected`), via Theorem 2.4 (`thm:main`) and Lemmas 2.5-2.9,
following the paper's own route. The author wrote the proof and wants to know whether it is correct as written.

Done means: `lake build` succeeds with no errors, no `sorry`/`admit`, no `axiom` declarations, no
`native_decide`, no `unsafe`/`implemented_by` tricks; `#print axioms` of the final theorem shows only
`propext`, `Classical.choice`, `Quot.sound`; and every numbered item of the paper has a Lean counterpart that says
the same thing.

## The two requirements, in priority order

1. **Faithful statements.** Each Lean definition and statement must say what the paper says. Never weaken a
   conclusion, strengthen a hypothesis, or specialise a definition to make a proof go through. If a statement in
   the paper is false or unprovable as literally written, or a proof step does not work, STOP on that item and
   report it to me (what fails, a concrete counterexample if you have one, and the smallest repair you can see).
   Do not silently repair it. A found gap in the paper is a valuable result, not a failure. A project that
   compiles but proves something different from the paper is the worst outcome.
2. **Same route as the paper.** Same definitions, same lemmas, same argument inside each proof (the same case
   splits, the same counting, the same sequences of swaps, the same inductions). One Lean theorem per numbered
   paper result, named after its label, with a docstring quoting the paper's statement and its number.
   Auxiliary lemmas are fine, but each should correspond to a step of the paper's argument or to a fact the
   paper uses silently. Where Lean forces a deviation (an encoding, an extra hypothesis the paper leaves
   implicit, a reordering, a step the paper skips), take the smallest one that works and record it in
   `DEVIATIONS.md` (item, what the paper says, what Lean does, why).

## What the paper says (items to formalize)

Standing setup (line 94): `G` a finite simple connected bipartite graph, `T` a 2-factor of `G` whose cycles
(connected components) each have more than `2k` vertices; `k >= 1` (introduction, line 67).

| Paper | Label | Content |
|---|---|---|
| Def 2.1 | 2-factor | spanning subgraph, every vertex of degree 2 |
| (text) | state, `O_k(G)` | spanning subgraph of `G` made of rings and chains; with `k` chains: `2k` vertices of degree 1, the rest of degree 2 (line 67) |
| (text) | swap `+xy-yz` | `x` an endpoint of `Gamma`, `y` a `G`-neighbour with `xy` unoccupied, `yz` in `Gamma`; delete `yz`, add `xy`; the result must again be a state |
| Def 2.2 | `q` | `q(Gamma) = |Gamma ∩ T|` (edges) |
| Def 2.3 | `N(Gamma)` | states of `O_k(G)` reachable from `Gamma` by swaps with `q <= q(Gamma)` |
| Thm 2.4 | `thm:main` | there is a unique maximal neighbourhood, and it is `N(T \ D)` |
| Thm 1.1 | `thm:samc-connected` | any two states of `O_k(G)` are joined by a sequence of swaps |
| Lem 2.5 | `lem:completion` | `N(Gamma)` maximal implies `Gamma = F \ D`, `F` a 2-factor, `D` a set of `k` edges of `T` |
| Lem 2.6 | `lem:gap-transport` | moving a gap along a path by slides, touching only the path |
| Lem 2.7 | `lem:edge-swaps` | for `Gamma = F \ D`, any edge of `Gamma` can be replaced by a gap |
| Lem 2.8 | `lem:F-is-T` | `Gamma = F \ D`, `D ⊆ T`, `N(Gamma)` maximal implies `F = T` |
| Lem 2.9 | `lem:gap-states-connected` | any two states `T \ D`, `T \ D'` are joined by swaps |

Also formalize the named notions the proofs use (occupied/unoccupied, endpoint, red/blue/black, crossing edge,
improving, slide, gap, transfer and transfer edge, stuck cycle, the graph `H` of cycles of `F`), as close to the
paper's wording as Lean allows.

Requirements on the statements that I will check:

- Theorem 1.1 must be stated for an arbitrary finite vertex type, arbitrary `G`, `T`, `k` with exactly the
  hypotheses above (simple, connected, bipartite, `T` a 2-factor of `G`, every `T`-cycle has more than `2k`
  vertices, plus `k >= 1` if needed) and conclude that the swap relation's reflexive-transitive closure relates
  any two states of `O_k(G)`. No extra hypotheses (no "lattice", no bound on sizes, no nonemptiness or
  decidability assumptions that restrict generality).
- States are subgraphs of `G` with every degree 1 or 2 and exactly `2k` vertices of degree 1. A swap is a single
  SAMC move exactly as defined; "by swaps" means through states of `O_k(G)`, with no constraint on `q` along the way.
- "Maximal neighbourhood" means maximal under inclusion among the sets `N(Gamma)`, `Gamma` in `O_k(G)`.
  Theorem 2.4 should be stated in those terms (you may additionally prove equivalent characterisations).
- Lemma 2.7 is used in the paper for an arbitrary 2-factor `F` of `G` (in Lemma 2.8), not just `T`, and in
  Lemma 2.9 on `G` with one cycle deleted. State it with the generality the paper's uses need.
- The proof of Theorem 1.1 from Theorem 2.4 should be the paper's (finiteness, maximal neighbourhoods), not a shortcut.

Things I noticed reading the paper; judge them yourself and tell me what you find, do not just patch around them:

- Lemma 2.6: "e_0 is an unoccupied edge incident to an endpoint" does not say which end of `e_0`; check which
  reading the proof needs and the uses supply. Also check whether the uses ever need `P` to close up into a
  whole cycle.
- Lemma 2.7's proof defines "stuck" as "no slides available on the cycle", but then treats a cycle with no gaps
  as unstuck and uses "stuck" to conclude that every vertex sees a gap. Find the reading under which each step holds.
- Lemma 2.5: the final "swap the red edge with the blue edge f" and the direction of each `+e_i - e_{i-1}` need
  the right choice of acting endpoint; pin down exactly which swaps are meant.
- Lemma 2.9: "delete C from the graph ... adding C back" needs Lemma 2.7 relative to a part of the graph.
- The paper proves Theorem 2.4 before the lemmas it cites; in Lean the lemmas come first. Record that.

## Rules

- Work only inside `lean/`. Do not edit, move or delete anything else in this folder (the paper, figures,
  `AGENTS.md`, ...). `AGENTS.md` describes the LaTeX paper; its build instructions are not your task.
- This folder is a git repository: make no commits, and do not leave a nested `.git` inside `lean/`
  (if `lake init`/`lake new` creates one, remove it). Keep `.lake/` out of git via `lean/.gitignore`.
- Installs: the user forbids package-manager installs (`brew`, `pip`, `npm`, `uv`, `elan self update`, ...)
  without explicit approval. The ONE approved exception: fetching Mathlib and its dependencies into
  `lean/.lake` through `lake` (including `lake exe cache get` for prebuilt oleans, and the Lean toolchain that
  Mathlib pins if elan needs to fetch it). Lean 4.36.0, 4.26.0 and 4.21.0 toolchains are already installed;
  prefer a Mathlib release matching an installed toolchain (4.36.0) if one exists. Never build Mathlib from
  source: if the cache is unavailable, stop and tell me. Disk is tight (about 25 GB free).
- If you hit something needing any other install or download, stop and ask.

## Working method

- First turn: set up the project (Mathlib dependency, cache, a trivial file importing Mathlib builds), then write
  the definitions and the *statements* of all numbered results (proofs may be `sorry` at this stage only) in
  paper order, and stop for my review of the statements before proving anything. Suggested layout: one file per
  paper item or small group, e.g. `Samc/Defs.lean`, `Samc/Completion.lean`, `Samc/GapTransport.lean`,
  `Samc/EdgeSwaps.lean`, `Samc/FIsT.lean`, `Samc/GapStates.lean`, `Samc/Main.lean`.
- After statements are agreed: prove in paper order, building as you go. Do not change an agreed definition or
  statement without telling me what and why in your reply.
- Keep `PROGRESS.md` (what is proved, what is in progress, current obstacles, the remaining `sorry`s with
  locations) and `DEVIATIONS.md` current at the end of every turn; a fresh agent may have to take over from
  those files alone.
- End each turn with a short reply: what you did, the build status, the list of remaining `sorry`s, any change to
  definitions or statements, and any doubt about the paper's argument.

## Decisions after the statement review (2026-12-04, manager)

The statements in `Samc/*.lean` as of the first checkpoint are approved, with the rulings below. Theorem 1.1,
Theorem 2.4, Lemma 2.5, Lemma 2.8 and Lemma 2.9 keep their current statements unchanged. The paper-wording
problems found are findings for the author: keep each one documented in `DEVIATIONS.md` under a heading
"Findings about the paper" (what the paper says, why it fails or is ambiguous, the counterexample, the reading
adopted). Proceed under the following readings, which are the ones the paper's proofs actually use.

1. **Lemma 2.6, endpoint.** Adopt the reading: the starting vertex `v0` of `P` (the end of `e_0` not shared with
   `e_1`) is an endpoint of Gamma. Replace `hendpoint` by `Endpoint Γ a`. Keep the six-vertex counterexample to
   the other reading in `DEVIATIONS.md` (ideally also as a small Lean-checked example, low priority, at the end).
2. **Lemma 2.6, closed paths.** Prove one general form that the paper's uses need: a path `v0..v(n+1)` carrying
   `e_0..e_n`, plus an occupied edge `e_(n+1) = v(n+1) c` different from `e_n`, where `c` may be off the path or
   equal to `v0` (the whole-cycle case). Then derive `lem_gap_transport` with the paper's literal shape (simple
   path with edges `e_0..e_(n+1)`, start vertex an endpoint) as a corollary. The proof must be the paper's:
   alternating case by the slides `+e(j-1) - e(j)`, then induction on the first doubly-occupied position.
3. **"Stuck" (Lemma 2.7).** Define `Stuck` as: every vertex of the cycle is an endpoint of Gamma (the reading
   every step of the proof uses). Also prove the bridge lemma: on a cycle of `F` carrying at least one gap of
   `Γ = F \ D`, this is equivalent to the literal "no slide is available on the cycle"; keep the literal
   definition under another name (`NoSlides`) and the eight-vertex example in `DEVIATIONS.md`.
4. **Lemma 2.7, conclusion.** State `lem_edge_swaps` with the conclusion the paper's own use in Lemma 2.8 reads
   into it: there is `D'` with `IsGapSet G F k D'`, `f ∈ D'`, and `BySwaps G k (F \ D) (F \ D')`. This is stronger
   than the printed sentence (it implies it; also state the printed form as a corollary). Hypotheses stay as
   they are now (arbitrary 2-factor `F`, `1 ≤ k`, connected, bipartite, `2k < card V`). If Lemma 2.9 needs a
   further "relative to a part of the graph" form, obtain it the way the paper does (apply 2.7 to the graph
   with the cycle deleted, then lift the swaps back), as separate lifting lemmas; record them.
5. **Lemma 2.5.** "z and x at minimal distance" is read as minimising over all pairs (Case 2 endpoint, non-endpoint
   on its T-cycle). Acting endpoints as you listed them. Follow the paper's order: crossing-edge count
   (`b ≤ r`, `2r ≤ b`), then exclusion of Case 2, then construction of `D` and `F`.
6. **Theorem 2.4.** Keep the statement. Additionally prove the form the paper's proof states: for every gap set
   `D` of `T`, `N(T \ D)` is that maximal neighbourhood. The proof must go through Lemmas 2.5, 2.8, 2.9 as in
   the paper; Theorem 1.1 must be derived from Theorem 2.4 by the paper's finiteness argument.
7. **Order.** Imports/proofs in dependency order 2.5, 2.6, 2.7, 2.8, 2.9, 2.4, 1.1 (recorded deviation).
8. Mathlib cache: keep using `MATHLIB_CACHE_DIR="$PWD/.lake/mathlib-cache"`; do not touch `~/.cache/mathlib`.

Anything beyond these rulings that changes a definition or a numbered statement needs to be reported first.
If while proving you find a step of the paper that is actually wrong (not merely terse), stop on it and report.

## Parallel work (2026-12-04, manager): three agents, disjoint files

Three agents now work in this directory at the same time. Statements of all numbered results and all
definitions in `Samc/Defs.lean` are frozen; each agent proves its own items using the other items only through
their (possibly still `sorry`) statements.

| Agent | Items | Files it owns (may create/edit) |
|---|---|---|
| lean-worker | Lemma 2.6 (general form + numbered), Lemma 2.7 + stuck bridge | `Samc/GapTransport*.lean`, `Samc/EdgeSwaps*.lean`, `PROGRESS.md`, `DEVIATIONS.md` |
| lean-worker-gapstates | Lemma 2.9 (incl. deleting the leaf cycle and lifting swaps back) | `Samc/GapStates*.lean`, `PROGRESS-gapstates.md`, `DEVIATIONS-gapstates.md` |
| lean-worker-main | Lemma 2.8, Theorem 2.4 (both forms), Theorem 1.1 | `Samc/FIsT*.lean`, `Samc/Main*.lean`, `Samc/Connected*.lean`, `PROGRESS-main.md`, `DEVIATIONS-main.md` |

Rules for all three:

- Edit only files you own. Everything else is read-only for you, in particular `Samc/Defs.lean`,
  `Samc/SwapBasics.lean`, `Samc/Completion*.lean`, `Samc.lean`, `lakefile.toml`, and the other agents' files.
  If you need a general helper that is not there, put it in a new file of your own (e.g.
  `Samc/GapStatesBasics.lean`); do not add it to a shared file. If you believe a frozen statement or definition
  must change, or another agent's statement is not usable as stated for your proof, stop and report to the manager.
- Build only your own modules, e.g. `lake build Samc.GapStates`, never bare `lake build`, and never any
  `lake update` / `lake exe cache` command: the other agents share this `.lake`. If a build reports another
  agent's file as broken, wait a minute and retry before reporting; do not fix it.
- New files of yours need no entry in `Samc.lean` beyond being imported by your own top file
  (`Samc/GapStates.lean`, `Samc/Main.lean`, ...), which `Samc.lean` already imports.
- Record your status and deviations in your own `PROGRESS-*.md` / `DEVIATIONS-*.md` (same content rules as
  `PROGRESS.md` / `DEVIATIONS.md`). The manager merges them at the end.
- Everything else in this briefing applies unchanged (faithful statements, the paper's route, no installs,
  no commits, work only inside `lean/`).
