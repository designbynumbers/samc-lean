# Lean verification handover — lean-worker

Updated 2026-12-04, fifth checkpoint. Read the whole `BRIEFING.md`, including
**Decisions after the statement review** and **Parallel work**, before resuming.

**Both forms of Lemma 2.6, the Stuck bridge, and all of Lemma 2.7 are fully
proved.** All three paragraphs of 2.7 follow the paper's route: local gap
transport, three-occupied-edge preparation and the minimal-H-path induction
for stuck cycles, then the minimal-H-path induction for gap-free cycles.
The printed-form corollary is proved too. There are no remaining `sorry`s
in this worker's scope, and no frozen statement or definition was changed.
There is no mathematical stop and no approval request pending.

## Scope during parallel work

This worker owns only `Samc/GapTransport*.lean`, `Samc/EdgeSwaps*.lean`,
`PROGRESS.md`, and `DEVIATIONS.md`. Other files are read-only, including Defs,
SwapBasics, Completion, Samc.lean, lakefile.toml, and Review.lean.
The statements of all numbered results and the definitions in Defs are
frozen. Do not alter them. Other workers own 2.9 and 2.8/2.4/1.1; consult
`PROGRESS-gapstates.md` and `PROGRESS-main.md` for their current status.
Do not overwrite or consolidate their handovers.

Build only owned modules, e.g. `lake build Samc.EdgeSwaps`, never bare
`lake build`. No Lake update or cache commands while the workers share
`.lake`. If another worker's file breaks a build, wait a minute and retry;
do not fix their file. All work stays inside lean; no commits or installs.

The author's previous ruling remains: adopt evident readings of figure,
wording and bookkeeping discrepancies, document them, and continue. Stop
only if the argument fails under every reasonable reading or a frozen
statement/definition would have to change. The Case 1 diagram is resolved
by the text, with the original Lean counterexample retained.

## Build and trust status

- `lake build Samc.EdgeSwaps` succeeds (2,673 jobs at this checkpoint).
- The top module now includes scoped `#print axioms` checks, so the prescribed
  build alone audits 2.6, the Stuck bridge, receiver preparation, both H-path
  inductions, 2.7 and its printed corollary. All list exactly
  `[propext, Classical.choice, Quot.sound]`; none lists `sorryAx`.
- No explicit placeholders remain in `Samc/GapTransport*.lean` or
  `Samc/EdgeSwaps*.lean`. The completed numbered theorem is still at
  `Samc/EdgeSwaps.lean:39`; its printed corollary is at line 87.
- `EdgeSwapsAudit.lean` retains the expanded independent audit declarations.
  It was not separately run this turn: the user permitted only
  `lake build Samc.EdgeSwaps`, and every build/check invocation respected that.
- There are two harmless unused-variable warnings in the frozen 2.6
  signatures: `hc` and `hsetup`. The auxiliary proof is stronger locally,
  but those hypotheses have not been removed or renamed.
- All new auxiliaries are proved without placeholders. No custom axioms,
  `admit`, `native_decide`, `unsafe`, or `implemented_by` were introduced.
- Lean/Mathlib remain pinned at 4.36.0. Existing prebuilt oleans supplied the
  two additional Mathlib imports (Connectivity.Subgraph and Matching).
  No Mathlib source compilation, downloads, installs, Lake cache/update
  commands, or commits occurred. No files outside lean were edited.

## Completed numbered results and bridge

- `gap_transport_general`, `Samc/GapTransport.lean:20`.
- `lem_gap_transport` (Lemma 2.6), `Samc/GapTransport.lean:49`.
- `stuck_iff_noSlides_of_gap`, `Samc/EdgeSwaps.lean:14`.
- `lem_edge_swaps` (Lemma 2.7), `Samc/EdgeSwaps.lean:39`.
- `lem_edge_swaps_printed`, `Samc/EdgeSwaps.lean:87`.

All retain their frozen statements. The previous `lem_completion` (2.5)
remains approved and fully proved, unchanged. No later numbered theorem is
claimed proved by this worker; their owners maintain separate status.

## How the 2.6 proof follows the paper

The previous GapTransportBasics, GapTransportPath and
GapTransportAlternating files already proved legality, locality and the
backward alternating sequence. This turn added:

1. `GapTransportFirstDouble.lean`: `first_double_occupancy` scans successive
   gap/occupied pairs without moving anything. It returns either the whole
   alternating path or the first occupied/occupied junction uv followed by
   the next edge of R. The prefix is `Q.concat huv`; the shorter induction
   path is `R.cons huv`. Recursion in this selection only proceeds when the
   next edge is unoccupied, so it really selects the first double occupancy.
2. `GapTransportInduction.lean`: `gap_transport_first_double_induction`
   applies `alternating_gap_transport` to the prefix first, filling e0 and
   emptying uv. Only then does it recurse on the shorter suffix. It checks
   the new starting endpoint using `endpoint_at_last_path_gap`, preserves
   interior containment, and uses edge confinement to preserve the filled
   e0 and the final guard. The auxiliary head/last edge encoding avoids
   list-index casts; it does not change a numbered statement.
3. `GapTransport.lean`: the general statement supplies its head/last facts
   directly. The numbered corollary drops the final edge of its simple
   path, uses that edge as occupied guard, and enlarges the permitted edge
   set back to the original path. No parity or connectedness was used.

`GapTransportPath.lean` also gained reversal and prefix/suffix containment
lemmas and the endpoint fact for the newly empty final prefix edge.

## Established parts of 2.7, by file

- `EdgeSwapsBasics.lean`: at a degree-two vertex of Γ inside F both F-edges
  are occupied; both ends of a missing F-edge are endpoints; another F-neighbor
  always exists; bipartiteness rules out a triangle; component edge membership.
- `EdgeSwapsStuck.lean`: a boundary from endpoint a to non-endpoint b admits
  the slide +xa-ab using the gap xa before a and occupied guard bc after b.
  The four vertices are distinct using bipartiteness. No slides forces
  endpoint status to propagate along all F-walks. A gap supplies an endpoint,
  proving the bridge; conversely all endpoints prohibit the two occupied
  edges needed for a slide. The numbered bridge assembles these facts.
- `EdgeSwapsGapSets.lean`: `factor_card_edges`; moves confined to F remain
  inside F; `gapSet_of_state_le_factor` counts exactly k missing F-edges
  for any state inside F, using |E(Γ)|+k=|V| and |E(F)|=|V|.
- `EdgeSwapsTransfer.lean`: `transfer_gap_to_degree_two_edge` performs exactly
  +bd-dc then +ab-bd, for a gap ab and target cd with both vertices degree
  two on a distinct F-cycle. It proves the final edge set is Γ minus cd
  plus ab and that cd is a gap. `transfer_preserves_gapSet` gives a final
  gap set inside the same F. The temporary connector may lie outside F.
- `EdgeSwapsCycleGraph.lean`: host walks project to H-reachability by
  suppressing steps inside one component; `cycleGraph_connected`; the size
  bound gives an unstuck component; positive k gives a gap-bearing component.
- `EdgeSwapsCyclePaths.lean`: every simple F-path automatically satisfies
  InteriorEdgesContained for Γ inside F, because its interior vertices
  already have two path neighbors. `transport_on_factor_path` applies 2.6
  and returns a gap set, retaining the restriction to that path's edges.
- `EdgeSwapsCycleCover.lean`: `factor_cycle_starting_with` converts the
  degree-two definition to Mathlib's cycle API and chooses an orientation.
  `cover_cycle_edge_with_occupied_neighbor` drops the occupied guard from
  that cycle, splits at a gap edge, reverses the prefix through that edge,
  and applies 2.6. Every changed edge remains in the specified component.
- `EdgeSwapsUnstuck.lean`: `fill_gap_on_unstuck_cycle` takes an adjacent gap
  toward a degree-two vertex on the cycle and applies 2.6; the old occupied
  edge at the start stays occupied, so the start becomes degree two.
  `cover_edge_on_unstuck_cycle` (line 70) implements both cases of the first
  paragraph of 2.7: direct transport with an occupied neighbor; otherwise
  this preparation followed by direct transport. It returns D' and a
  sequence confined to the specified F-cycle, with the target in D'.
- `EdgeSwapsPreparation.lean` (new this turn): proves even vertex count for
  a bipartite degree-two graph, applies it to each F-component, and uses the
  degree sum to exclude exactly one degree-two vertex in a state on that
  component. `fill_gap_along_factor_path` packages the path transport while
  keeping the other starting edge occupied. `fill_gap_preserving_neighbor`
  follows the cycle away from an occupied neighbor a, stopping at another
  degree-two vertex before a; path confinement preserves a's degree.
  `prepare_transfer_receiver` (line 153) chooses an initially occupied middle
  edge at x and fills the at most two neighboring gaps by these applications
  of 2.6. Both ends of that middle edge finish with degree two.
- `EdgeSwapsPropagation.lean` (new): `unstick_adjacent_cycle` (line 51)
  prepares the receiver and transfers from the adjacent stuck donor. It
  proves the donor is now unstuck and still carries a gap. A gap remains
  at the occupied neighbor of the transfer vertex; it is distinct from
  the gap just filled. All other cycles retain their vertex degrees.
  `shortest_cycle_path` uses `Nat.find` to minimize H-walk length to a
  selected class of cycles. `unstick_cycle` (line 133) uses strong induction
  on a length bound, choosing a shortest path anew at each state. Minimality
  makes its penultimate cycle stuck. One transfer makes it unstuck and
  yields a strictly shorter prefix. If the target is not that penultimate
  cycle, its degrees are unchanged, so it remains stuck for induction.
- `EdgeSwapsGapPropagation.lean` (new): `gap_to_transfer_vertex` (line 37)
  either uses the incident gap or applies the occupied-neighbor case of
  2.6 to bring one there. `gap_to_adjacent_full_cycle` (line 59) transfers
  it into a full cycle, proving that cycle has both a gap and a degree-two
  vertex afterwards. Other cycles retain their degrees.
  `bring_gap_to_gap_free_cycle` (line 107) minimizes distance to a gap-bearing
  cycle and inducts on length, with full penultimate cycle by minimality.
- `EdgeSwaps.lean`: assembles the three cases, and checks whether the target
  edge has already become a gap before the final local transport.
- `EdgeSwapsAudit.lean`: scoped axiom checks; not imported by the top module.
  The prescribed build runs the key checks directly in `EdgeSwaps.lean`.

All other owned helper files are imported transitively by EdgeSwaps.lean;
no Samc.lean edit is necessary or permitted.

## Remaining work in this worker's scope

None for the assigned 2.6/2.7 work. All numbered statements and all of Defs
remain unchanged. No additional Mathlib import was needed this turn.
Do not alter or audit the other owners' work; their handovers govern it.

## Review constraints and retained findings

There were no new paper failures this turn. The formerly pending two-degree-
two-vertex assertion and the two gap-filling paths are now proved. The
short explanation of why the second path must stop before the protected
vertex is recorded under Findings about the paper. The existing findings
remain, including the Lean-checked C6 Case 1 counterexample, the documented
2.6 endpoint counterexample, the need for closing guards, the literal Stuck
problem, and the stronger 2.7 gap-set conclusion. The full local 2.6 proof
needs neither bipartiteness nor the guard-location alternative, but only
hbipartite was removed earlier under explicit authorization; hc remains
frozen. Definitions and numbered statements were not changed this turn.

The older six-vertex 2.6 and eight-vertex literal-NoSlides examples remain
unformalized and lower priority. Existing 2.5 foundations and the Case 1
example are read-only in the parallel phase.

Commands from lean/:

```sh
lake build Samc.EdgeSwaps
rg -n '^\s*sorry\b' Samc/GapTransport*.lean Samc/EdgeSwaps*.lean
```


---

# Appended: Lemma 2.8, Theorem 2.4, Theorem 1.1


Updated 2026-12-04. Read `BRIEFING.md` (including its last two sections),
`PROGRESS.md`, and `DEVIATIONS.md` before continuing.

Worker: `lean-worker-main`. Owns only `Samc/FIsT*.lean`, `Samc/Main*.lean`,
`Samc/Connected*.lean`, and these `*-main.md` notes. No changes to frozen
statements, shared files, or other workers' files. No installs/downloads,
cache commands, or commits. Build only `lake build Samc.FIsT`,
`lake build Samc.Main`, or `lake build Samc.Connected` from `lean/`.

## Completed assigned work

All four requested proof terms compile with their approved statements
unchanged. No `sorry` or other placeholder remains in this worker's files.
The results remain conditional on the unfinished dependency proofs below.

| Item | Declaration | Location |
|---|---|---|
| Lemma 2.8 | `lem_F_is_T` | `Samc/FIsT.lean:18` |
| Theorem 2.4 | `thm_main` | `Samc/Main.lean:34` |
| Every-D form of 2.4 | `thm_main_for_gapSet` | `Samc/Main.lean:53` |
| Theorem 1.1 | `thm_samc_connected` | `Samc/Connected.lean:20` |

### Argument and helper map

- `FIsTBasics.lean`: degree counting gives equal edge counts for 2-factors,
  hence an F-edge outside T if F differs from T. The long-cycle hypothesis
  supplies `2*k < card V`. Finally,
  `q(T,F minus D) + |D intersect T| = q(T,F)` proves strict improvement
  when a final k-edge gap set contains a red edge and the original gaps
  all lie in T.
- `FIsT.lean`: the red edge is occupied initially because D lies in T;
  `lem_edge_swaps` gives the final gap set containing that edge; strict
  improvement contradicts `overlap_le_of_maximal`. It uses 2.7 only through
  its approved statement.
- `MainGapSet.lean`: `gapSet_of_nonincident` checks the degree and endpoint
  counts after deleting nonincident edges. `StandingHypotheses.exists_gapSet`
  chooses k alternating edges on one long T-cycle to supply the implicit
  initial state needed for existence in 2.4. No swap argument is used here.
- `MainBasics.lean`: `exists_maximalNeighborhood_containing` uses the finite
  family of all neighborhoods, ordered by inclusion. `q_gapSet_eq` counts
  edges to show that all admissible T-gap states have equal overlap.
- `Main.lean`: `maximalNeighborhood_eq_gapState` follows 2.5 then 2.8.
  Finite maximal-neighborhood existence gives one such neighborhood;
  2.9 and equal overlap identify all of them. The every-D form follows by
  the same 2.9 comparison with the witness from `thm_main`.
- `Connected.lean`: finite maximal-neighborhood existence puts Γ and Γ'
  in maximal A and B. Theorem 2.4 gives A = B. Membership gives paths
  from a common center; reversal and concatenation give Γ → Γ'. This is
  the paper's finiteness argument, not a direct gap-state shortcut.

## Build and trust status

Final verification: `cd lean && lake build Samc.Connected` **succeeded**
(2,693 jobs). Main and Connected compiled without local warnings.
Earlier `lake build Samc.FIsT` also succeeded. Transient errors in the
parallel worker's files were retried after waiting; none were edited.

The six `#print axioms` commands at `Connected.lean:42` onward report:

- `lem_F_is_T`, `thm_main`, `thm_main_for_gapSet`, `thm_samc_connected`:
  `[propext, sorryAx, Classical.choice, Quot.sound]`.
- `StandingHypotheses.exists_gapSet`, `exists_maximalNeighborhood_containing`:
  `[propext, Classical.choice, Quot.sound]`.

Thus the assigned proof terms are complete, but the whole paper is **not**
yet verified without `sorryAx`. The following were the only explicit
placeholders found in `Samc/*.lean` at the final scan:

| Owner / item | Declaration | Placeholder location |
|---|---|---|
| lean-worker / 2.7 | `lem_edge_swaps` | `Samc/EdgeSwaps.lean:48` |
| lean-worker-gapstates / 2.9 | `lem_gap_states_connected` | `Samc/GapStates.lean:21` |

The scan found no `admit`, custom `axiom`, `native_decide`, `unsafe`, or
`implemented_by` in project Samc sources. Other workers are active, so the
dependency placeholder locations may change. After they finish, rerun the
same Connected build to recompute the audits. No assigned work remains.

## Paper and handoff

No new mathematical obstruction was found. `DEVIATIONS-main.md` records
the implicit state-existence construction and the previously approved
qualifications about final F-gap states in 2.8 and ambient neighborhood
connectivity in 1.1. No frozen statement or definition was altered.

No context compaction occurred in this worker session; exact context
occupancy is not exposed. These notes contain the full implementation map
and trust status for a fresh worker or the supervising manager.


---

# Appended: Lemma 2.9


Updated 2026-12-04, completion checkpoint. Read `BRIEFING.md` completely,
including its last two sections, before further work. This file supplements
the other workers' notes.

**Lemma 2.9 is fully proved.** The frozen statement of
`Samc.lem_gap_states_connected` is unchanged. Its original placeholder has
been replaced by the common-target construction and reversal. There are
**no remaining sorrys in `Samc/GapStates*.lean`**.

## Verification and ownership

- `cd lean && lake build Samc.GapStates` succeeds (2,733 jobs).
- `#print axioms lem_gap_states_connected`, retained at the end of
  `Samc/GapStates.lean`, reports exactly
  `[propext, Classical.choice, Quot.sound]`. There is no `sorryAx`.
- The other worker completed `lem_edge_swaps` during this continuation.
  Both numbered dependencies, 2.6 and 2.7, now have standard-only axiom
  audits, and the final 2.9 audit includes their entire dependency closure.
- No `sorry`, `admit`, `axiom` declaration, `native_decide`, `unsafe`, or
  `implemented_by` occurs in the owned Lean files.
- Only `Samc/GapStates*.lean`, this file, and `DEVIATIONS-gapstates.md`
  were edited. Shared definitions, every numbered statement, and the other
  workers' files remain untouched.
- All builds used the requested `lake build Samc.GapStates` target. No bare
  build, download, install, cache command, or commit was run.
- Transient errors in the other worker's in-progress EdgeSwaps modules
  cleared during the turn; none remain in this target's dependency build.

## Completed argument

1. If T has multiple components, choose a leaf of a spanning tree of H;
   its complement is connected and there is a transfer edge xy with x on C.
   If T has one component, choose any x and use gathering alone.
2. Obtain a cycle walk based at x. Its tail P is a simple path through all
   vertices of C. Its first edge is e₁, its last is eₙ, and the discarded
   first edge of the cycle is the closing edge fₙ at x. Bipartiteness gives
   `P.length + 1 = 2*n`; LongCycles gives n>k.
3. Define `placed P m` to be the edges in positions 0,2,…,2m−2 of P.
   These are exactly {e₁,…,e_m}, with cardinality m.
4. If C initially has no gaps, use the same relative-2.7/transfer step
   with m=0 to import one at eₙ. Then apply 2.7 for the first placement at
   e₁ (or do nothing if e₁ already is a gap).
5. Given m>0 placed gaps, if the remaining suffix carries a gap, choose
   its nearest gap with `Nat.find`. Reverse the prefix through that gap
   and apply `transport_gapSet`, hence the stated `gap_transport_general`.
   The occupied preceding edge is the guard. The changed path excludes
   every previously placed edge.
6. If the suffix carries no gaps, all C-gaps are already placed. Matching
   of gaps forces the intervening edges and closing edge to be occupied.
   If m<k there is an outside gap. If y already sees a gap, use it;
   otherwise apply 2.7 on the complement and lift, leaving C unchanged.
   The late vertices of P have degree two, so transfer the source gap
   exactly to eₙ, then perform the next gathering step.
7. Induct on m to k. The reachable gap set contains `placed P k` and both
   have cardinality k, so they are equal. This also proves the canonical
   target is an admissible gap set without a separate matching count.
8. Run both inputs to that same target; compose the first sequence with
   the reversal of the second.

No use of Theorems 1.1 or 2.4, no alternative connectivity argument, and no
reproof or bypass of 2.6 or 2.7 is involved. The four elementary graph/path
helpers reused from the other worker are `split_walk_at_edge`,
`factor_path_interior`, `cycleEdge_of_adj`, and
`factor_edges_occupied_at_degree_two`. They do not replace either numbered
lemma. The actual move constructions use the frozen numbered statements
and the predecessor's proved transfer and transport interfaces.

## File inventory

All auxiliary declarations are in `Samc.GapStates`; the numbered theorem
is in `Samc`.

- `GapStatesLifting.lean`: complementary vertex subtypes and `joinParts`;
  degree/count formulas; `lift_swapAt`, `lift_bySwaps`; split/rejoin identities.
- `GapStatesCycles.lean`: connectivity of H; spanning-tree leaf;
  connectivity after deleting C; `exists_leaf_with_transfer`;
  restricted factor and strict vertex bound.
- `GapStatesRestriction.lean`: `missingEdges`; exact counts and restriction;
  `gap_count_partition`; relative application and lifting of 2.7 via
  `move_gap_outside_cycle`.
- `GapStatesTransfer.lean`: endpoints of gaps and the exact two moves
  +bd−dc, +ab−bd; `transfer_gapSet` returns the exact modified gap set.
- `GapStatesTransport.lean`: containment in T under confined swaps and
  `transport_gapSet`, the gap-set interface to the stated 2.6 general form.
- **`GapStatesOrder.lean` (new)**: `edgeAt`, `placed`, and their cardinality
  and exclusion facts; `CycleOrder`, `exists_cycle_order`, `CycleOrder.room`;
  adjacent-gap exclusion; `gaps_gathered`; `degree_two_after_placed`.
- **`GapStatesGather.lean` (new)**: `gather_path_first` applies 2.6 to the
  reversed prefix through the selected gap; `gather_next` selects the
  nearest gap and preserves all placed ones.
- **`GapStatesCanonical.lean` (new)**: outside-gap existence and positive
  restricted chain count; invariance of C-gap memberships;
  `gap_to_transfer_source`, `import_gap_to_leaf`; `LeafAccess`;
  `gather_advance`, `reach_canonical`.
- `GapStates.lean`: unchanged numbered statement, completed proof, axiom audit.

## Remaining work in this scope

None. The target builds, the theorem is kernel-checked with only standard
axioms, and there are no owned placeholders. Consult the other workers'
notes for the rest of the project; no whole-project build was performed.

## Lean-specific cautions

Component-support decidability can cause subtype enumeration instances to
be propositionally, but not definitionally, equal. The relative-application
and new transfer-composition declarations locally disable
`SimpleGraph.instDecidableMemSupp`, as in the predecessor's implementation.
This is confined to those declarations. No global/shared instance changed.
For cardinalities use `Nat.card` to avoid enumeration dependence; for
neighbors use `← SimpleGraph.ncard_neighborSet` if needed.

`removeEdges` is graph difference internally. For an arbitrary undirected
edge use `SimpleGraph.edgeSet_deleteEdges`; for adjacency use
`SimpleGraph.deleteEdges_adj`. Do not rely on raw projections for membership
in a finite deleted set.

## Paper assessment and context

No fatal proof gap, unusable frozen statement, or requested statement change
was found. The previously recorded wording issues are now covered by actual
proofs: spanning-tree monotonicity, the direction of the gathering path,
initially empty C, the one-cycle case, and the common target/reversal.
See `DEVIATIONS-gapstates.md` for precise readings.

At this completion checkpoint the agent's context is roughly half full;
this handover is complete and no continuation is needed for Lemma 2.9.
