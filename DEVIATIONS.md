# Verification progress and deviations

Updated 2026-12-04, lean-worker fifth checkpoint under the parallel-work rules.
Lemma 2.5 remains approved and fully proved. Both forms of 2.6 and the Stuck
bridge are fully proved. All of 2.7 and its printed corollary are now proved:
the three-edge preparation and both minimal-H-path inductions are complete.
The scoped build and axiom audit pass, with no placeholders in this worker's
modules and only the standard three axioms. No frozen statement or definition
was changed this turn.
The diagram discrepancy is resolved by the author's textual reading, documented
below with the retained Lean counterexample. There is no current mathematical stop.

## Approved review changes applied

- 2.6 now requires `Endpoint Γ a`, the starting vertex. The separately stated
  `gap_transport_general` permits an occupied last edge to end outside the
  simple path or close at its start. It changes only edges on the path and
  has only local hypotheses (a finite simple host and the stated state
  and path conditions), so it is usable for arbitrary F in 2.7.
  At the author's request, the unused `hbipartite` hypothesis was dropped.
  The proved elementary and alternating constructions use only degrees,
  adjacency and simple-path support. The full induction and literal-shaped
  corollary are now proved without a bipartite hypothesis in the auxiliary.
- `NoSlides` preserves the literal definition; `Stuck` now means every
  vertex of the cycle is an endpoint. `Unstuck` remains its negation.
  `stuck_iff_noSlides_of_gap` now proves the requested bridge.
- 2.7 concludes with a gap set `D'`, `f ∈ D'`, and reachability from
  `F \ D` to `F \ D'`. `lem_edge_swaps_printed` derives the former printed
  conclusion from this strengthened result. Both the strengthened theorem
  and the corollary are fully proved and audited without `sorryAx`.
- The global minimization reading, crossing counts, acting endpoints,
  Case 2 contradiction, and final construction for 2.5 are all now proved.
- `thm_main_for_gapSet` states the requested additional form for every gap
  set of T. This item is now owned by lean-worker-main; consult its handover
  for current status. This worker does not edit its statement or proof.
- The root imports list the paper items in dependency order 2.5, 2.6, 2.7,
  2.8, 2.9, 2.4, 1.1. Actual dependencies will be added as proofs reach each
  item. `Completion` imports its counting, path and construction auxiliaries,
  which depend on `SwapBasics`. The 2.6 auxiliary modules follow `Completion`.
  The independent findings module is also included in the default build.

No approved definition or numbered statement was changed beyond these
rulings. `exchange` and the named finite examples are new auxiliary
definitions, not replacements for the agreed state or swap definitions.
The new `CaseTwo`, `crossingCount`, `completionGapGraph`, and
`AlternatingGapPath` similarly name intermediate objects used in the proofs.

## Completed proof details and encodings

**2.5 counting.** `crossingCount` counts at the endpoint of a crossing edge,
so each undirected crossing edge is counted exactly once. Reversing the
double sum gives the count at non-endpoints. The local blue/red degree
balance supplies multiplicities in the paper's terse count at y; the proofs
then establish `b ≤ r`, `2r ≤ b`, and `b = r = 0` in that order.
`countedNeighbors` fixes a classical finite enumeration for these sums,
avoiding instance-dependent neighbor-finset terms without altering any
approved graph, degree or endpoint definition.

**2.5 path.** `shortest_caseTwo_path` minimizes path length over all pairs
(non-endpoint, Case 2 endpoint) joined by a T-path, using `Nat.find`.
Strictly shorter prefixes and suffixes prove every interior vertex is
an endpoint and is not Case 2. `completion_path_swaps` consumes two edges
per step, performing exactly the paper's odd-indexed swaps in increasing
order. Each step preserves q and the red edge set. At the end, only z and x
have changed degrees: z becomes degree one and x degree two. All interior
degrees are restored. This explicitly justifies the final acting endpoint
u even if u lies inside the selected path; it is enough that u is neither
z nor x. `no_caseTwo` then performs the exact final swap +uw-wx.

**2.5 completion.** `completionGapGraph` is exactly the blue non-crossing
edges at endpoints. Its degree is one at each endpoint and zero elsewhere.
The degree-sum formula counts its edges as k. Its union with Γ has every
degree two, and deleting those same edges recovers Γ. The final
`lem_completion` assembles these facts without changing its statement.

**2.6 alternating construction.** `AlternatingGapPath` records an alternating
run of gap/occupied pairs and the required acting endpoints. The local
interior-edge lemmas verify how gaps force those endpoint conditions.
`alternating_gap_transport` performs the backward slides n,n−2,...,1,
proving state preservation and edge confinement at each step.

**2.6 first-double induction.** `first_double_occupancy` scans successive
pairs without making moves. It returns either a fully alternating path or
an alternating prefix Q followed by uv whose next edge is occupied. This
is the first such position, since recursion only proceeds when that next
edge is unoccupied. `gap_transport_first_double_induction` applies the
backward slides to that prefix first, then recurses on the strictly shorter
suffix beginning with uv. Edge confinement preserves the original filled
e0 and the final guard. The newly unoccupied uv has an endpoint at its
starting vertex, checked via the prefix's interior-edge condition. The
head/last edge encoding is an auxiliary convenience, not a statement change.
`lem_gap_transport` drops its last edge, uses it as the guard, and applies
`gap_transport_general`. Both frozen statements are proved unchanged.

The local induction actually does not need the frozen guard-location
hypothesis `hc` (distinctness from the last edge suffices), and the numbered
corollary does not need its standing setup `hsetup`. Those hypotheses are
retained exactly as frozen; Lean emits unused-variable warnings for them.
No statement has been generalized by removing them.

**2.7 Stuck bridge.** A boundary from an endpoint a to a degree-two vertex b
has a gap xa before a and an occupied continuation bc after b. The valid
slide +xa-ab exists; bipartiteness rules out x=c. With no slides, endpoint
status therefore propagates along F-walks. A gap supplies an endpoint, so
every vertex of its component is an endpoint. Conversely, a cycle of only
endpoints cannot have the two occupied edges meeting in a slide. This proves
the approved bridge without imposing a gap condition on `Stuck` itself.

**2.7 first paragraph.** `factor_cycle_starting_with` uses Mathlib's theorem
that finite degree-two components are cycles and chooses the orientation
beginning with the target. With an occupied neighbor as the final guard,
`cover_cycle_edge_with_occupied_neighbor` drops that guard, selects a prefix
ending at a gap, reverses the prefix, and applies 2.6. This is the paper's
path from occupied neighbor through target to gap, read in transport order.
If the target has no occupied neighbor, `fill_gap_on_unstuck_cycle` follows
an adjacent gap toward a degree-two vertex and applies 2.6 first; the
original target edge is preserved and its endpoint becomes degree two.
`cover_edge_on_unstuck_cycle` then applies the first case. Both constructions
prove that every changed edge stays on the specified cycle.

**2.7 transfers and invariants.** `transfer_gap_to_degree_two_edge` performs
exactly +bd-dc, then +ab-bd, and proves the temporary bd cancels. Its final
edge set is the original edge set minus cd plus ab. `gapSet_of_state_le_factor`
uses the degree-sum formula to show that any resulting state inside F has
exactly k missing F-edges. These facts retain the approved stronger 2.7
conclusion. The three-occupied-edge preparation and both inductions in H
are now proved as described below.

**2.7 preparation.** On the vertex subtype of an F-component, bipartiteness
and degree two give equal color-class sizes, hence even cycle size. The
degree sum of the restricted state excludes exactly one degree-two vertex:
it would equal the even cycle size plus one. Thus after filling the first
neighboring gap at x, there is still another degree-two vertex. For the
second neighboring gap, choose the cycle orientation away from x and
stop at that other vertex before reaching x. Lemma 2.6's edge confinement
keeps both edges at x occupied. The middle edge was chosen occupied in the
original state and remains occupied. These are the paper's two applications
of 2.6, with their direction and stopping point made explicit.

**2.7 minimal paths and induction.** `shortest_cycle_path` minimizes H-walk
length by `Nat.find`. A shortest walk is a path; the formal proof only needs
prefix minimality, so it does not separately construct an `IsPath` proof.
Each induction is strong induction on a length bound, reselecting a shortest
path for the current state. A last-edge transfer creates an unstuck cycle
(paragraph 2) or a cycle with a gap (paragraph 3) at the penultimate vertex;
its prefix gives a strictly smaller bound. Minimality makes all preceding
cycles stuck or full respectively. Other cycles retain their degrees, so
the target retains that status until the final transfer. A formerly stuck
donor retains another gap; a formerly full receiver retains a degree-two
vertex. Both facts are proved before returning to paragraph 1. Every
completed step returns a genuine gap set in the same F.

**Parallel scope.** After the manager's interruption, only this worker's
GapTransport*, EdgeSwaps*, PROGRESS.md and DEVIATIONS.md files were edited.
Shared definitions, all frozen numbered statements, and other workers'
modules were left unchanged. Builds are targeted to this worker's modules;
no Lake update or cache command is used during parallel work. The audit is
in `Samc/EdgeSwapsAudit.lean`, with the key `#print axioms` checks also in
`EdgeSwaps.lean` so the sole permitted build command runs them. The shared
Review.lean remains read-only.

The transport auxiliary's conclusion is a sequence of swaps. In the
non-bipartite three-cycle case, a closing guard permits the same legal
`guarded_slide`, but the approved four-distinct-vertex `SlideAt` predicate
does not apply. That definition remains unchanged; `slideAt_exchange`
checks it when the four vertices are distinct. Thus dropping `hbipartite`
does not silently redefine slides or change a numbered result.

## Added foundational proofs

`Samc/SwapBasics.lean` proves the exact edge replacement, its four neighbor
formulas, its degree changes, and preservation of states when the acting
vertex has degree one and the far end of the removed edge has degree two.
The proof tracks the endpoint set by removing the acting endpoint and adding
the new one; it therefore checks the chain count, not just degree bounds.

It also proves reversal of swaps and sequences, the neighborhood containment
observation after Definition 2.3, absence of improving sequences from a
maximal neighborhood, and equality of neighborhoods after overlap-preserving
moves. These are the silent facts needed for the initial contradictions in
2.5. Degree counting proves `|E(Γ)| + k = |V|`; the global-maximum criterion
then certifies maximality in the new counterexample without using any of the
unfinished numbered theorems.

The example uses ordinary kernel-checked `decide`, not `native_decide`.
Lean needed finite-neighbor enumerations to be compared extensionally when
switching between classical and computable decidability (using extensional
finite-set equality or subsingleton elimination on Fintype instances). That is an encoding
issue, not a new mathematical assumption or a change to `Endpoint`/`IsState`.

## Encodings and explicit conventions

| Item | Paper | Lean | Reason / status |
|---|---|---|---|
| Standing setup / 1.1 | Finite simple connected bipartite host; reference 2-factor with cycles longer than `2k`; `k ≥ 1` from the introduction | Arbitrary universe and `V` with `[Fintype V]`, `SimpleGraph V`, `G.Connected`, `G.IsBipartite`, `IsTwoFactor G T`, `LongCycles T k`, `1 ≤ k` | No restriction to a lattice or particular finite type. Finiteness is implicit in the printed theorem and explicit in the briefing. Mathlib connectedness includes nonemptiness; no separate nonemptiness assumption is added. Classical decidability is internal, never an input hypothesis. |
| 2.1 / spanning subgraphs | `F ⊆ G` on the full vertex set | Another `SimpleGraph V`, with `F ≤ G` | Sharing the vertex type makes spanning literal, rather than using a subgraph with a separately chosen vertex set. |
| Cycles of a 2-factor | Each component is a ring | `F.ConnectedComponent`; `Nat.card C.supp` | In finite degree-two graphs these are exactly the cycles. The length condition is imposed on `T`, never silently on an arbitrary `F`. |
| States / `O_k(G)` | `2k` degree-one vertices, all others degree two | `IsState`, `stateSpace`, `State` | Uses the introduction's exact degree characterization. Isolated vertices are excluded. No separate decomposition or extra matching hypothesis is required. |
| Edges / 2.2 | Undirected edges, counted once | `Sym2 V`, graph edge sets and finite edge sets | `q` counts the intersection of edge sets, not ordered adjacent vertex pairs. |
| Swaps | `+xy-yz`, acting endpoint `x`, result again a state | `SwapAt`, with both state conditions and exact edge-set replacement; existential witnesses in `Swap` | Directions of acting endpoints cannot be suppressed. `BySwaps` is `Relation.ReflTransGen (Swap G k)`. |
| 2.3 | Reachable `Γ'` with `q(Γ') ≤ q(Γ)` | Only final overlap is bounded | No bound is imposed on intermediate states. Maximality is inclusion among all neighborhoods, not local maximality of overlap. |
| 2.4 | Unique maximal neighborhood `N(T \ D)` | Existence of an admissible `D`, maximality of its neighborhood, and equality to it of every maximal neighborhood | The paper leaves `D` unbound in the theorem statement. This makes its intended existential binding and `|D| = k` explicit. Uniqueness is of a set, not of `D`. |
| Deleted sets / 2.5, 2.7–2.9 | A *state* obtained by removing `k` edges | `IsGapSet G F k D`: `D ⊆ F.edgeSet`, `D.card = k`, and `IsState G k (F \ D)` | These spell out "removed edges" and "state". Cardinality alone does not imply the state condition. Under a 2-factor the state condition forces removed edges to be pairwise nonincident. |
| Slide | Three adjacent edges `e0,e1,e2`, the latter two occupied, swap `+e0-e1` | A three-edge path on four distinct vertices, with a valid `SwapAt` | Interprets "adjacent edges" as consecutive along the illustrated path. In the standing bipartite simple-graph setting, a triangle cannot supply a different case. |
| 2.6 path and indexing | `e0,…,en,e(n+1)` | A Mathlib walk with `IsPath`, and edge list `e0 :: (middle ++ [en,eNext])` | `middle` is `e1,…,e(n−1)`. This encodes `n ≥ 1`. For `n = 0` the printed hypotheses declare `e0` both occupied and unoccupied, so that omitted case is vacuous. It does not authorize closed paths. |
| 2.6 support | Only moves gaps on `P` | Every swap's added and removed edge belongs to `P.edgeSet` | Enforces the proof's assertion "at no point" were edges outside `P` used, not merely equality outside `P` at the end. The conclusion remains swaps, as printed; the completed construction uses the approved alternating slides and first-double induction. |
| 2.7 generality | Arbitrary `F`, later also applied after deleting a cycle | Arbitrary finite connected bipartite host, arbitrary 2-factor `F`, `k ≥ 1`, `2k < card V` | No reference `T` or bound on individual `F`-cycles is required. The global size bound is the precise consequence of the standing setup invoked in its proof. This extraction of the implicit hypotheses was approved in the statement review. Without positive gaps or without a degree-two vertex, the unrestricted isolated sentence is false (a full factor or a perfect matching has no usable moves). |
| Transfer and `H` | Move gap `ab` to `cd` using `bd`; cycles adjacent in `G` | `TransferAt` uses exactly `+bd-dc`, then `+ab-bd`; `cycleGraph` is a simple graph on components | The intermediate state may leave `F`; initial and final graphs lie in `F`. `TransferEdge` joins distinct components. The two structural field proofs for `cycleGraph` only make this definition well-formed; they are not paper proofs. |
| "Stuck" | No available slides on the cycle | Literal `NoSlides`; approved `Stuck` means every cycle vertex is an endpoint | The bridge equivalence on a gap-bearing cycle is proved. |
| Declaration order | 1.1 appears before definitions; 2.4 before the lemmas it cites | Shared definitions, then 2.5–2.9, 2.4, 1.1 | Approved dependency order; keep the paper's finiteness/maximal-neighborhood argument for 1.1. |

## Findings about the paper

### Lemma 2.5: Case 1 in the first diagram is too strong (resolved)

**Paper claim.** Before the crossing-edge count, the proof says "We prove
every endpoint x has the following local picture". In Case 1, the vertex
at the other end of the black edge is drawn solid. The following sentence
explicitly defines solid vertices to be non-endpoints. Thus this picture
claims that the black neighbor of a Case 1 endpoint is a non-endpoint.

**Counterexample under all hypotheses, including maximality.** Let
`G = T = C6`, numbered `0–1–2–3–4–5–0`, let `k = 2`, and remove `01,23`.
Then `Γ = {12,34,45,50}`. Its endpoints are `0,1,2,3`; vertices `4,5` have
degree two. The edge `12` is black and joins two endpoints. There are no red
edges and the blue edges `01,23` are both non-crossing, so the claimed
sufficiency of "no red or blue crossing edges" does not imply the drawn
solid black neighbor either.

The host is finite, simple, connected and bipartite; its reference cycle
has length `6 > 2k = 4`. Every state has exactly four edges, and this state's
overlap is four, so its neighborhood is maximal. All of this is now checked
in Lean by `Findings.completion_picture_counterexample`. The separate lemma
`Findings.completion_picture_claim_false` negates the universal black-neighbor
claim. Both are independent of all numbered results.

**Adopted reading (author approved).** Case 1 is defined by the text:
the endpoint's Γ-edge is black and its one blue edge is non-crossing,
with no condition on the black neighbor. The author also points out that
the paper's own Case 2 path has black edges joining two Case 1 endpoints.
The solid node is an inaccurate figure detail, not a failure of the
numbered lemma. `endpoint_edge_mem_T` imposes no condition on the black
neighbor, and Lemma 2.5 is now fully proved under this reading. The example
and this finding are retained. Future evident figure, wording or bookkeeping
issues are recorded and interpreted as directed; only an argument failing
under every reasonable reading or a needed change to an approved numbered
statement/definition requires stopping.

The sentence "Since x is degree 1 in Γ and degree 2 in T, it sees one blue
edge" must mean **at least one** blue edge: Case 2 has two, as the very next
sentence states. The formal local degree balance makes this explicit;
exactly one follows only after Case 2 is excluded.

### Lemma 2.6: counterexample to the literal statement

Use vertices `0,1,2,3,4,5`, `k = 1`, and undirected edge notation `ij`.

- `T = {01,12,23,34,45,50}` is the six-cycle.
- `G = T ∪ {03}`. It is simple, connected and bipartite (even versus odd vertices).
- `Γ = {03,05,12,23,45}` is the Hamiltonian path `1–2–3–0–5–4`.
- `P = 0–1–2–3`, so `e0 = 01`, `en = 12`, `e(n+1) = 23` and `n = 1`.

All standing hypotheses hold: `T` is a 2-factor and its length `6 > 2k`.
The degrees of `Γ` in vertex order are `[2,1,2,2,1,2]`.
The edge `01` is unoccupied and incident to the endpoint `1`. Both `12` and
`23` are occupied. The interior vertices of `P` are `1,2`, and all their
occupied incident edges lie on `P`.

But outside `P` the edges `03` and `05` are fixed. Occupying `01` would give
vertex `0` degree at least three. Thus even an arbitrary final state with
the specified outside edges cannot have `e0` occupied, regardless of the
swap sequence. A small standard-library Python enumeration of all subsets
of the three path edges also found zero such final states. This is a
mathematical counterexample, not a Lean-certified counterexample at this stage.

Smallest apparent repair: in the ordered path `v0,…`, require **`v0` to be
an endpoint of Γ**, not merely either endpoint of `e0 = v0v1`. With this
condition, the alternating-case swap `+e(k−1)−ek` acts at `v(k−1)`, pivots
at `vk`, and removes the edge to `v(k+1)`. The interior-edge condition alone
does not supply the missing hypothesis at `v0`.

Adopted reading (approved): the starting vertex is the endpoint. The Lean
statement now uses `Endpoint Γ a`. The counterexample to the other reading
is retained here; it has not yet been separately formalized in Lean.

#### The path may also need to close up

There is a separate issue with applications of 2.6. Let `G = F = T` be a
four-cycle `0–1–2–3–0`, `k = 1`, and remove `01`. To use the first paragraph
of 2.7 directly to cover the opposite edge `23`, its selected edge sequence
consists of a gap, a route to `23`, and an occupied neighbor after `23`.
Either choice traverses all four edges of the cycle. This is not a simple
path: its first and last vertex coincide.

The four-cycle satisfies the standing bound `4 > 2`. A gap can in fact be
moved to `23` by two slides, so this is an applicability gap rather than a
counterexample to 2.7. Adopted reading (approved): prove the general simple
path plus occupied final-edge form, allowing the last edge to close at the
start, then derive the printed simple-path version. That general statement
is now fully proved by the alternating construction and first-double
induction, and the numbered simple-path form follows as a corollary. The uses
on actual `F \ D` states do supply endpoints at both ends of a missing
`F`-edge, so they avoid the first, endpoint-direction counterexample.

### Lemma 2.7: the literal definition of stuck breaks its proof

Every fully occupied cycle has no slides, hence is *stuck* under the printed
definition. It need not have any gaps. Consequently neither "a degree-two
vertex implies an unstuck cycle" nor "on a stuck cycle y sees a gap" follows.

This can happen under the full standing setup. On vertices `0,…,7`, take:

- `F`: the two four-cycles `0–1–2–3–0` and `4–5–6–7–4`;
- `T`: the eight-cycle `0–1–2–3–4–5–6–7–0`;
- `G = F ∪ T`, `k = 2`, and `D = {01,23}`;
- `Γ = F \ D`.

Then `G` is connected and bipartite and `T` has length `8 > 4`. The first
`F`-cycle alternates occupied edges and gaps and has no slides. The second
is fully occupied and also has no slides. Thus every `F`-cycle is literally
stuck, although four vertices have degree two. The asserted path to an
unstuck cycle does not exist.

Adopted reading (approved): `Stuck` means every vertex of the cycle is an
endpoint. The literal predicate is retained as `NoSlides`. Fully occupied
cycles are now unstuck. The required bridge equivalence on a gap-bearing
cycle is fully proved. The two-degree-two-vertex argument and its chosen
paths have now also been proved; no further change of reading was needed.

#### Three occupied edges and the return to the first paragraph (verified)

The sentence "Since there are two degree 2 vertices, we may fill in both"
needs the second path to avoid the vertex made degree two by the first
transport. Choose the initially occupied middle edge xz. Fill the other
edge at x first, if necessary. If the other edge at z is empty, orient the
cycle from z along that gap, away from x, and stop at another degree-two
vertex before x. Evenness guarantees such a vertex; locality in 2.6 keeps
x's edges occupied. This is a clarification of the stated path choice,
not a counterexample or a replacement argument.

After transferring out of a stuck cycle, a gap remains at the occupied
neighbor of the donating endpoint, distinct from the gap just filled.
After transferring into a full cycle, a vertex adjacent to the receiving
edge but different from its endpoints retains degree two. These checks
justify both uses of the first paragraph at the end of the inductions.
All these assertions are now Lean-checked. There is no newly found failure
of Lemma 2.7 under the review-approved readings.

### Lemma 2.5: acting endpoints and shortest-path choice

The notation hides different acting endpoints. All the following choices
are now justified in the Lean proof of 2.5.

- The initial `+xy−yz` acts at `x`, pivots at `y`, deletes toward `z`.
- The later `+xz−xy` must act at `z` and pivot at `x`, rather than act at `x`.
- Write the path from `z` to `x` as vertices `v0=z,…,v(n+1)=x`, with
  `ei = vi v(i+1)`. For odd `i`, `+ei−e(i−1)` acts at **`v(i+1)`**,
  pivots at `vi`, and deletes toward `v(i−1)`.
- If the final blue edge is `f = wu`, the last move is **`+uw−wx`**:
  it acts at `u`, pivots at `w`, and removes the red edge `wx`. It cannot
  be justified by taking `w` as the acting endpoint in that notation.

In particular `u` must still be an endpoint after the path moves. The
review-approved shortest-path choice minimizes over *all* pairs (Case 2
endpoint, non-endpoint on its `T`-cycle), including every choice of Case 2
endpoint, not merely the nearest non-endpoint to one fixed `x`. The Lean
global minimum proves that intervening endpoints are Case 1. The swap
sequence restores all interior degrees, which proves that u is still an
endpoint before the final swap. The printed "z and x are at a minimal
distance from each other" does not spell out the minimization domain.
This ambiguity is resolved by the approved reading and its completed proof.

### Lemmas 2.7 and 2.8: a needed invariant is stronger than the printed result

The printed numbered 2.7 only promises a reachable state in which `f` is
absent. That was the first checkpoint's Lean conclusion. The argument in 2.8 additionally uses
the claim that the sequence is made of completed slides and transfers
relative to the same `F`. It needs its final state to be `F \ Dnew`, with
`|Dnew| = k`. The intermediate state of a transfer may temporarily leave `F`.

For such final states, if the initial `D ⊆ T`, overlap gain is exactly the
number of red `F`-edges in `Dnew`. This explains the intended inference.
For arbitrary reachable states, merely removing a particular red edge does
not guarantee gain: other red edges might have been added. Thus the printed
"if and only if" is scoped too broadly if read as a claim about all swap
sequences. Adopted reading (approved): the numbered Lean 2.7 statement now explicitly
returns the final gap set inside the same F, and the printed form follows
as a corollary. The completed proof now establishes this invariant by the
paper's slides and transfers, with no use of the final connectivity theorem.

### Lemma 2.9: states, restricted hosts, and target choice

The statement says *states*, so `D,D'` must be admissible gap sets. The earlier
summary in the proof of 2.4 says "whenever |D| = k = |D'|" and omits this
qualification. For example, removing two adjacent edges of a six-cycle
creates an isolated vertex and is not a state in `O_2(G)`, even though `6 > 4`.
The Lean statement follows the numbered lemma, not that overbroad summary.

Deleting a leaf cycle requires restricting the host and `T` to the vertex
subtype outside that cycle, using the remaining number of gaps `ℓ = k−m`.
In the case where it is invoked, `ℓ > 0`; every remaining `T`-cycle has more
than `2k ≥ 2ℓ` vertices. The remaining host is connected because the spanning
tree with its leaf removed connects all remaining cycles. One can either
use that directly or first restrict inter-cycle edges to those of the chosen
tree. Saying `H = H0` cannot simply identify the two graphs without an
argument. The generalized 2.7 is usable on this subtype with count `ℓ`;
its swaps must then be lifted back while keeping the deleted cycle fixed.
No lemma currently assumes the original chain count on that smaller host.

The proof replaces the arbitrary `D'` by a particular alternating target
on one leaf cycle. To conclude the numbered statement one must move *both*
input states to the same target and reverse one swap sequence. Similarly,
the one-cycle case needs no transfer edge and should be handled separately.
These are explicit pending proof steps, not extra hypotheses in Lean.

### Theorems 2.4 and 1.1: neighborhood connectivity language

The printed 2.4 leaves D unbound. The approved reading binds it
existentially as an admissible k-edge gap set of T; uniqueness is of the
maximal neighborhood, not of D. The additional every-D form is now stated.

Definition 2.3 bounds only the final overlap. Membership therefore gives
ambient swap reachability, not necessarily a path staying inside the
neighborhood as an induced subgraph. The paper's phrase "each neighborhood
is connected under swaps" must be used in the ambient sense (via the
center and swap reversibility), unless an additional internal-connectivity
argument is supplied. The intended finiteness/maximal-neighborhood proof
only needs the ambient sense. No internal bound was added to the definition.

## Environment and cache notes

This continuation used no downloads or installs and did not access or
change `~/.cache/mathlib`. The following records the first setup turn.


The project pins Mathlib `v4.36.0`, commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, matching installed Lean 4.36.0.
Only Lake fetched Mathlib and its dependencies. No package-manager install
or independent download was used. Mathlib mathematical modules were not
built from source; Lake built the cache utility and its helper dependency,
then downloaded 9,117 prebuilt cache entries.

The automatic post-update hook initially used Mathlib's default archive
cache `~/.cache/mathlib`. On noticing this, that invocation was interrupted
and the cache operation was rerun with
`MATHLIB_CACHE_DIR="$PWD/.lake/mathlib-cache"`. Thus project sources and
dependency checkouts are under `lean/`, but the initial tool-managed archive
cache did write outside it. Those external files were not edited/deleted
afterward. Future cache operations should use the explicit local directory.

A `--no-build` freshness check initially flagged two incomplete cached
targets (`Ideal.Cotangent`, `RootsOfUnity.Complex`). A normal build was
started in error immediately after that failed check and promptly cancelled;
it logged no completed build jobs. Re-fetching those targets and their
cached dependencies with `lake exe cache get!` fixed the artifacts. The full
`lake --no-build build Mathlib` then succeeded (18,249 jobs up to date).
Only after that check did the import-only `Samc` project build successfully.
No Mathlib source-build output was produced or used.

There is no `lean/.git` project repository. Lake's dependency checkouts have
their ordinary internal Git metadata under ignored `.lake/packages/`; these
are dependency-management data, not a separately initialized project. No
commits were made, and no tracked paper files were changed.


---

# Appended: Lemma 2.8, Theorem 2.4, Theorem 1.1 (from the worker on those items)


Updated 2026-12-04. No frozen statement or definition changed.

## Proof bookkeeping

- Dependency order is 2.8, then 2.4 using 2.5/2.8/2.9, then 1.1.
- Lemma 2.8 explicitly counts edges of a finite 2-factor to justify that
  distinct F and T have an F-edge outside T. Its global size bound comes
  from any T-component and the standing connectedness/nonemptiness.
- The overlap count is `q(T,F minus D) + |D intersect T| = q(T,F)`.
  Initial D lies in T; final D' has cardinality k and a red member, so its
  overlap with T is strictly less than k. This is the paper's improvement.
- Theorem 2.4 implicitly needs at least one state. The auxiliary
  `StandingHypotheses.exists_gapSet` chooses k alternating edges on one
  long T-cycle, as in the target construction in 2.9. A general helper
  verifies the degree and endpoint counts after deleting nonincident edges.
  This existence construction does not invoke 2.9 or reproduce its swaps.
- Finite maximal-neighborhood existence is used both to establish existence
  in 2.4 and in the paper's corollary argument for 1.1. The order on the
  finite family is inclusion, exactly the approved definition.

## Findings about the paper

The previously recorded scope qualification for the "if and only if"
in Lemma 2.8 is essential: the final state must remain F minus k edges.
The approved statement of 2.7 supplies exactly that condition. No new
mathematical obstruction has been found.

For 1.1, the phrase "each neighborhood is connected under swaps" is used
in the ambient sense already identified in `DEVIATIONS.md`: both members
are reachable from its center, so reversing one path and concatenating
gives the required sequence. No assertion that intermediate states stay
inside the neighborhood is needed or added.


---

# Appended: Lemma 2.9 (from the workers on that item)


Updated 2026-12-04, completion checkpoint. Lemma 2.9 is fully proved with
its frozen statement unchanged. All shared definitions and other numbered
statements are unchanged. The final theorem's axiom audit is exactly
`[propext, Classical.choice, Quot.sound]`.

## Encodings and explicit steps

- The leaf cycle and its complement are complementary vertex subtypes.
  `joinParts` restores the fixed state on C to every intermediate state on
  the complement. Neighbor and degree equalities, additive endpoint counts,
  and lifting of each actual swap are proved. Thus "adding C back" preserves
  membership in O_k(G), including when intermediate swaps leave T.
- The restricted chain count is the cardinality of the actual missing
  edges on the complement. Degree counting proves its endpoint count and
  that the two local chain counts add to k. Nothing assumes the original
  k on the smaller host. An outside gap proves this count positive.
- `move_gap_outside_cycle` applies the approved stronger Lemma 2.7 to the
  restricted host, then lifts the sequence. No strengthening or replacement
  of that lemma was needed. Its proof was completed by the other worker
  during this continuation; there are no unproved dependencies of 2.9.
- Transfers are exactly +bd−dc, then +ab−bd. Their far endpoints have degree
  two at the required steps. The final gap set is exactly (D\{ab})∪{cd}.
- `transport_gapSet` calls the approved `gap_transport_general` as stated.
  Edge confinement preserves the placed gaps outside the selected path.
  Neither 2.6 nor 2.7 is reproved or bypassed.
- The new `CycleOrder` consists of a simple path P from the start of e₁ to
  x, plus its closing edge fₙ. Obtain it by taking the tail of a cycle walk
  based at x. Edge positions 0,2,…,2n−2 of P are e₁,…,eₙ; positions
  1,3,…,2n−3 are f₁,…,f_(n−1). Bipartiteness and the component-size bound
  prove `P.length+1 = 2*n` and n>k.
- `placed P m` is the finite image of {0,…,m−1} under i↦edgeAt(P,2i).
  Path simplicity proves its cardinality is m. The target is fixed before
  either input state is considered. Its admissibility is proved at the end
  of the construction: a reachable admissible gap set contains the target
  and also has cardinality k, hence equals it. This delays a bookkeeping
  check rather than adding an assumption about the target.
- The gathering induction tracks the number m of already placed gaps.
  A remaining gap is moved onto the next alternating edge; if none remains
  on C, an outside gap is imported and then moved there. This combines the
  paper's gathering loop and transfer loop into one induction on m, using
  the same cases and moves. If C starts empty, the transfer case is applied
  first with m=0. A single cycle is handled without a transfer edge.
- `missingEdges` uses finiteness rather than enumeration data. Relative
  application and its composition locally disable the computable component
  membership instance to avoid reducing finite reachability during instance
  comparisons. No shared definition or global instance registration changes.

## Findings about the paper

### "No loss to assume H = H₀" needs an explicit justification

There may be extra inter-cycle edges in H, so equality with a selected
spanning tree is not literal. The implemented reading keeps H and G
unchanged: choose a leaf of the spanning tree, delete it from the tree,
and use monotonicity of connectivity to obtain connectivity in H with
that vertex deleted. Lift walks through the remaining cycle components
to show that G with C deleted is connected. This is the same spanning-tree
argument with its monotonicity step explicit, and no extra hypothesis.
It agrees with the approved observation in the main `DEVIATIONS.md`.

### The first and subsequent placements have different roles

The paper uses Lemma 2.7 for the first gap on e₁, then Lemma 2.6 to protect
e₁,…,e_(m−1). Read "there is some gap remaining on C" as a gap other than
those already placed. Its "minimal path e_m,f_m,…,e'" is the prefix ending
at the first remaining gap along that oriented forward arc, traversed in
reverse for Lemma 2.6. The preceding edge f_(m−1) is the occupied guard;
it is occupied because it adjoins the gap e_(m−1).

These facts are now proved: `Nat.find` selects the nearest remaining gap,
path simplicity excludes the guard and earlier placed gaps from the
transport path, and admissibility of D forbids neighboring gaps. The phrase
"e_m is uncovered" here means it is not covered by a gap, hence is occupied.
No counterexample to this reading was found.

### Initially no gap on C

The first gathering paragraph only starts "if there are any gaps ... on C".
When there are none, use the next paragraph with m=0: all destination edges
are occupied, the complement has a positive gap count, and a gap can be
brought to y and transferred to eₙ. The implementation performs this step
before using 2.7 to place the first gap. This is an explicit base case of
the paper's own transfer argument, without a new move or lemma hypothesis.

### Common target and the one-cycle case

The displayed D' is a chosen canonical target, not the arbitrary second
input. Both inputs must reach it and one sequence must be reversed. The
finished theorem does exactly this, using the same C, x, orientation, and
{e₁,…,e_k} for both inputs.

If T has one cycle, H has one vertex and there is no transfer edge. Gathering
alone suffices: whenever m<k, a gap must remain on that same cycle. The
formal one-cycle branch makes this explicit and never applies 2.7 to an
empty complement. These are omitted cases/bookkeeping in the prose, not
counterexamples to the numbered lemma.

No fatal flaw, unusable frozen statement, or requested statement change
was found. Under the review-approved readings, Lemma 2.9 is now formally
verified along the paper's spanning-tree, gathering, and transfer argument.
