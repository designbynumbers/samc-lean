module

public import Samc.EdgeSwapsGapPropagation

public section

namespace Samc

universe u

/-- Review-requested bridge to the literal wording: on an F-cycle carrying
a gap, every vertex is an endpoint iff no slide is available on that cycle.
Bipartiteness excludes triangles, consistent with the four-vertex SlideAt. -/
theorem stuck_iff_noSlides_of_gap {V : Type u} [Fintype V]
    (G F : SimpleGraph V) (k : ℕ) (hbipartite : G.IsBipartite)
    (hfactor : IsTwoFactor G F) (D : Finset (Sym2 V)) (hD : IsGapSet G F k D)
    (C : F.ConnectedComponent)
    (hgap : ∃ e, CycleEdge F C e ∧ Gap G (removeEdges F D) e) :
    Stuck G F k (removeEdges F D) C ↔ NoSlides G F k (removeEdges F D) C := by
  constructor
  · exact stuck_implies_noSlides
  · exact noSlides_implies_stuck_of_gap hbipartite hfactor hD.2.2
      (F.deleteEdges_le _) C hgap

/-- Lemma 2.7 (`lem:edge-swaps`):
"Let Γ = F \ D. Then, any edge f of Γ may be replaced by a gap."

F is an arbitrary 2-factor of this host graph, not necessarily T. The ambient
assumptions used by this lemma's proof are exposed: finite, connected,
bipartite, k ≥ 1, and more than 2k vertices. No lower bound on individual
F-cycle lengths is imposed. The last size condition follows from the paper's
standing setup and is needed on each host to which the lemma is applied.
This permits use on an induced vertex subtype after deleting a leaf cycle,
with its own remaining chain count. See the review notes in DEVIATIONS.md.

The review-approved conclusion makes explicit the invariant used in 2.8:
the final state is again F with exactly k edges removed, one of which is f.
The printed form will be derived as a corollary. -/
theorem lem_edge_swaps {V : Type u} [Fintype V]
    (G F : SimpleGraph V) (k : ℕ)
    (hk : 1 ≤ k) (hconnected : G.Connected) (hbipartite : G.IsBipartite)
    (hfactor : IsTwoFactor G F) (hroom : 2 * k < Fintype.card V)
    (D : Finset (Sym2 V)) (hD : IsGapSet G F k D)
    (Γ : SimpleGraph V) (hΓ : Γ = removeEdges F D)
    (f : Sym2 V) (hf : Occupied Γ f) :
    ∃ D' : Finset (Sym2 V), IsGapSet G F k D' ∧ f ∈ D' ∧
      BySwaps G k (removeEdges F D) (removeEdges F D') := by
  classical
  subst Γ
  induction f using Sym2.inductionOn with
  | _ a b =>
    let C := F.connectedComponentMk a
    have habF : F.Adj a b := F.deleteEdges_le _ hf
    have finish : ∀ E, IsGapSet G F k E →
        BySwaps G k (removeEdges F D) (removeEdges F E) →
        Unstuck G F k (removeEdges F E) C →
        (∃ e, CycleEdge F C e ∧ Gap G (removeEdges F E) e) →
        ∃ D', IsGapSet G F k D' ∧ s(a, b) ∈ D' ∧
          BySwaps G k (removeEdges F D) (removeEdges F D') := by
      intro E hE hr hu hg
      by_cases hfE : Occupied (removeEdges F E) s(a, b)
      · obtain ⟨D', hD', hfD', hr'⟩ := cover_edge_on_unstuck_cycle hfactor hE.2.2
          (F.deleteEdges_le _) C hu hg rfl hfE
        exact ⟨D', hD', hfD', hr.trans hr'.bySwaps⟩
      · have hfD : s(a, b) ∈ E := by
          by_contra hh
          apply hfE
          change (removeEdges F E).Adj a b
          simp [removeEdges, SimpleGraph.deleteEdges_adj, habF, hh]
        exact ⟨E, hE, hfD, hr⟩
    by_cases hu : Unstuck G F k (removeEdges F D) C
    · by_cases hg : ∃ e, CycleEdge F C e ∧ Gap G (removeEdges F D) e
      · -- Paragraph 1: an unstuck cycle already carrying a gap.
        exact finish D hD .refl hu hg
      · -- Paragraph 3: bring a gap along a minimal path in H.
        obtain ⟨E, hE, hr, huE, hgE⟩ :=
          bring_gap_to_gap_free_cycle hk hconnected hfactor D hD C hg
        exact finish E hE hr huE hgE
    · -- Paragraph 2: unstick along a minimal path to an unstuck cycle.
      have hstuck : Stuck G F k (removeEdges F D) C := Classical.not_not.mp hu
      obtain ⟨E, hE, hr, huE, hgE⟩ :=
        unstick_cycle hconnected hbipartite hfactor hroom D hD C hstuck
      exact finish E hE hr huE hgE

/-- The printed conclusion of Lemma 2.7, recovered from the review-approved
stronger conclusion. -/
theorem lem_edge_swaps_printed {V : Type u} [Fintype V]
    (G F : SimpleGraph V) (k : ℕ)
    (hk : 1 ≤ k) (hconnected : G.Connected) (hbipartite : G.IsBipartite)
    (hfactor : IsTwoFactor G F) (hroom : 2 * k < Fintype.card V)
    (D : Finset (Sym2 V)) (hD : IsGapSet G F k D)
    (Γ : SimpleGraph V) (hΓ : Γ = removeEdges F D)
    (f : Sym2 V) (hf : Occupied Γ f) :
    ∃ Γ' : SimpleGraph V, IsState G k Γ' ∧ BySwaps G k Γ Γ' ∧ Gap G Γ' f := by
  obtain ⟨D', hD', hfD', hpath⟩ :=
    lem_edge_swaps G F k hk hconnected hbipartite hfactor hroom D hD Γ hΓ f hf
  refine ⟨removeEdges F D', hD'.2.2, hΓ.symm ▸ hpath, ?_⟩
  refine ⟨SimpleGraph.edgeSet_mono hfactor.1 (hD'.1 hfD'), ?_⟩
  simp [Occupied, removeEdges, SimpleGraph.edgeSet_deleteEdges, hfD']

end Samc

-- Scoped trust audit, run by the prescribed `lake build Samc.EdgeSwaps`.
#print axioms Samc.lem_gap_transport
#print axioms Samc.stuck_iff_noSlides_of_gap
#print axioms Samc.prepare_transfer_receiver
#print axioms Samc.unstick_cycle
#print axioms Samc.bring_gap_to_gap_free_cycle
#print axioms Samc.lem_edge_swaps
#print axioms Samc.lem_edge_swaps_printed
