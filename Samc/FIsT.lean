module

public import Samc.FIsTBasics
public import Samc.EdgeSwaps

public section

namespace Samc

universe u

/-- Lemma 2.8 (`lem:F-is-T`):
"Let Γ = F \ D be a 2-factor with k edges D ⊆ T removed.
If N(Γ) is maximal, then F = T."

F is the 2-factor; Γ is the state obtained by deletion. F is not assumed
to satisfy the length bound imposed on the reference factor T. -/
theorem lem_F_is_T {V : Type u} [Fintype V]
    (G T : SimpleGraph V) (k : ℕ) (hsetup : StandingHypotheses G T k)
    (F : SimpleGraph V) (hfactor : IsTwoFactor G F)
    (D : Finset (Sym2 V)) (hD : IsGapSet G F k D)
    (hDT : (D : Set (Sym2 V)) ⊆ T.edgeSet)
    (Γ : SimpleGraph V) (hΓ : Γ = removeEdges F D)
    (hmax : IsMaximalNeighborhood G T k (neighborhood G T k Γ)) :
    F = T := by
  classical
  by_contra hne
  obtain ⟨f, hfF, hfT⟩ := hfactor.exists_edge_not_mem hsetup.factor hne
  have hfD : f ∉ D := fun hf => hfT (hDT hf)
  have hfΓ : Occupied Γ f := by
    rw [hΓ]
    simpa only [Occupied, removeEdges, SimpleGraph.edgeSet_deleteEdges,
      Set.mem_sdiff, Finset.mem_coe] using And.intro hfF hfD
  obtain ⟨D', hD', hfD', hpath⟩ :=
    lem_edge_swaps G F k hsetup.positive hsetup.connected hsetup.bipartite
      hfactor hsetup.room D hD Γ hΓ f hfΓ
  have himprove := q_improves_of_red_gap hD hD' hDT hfD' hfT
  rw [← hΓ] at hpath himprove
  have hbound := overlap_le_of_maximal (hΓ.symm ▸ hD.2.2) hmax hpath
  omega

end Samc
