module

public import Samc.CompletionConstruction

public section

namespace Samc

universe u

/-- Lemma 2.5 (`lem:completion`):
"Let Γ ∈ O_k(G), and suppose that N(Γ) is maximal. Then, Γ = F \ D,
where D is a set of k edges in T, and F is a 2-factor on G."

The removed edges belong to F as well as T. The state condition in IsGapSet
records the already assumed fact that Γ is a state, not a new hypothesis. -/
theorem lem_completion {V : Type u} [Fintype V]
    (G T : SimpleGraph V) (k : ℕ) (hsetup : StandingHypotheses G T k)
    (Γ : SimpleGraph V) (hΓ : IsState G k Γ)
    (hmax : IsMaximalNeighborhood G T k (neighborhood G T k Γ)) :
    ∃ (F : SimpleGraph V) (D : Finset (Sym2 V)),
      IsTwoFactor G F ∧ IsGapSet G F k D ∧
      (D : Set (Sym2 V)) ⊆ T.edgeSet ∧ Γ = removeEdges F D := by
  classical
  let B := completionGapGraph T Γ
  let F := Γ ⊔ B
  let D := B.edgeFinset
  have hF : IsTwoFactor G F := completion_factor hsetup.factor hΓ hsetup.long_cycles hmax
  have hcard : D.card = k := completionGapGraph_card hsetup.factor hΓ hsetup.long_cycles hmax
  have hremove : removeEdges F D = Γ := completion_remove T Γ
  have hDF : (D : Set (Sym2 V)) ⊆ F.edgeSet := by
    change (B.edgeFinset : Set (Sym2 V)) ⊆ (Γ ⊔ B).edgeSet
    rw [SimpleGraph.coe_edgeFinset]
    exact SimpleGraph.edgeSet_mono le_sup_right
  have hDT : (D : Set (Sym2 V)) ⊆ T.edgeSet := by
    change (B.edgeFinset : Set (Sym2 V)) ⊆ T.edgeSet
    rw [SimpleGraph.coe_edgeFinset]
    exact SimpleGraph.edgeSet_mono (show B ≤ T from fun _ _ h => h.1)
  exact ⟨F, D, hF, ⟨hDF, hcard, hremove.symm ▸ hΓ⟩, hDT, hremove.symm⟩

end Samc
