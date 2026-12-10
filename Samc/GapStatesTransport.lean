module

public import Samc.GapStatesTransfer
public import Samc.GapTransport

/-! Applying Lemma 2.6 during the gathering of gaps on the leaf cycle. -/

@[expose] public section
noncomputable section
namespace Samc
namespace GapStates
open SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- A sequence changing only T-edges cannot leave T if it starts inside T. -/
lemma within_factor {G T Γ Γ' : SimpleGraph V} {k : ℕ} {E : Set (Sym2 V)}
    (h : BySwapsWithin G k E Γ Γ') (hE : E ⊆ T.edgeSet) (hΓ : Γ ≤ T) : Γ' ≤ T := by
  induction h with
  | refl => exact hΓ
  | @tail B B' _ hs ih =>
    obtain ⟨x, y, z, hs, hxy, _⟩ := hs
    intro v w hvw
    have he : s(v, w) ∈ B'.edgeSet := hvw
    rw [hs.2.2.2.2.2.2] at he
    rcases he with h | h
    · exact ih h.1
    · change s(v, w) ∈ T.edgeSet
      rw [show s(v, w) = s(x, y) from h]
      exact hE hxy

/-- The transport used by the gathering induction: apply Lemma 2.6 on
the selected path, recover an admissible gap set, and retain every already
placed gap outside that path. The path selection itself belongs to the
remaining gathering induction. -/
lemma transport_gapSet {G T : SimpleGraph V} {k : ℕ}
    (hT : IsTwoFactor G T) (D : Finset (Sym2 V)) (hD : IsGapSet G T k D)
    {a b : V} (P : G.Walk a b) (hpath : P.IsPath)
    (hPT : P.edgeSet ⊆ T.edgeSet)
    (e₀ eₙ : Sym2 V) (middle : List (Sym2 V))
    (hedges : P.edges = e₀ :: (middle ++ [eₙ]))
    (hgap : Gap G (removeEdges T D) e₀) (ha : Endpoint (removeEdges T D) a)
    (hoccupied : Occupied (removeEdges T D) eₙ)
    (c : V) (hguard : (removeEdges T D).Adj b c)
    (hguard_ne : s(b, c) ≠ eₙ) (hc : c = a ∨ c ∉ P.support)
    (hinterior : InteriorEdgesContained (removeEdges T D) P) :
    ∃ D', IsGapSet G T k D' ∧
      BySwapsWithin G k P.edgeSet (removeEdges T D) (removeEdges T D') ∧
      e₀ ∉ D' ∧ eₙ ∈ D' ∧
      ∀ e ∉ P.edgeSet, (e ∈ D' ↔ e ∈ D) := by
  obtain ⟨Γ', hstate, hs, he₀, heₙ⟩ :=
    gap_transport_general G k (removeEdges T D) hD.2.2 P hpath e₀ eₙ middle
      hedges hgap ha hoccupied c hguard hguard_ne hc hinterior
  have hsub : Γ' ≤ T := within_factor hs hPT (fun _ _ h => h.1)
  let D' := missingEdges T Γ'
  have hD' : IsGapSet G T k D' := gapSet_of_state hT hsub hstate
  have hrestore : removeEdges T D' = Γ' := remove_missingEdges hsub
  refine ⟨D', hD', hrestore ▸ hs, ?_, ?_, ?_⟩
  · exact fun h => ((mem_missingEdges T Γ' e₀).mp h).2 he₀
  · rw [mem_missingEdges]
    exact ⟨SimpleGraph.edgeSet_mono (show removeEdges T D ≤ T from fun _ _ h => h.1)
      hoccupied, heₙ.2⟩
  · intro e he
    change e ∈ missingEdges T Γ' ↔ e ∈ D
    rw [mem_missingEdges]
    have hsame := hs.occupied_outside he
    unfold Occupied at hsame
    rw [hsame]
    simp only [removeEdges, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Finset.mem_coe]
    have hsubD : e ∈ D → e ∈ T.edgeSet := fun h => hD.1 h
    tauto

end GapStates
end Samc
