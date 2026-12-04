module

public import PaperLib.Combinatorics.Digraph.Dicut
public import PaperLib.Combinatorics.SimpleGraph.KChordal

/-!
# The 5-Chordal Edmonds–Giles Conjecture and Structural Reductions

This module isolates the open 5-chordal and 4-chordal specializations of the Edmonds–Giles
min-max conjecture for dicuts and dijoins in weighted digraphs, together with their structural
reductions to acyclic condensations and transitively closed oriented digraphs:

1. **Conjecture predicates (`PaperLib.Digraph.FiveChordalEdmondsGilesConjecture`,
   `PaperLib.Digraph.FourChordalEdmondsGilesConjecture`)**:
   the Cornuéjols–Liu–Ravi (2026) conjecture that every finite weighted digraph whose inclusive
   underlying simple graph is `5`-chordal satisfies `HasEdmondsGilesProperty`, and its `4`-chordal
   specialization.
2. **Acyclic-condensation and transitive-orientation reductions**:
   implications from the full Edmonds–Giles conjecture, specialization to `4`-chordal and unit
   weights (`Woodall`), equivalence with the acyclic case via SCC condensation
   (`fiveChordalEdmondsGilesConjecture_iff_acyclic`,
   `fourChordalEdmondsGilesConjecture_iff_acyclic`), and equivalence between `5`-chordality and
   `4`-chordality on transitively closed oriented digraphs.
3. **Concrete witness (`finThreeDicutDigraph_isKChordal_four`,
   `finThreeDicutDigraph_isKChordal_five`)**:
   verification that `Digraph.finThreeDicutDigraph` has a `4`-chordal and `5`-chordal underlying
   graph, witnessing non-vacuity alongside `Digraph.finThreeDicutWitness`.

## Main declarations

- `PaperLib.Digraph.FiveChordalEdmondsGilesConjecture`
- `PaperLib.Digraph.FourChordalEdmondsGilesConjecture`
- `PaperLib.Digraph.fiveChordalEdmondsGilesConjecture_of_edmondsGiles`
- `PaperLib.Digraph.fourChordalEdmondsGilesConjecture_of_edmondsGiles`
- `PaperLib.Digraph.FiveChordalEdmondsGilesConjecture.fourChordal`
- `PaperLib.Digraph.FiveChordalEdmondsGilesConjecture.woodall_of_isKChordal`
- `PaperLib.Digraph.fiveChordalEdmondsGilesConjecture_iff_acyclic`
- `PaperLib.Digraph.fourChordalEdmondsGilesConjecture_iff_acyclic`
- `PaperLib.Digraph.hasEdmondsGilesProperty_fiveChordal_iff_fourChordal_of_isTransitive`
- `PaperLib.Digraph.finThreeDicutDigraph_isKChordal_four`
- `PaperLib.Digraph.finThreeDicutDigraph_isKChordal_five`

## References

- G. Cornuéjols, S. Liu, and R. Ravi, *A Min-Max Relation on Dicuts and Dijoins in Weighted
  Chordal Digraphs*, J. Graph Theory (2026), `doi:10.1002/jgt.70076`.
- J. Edmonds and R. Giles, *A Min-Max Relation for Submodular Functions on Graphs*, Studies in
  Integer Programming (1977), 185–204.
- A. Schrijver, *A counterexample to a conjecture of Edmonds and Giles*, Discrete Math. **32**
  (1980), 213–215.
-/

public section

namespace PaperLib.Digraph

open _root_.Digraph

/-! ### 1. The 5-Chordal and 4-Chordal Edmonds–Giles Conjectures -/

section Conjectures

/-- **The 5-Chordal Edmonds–Giles Conjecture** (Cornuéjols–Liu–Ravi 2026): every weighted finite
digraph whose inclusive underlying simple graph is `5`-chordal satisfies the Edmonds–Giles
min-max relation for dicuts and dijoins. -/
@[expose] def FiveChordalEdmondsGilesConjecture : Prop :=
  ∀ {V : Type} [Fintype V] (D : Digraph V) (w : V × V → ℕ),
    PaperLib.SimpleGraph.IsKChordal D.toSimpleGraphInclusive 5 → D.HasEdmondsGilesProperty w

/-- **The 4-Chordal Edmonds–Giles Conjecture**: every weighted finite digraph whose inclusive
underlying simple graph is `4`-chordal satisfies the Edmonds–Giles min-max relation. -/
@[expose] def FourChordalEdmondsGilesConjecture : Prop :=
  ∀ {V : Type} [Fintype V] (D : Digraph V) (w : V × V → ℕ),
    PaperLib.SimpleGraph.IsKChordal D.toSimpleGraphInclusive 4 → D.HasEdmondsGilesProperty w

/-- The general Edmonds–Giles conjecture implies `FiveChordalEdmondsGilesConjecture`. -/
theorem fiveChordalEdmondsGilesConjecture_of_edmondsGiles (h : EdmondsGilesConjecture) :
    FiveChordalEdmondsGilesConjecture :=
  fun D w _ ↦ h D w

/-- The general Edmonds–Giles conjecture implies `FourChordalEdmondsGilesConjecture`. -/
theorem fourChordalEdmondsGilesConjecture_of_edmondsGiles (h : EdmondsGilesConjecture) :
    FourChordalEdmondsGilesConjecture :=
  fun D w _ ↦ h D w

/-- The `5`-chordal Edmonds–Giles conjecture implies the `4`-chordal Edmonds–Giles conjecture. -/
theorem FiveChordalEdmondsGilesConjecture.fourChordal (h : FiveChordalEdmondsGilesConjecture) :
    FourChordalEdmondsGilesConjecture :=
  fun D w hD ↦ h D w (hD.mono (by omega))

/-- Under `FiveChordalEdmondsGilesConjecture`, every finite `5`-chordal digraph satisfies Woodall's
min-max relation for unit weights `w ≡ 1`. -/
theorem FiveChordalEdmondsGilesConjecture.woodall_of_isKChordal
    (h : FiveChordalEdmondsGilesConjecture) {V : Type} [Fintype V] (D : Digraph V)
    (hD : PaperLib.SimpleGraph.IsKChordal D.toSimpleGraphInclusive 5) :
    D.HasEdmondsGilesProperty (fun _ ↦ 1) :=
  h D (fun _ ↦ 1) hD

end Conjectures

/-! ### 2. Acyclic-Condensation and Transitive-Orientation Reductions -/

section Reductions

/-- **Acyclic reduction for the `5`-chordal Edmonds–Giles conjecture**:
`FiveChordalEdmondsGilesConjecture` holds for all finite digraphs iff it holds for all finite
acyclic digraphs. -/
theorem fiveChordalEdmondsGilesConjecture_iff_acyclic :
    FiveChordalEdmondsGilesConjecture ↔
      ∀ {V : Type} [Fintype V] (D : Digraph V) (w : V × V → ℕ),
        D.IsAcyclic → PaperLib.SimpleGraph.IsKChordal D.toSimpleGraphInclusive 5 →
          D.HasEdmondsGilesProperty w := by
  refine ⟨fun h _ _ D w _ hD ↦ h D w hD, fun hacyc V _ D w hD ↦ ?_⟩
  let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
  exact (condensation_hasEdmondsGilesProperty_iff D w).mpr
    (hacyc D.condensation (D.condensationWeight w) (isAcyclic_condensation D)
      (isKChordal_condensation_of_isKChordal (by omega) hD))

/-- **Acyclic reduction for the `4`-chordal Edmonds–Giles conjecture**:
`FourChordalEdmondsGilesConjecture` holds for all finite digraphs iff it holds for all finite
acyclic digraphs. -/
theorem fourChordalEdmondsGilesConjecture_iff_acyclic :
    FourChordalEdmondsGilesConjecture ↔
      ∀ {V : Type} [Fintype V] (D : Digraph V) (w : V × V → ℕ),
        D.IsAcyclic → PaperLib.SimpleGraph.IsKChordal D.toSimpleGraphInclusive 4 →
          D.HasEdmondsGilesProperty w := by
  refine ⟨fun h _ _ D w _ hD ↦ h D w hD, fun hacyc V _ D w hD ↦ ?_⟩
  let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
  exact (condensation_hasEdmondsGilesProperty_iff D w).mpr
    (hacyc D.condensation (D.condensationWeight w) (isAcyclic_condensation D)
      (isKChordal_condensation_of_isKChordal (by omega) hD))

/-- On a transitively closed oriented finite digraph `D`, satisfying the Edmonds–Giles property
under `5`-chordality is equivalent to satisfying it under `4`-chordality. -/
theorem hasEdmondsGilesProperty_fiveChordal_iff_fourChordal_of_isTransitive {V : Type*}
    [Fintype V] {D : Digraph V} {w : V × V → ℕ}
    (htrans : D.IsTransitive) (hori : D.IsOriented) :
    (PaperLib.SimpleGraph.IsKChordal D.toSimpleGraphInclusive 5 →
        D.HasEdmondsGilesProperty w) ↔
      (PaperLib.SimpleGraph.IsKChordal D.toSimpleGraphInclusive 4 →
        D.HasEdmondsGilesProperty w) := by
  rw [IsTransitive.isKChordal_five_iff_four htrans hori]

end Reductions

/-! ### 3. Concrete Non-Vacuity Witness -/

section Witnesses

private theorem isKChordal_of_card_le {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : Fintype.card V ≤ k) : PaperLib.SimpleGraph.IsKChordal G k := by
  rw [PaperLib.SimpleGraph.isKChordal_iff_forall_not_hasInducedCycle]
  intro m hkm _ ⟨f⟩
  have hcard : m ≤ Fintype.card V := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective f f.injective
  omega

/-- `Digraph.finThreeDicutDigraph` has a `4`-chordal inclusive underlying simple graph, so
together with `Digraph.finThreeDicutWitness` it witnesses non-vacuity of the `4`-chordal and
`5`-chordal Edmonds–Giles hypotheses. -/
theorem finThreeDicutDigraph_isKChordal_four :
    PaperLib.SimpleGraph.IsKChordal finThreeDicutDigraph.toSimpleGraphInclusive 4 :=
  isKChordal_of_card_le _ (by simp)

/-- `Digraph.finThreeDicutDigraph` has a `5`-chordal inclusive underlying simple graph. -/
theorem finThreeDicutDigraph_isKChordal_five :
    PaperLib.SimpleGraph.IsKChordal finThreeDicutDigraph.toSimpleGraphInclusive 5 :=
  finThreeDicutDigraph_isKChordal_four.mono (by omega)

end Witnesses

end PaperLib.Digraph
