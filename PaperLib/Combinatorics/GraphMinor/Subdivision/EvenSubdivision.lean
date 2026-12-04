module

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import PaperLib.Combinatorics.GraphMinor.OddMinor

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.FinCases

/-!
# Edge-Cut Even Subdivisions and Odd-Path Topological Minors

This module develops parity-preserving edge-cut subdivisions and odd-path topological minors on
`SimpleGraph`, together with their reductions to odd graph minors:

1. **Edge-cut sets (`SimpleGraph.edgeCutSet`, `SimpleGraph.IsEdgeCutSet`,
   `SimpleGraph.IsMinimalEdgeCutSet`)**: the coboundary edge set `{s(x, y) ∈ E(G) | x ∈ X, y ∉ X}`
   determined by a vertex subset `X : Set V`, edge-cut sets, and nonempty minimal edge-cut sets.
2. **Even edge-cut subdivisions (`SimpleGraph.evenlySubdivideSet`,
   `SimpleGraph.IsEvenCutSubdivision`)**: replacing every edge in `F : Set (Sym2 V)` by a length-2
   path through a new subdivision vertex `Sum.inr e` on `V ⊕ F`, together with one-step cut
   subdivisions and the key theorem `SimpleGraph.isOddMinor_evenlySubdivideSet` showing
   `IsOddMinor G (G.evenlySubdivideSet (G.edgeCutSet X))` for any `X : Set V`.
3. **Odd-path topological minors (`SimpleGraph.IsOddPathTopologicalMinorModel`,
   `SimpleGraph.IsOddPathTopologicalMinor`)**: topological minor models whose branch paths all have
   odd length, complete preorder/isomorphism/monotone API (including transitivity), and the
   fundamental theorem `SimpleGraph.IsOddPathTopologicalMinor.isOddMinor`.
4. **Concrete witnesses**: `cycleGraph 3` is an odd-path topological minor of `cycleGraph 5`, not
   an odd-path topological minor of `cycleGraph 4` or `⊥`, and `(cycleGraph 3).edgeCutSet {0}` is a
   minimal edge-cut set whose subdivision contains `cycleGraph 3` as an odd minor.

## Main declarations

* `SimpleGraph.edgeCutSet`, `SimpleGraph.edgeCutSet_def`, `SimpleGraph.mem_edgeCutSet_iff`,
  `SimpleGraph.sym2_mem_edgeCutSet_iff`, `SimpleGraph.edgeCutSet_subset_edgeSet`,
  `SimpleGraph.edgeCutSet_compl`, `SimpleGraph.edgeCutSet_empty`, `SimpleGraph.edgeCutSet_univ`,
  `SimpleGraph.IsEdgeCutSet`, `SimpleGraph.isEdgeCutSet_def`, `SimpleGraph.isEdgeCutSet_iff`,
  `SimpleGraph.isEdgeCutSet_edgeCutSet`, `SimpleGraph.IsEdgeCutSet.subset_edgeSet`,
  `SimpleGraph.IsMinimalEdgeCutSet`, `SimpleGraph.isMinimalEdgeCutSet_def`,
  `SimpleGraph.isMinimalEdgeCutSet_iff`, `SimpleGraph.IsMinimalEdgeCutSet.isEdgeCutSet`,
  `SimpleGraph.IsMinimalEdgeCutSet.nonempty`, `SimpleGraph.IsMinimalEdgeCutSet.minimal`.
* `SimpleGraph.evenlySubdivideSet`, `SimpleGraph.evenlySubdivideSet_def`,
  `SimpleGraph.evenlySubdivideSet_adj_iff`, `SimpleGraph.evenlySubdivideSet_adj_inl_inl`,
  `SimpleGraph.evenlySubdivideSet_adj_inl_inr`, `SimpleGraph.evenlySubdivideSet_adj_inr_inl`,
  `SimpleGraph.evenlySubdivideSet_adj_inr_inr`, `SimpleGraph.evenlySubdivideSetEmptyIso`,
  `SimpleGraph.evenlySubdivideSetEmptyIso_apply`,
  `SimpleGraph.evenlySubdivideSetEmptyIso_symm_apply`, `SimpleGraph.IsEvenCutSubdivision`,
  `SimpleGraph.isEvenCutSubdivision_def`, `SimpleGraph.isEvenCutSubdivision_iff`,
  `SimpleGraph.isEvenCutSubdivision_evenlySubdivideSet`,
  `SimpleGraph.IsMinimalEdgeCutSet.isEvenCutSubdivision`, `SimpleGraph.IsEvenCutSubdivision.refl`,
  `SimpleGraph.isOddMinor_evenlySubdivideSet`,
  `SimpleGraph.IsEdgeCutSet.isOddMinor_evenlySubdivideSet`,
  `SimpleGraph.IsMinimalEdgeCutSet.isOddMinor_evenlySubdivideSet`,
  `SimpleGraph.IsEvenCutSubdivision.isOddMinor`.
* `SimpleGraph.IsOddPathTopologicalMinorModel`, `SimpleGraph.isOddPathTopologicalMinorModel_def`,
  `SimpleGraph.isOddPathTopologicalMinorModel_iff`,
  `SimpleGraph.IsOddPathTopologicalMinorModel.injective`,
  `SimpleGraph.IsOddPathTopologicalMinorModel.isTopologicalMinorModel`,
  `SimpleGraph.IsOddPathTopologicalMinorModel.of_unsymmetrized`,
  `SimpleGraph.Copy.isOddPathTopologicalMinorModel`, `SimpleGraph.IsOddPathTopologicalMinor`,
  `SimpleGraph.isOddPathTopologicalMinor_def`, `SimpleGraph.isOddPathTopologicalMinor_iff`,
  `SimpleGraph.IsOddPathTopologicalMinor.refl`,
  `SimpleGraph.IsOddPathTopologicalMinor.isTopologicalMinor`,
  `SimpleGraph.IsTopologicalMinor.of_isOddPathTopologicalMinor`,
  `SimpleGraph.Copy.isOddPathTopologicalMinor`,
  `SimpleGraph.IsContained.isOddPathTopologicalMinor`,
  `SimpleGraph.IsOddPathTopologicalMinor.of_injective_of_adj`,
  `SimpleGraph.IsOddPathTopologicalMinor.of_le`,
  `SimpleGraph.IsOddPathTopologicalMinor.of_le_left`,
  `SimpleGraph.Iso.isOddPathTopologicalMinor_congr_left`,
  `SimpleGraph.Iso.isOddPathTopologicalMinor_congr_right`,
  `SimpleGraph.IsOddPathTopologicalMinorModel.comp`,
  `SimpleGraph.IsOddPathTopologicalMinor.trans`,
  `SimpleGraph.IsOddPathTopologicalMinorModel.isOddMinorModel`,
  `SimpleGraph.IsOddPathTopologicalMinor.isOddMinor`,
  `SimpleGraph.IsOddMinor.of_isOddPathTopologicalMinor`.
* `SimpleGraph.isOddPathTopologicalMinor_cycleGraph_three_five`,
  `SimpleGraph.not_isOddPathTopologicalMinor_cycleGraph_three_four`,
  `SimpleGraph.not_isOddPathTopologicalMinor_cycleGraph_three_bot`,
  `SimpleGraph.isMinimalEdgeCutSet_cycleGraph_three_singleton`,
  `SimpleGraph.isOddMinor_evenlySubdivideSet_cycleGraph_three`.
-/

public section

namespace SimpleGraph

/-! ### 1. Edge-Cut Sets and Minimal Edge-Cut Sets -/

section EdgeCuts

variable {V : Type*}

/-- The *edge-cut set* `G.edgeCutSet X` of a vertex subset `X : Set V` is the set of edges of
`G` having one endpoint in `X` and the other outside `X`. -/
def edgeCutSet (G : SimpleGraph V) (X : Set V) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | ∃ u ∈ X, ∃ v ∉ X, e = s(u, v)}

/-- Definitional expansion of `SimpleGraph.edgeCutSet`. -/
theorem edgeCutSet_def (G : SimpleGraph V) (X : Set V) :
    G.edgeCutSet X = {e ∈ G.edgeSet | ∃ u ∈ X, ∃ v ∉ X, e = s(u, v)} := by rfl

/-- Membership characterization for `SimpleGraph.edgeCutSet`. -/
@[simp, grind =]
lemma mem_edgeCutSet_iff {G : SimpleGraph V} {X : Set V} {e : Sym2 V} :
    e ∈ G.edgeCutSet X ↔ e ∈ G.edgeSet ∧ ∃ u ∈ X, ∃ v ∉ X, e = s(u, v) := Iff.rfl

/-- Unordered-pair membership characterization for `SimpleGraph.edgeCutSet`. -/
@[grind =]
lemma sym2_mem_edgeCutSet_iff {G : SimpleGraph V} {X : Set V} {u v : V} :
    s(u, v) ∈ G.edgeCutSet X ↔ G.Adj u v ∧ ((u ∈ X ∧ v ∉ X) ∨ (v ∈ X ∧ u ∉ X)) := by
  simp only [mem_edgeCutSet_iff, mem_edgeSet]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨x, hx, y, hy, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr ⟨hx, hy⟩
  · rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
    · exact ⟨u, hu, v, hv, rfl⟩
    · exact ⟨v, hv, u, hu, Sym2.eq_swap⟩

/-- Every edge-cut set of `G` is a subset of `G.edgeSet`. -/
lemma edgeCutSet_subset_edgeSet (G : SimpleGraph V) (X : Set V) : G.edgeCutSet X ⊆ G.edgeSet :=
  fun _ h ↦ h.1

/-- Taking the complement of `X` leaves `G.edgeCutSet X` unchanged. -/
@[simp]
lemma edgeCutSet_compl (G : SimpleGraph V) (X : Set V) : G.edgeCutSet Xᶜ = G.edgeCutSet X := by
  ext e
  rcases e with ⟨u, v⟩
  simp only [sym2_mem_edgeCutSet_iff, Set.mem_compl_iff, not_not]
  tauto

/-- The edge-cut set of the empty vertex set is empty. -/
@[simp]
lemma edgeCutSet_empty (G : SimpleGraph V) : G.edgeCutSet ∅ = ∅ := by
  ext e
  simp

/-- The edge-cut set of `Set.univ` is empty. -/
@[simp]
lemma edgeCutSet_univ (G : SimpleGraph V) : G.edgeCutSet Set.univ = ∅ := by
  ext e
  simp

/-- A set `F : Set (Sym2 V)` is an *edge-cut set* of `G` if `F = G.edgeCutSet X` for some
vertex subset `X : Set V`. -/
def IsEdgeCutSet (G : SimpleGraph V) (F : Set (Sym2 V)) : Prop :=
  ∃ X : Set V, F = G.edgeCutSet X

/-- Definitional expansion of `SimpleGraph.IsEdgeCutSet`. -/
theorem isEdgeCutSet_def (G : SimpleGraph V) (F : Set (Sym2 V)) :
    G.IsEdgeCutSet F = ∃ X : Set V, F = G.edgeCutSet X := by rfl

/-- Unfolding characterization of `SimpleGraph.IsEdgeCutSet`. -/
@[simp, grind =]
lemma isEdgeCutSet_iff (G : SimpleGraph V) (F : Set (Sym2 V)) :
    G.IsEdgeCutSet F ↔ ∃ X : Set V, F = G.edgeCutSet X := Iff.rfl

/-- Every `G.edgeCutSet X` is an edge-cut set of `G`. -/
lemma isEdgeCutSet_edgeCutSet (G : SimpleGraph V) (X : Set V) : G.IsEdgeCutSet (G.edgeCutSet X) :=
  ⟨X, rfl⟩

/-- Every edge-cut set of `G` is contained in `G.edgeSet`. -/
theorem IsEdgeCutSet.subset_edgeSet {G : SimpleGraph V} {F : Set (Sym2 V)}
    (h : G.IsEdgeCutSet F) : F ⊆ G.edgeSet := by
  rcases h with ⟨X, rfl⟩
  exact edgeCutSet_subset_edgeSet G X

/-- A *minimal edge-cut set* of `G` is a nonempty edge-cut set `F` of `G` that is minimal under
inclusion among all nonempty edge-cut sets of `G`. -/
def IsMinimalEdgeCutSet (G : SimpleGraph V) (F : Set (Sym2 V)) : Prop :=
  G.IsEdgeCutSet F ∧ F.Nonempty ∧
    ∀ ⦃F' : Set (Sym2 V)⦄, G.IsEdgeCutSet F' → F'.Nonempty → F' ⊆ F → F' = F

/-- Definitional expansion of `SimpleGraph.IsMinimalEdgeCutSet`. -/
theorem isMinimalEdgeCutSet_def (G : SimpleGraph V) (F : Set (Sym2 V)) :
    G.IsMinimalEdgeCutSet F =
      (G.IsEdgeCutSet F ∧ F.Nonempty ∧
        ∀ ⦃F' : Set (Sym2 V)⦄, G.IsEdgeCutSet F' → F'.Nonempty → F' ⊆ F → F' = F) := by rfl

/-- Unfolding characterization of `SimpleGraph.IsMinimalEdgeCutSet`. -/
@[simp, grind =]
lemma isMinimalEdgeCutSet_iff (G : SimpleGraph V) (F : Set (Sym2 V)) :
    G.IsMinimalEdgeCutSet F ↔
      G.IsEdgeCutSet F ∧ F.Nonempty ∧
        ∀ ⦃F' : Set (Sym2 V)⦄, G.IsEdgeCutSet F' → F'.Nonempty → F' ⊆ F → F' = F := Iff.rfl

/-- Every minimal edge-cut set is an edge-cut set. -/
theorem IsMinimalEdgeCutSet.isEdgeCutSet {G : SimpleGraph V} {F : Set (Sym2 V)}
    (h : G.IsMinimalEdgeCutSet F) : G.IsEdgeCutSet F := h.1

/-- Every minimal edge-cut set is nonempty. -/
theorem IsMinimalEdgeCutSet.nonempty {G : SimpleGraph V} {F : Set (Sym2 V)}
    (h : G.IsMinimalEdgeCutSet F) : F.Nonempty := h.2.1

/-- No proper nonempty edge-cut set is contained in a minimal edge-cut set. -/
theorem IsMinimalEdgeCutSet.minimal {G : SimpleGraph V} {F : Set (Sym2 V)}
    (h : G.IsMinimalEdgeCutSet F) {F' : Set (Sym2 V)} (hF' : G.IsEdgeCutSet F')
    (hne : F'.Nonempty) (hsub : F' ⊆ F) : F' = F :=
  h.2.2 hF' hne hsub

end EdgeCuts

/-! ### 2. Even Edge-Cut Subdivisions and Odd Minors -/

section EvenlySubdivideSet

variable {W V : Type*}

/-- Subdividing a set `F : Set (Sym2 V)` of unordered pairs in `G` removes all edges in `F` from
`V` and adjoins one subdivision vertex `Sum.inr e` for each `e : F`, adjacent precisely to the
elements of `e.1` in `V`. -/
def evenlySubdivideSet (G : SimpleGraph V) (F : Set (Sym2 V)) : SimpleGraph (V ⊕ F) where
  Adj a b :=
    match a, b with
    | Sum.inl x, Sum.inl y => G.Adj x y ∧ s(x, y) ∉ F
    | Sum.inl x, Sum.inr e => x ∈ e.1
    | Sum.inr e, Sum.inl y => y ∈ e.1
    | Sum.inr _, Sum.inr _ => False
  symm.symm a b := by
    cases a <;> cases b
    · rintro ⟨h1, h2⟩
      exact ⟨h1.symm, by rwa [Sym2.eq_swap]⟩
    · exact id
    · exact id
    · exact id
  loopless.irrefl a := by
    cases a
    · rintro ⟨h1, _⟩
      exact G.loopless.irrefl _ h1
    · exact id

/-- Definitional characterization of adjacency in `SimpleGraph.evenlySubdivideSet`. -/
theorem evenlySubdivideSet_def (G : SimpleGraph V) (F : Set (Sym2 V)) (a b : V ⊕ F) :
    (G.evenlySubdivideSet F).Adj a b =
      match a, b with
      | Sum.inl x, Sum.inl y => G.Adj x y ∧ s(x, y) ∉ F
      | Sum.inl x, Sum.inr e => x ∈ e.1
      | Sum.inr e, Sum.inl y => y ∈ e.1
      | Sum.inr _, Sum.inr _ => False := by rfl

/-- Full adjacency characterization for `SimpleGraph.evenlySubdivideSet`. -/
lemma evenlySubdivideSet_adj_iff (G : SimpleGraph V) (F : Set (Sym2 V)) (a b : V ⊕ F) :
    (G.evenlySubdivideSet F).Adj a b ↔
      match a, b with
      | Sum.inl x, Sum.inl y => G.Adj x y ∧ s(x, y) ∉ F
      | Sum.inl x, Sum.inr e => x ∈ e.1
      | Sum.inr e, Sum.inl y => y ∈ e.1
      | Sum.inr _, Sum.inr _ => False := Iff.rfl

/-- Adjacency between original vertices in `SimpleGraph.evenlySubdivideSet`. -/
@[simp, grind =]
lemma evenlySubdivideSet_adj_inl_inl (G : SimpleGraph V) (F : Set (Sym2 V)) (x y : V) :
    (G.evenlySubdivideSet F).Adj (Sum.inl x) (Sum.inl y) ↔
      G.Adj x y ∧ s(x, y) ∉ F := Iff.rfl

/-- Adjacency from an original vertex to a subdivision vertex in
`SimpleGraph.evenlySubdivideSet`. -/
@[simp, grind =]
lemma evenlySubdivideSet_adj_inl_inr (G : SimpleGraph V) (F : Set (Sym2 V)) (x : V) (e : F) :
    (G.evenlySubdivideSet F).Adj (Sum.inl x) (Sum.inr e) ↔ x ∈ e.1 := Iff.rfl

/-- Adjacency from a subdivision vertex to an original vertex in
`SimpleGraph.evenlySubdivideSet`. -/
@[simp, grind =]
lemma evenlySubdivideSet_adj_inr_inl (G : SimpleGraph V) (F : Set (Sym2 V)) (e : F) (y : V) :
    (G.evenlySubdivideSet F).Adj (Sum.inr e) (Sum.inl y) ↔ y ∈ e.1 := Iff.rfl

/-- Subdivision vertices in `SimpleGraph.evenlySubdivideSet` are never adjacent to one another. -/
@[simp, grind =]
lemma evenlySubdivideSet_adj_inr_inr (G : SimpleGraph V) (F : Set (Sym2 V)) (e₁ e₂ : F) :
    (G.evenlySubdivideSet F).Adj (Sum.inr e₁) (Sum.inr e₂) ↔ False := Iff.rfl

/-- Subdividing the empty set of edges produces a graph canonically isomorphic to `G`. -/
def evenlySubdivideSetEmptyIso (G : SimpleGraph V) :
    G.evenlySubdivideSet (∅ : Set (Sym2 V)) ≃g G where
  toFun := Sum.elim id fun e ↦ False.elim e.2
  invFun := Sum.inl
  left_inv a := by
    cases a with
    | inl _ => rfl
    | inr e => exact False.elim e.2
  right_inv _ := rfl
  map_rel_iff' := by
    intro a b
    cases a with
    | inl x =>
      cases b with
      | inl y =>
        change G.Adj x y ↔ (G.evenlySubdivideSet (∅ : Set (Sym2 V))).Adj (Sum.inl x) (Sum.inl y)
        simp
      | inr e => exact False.elim e.2
    | inr e => exact False.elim e.2

/-- Forward evaluation of `SimpleGraph.evenlySubdivideSetEmptyIso`. -/
@[simp]
theorem evenlySubdivideSetEmptyIso_apply (G : SimpleGraph V) (x : V) :
    G.evenlySubdivideSetEmptyIso (Sum.inl x) = x := by rfl

/-- Inverse evaluation of `SimpleGraph.evenlySubdivideSetEmptyIso`. -/
@[simp]
theorem evenlySubdivideSetEmptyIso_symm_apply (G : SimpleGraph V) (x : V) :
    (G.evenlySubdivideSetEmptyIso).symm x = Sum.inl x := by rfl

/-- One-step even cut-subdivision relation: `IsEvenCutSubdivision H G` holds when `G` is
isomorphic to `H.evenlySubdivideSet F` for some edge-cut set `F` of `H`. -/
def IsEvenCutSubdivision (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ F : Set (Sym2 W), H.IsEdgeCutSet F ∧ Nonempty (G ≃g H.evenlySubdivideSet F)

/-- Definitional expansion of `SimpleGraph.IsEvenCutSubdivision`. -/
theorem isEvenCutSubdivision_def (H : SimpleGraph W) (G : SimpleGraph V) :
    IsEvenCutSubdivision H G =
      ∃ F : Set (Sym2 W), H.IsEdgeCutSet F ∧ Nonempty (G ≃g H.evenlySubdivideSet F) := by rfl

/-- Unfolding characterization of `SimpleGraph.IsEvenCutSubdivision`. -/
@[simp, grind =]
lemma isEvenCutSubdivision_iff (H : SimpleGraph W) (G : SimpleGraph V) :
    IsEvenCutSubdivision H G ↔
      ∃ F : Set (Sym2 W), H.IsEdgeCutSet F ∧ Nonempty (G ≃g H.evenlySubdivideSet F) := Iff.rfl

/-- Every `H.evenlySubdivideSet (H.edgeCutSet X)` is a one-step even cut-subdivision of `H`. -/
theorem isEvenCutSubdivision_evenlySubdivideSet (H : SimpleGraph W) (X : Set W) :
    IsEvenCutSubdivision H (H.evenlySubdivideSet (H.edgeCutSet X)) :=
  ⟨H.edgeCutSet X, H.isEdgeCutSet_edgeCutSet X, ⟨SimpleGraph.Iso.refl⟩⟩

/-- Subdividing any minimal edge-cut set produces a one-step even cut-subdivision. -/
theorem IsMinimalEdgeCutSet.isEvenCutSubdivision {H : SimpleGraph W} {F : Set (Sym2 W)}
    (hF : H.IsMinimalEdgeCutSet F) : IsEvenCutSubdivision H (H.evenlySubdivideSet F) :=
  ⟨F, hF.isEdgeCutSet, ⟨SimpleGraph.Iso.refl⟩⟩

/-- Every graph is a one-step even cut-subdivision of itself (via the empty cut). -/
theorem IsEvenCutSubdivision.refl (G : SimpleGraph V) : IsEvenCutSubdivision G G :=
  ⟨∅, ⟨∅, (edgeCutSet_empty G).symm⟩, ⟨G.evenlySubdivideSetEmptyIso.symm⟩⟩

/-- **Key Cut-Subdivision Odd-Minor Lemma**: for any vertex subset `X : Set V` and cut
`F = G.edgeCutSet X`, the graph `G` is an odd minor of `G.evenlySubdivideSet F`. -/
theorem isOddMinor_evenlySubdivideSet (G : SimpleGraph V) (X : Set V) :
    IsOddMinor G (G.evenlySubdivideSet (G.edgeCutSet X)) := by
  classical
  let F : Set (Sym2 V) := G.edgeCutSet X
  let G' : SimpleGraph (V ⊕ F) := G.evenlySubdivideSet F
  let B : V → Set (V ⊕ F) := fun u ↦
    {z : V ⊕ F |
      match z with
      | Sum.inl v => v = u
      | Sum.inr e => u ∈ X ∧ u ∈ e.1}
  let c : V ⊕ F → Bool := Sum.elim (fun v ↦ decide (v ∈ X)) (fun _ ↦ false)
  have hmem_inl : ∀ u : V, Sum.inl u ∈ B u := fun _ ↦ rfl
  refine ⟨B, c, fun u ↦ ⟨Sum.inl u, hmem_inl u⟩, fun u ↦ ?_, ?_, fun u v huv ↦ ?_⟩
  · rw [connected_iff]
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨Sum.inl u, hmem_inl u⟩⟩⟩
    have hreach : ∀ z (hz : z ∈ B u),
        ((G'.cutSubgraph c).induce (B u)).Reachable ⟨Sum.inl u, hmem_inl u⟩ ⟨z, hz⟩ := by
      intro z hz
      cases z with
      | inl v =>
        obtain rfl : v = u := hz
        exact .refl _
      | inr e =>
        obtain ⟨huX, hue⟩ := hz
        have hadj : ((G'.cutSubgraph c).induce (B u)).Adj
            ⟨Sum.inl u, hmem_inl u⟩ ⟨Sum.inr e, ⟨huX, hue⟩⟩ := by
          refine ⟨(evenlySubdivideSet_adj_inl_inr G F u e).mpr hue, ?_⟩
          change c (Sum.inl u) ≠ c (Sum.inr e)
          simp [c, huX]
        exact hadj.reachable
    exact (hreach a ha).symm.trans (hreach b hb)
  · intro u₁ u₂ hne
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    cases z with
    | inl v =>
      exact hne (hz₁.symm.trans hz₂)
    | inr e =>
      obtain ⟨hu₁X, hu₁e⟩ := hz₁
      obtain ⟨hu₂X, hu₂e⟩ := hz₂
      obtain ⟨_, x, hx, y, hy, heq⟩ := e.2
      rw [heq, Sym2.mem_iff] at hu₁e hu₂e
      rcases hu₁e with rfl | rfl
      · rcases hu₂e with rfl | rfl
        · exact hne rfl
        · exact hy hu₂X
      · exact hy hu₁X
  · by_cases huX : u ∈ X <;> by_cases hvX : v ∈ X
    · have hnot : s(u, v) ∉ F := by
        intro hmem
        simp only [F, sym2_mem_edgeCutSet_iff] at hmem
        tauto
      exact ⟨Sum.inl u, hmem_inl u, Sum.inl v, hmem_inl v,
        (evenlySubdivideSet_adj_inl_inl G F u v).mpr ⟨huv, hnot⟩, by simp [c, huX, hvX]⟩
    · have heF : s(u, v) ∈ F :=
        sym2_mem_edgeCutSet_iff.mpr ⟨huv, Or.inl ⟨huX, hvX⟩⟩
      let e₀ : F := ⟨s(u, v), heF⟩
      exact ⟨Sum.inr e₀, Set.mem_ofPred.mpr ⟨huX, Sym2.mem_mk_left u v⟩, Sum.inl v, hmem_inl v,
        (evenlySubdivideSet_adj_inr_inl G F e₀ v).mpr (Sym2.mem_mk_right u v),
        by simp [c, hvX]⟩
    · have heF : s(u, v) ∈ F :=
        sym2_mem_edgeCutSet_iff.mpr ⟨huv, Or.inr ⟨hvX, huX⟩⟩
      let e₀ : F := ⟨s(u, v), heF⟩
      exact ⟨Sum.inl u, hmem_inl u, Sum.inr e₀, Set.mem_ofPred.mpr ⟨hvX, Sym2.mem_mk_right u v⟩,
        (evenlySubdivideSet_adj_inl_inr G F u e₀).mpr (Sym2.mem_mk_left u v),
        by simp [c, huX]⟩
    · have hnot : s(u, v) ∉ F := by
        intro hmem
        simp only [F, sym2_mem_edgeCutSet_iff] at hmem
        tauto
      exact ⟨Sum.inl u, hmem_inl u, Sum.inl v, hmem_inl v,
        (evenlySubdivideSet_adj_inl_inl G F u v).mpr ⟨huv, hnot⟩, by simp [c, huX, hvX]⟩

/-- Subdividing any edge-cut set `F` of `G` yields a graph containing `G` as an odd minor. -/
theorem IsEdgeCutSet.isOddMinor_evenlySubdivideSet {G : SimpleGraph V} {F : Set (Sym2 V)}
    (hF : G.IsEdgeCutSet F) : IsOddMinor G (G.evenlySubdivideSet F) := by
  rcases hF with ⟨X, rfl⟩
  exact SimpleGraph.isOddMinor_evenlySubdivideSet G X

/-- Subdividing any minimal edge-cut set `F` of `G` yields a graph containing `G` as an odd
minor. -/
theorem IsMinimalEdgeCutSet.isOddMinor_evenlySubdivideSet {G : SimpleGraph V} {F : Set (Sym2 V)}
    (hF : G.IsMinimalEdgeCutSet F) : IsOddMinor G (G.evenlySubdivideSet F) :=
  hF.isEdgeCutSet.isOddMinor_evenlySubdivideSet

/-- Every one-step even cut-subdivision of `H` contains `H` as an odd minor. -/
theorem IsEvenCutSubdivision.isOddMinor {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsEvenCutSubdivision H G) : IsOddMinor H G := by
  rcases h with ⟨F, hF, ⟨iso⟩⟩
  exact (iso.isOddMinor_congr_right).mpr hF.isOddMinor_evenlySubdivideSet

end EvenlySubdivideSet

/-! ### 3. Odd-Path Topological Minors -/

section OddPathTopologicalMinor

variable {U W V : Type*}

/-- An injective map `f : W → V` extends to an *odd-path topological minor model* of `H` in `G` if
it extends to a topological minor model of `H` in `G` in which every branch path `P h` has odd
length. -/
def IsOddPathTopologicalMinorModel (H : SimpleGraph W) (G : SimpleGraph V) (f : W → V) : Prop :=
  Function.Injective f ∧
    ∃ P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v),
      (∀ ⦃u v : W⦄ (h : H.Adj u v), P h.symm = (P h).reverse) ∧
      (∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath) ∧
      (∀ ⦃u v : W⦄ (h : H.Adj u v), Odd (P h).length) ∧
      (∀ ⦃u v : W⦄ (h : H.Adj u v) (w : W), f w ∈ (P h).support → w = u ∨ w = v) ∧
      ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
        s(u₁, v₁) ≠ s(u₂, v₂) → ∀ z : V, z ∈ (P h₁).support → z ∈ (P h₂).support →
          (z = f u₁ ∨ z = f v₁) ∧ (z = f u₂ ∨ z = f v₂)

/-- Definitional expansion of `SimpleGraph.IsOddPathTopologicalMinorModel`. -/
theorem isOddPathTopologicalMinorModel_def (H : SimpleGraph W) (G : SimpleGraph V) (f : W → V) :
    IsOddPathTopologicalMinorModel H G f =
      (Function.Injective f ∧
        ∃ P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v),
          (∀ ⦃u v : W⦄ (h : H.Adj u v), P h.symm = (P h).reverse) ∧
          (∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath) ∧
          (∀ ⦃u v : W⦄ (h : H.Adj u v), Odd (P h).length) ∧
          (∀ ⦃u v : W⦄ (h : H.Adj u v) (w : W), f w ∈ (P h).support → w = u ∨ w = v) ∧
          ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
            s(u₁, v₁) ≠ s(u₂, v₂) → ∀ z : V, z ∈ (P h₁).support → z ∈ (P h₂).support →
              (z = f u₁ ∨ z = f v₁) ∧ (z = f u₂ ∨ z = f v₂)) := by rfl

/-- Unfolding characterization of `SimpleGraph.IsOddPathTopologicalMinorModel`. -/
@[simp, grind =]
lemma isOddPathTopologicalMinorModel_iff (H : SimpleGraph W) (G : SimpleGraph V) (f : W → V) :
    IsOddPathTopologicalMinorModel H G f ↔
      Function.Injective f ∧
        ∃ P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v),
          (∀ ⦃u v : W⦄ (h : H.Adj u v), P h.symm = (P h).reverse) ∧
          (∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath) ∧
          (∀ ⦃u v : W⦄ (h : H.Adj u v), Odd (P h).length) ∧
          (∀ ⦃u v : W⦄ (h : H.Adj u v) (w : W), f w ∈ (P h).support → w = u ∨ w = v) ∧
          ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
            s(u₁, v₁) ≠ s(u₂, v₂) → ∀ z : V, z ∈ (P h₁).support → z ∈ (P h₂).support →
              (z = f u₁ ∨ z = f v₁) ∧ (z = f u₂ ∨ z = f v₂) := Iff.rfl

/-- Every odd-path topological minor model has an injective branch-vertex embedding. -/
theorem IsOddPathTopologicalMinorModel.injective {H : SimpleGraph W} {G : SimpleGraph V}
    {f : W → V} (hf : IsOddPathTopologicalMinorModel H G f) : Function.Injective f :=
  hf.1

/-- Every odd-path topological minor model forgets the parity requirement to yield a topological
minor model. -/
theorem IsOddPathTopologicalMinorModel.isTopologicalMinorModel {H : SimpleGraph W}
    {G : SimpleGraph V} {f : W → V} (hf : IsOddPathTopologicalMinorModel H G f) :
    IsTopologicalMinorModel H G f := by
  rcases hf with ⟨hinj, P, hsymm, hpath, _, havoid, hdisj⟩
  exact ⟨hinj, P, hsymm, hpath, havoid, hdisj⟩

/-- Constructor for `SimpleGraph.IsOddPathTopologicalMinorModel` that canonically symmetrizes any
directed assignment of internally disjoint odd simple paths using `Quot.out` and walk reversal. -/
theorem IsOddPathTopologicalMinorModel.of_unsymmetrized {H : SimpleGraph W} {G : SimpleGraph V}
    {f : W → V} (hf : Function.Injective f)
    (P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v))
    (hpath : ∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath)
    (hodd : ∀ ⦃u v : W⦄ (h : H.Adj u v), Odd (P h).length)
    (havoid : ∀ ⦃u v : W⦄ (h : H.Adj u v) (w : W), f w ∈ (P h).support → w = u ∨ w = v)
    (hdisj : ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) → ∀ z : V, z ∈ (P h₁).support → z ∈ (P h₂).support →
        (z = f u₁ ∨ z = f v₁) ∧ (z = f u₂ ∨ z = f v₂)) :
    IsOddPathTopologicalMinorModel H G f := by
  classical
  let Q : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v) := fun u v h ↦
    if (Quot.out s(u, v)).1 = u then P h else (P h.symm).reverse
  have hQ_or : ∀ ⦃u v : W⦄ (h : H.Adj u v), Q h = P h ∨ Q h = (P h.symm).reverse := fun u v h ↦ by
    dsimp [Q]
    split_ifs <;> simp
  refine ⟨hf, Q, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v h
    have hmem : (Quot.out s(u, v)).1 ∈ s(u, v) := Sym2.out_fst_mem s(u, v)
    rw [Sym2.mem_iff] at hmem
    have hne : u ≠ v := h.ne
    have hcomm : s(v, u) = s(u, v) := Sym2.eq_swap
    dsimp [Q]
    rw [hcomm]
    rcases hmem with h1 | h2
    · have hnv : (Quot.out s(u, v)).1 ≠ v := fun hv ↦ hne (h1.symm.trans hv)
      rw [ite_eq_right_iff.mpr (fun hv ↦ False.elim (hnv hv)),
        ite_eq_left_iff.mpr (fun hu ↦ False.elim (hu h1))]
    · have hnu : (Quot.out s(u, v)).1 ≠ u := fun hu ↦ hne (hu.symm.trans h2)
      rw [ite_eq_left_iff.mpr (fun hv ↦ False.elim (hv h2)),
        ite_eq_right_iff.mpr (fun hu ↦ False.elim (hnu hu))]
      exact (Walk.reverse_reverse (P h.symm)).symm
  · intro u v h
    rcases hQ_or h with hQ | hQ <;> rw [hQ]
    · exact hpath h
    · exact (hpath h.symm).reverse
  · intro u v h
    rcases hQ_or h with hQ | hQ <;> rw [hQ]
    · exact hodd h
    · simpa using hodd h.symm
  · intro u v h w hw
    rcases hQ_or h with hQ | hQ
    · rw [hQ] at hw
      exact havoid h w hw
    · rw [hQ, Walk.support_reverse, List.mem_reverse] at hw
      exact (havoid h.symm w hw).symm
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne z hz₁ hz₂
    rcases hQ_or h₁ with hQ₁ | hQ₁ <;> rcases hQ_or h₂ with hQ₂ | hQ₂
    · rw [hQ₁] at hz₁
      rw [hQ₂] at hz₂
      exact hdisj h₁ h₂ hne z hz₁ hz₂
    · rw [hQ₁] at hz₁
      rw [hQ₂, Walk.support_reverse, List.mem_reverse] at hz₂
      have hd := hdisj h₁ h₂.symm (by rwa [Sym2.eq_swap (a := v₂)]) z hz₁ hz₂
      exact ⟨hd.1, hd.2.symm⟩
    · rw [hQ₁, Walk.support_reverse, List.mem_reverse] at hz₁
      rw [hQ₂] at hz₂
      have hd := hdisj h₁.symm h₂ (by rwa [Sym2.eq_swap (a := v₁)]) z hz₁ hz₂
      exact ⟨hd.1.symm, hd.2⟩
    · rw [hQ₁, Walk.support_reverse, List.mem_reverse] at hz₁
      rw [hQ₂, Walk.support_reverse, List.mem_reverse] at hz₂
      have hd := hdisj h₁.symm h₂.symm
        (by rwa [Sym2.eq_swap (a := v₁), Sym2.eq_swap (a := v₂)]) z hz₁ hz₂
      exact ⟨hd.1.symm, hd.2.symm⟩

/-- Every subgraph copy `f : Copy H G` defines an odd-path topological minor model of `H` in `G`
via single-edge paths of length `1`. -/
theorem Copy.isOddPathTopologicalMinorModel {H : SimpleGraph W} {G : SimpleGraph V}
    (f : Copy H G) : IsOddPathTopologicalMinorModel H G f := by
  refine ⟨f.injective, fun u v h ↦ (f.toHom.map_adj h).toWalk, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v h
    simp
  · intro u v h
    exact (f.toHom.map_adj h).isPath_toWalk
  · intro u v h
    simp [Adj.toWalk]
  · intro u v h w hw
    simp only [Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    exact hw.imp (fun h1 ↦ f.injective h1) (fun h2 ↦ f.injective h2)
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne z hz₁ hz₂
    simp only [Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz₁ hz₂
    exact ⟨hz₁, hz₂⟩

/-- A simple graph `H` on `W` is an *odd-path topological minor* (or even subdivision) of `G` on
`V` if there exists `f : W → V` extending to an odd-path topological minor model of `H` in `G`. -/
def IsOddPathTopologicalMinor (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ f : W → V, IsOddPathTopologicalMinorModel H G f

/-- Definitional expansion of `SimpleGraph.IsOddPathTopologicalMinor`. -/
lemma isOddPathTopologicalMinor_def (H : SimpleGraph W) (G : SimpleGraph V) :
    IsOddPathTopologicalMinor H G = ∃ f : W → V, IsOddPathTopologicalMinorModel H G f := by rfl

/-- Unfolding characterization of `SimpleGraph.IsOddPathTopologicalMinor`. -/
@[simp, grind =]
lemma isOddPathTopologicalMinor_iff (H : SimpleGraph W) (G : SimpleGraph V) :
    IsOddPathTopologicalMinor H G ↔ ∃ f : W → V, IsOddPathTopologicalMinorModel H G f := Iff.rfl

/-- Reflexivity of `SimpleGraph.IsOddPathTopologicalMinor`. -/
@[refl]
theorem IsOddPathTopologicalMinor.refl (G : SimpleGraph V) : IsOddPathTopologicalMinor G G :=
  ⟨id, (Copy.id G).isOddPathTopologicalMinorModel⟩

/-- Every odd-path topological minor of `G` is a topological minor of `G`. -/
theorem IsOddPathTopologicalMinor.isTopologicalMinor {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsOddPathTopologicalMinor H G) : IsTopologicalMinor H G :=
  let ⟨f, hf⟩ := h
  ⟨f, hf.isTopologicalMinorModel⟩

/-- An odd-path topological minor of `G` is in particular a topological minor of `G`. -/
theorem IsTopologicalMinor.of_isOddPathTopologicalMinor {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsOddPathTopologicalMinor H G) : IsTopologicalMinor H G :=
  h.isTopologicalMinor

/-- Every subgraph copy `f : Copy H G` exhibits `H` as an odd-path topological minor of `G`. -/
theorem Copy.isOddPathTopologicalMinor {H : SimpleGraph W} {G : SimpleGraph V} (f : Copy H G) :
    IsOddPathTopologicalMinor H G :=
  ⟨f, f.isOddPathTopologicalMinorModel⟩

/-- Subgraph containment (`H ⊑ G`) implies odd-path topological minor containment. -/
theorem IsContained.isOddPathTopologicalMinor {H : SimpleGraph W} {G : SimpleGraph V}
    (h : H ⊑ G) : IsOddPathTopologicalMinor H G :=
  let ⟨f⟩ := h
  f.isOddPathTopologicalMinor

/-- An injective map preserving adjacency exhibits the domain graph as an odd-path topological
minor of the codomain graph. -/
theorem IsOddPathTopologicalMinor.of_injective_of_adj {H : SimpleGraph W} {G : SimpleGraph V}
    {f : W → V} (hf : Function.Injective f) (hadj : ∀ ⦃u v : W⦄, H.Adj u v → G.Adj (f u) (f v)) :
    IsOddPathTopologicalMinor H G :=
  Copy.isOddPathTopologicalMinor ⟨⟨f, fun h ↦ hadj h⟩, hf⟩

/-- Every spanning subgraph `G₁ ≤ G₂` on the same vertex type is an odd-path topological minor of
`G₂`. -/
theorem IsOddPathTopologicalMinor.of_le {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    IsOddPathTopologicalMinor G₁ G₂ :=
  (Copy.ofLE G₁ G₂ h).isOddPathTopologicalMinor

/-- Deleting edges from the pattern graph preserves odd-path topological minor containment. -/
theorem IsOddPathTopologicalMinor.of_le_left {H₁ H₂ : SimpleGraph W} {G : SimpleGraph V}
    (hle : H₁ ≤ H₂) (h : IsOddPathTopologicalMinor H₂ G) :
    IsOddPathTopologicalMinor H₁ G := by
  rcases h with ⟨f, hinj, P, hsymm, hpath, hodd, havoid, hdisj⟩
  refine ⟨f, hinj, fun _ _ hadj ↦ P (hle hadj), fun _ _ hadj ↦ hsymm (hle hadj),
    fun _ _ hadj ↦ hpath (hle hadj), fun _ _ hadj ↦ hodd (hle hadj),
    fun _ _ hadj ↦ havoid (hle hadj), fun _ _ _ _ hadj₁ hadj₂ ↦ hdisj (hle hadj₁) (hle hadj₂)⟩

private def expandOddWalk {H : SimpleGraph W} {G : SimpleGraph V} {g : W → V}
    (Q : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (g u) (g v)) :
    ∀ {u v : W}, H.Walk u v → G.Walk (g u) (g v)
  | _, _, .nil => .nil
  | _, _, .cons h p => (Q h).append (expandOddWalk Q p)

private lemma expandOddWalk_append {H : SimpleGraph W} {G : SimpleGraph V} {g : W → V}
    (Q : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (g u) (g v)) :
    ∀ {u v w : W} (p : H.Walk u v) (q : H.Walk v w),
      expandOddWalk Q (p.append q) = (expandOddWalk Q p).append (expandOddWalk Q q)
  | _, _, _, .nil, _ => by simp [expandOddWalk]
  | _, _, _, .cons h p, q => by simp [expandOddWalk, expandOddWalk_append Q p q, Walk.append_assoc]

private lemma expandOddWalk_reverse {H : SimpleGraph W} {G : SimpleGraph V} {g : W → V}
    {Q : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (g u) (g v)}
    (hQ_symm : ∀ ⦃u v : W⦄ (h : H.Adj u v), Q h.symm = (Q h).reverse) :
    ∀ {u v : W} (p : H.Walk u v), expandOddWalk Q p.reverse = (expandOddWalk Q p).reverse
  | _, _, .nil => by simp [expandOddWalk]
  | _, _, .cons h p => by
    rw [Walk.reverse_cons, expandOddWalk_append, expandOddWalk, expandOddWalk, Walk.append_nil,
      hQ_symm h, expandOddWalk_reverse hQ_symm p, ← Walk.reverse_append, expandOddWalk]

private lemma even_length_expandOddWalk_iff {H : SimpleGraph W} {G : SimpleGraph V} {g : W → V}
    {Q : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (g u) (g v)}
    (hQ_odd : ∀ ⦃u v : W⦄ (h : H.Adj u v), Odd (Q h).length) :
    ∀ {u v : W} (p : H.Walk u v), Even (expandOddWalk Q p).length ↔ Even p.length
  | _, _, .nil => Iff.rfl
  | _, _, .cons h p => by
    have ih := even_length_expandOddWalk_iff hQ_odd p
    have hnot : ¬ Even (Q h).length := Nat.not_even_iff_odd.mpr (hQ_odd h)
    simp only [expandOddWalk, Walk.length_append, Walk.length_cons, Nat.even_add, Nat.even_add_one]
    tauto

private lemma mem_support_expandOddWalk {H : SimpleGraph W} {G : SimpleGraph V} {g : W → V}
    {Q : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (g u) (g v)}
    (hQ_symm : ∀ ⦃u v : W⦄ (h : H.Adj u v), Q h.symm = (Q h).reverse) :
    ∀ {u v : W} (p : H.Walk u v) {z : V},
      z ∈ (expandOddWalk Q p).support ↔
        z = g u ∨ ∃ (a b : W) (hab : H.Adj a b), s(a, b) ∈ p.edges ∧ z ∈ (Q hab).support
  | _, _, .nil, _ => by simp [expandOddWalk]
  | _, _, .cons (u := u) (v := w) h p, z => by
    rw [expandOddWalk, Walk.mem_support_append_iff, mem_support_expandOddWalk hQ_symm p,
      Walk.edges_cons]
    constructor
    · rintro (hz | hz | ⟨a, b, hab, he, hz⟩)
      · exact Or.inr ⟨u, w, h, List.mem_cons_self, hz⟩
      · subst hz
        exact Or.inr ⟨u, w, h, List.mem_cons_self, (Q h).end_mem_support⟩
      · exact Or.inr ⟨a, b, hab, List.mem_cons_of_mem _ he, hz⟩
    · rintro (rfl | ⟨a, b, hab, he, hz⟩)
      · exact Or.inl (Q h).start_mem_support
      · rcases List.mem_cons.mp he with heq | he'
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl hz
          · have hz' : z ∈ (Q h).support := by
              have hrev : Q hab = (Q h).reverse := hQ_symm h
              rw [hrev, Walk.support_reverse, List.mem_reverse] at hz
              exact hz
            exact Or.inl hz'
        · exact Or.inr (Or.inr ⟨a, b, hab, he', hz⟩)

private lemma mem_dropLast_support_of_isPath {G : SimpleGraph V} {x y z : V} {q : G.Walk x y}
    (hq : q.IsPath) (hz : z ∈ q.support.dropLast) : z ∈ q.support ∧ z ≠ y := by
  refine ⟨List.mem_of_mem_dropLast hz, fun hzy ↦ ?_⟩
  have hnodup : q.support.Nodup := hq.support_nodup
  have hconcat : q.support.dropLast ++ [y] = q.support := by
    have hlast := Walk.getLast_support q
    have happ := List.dropLast_append_getLast (Walk.support_ne_nil q)
    rwa [hlast] at happ
  rw [← hconcat, List.nodup_append'] at hnodup
  exact hnodup.2.2 hz (hzy ▸ List.mem_singleton.mpr rfl)

private lemma isPath_expandOddWalk {H : SimpleGraph W} {G : SimpleGraph V} {g : W → V}
    (hg : Function.Injective g)
    {Q : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (g u) (g v)}
    (hQ_symm : ∀ ⦃u v : W⦄ (h : H.Adj u v), Q h.symm = (Q h).reverse)
    (hQ_path : ∀ ⦃u v : W⦄ (h : H.Adj u v), (Q h).IsPath)
    (hQ_disj : ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) → ∀ z : V, z ∈ (Q h₁).support → z ∈ (Q h₂).support →
        (z = g u₁ ∨ z = g v₁) ∧ (z = g u₂ ∨ z = g v₂)) :
    ∀ {u v : W} {p : H.Walk u v}, p.IsPath → (expandOddWalk Q p).IsPath
  | _, _, .nil, _ => by simp [expandOddWalk]
  | _, _, .cons (u := u) (v := w) h p, hp => by
    rw [Walk.cons_isPath_iff] at hp
    rcases hp with ⟨hp_path, hu_not_mem⟩
    have hexp_path := isPath_expandOddWalk hg hQ_symm hQ_path hQ_disj hp_path
    rw [expandOddWalk, Walk.isPath_append']
    refine ⟨(hQ_path h).dropLast, hexp_path, ?_⟩
    intro z hz₁ hz₂
    obtain ⟨hz₁_supp, hz_ne_gw⟩ := mem_dropLast_support_of_isPath (hQ_path h) hz₁
    rw [mem_support_expandOddWalk hQ_symm p] at hz₂
    rcases hz₂ with rfl | ⟨a, b, hab, he, hz₂_supp⟩
    · exact hz_ne_gw rfl
    · have hne_edge : s(u, w) ≠ s(a, b) := by
        intro heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hu_not_mem (p.fst_mem_support_of_mem_edges he)
        · exact hu_not_mem (p.snd_mem_support_of_mem_edges he)
      obtain ⟨hz_uw, hz_ab⟩ := hQ_disj h hab hne_edge z hz₁_supp hz₂_supp
      have hz_eq : z = g u := hz_uw.resolve_right hz_ne_gw
      rcases hz_ab with hza | hzb
      · exact hu_not_mem (hg (hz_eq.symm.trans hza) ▸ p.fst_mem_support_of_mem_edges he)
      · exact hu_not_mem (hg (hz_eq.symm.trans hzb) ▸ p.snd_mem_support_of_mem_edges he)

/-- Composition of odd-path topological minor models: if `f` extends to an odd-path topological
minor model of `F` in `H` and `g` extends to one of `H` in `G`, then `g ∘ f` extends to an
odd-path topological minor model of `F` in `G`. -/
theorem IsOddPathTopologicalMinorModel.comp {F : SimpleGraph U} {H : SimpleGraph W}
    {G : SimpleGraph V} {f : U → W} {g : W → V}
    (hf : IsOddPathTopologicalMinorModel F H f)
    (hg : IsOddPathTopologicalMinorModel H G g) :
    IsOddPathTopologicalMinorModel F G (g ∘ f) := by
  rcases hf with ⟨hf_inj, P, hP_symm, hP_path, hP_odd, hP_avoid, hP_disj⟩
  rcases hg with ⟨hg_inj, Q, hQ_symm, hQ_path, hQ_odd, hQ_avoid, hQ_disj⟩
  let R : ∀ ⦃u v : U⦄, F.Adj u v → G.Walk (g (f u)) (g (f v)) :=
    fun _ _ h ↦ expandOddWalk Q (P h)
  refine ⟨hg_inj.comp hf_inj, R, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v h
    dsimp [R]
    rw [hP_symm h, expandOddWalk_reverse hQ_symm]
  · intro u v h
    exact isPath_expandOddWalk hg_inj hQ_symm hQ_path hQ_disj (hP_path h)
  · intro u v h
    rw [← Nat.not_even_iff_odd]
    dsimp [R]
    rw [even_length_expandOddWalk_iff hQ_odd (P h), Nat.not_even_iff_odd]
    exact hP_odd h
  · intro u v h x hx
    dsimp [R] at hx
    rw [mem_support_expandOddWalk hQ_symm] at hx
    rcases hx with heq | ⟨a, b, hab, he, hmem⟩
    · exact Or.inl (hf_inj (hg_inj heq))
    · have hw_supp : f x ∈ (P h).support := by
        rcases hQ_avoid hab (f x) hmem with rfl | rfl
        · exact (P h).fst_mem_support_of_mem_edges he
        · exact (P h).snd_mem_support_of_mem_edges he
      exact hP_avoid h x hw_supp
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne z hz₁ hz₂
    dsimp [R] at hz₁ hz₂
    rw [mem_support_expandOddWalk hQ_symm] at hz₁ hz₂
    rcases hz₁ with rfl | ⟨a₁, b₁, hab₁, he₁, hz₁_Q⟩
    · rcases hz₂ with heq | ⟨a₂, b₂, hab₂, he₂, hz₂_Q⟩
      · exact ⟨Or.inl rfl, Or.inl heq⟩
      · have hfu₁ : f u₁ ∈ (P h₂).support := by
          rcases hQ_avoid hab₂ (f u₁) hz₂_Q with rfl | rfl
          · exact (P h₂).fst_mem_support_of_mem_edges he₂
          · exact (P h₂).snd_mem_support_of_mem_edges he₂
        rcases hP_avoid h₂ u₁ hfu₁ with rfl | rfl
        · exact ⟨Or.inl rfl, Or.inl rfl⟩
        · exact ⟨Or.inl rfl, Or.inr rfl⟩
    · rcases hz₂ with rfl | ⟨a₂, b₂, hab₂, he₂, hz₂_Q⟩
      · have hfu₂ : f u₂ ∈ (P h₁).support := by
          rcases hQ_avoid hab₁ (f u₂) hz₁_Q with rfl | rfl
          · exact (P h₁).fst_mem_support_of_mem_edges he₁
          · exact (P h₁).snd_mem_support_of_mem_edges he₁
        rcases hP_avoid h₁ u₂ hfu₂ with rfl | rfl
        · exact ⟨Or.inl rfl, Or.inl rfl⟩
        · exact ⟨Or.inr rfl, Or.inl rfl⟩
      · have hedge_ne : s(a₁, b₁) ≠ s(a₂, b₂) := by
          intro heq
          have he₂' : s(a₁, b₁) ∈ (P h₂).edges := heq ▸ he₂
          have ha₁_supp₁ : a₁ ∈ (P h₁).support := (P h₁).fst_mem_support_of_mem_edges he₁
          have hb₁_supp₁ : b₁ ∈ (P h₁).support := (P h₁).snd_mem_support_of_mem_edges he₁
          have ha₁_supp₂ : a₁ ∈ (P h₂).support := (P h₂).fst_mem_support_of_mem_edges he₂'
          have hb₁_supp₂ : b₁ ∈ (P h₂).support := (P h₂).snd_mem_support_of_mem_edges he₂'
          obtain ⟨ha₁_1, ha₁_2⟩ := hP_disj h₁ h₂ hne a₁ ha₁_supp₁ ha₁_supp₂
          obtain ⟨hb₁_1, hb₁_2⟩ := hP_disj h₁ h₂ hne b₁ hb₁_supp₁ hb₁_supp₂
          have hab_ne : a₁ ≠ b₁ := hab₁.ne
          have hsym1 : s(a₁, b₁) = s(f u₁, f v₁) := by
            rcases ha₁_1 with rfl | rfl <;> rcases hb₁_1 with h | h
            · exact absurd h.symm hab_ne
            · rw [h]
            · rw [h, Sym2.eq_swap]
            · exact absurd h.symm hab_ne
          have hsym2 : s(a₁, b₁) = s(f u₂, f v₂) := by
            rcases ha₁_2 with rfl | rfl <;> rcases hb₁_2 with h | h
            · exact absurd h.symm hab_ne
            · rw [h]
            · rw [h, Sym2.eq_swap]
            · exact absurd h.symm hab_ne
          have hsym_eq : s(f u₁, f v₁) = s(f u₂, f v₂) := hsym1.symm.trans hsym2
          rw [Sym2.eq_iff] at hsym_eq
          rcases hsym_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hne (by rw [hf_inj h1, hf_inj h2])
          · exact hne (by rw [hf_inj h1, hf_inj h2, Sym2.eq_swap])
        obtain ⟨hz_1, hz_2⟩ := hQ_disj hab₁ hab₂ hedge_ne z hz₁_Q hz₂_Q
        have hw : ∃ w : W, z = g w ∧ w ∈ (P h₁).support ∧ w ∈ (P h₂).support := by
          rcases hz_1 with rfl | rfl
          · refine ⟨a₁, rfl, (P h₁).fst_mem_support_of_mem_edges he₁, ?_⟩
            rcases hz_2 with h | h
            · exact hg_inj h ▸ (P h₂).fst_mem_support_of_mem_edges he₂
            · exact hg_inj h ▸ (P h₂).snd_mem_support_of_mem_edges he₂
          · refine ⟨b₁, rfl, (P h₁).snd_mem_support_of_mem_edges he₁, ?_⟩
            rcases hz_2 with h | h
            · exact hg_inj h ▸ (P h₂).fst_mem_support_of_mem_edges he₂
            · exact hg_inj h ▸ (P h₂).snd_mem_support_of_mem_edges he₂
        rcases hw with ⟨w, rfl, hw₁, hw₂⟩
        obtain ⟨hw_end₁, hw_end₂⟩ := hP_disj h₁ h₂ hne w hw₁ hw₂
        exact ⟨hw_end₁.imp (congrArg g) (congrArg g), hw_end₂.imp (congrArg g) (congrArg g)⟩

/-- Transitivity of `SimpleGraph.IsOddPathTopologicalMinor`. -/
@[trans]
theorem IsOddPathTopologicalMinor.trans {F : SimpleGraph U} {H : SimpleGraph W}
    {G : SimpleGraph V} (hFH : IsOddPathTopologicalMinor F H)
    (hHG : IsOddPathTopologicalMinor H G) : IsOddPathTopologicalMinor F G :=
  let ⟨f, hf⟩ := hFH
  let ⟨g, hg⟩ := hHG
  ⟨g ∘ f, hf.comp hg⟩

/-- Graph isomorphism invariance of `SimpleGraph.IsOddPathTopologicalMinor` in the left argument. -/
theorem Iso.isOddPathTopologicalMinor_congr_left {H₁ : SimpleGraph U} {H₂ : SimpleGraph W}
    {G : SimpleGraph V} (e : H₁ ≃g H₂) :
    IsOddPathTopologicalMinor H₁ G ↔ IsOddPathTopologicalMinor H₂ G :=
  ⟨e.symm.toCopy.isOddPathTopologicalMinor.trans, e.toCopy.isOddPathTopologicalMinor.trans⟩

/-- Graph isomorphism invariance of `SimpleGraph.IsOddPathTopologicalMinor` in the right
argument. -/
theorem Iso.isOddPathTopologicalMinor_congr_right {H : SimpleGraph U} {G₁ : SimpleGraph W}
    {G₂ : SimpleGraph V} (e : G₁ ≃g G₂) :
    IsOddPathTopologicalMinor H G₁ ↔ IsOddPathTopologicalMinor H G₂ :=
  ⟨fun h ↦ h.trans e.toCopy.isOddPathTopologicalMinor,
    fun h ↦ h.trans e.symm.toCopy.isOddPathTopologicalMinor⟩

private def pathAltColor [DecidableEq V] {G : SimpleGraph V} :
    ∀ {x y : V}, G.Walk x y → Bool → V → Bool
  | _, _, .nil, b, _ => b
  | a, _, .cons _ q, b, z => if z = a then b else pathAltColor q (!b) z

private lemma pathAltColor_start [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (q : G.Walk x y) (b : Bool) : pathAltColor q b x = b := by
  cases q <;> simp [pathAltColor]

private lemma pathAltColor_penultimate [DecidableEq V] {G : SimpleGraph V} :
    ∀ {x y : V} (q : G.Walk x y) (b : Bool),
      ¬ q.Nil → q.IsPath →
      pathAltColor q b q.penultimate = if Even (q.length - 1) then b else !b
  | _, _, .nil, _, hnot, _ => False.elim (hnot .nil)
  | x, _, .cons hadj q, b, _, hq => by
    cases q with
    | nil =>
      simp [pathAltColor, Walk.penultimate]
    | @cons m y' _ hadj₂ r =>
      have hq_not : ¬ (Walk.cons hadj₂ r).Nil := by intro h; cases h
      rw [Walk.cons_isPath_iff] at hq
      rcases hq with ⟨hq_path, hx_not_mem⟩
      have hpen_mem : (Walk.cons hadj₂ r).penultimate ∈ (Walk.cons hadj₂ r).support :=
        List.mem_of_mem_dropLast (Walk.penultimate_mem_dropLast_support hq_not)
      have hpen_ne : (Walk.cons hadj₂ r).penultimate ≠ x := fun heq ↦
        hx_not_mem (heq ▸ hpen_mem)
      have hpen_eq : (Walk.cons hadj (Walk.cons hadj₂ r)).penultimate =
          (Walk.cons hadj₂ r).penultimate := rfl
      rw [hpen_eq, pathAltColor, ite_eq_right_iff.mpr (fun heq ↦ False.elim (hpen_ne heq)),
        pathAltColor_penultimate _ (!b) hq_not hq_path]
      have hlen : (Walk.cons hadj (Walk.cons hadj₂ r)).length - 1 =
          ((Walk.cons hadj₂ r).length - 1) + 1 := by
        simp only [Walk.length_cons]
        omega
      simp only [hlen, Nat.even_add_one]
      split_ifs <;> simp_all

private lemma reachable_cutSubgraph_dropLast_of_isPath [DecidableEq V] {G : SimpleGraph V}
    {S : Set V} {c : V → Bool} :
    ∀ {x y : V} (q : G.Walk x y) (b : Bool),
      ¬ q.Nil → q.IsPath → (hxS : x ∈ S) →
      (hsub : ∀ z ∈ q.support.dropLast, z ∈ S) →
      (∀ z ∈ q.support.dropLast, c z = pathAltColor q b z) →
      ∀ z (hz : z ∈ q.support.dropLast),
        ((G.cutSubgraph c).induce S).Reachable ⟨x, hxS⟩ ⟨z, hsub z hz⟩
  | _, _, .nil, _, hnot, _, _, _, _, _, _ => False.elim (hnot .nil)
  | x, _, .cons (v := m) hadj q, b, _, hq, hxS, hsub, hcol, z, hz => by
    cases q with
    | nil =>
      have hzx : z = x := by simpa using hz
      subst hzx
      exact .refl _
    | @cons _ y' _ hadj₂ r =>
      have hq_not : ¬ (Walk.cons hadj₂ r).Nil := by intro h; cases h
      rw [Walk.cons_isPath_iff] at hq
      rcases hq with ⟨hq_path, hx_not_mem⟩
      have hsub_q : ∀ w ∈ (Walk.cons hadj₂ r).support.dropLast, w ∈ S := fun w hw ↦
        hsub w (by
          rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil _)]
          exact List.mem_cons_of_mem _ hw)
      have hcol_q : ∀ w ∈ (Walk.cons hadj₂ r).support.dropLast,
          c w = pathAltColor (Walk.cons hadj₂ r) (!b) w := by
        intro w hw
        have hw_ne : w ≠ x := fun heq ↦
          hx_not_mem (heq ▸ List.mem_of_mem_dropLast hw)
        have hw_dl : w ∈ (Walk.cons hadj (Walk.cons hadj₂ r)).support.dropLast := by
          rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil _)]
          exact List.mem_cons_of_mem _ hw
        have hcw := hcol w hw_dl
        rw [pathAltColor, ite_eq_right_iff.mpr (fun heq ↦ False.elim (hw_ne heq))] at hcw
        exact hcw
      have hm_dl_q : m ∈ (Walk.cons hadj₂ r).support.dropLast := by
        simp [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil r)]
      have hx_dl : x ∈ (Walk.cons hadj (Walk.cons hadj₂ r)).support.dropLast := by
        simp [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil _)]
      have hcx : c x = b := by
        simpa [pathAltColor_start] using hcol x hx_dl
      have hcm : c m = !b := by
        simpa [pathAltColor_start] using hcol_q m hm_dl_q
      have hxm_cut : ((G.cutSubgraph c).induce S).Adj
          ⟨x, hxS⟩ ⟨m, hsub_q m hm_dl_q⟩ := by
        refine ⟨hadj, ?_⟩
        change c x ≠ c m
        rw [hcx, hcm]
        cases b <;> decide
      rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil _),
        List.mem_cons] at hz
      rcases hz with rfl | hz_q
      · exact .refl _
      · exact hxm_cut.reachable.trans
          (reachable_cutSubgraph_dropLast_of_isPath (Walk.cons hadj₂ r) (!b) hq_not hq_path
            (hsub_q m hm_dl_q) hsub_q hcol_q z hz_q)

/-- **Key Odd-Path Topological Minor Theorem**: every odd-path topological minor model of `H` in
`G` induces an odd minor model of `H` in `G`. -/
theorem IsOddPathTopologicalMinorModel.isOddMinorModel {H : SimpleGraph W} {G : SimpleGraph V}
    {f : W → V} (hf : IsOddPathTopologicalMinorModel H G f) :
    ∃ (B : W → Set V) (c : V → Bool), IsOddMinorModel H G B c := by
  classical
  rcases hf with ⟨hf_inj, P, hP_symm, hP_path, hP_odd, hP_avoid, hP_disj⟩
  let B : W → Set V := fun w ↦
    {x : V | x = f w ∨
      ∃ (v : W) (h : H.Adj w v), (Quot.out s(w, v)).1 = w ∧ x ∈ (P h).support.dropLast}
  let c : V → Bool := fun z ↦
    if h : ∃ (u v : W) (huv : H.Adj u v),
        (Quot.out s(u, v)).1 = u ∧ z ∈ (P huv).support.dropLast ∧ z ≠ f u
    then pathAltColor (P h.choose_spec.choose_spec.choose) true z
    else true
  have hfw_mem : ∀ w : W, f w ∈ B w := fun w ↦ Or.inl rfl
  have hc_fw : ∀ w : W, c (f w) = true := by
    intro w
    have hno : ¬ ∃ (u v : W) (huv : H.Adj u v),
        (Quot.out s(u, v)).1 = u ∧ f w ∈ (P huv).support.dropLast ∧ f w ≠ f u := by
      rintro ⟨u, v, huv, _, hz_dl, hne⟩
      obtain ⟨hz_supp, hz_ne_fv⟩ := mem_dropLast_support_of_isPath (hP_path huv) hz_dl
      rcases hP_avoid huv w hz_supp with rfl | rfl
      · exact hne rfl
      · exact hz_ne_fv rfl
    simp only [c, hno, ↓reduceDIte]
  have hc_path : ∀ {u v : W} (h : H.Adj u v), (Quot.out s(u, v)).1 = u →
      ∀ z ∈ (P h).support.dropLast, c z = pathAltColor (P h) true z := by
    intro u v h hout z hz_dl
    by_cases hzu : z = f u
    · subst hzu
      rw [hc_fw u, pathAltColor_start]
    · have hex : ∃ (u' v' : W) (huv' : H.Adj u' v'),
          (Quot.out s(u', v')).1 = u' ∧ z ∈ (P huv').support.dropLast ∧ z ≠ f u' :=
        ⟨u, v, h, hout, hz_dl, hzu⟩
      simp only [c, hex, ↓reduceDIte]
      let u' := hex.choose
      let v' := hex.choose_spec.choose
      let h' := hex.choose_spec.choose_spec.choose
      have hout' : (Quot.out s(u', v')).1 = u' := hex.choose_spec.choose_spec.choose_spec.1
      have hz_dl' : z ∈ (P h').support.dropLast := hex.choose_spec.choose_spec.choose_spec.2.1
      have hzu' : z ≠ f u' := hex.choose_spec.choose_spec.choose_spec.2.2
      have hedge_eq : s(u', v') = s(u, v) := by
        by_contra hne_e
        obtain ⟨hz_supp, hz_ne_fv⟩ := mem_dropLast_support_of_isPath (hP_path h) hz_dl
        obtain ⟨hz_supp', _⟩ := mem_dropLast_support_of_isPath (hP_path h') hz_dl'
        obtain ⟨_, hz_end⟩ := hP_disj h' h hne_e z hz_supp' hz_supp
        rcases hz_end with hzu_eq | hzv_eq
        · exact hzu hzu_eq
        · exact hz_ne_fv hzv_eq
      have hu_eq : u' = u := by
        rw [← hout', ← hout, hedge_eq]
      subst hu_eq
      have hv_eq : v' = v := by
        rcases Sym2.eq_iff.mp hedge_eq with ⟨_, hv⟩ | ⟨huv', _⟩
        · exact hv
        · exact absurd huv' h.ne
      subst hv_eq
      rfl
  refine ⟨B, c, fun w ↦ ⟨f w, hfw_mem w⟩, fun w ↦ ?_, fun w₁ w₂ hne ↦ ?_, fun u v huv ↦ ?_⟩
  · rw [connected_iff]
    have hreach_base : ∀ x (hx : x ∈ B w),
        ((G.cutSubgraph c).induce (B w)).Reachable ⟨f w, hfw_mem w⟩ ⟨x, hx⟩ := by
      intro x hx
      rcases hx with rfl | ⟨v, h, hout, hx_dl⟩
      · exact .refl _
      · have hnot_nil : ¬ (P h).Nil := fun hnil ↦ hf_inj.ne h.ne hnil.eq
        have hsub : ∀ y ∈ (P h).support.dropLast, y ∈ B w :=
          fun y hy ↦ Or.inr ⟨v, h, hout, hy⟩
        exact reachable_cutSubgraph_dropLast_of_isPath (P h) true hnot_nil (hP_path h)
          (hfw_mem w) hsub (hc_path h hout) x hx_dl
    refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ (hreach_base x hx).symm.trans (hreach_base y hy),
      ⟨⟨f w, hfw_mem w⟩⟩⟩
  · dsimp only
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    rcases hz₁ with rfl | ⟨v₁, h₁, hout₁, hz₁_dl⟩
    · rcases hz₂ with heq | ⟨v₂, h₂, _, hz₂_dl⟩
      · exact hne (hf_inj heq)
      · obtain ⟨hz_supp, hz_ne_fv₂⟩ := mem_dropLast_support_of_isPath (hP_path h₂) hz₂_dl
        rcases hP_avoid h₂ w₁ hz_supp with rfl | rfl
        · exact hne rfl
        · exact hz_ne_fv₂ rfl
    · rcases hz₂ with rfl | ⟨v₂, h₂, hout₂, hz₂_dl⟩
      · obtain ⟨hz_supp, hz_ne_fv₁⟩ := mem_dropLast_support_of_isPath (hP_path h₁) hz₁_dl
        rcases hP_avoid h₁ w₂ hz_supp with rfl | rfl
        · exact hne rfl
        · exact hz_ne_fv₁ rfl
      · obtain ⟨hz₁_supp, hz_ne_fv₁⟩ := mem_dropLast_support_of_isPath (hP_path h₁) hz₁_dl
        obtain ⟨hz₂_supp, hz_ne_fv₂⟩ := mem_dropLast_support_of_isPath (hP_path h₂) hz₂_dl
        have hedge_ne : s(w₁, v₁) ≠ s(w₂, v₂) := fun heq ↦
          hne (by rw [← hout₁, ← hout₂, heq])
        obtain ⟨hz_end₁, hz_end₂⟩ := hP_disj h₁ h₂ hedge_ne z hz₁_supp hz₂_supp
        exact hne (hf_inj ((hz_end₁.resolve_right hz_ne_fv₁).symm.trans
          (hz_end₂.resolve_right hz_ne_fv₂)))
  · have hmem_out : (Quot.out s(u, v)).1 ∈ s(u, v) := Sym2.out_fst_mem s(u, v)
    rw [Sym2.mem_iff] at hmem_out
    rcases hmem_out with hout_u | hout_v
    · have hnot_nil : ¬ (P huv).Nil := fun hnil ↦ hf_inj.ne huv.ne hnil.eq
      have hpen_dl : (P huv).penultimate ∈ (P huv).support.dropLast :=
        Walk.penultimate_mem_dropLast_support hnot_nil
      have hc_pen : c (P huv).penultimate = true := by
        rw [hc_path huv hout_u _ hpen_dl, pathAltColor_penultimate (P huv) true hnot_nil
          (hP_path huv)]
        obtain ⟨k, hk⟩ := hP_odd huv
        have heven : Even ((P huv).length - 1) := by
          rw [hk, Nat.add_sub_cancel]
          exact ⟨k, by omega⟩
        simp [heven]
      exact ⟨(P huv).penultimate, Or.inr ⟨v, huv, hout_u, hpen_dl⟩, f v, hfw_mem v,
        Walk.adj_penultimate hnot_nil, hc_pen.trans (hc_fw v).symm⟩
    · have hout_v' : (Quot.out s(v, u)).1 = v := by
        rw [Sym2.eq_swap]
        exact hout_v
      have hnot_nil : ¬ (P huv.symm).Nil := fun hnil ↦ hf_inj.ne huv.symm.ne hnil.eq
      have hpen_dl : (P huv.symm).penultimate ∈ (P huv.symm).support.dropLast :=
        Walk.penultimate_mem_dropLast_support hnot_nil
      have hc_pen : c (P huv.symm).penultimate = true := by
        rw [hc_path huv.symm hout_v' _ hpen_dl, pathAltColor_penultimate (P huv.symm) true hnot_nil
          (hP_path huv.symm)]
        obtain ⟨k, hk⟩ := hP_odd huv.symm
        have heven : Even ((P huv.symm).length - 1) := by
          rw [hk, Nat.add_sub_cancel]
          exact ⟨k, by omega⟩
        simp [heven]
      exact ⟨f u, hfw_mem u, (P huv.symm).penultimate, Or.inr ⟨u, huv.symm, hout_v', hpen_dl⟩,
        (Walk.adj_penultimate hnot_nil).symm, (hc_fw u).trans hc_pen.symm⟩

/-- Every odd-path topological minor of `G` is an odd minor of `G`. -/
theorem IsOddPathTopologicalMinor.isOddMinor {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsOddPathTopologicalMinor H G) : IsOddMinor H G :=
  let ⟨_, hf⟩ := h
  hf.isOddMinorModel

/-- An odd-path topological minor of `G` is an odd minor of `G`. -/
theorem IsOddMinor.of_isOddPathTopologicalMinor {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsOddPathTopologicalMinor H G) : IsOddMinor H G :=
  h.isOddMinor

end OddPathTopologicalMinor

/-! ### 4. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: `cycleGraph 3` is an odd-path topological minor of `cycleGraph 5` (edges
`(0, 1)` and `(1, 2)` map to paths of length `1`, and `(0, 2)` maps to `0 - 4 - 3 - 2` of length
`3`). -/
theorem isOddPathTopologicalMinor_cycleGraph_three_five :
    IsOddPathTopologicalMinor (cycleGraph 3) (cycleGraph 5) := by
  let f : Fin 3 → Fin 5 := fun i ↦ Fin.castLE (by decide) i
  have hf : Function.Injective f := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | rfl | cases hab
  have h01 : (cycleGraph 5).Adj 0 1 := by decide
  have h12 : (cycleGraph 5).Adj 1 2 := by decide
  have h04 : (cycleGraph 5).Adj 0 4 := by decide
  have h43 : (cycleGraph 5).Adj 4 3 := by decide
  have h32 : (cycleGraph 5).Adj 3 2 := by decide
  let P02 : (cycleGraph 5).Walk 0 2 := Walk.cons h04 (Walk.cons h43 (Walk.cons h32 .nil))
  let P : ∀ ⦃u v : Fin 3⦄, (cycleGraph 3).Adj u v → (cycleGraph 5).Walk (f u) (f v) :=
    fun u v hadj ↦
      match u, v with
      | ⟨0, _⟩, ⟨1, _⟩ => Walk.cons h01 .nil
      | ⟨0, _⟩, ⟨2, _⟩ => P02
      | ⟨1, _⟩, ⟨0, _⟩ => Walk.cons h01.symm .nil
      | ⟨1, _⟩, ⟨2, _⟩ => Walk.cons h12 .nil
      | ⟨2, _⟩, ⟨0, _⟩ => P02.reverse
      | ⟨2, _⟩, ⟨1, _⟩ => Walk.cons h12.symm .nil
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => absurd rfl hadj.ne
      | ⟨_ + 3, hu⟩, _ => absurd hu (by omega)
      | _, ⟨_ + 3, hv⟩ => absurd hv (by omega)
  have hP02_path : P02.IsPath := by
    refine Walk.IsPath.mk' ?_
    simp only [P02, Walk.support_cons, Walk.support_nil]
    decide
  have hP02_supp : ∀ z : Fin 5, z ∈ P02.support →
      z = 0 ∨ z = 4 ∨ z = 3 ∨ z = 2 := by
    intro z hz
    simp only [P02, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    tauto
  have hsupp_sub : ∀ ⦃u v : Fin 3⦄ (h : (cycleGraph 3).Adj u v) (z : Fin 5),
      z ∈ (P h).support →
      z = f u ∨ z = f v ∨ (s(u, v) = s(0, 2) ∧ (z = 3 ∨ z = 4)) := by
    intro u v hadj z hz
    fin_cases u <;> fin_cases v
    · exact absurd rfl hadj.ne
    · simp only [P, f, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      tauto
    · have hz' : z ∈ P02.support := hz
      rcases hP02_supp z hz' with rfl | rfl | rfl | rfl <;> simp [f]
    · simp only [P, f, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      tauto
    · exact absurd rfl hadj.ne
    · simp only [P, f, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      tauto
    · have hz' : z ∈ P02.reverse.support := hz
      rw [Walk.support_reverse, List.mem_reverse] at hz'
      rcases hP02_supp z hz' with rfl | rfl | rfl | rfl <;>
        simp [f, Sym2.eq_swap]
    · simp only [P, f, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      tauto
    · exact absurd rfl hadj.ne
  have hf_lt : ∀ w : Fin 3, (f w).1 < 3 := fun w ↦ w.2
  refine ⟨f, IsOddPathTopologicalMinorModel.of_unsymmetrized hf P ?_ ?_ ?_ ?_⟩
  · intro u v hadj
    fin_cases u <;> fin_cases v
    · exact absurd rfl hadj.ne
    · exact h01.isPath_toWalk
    · exact hP02_path
    · exact h01.symm.isPath_toWalk
    · exact absurd rfl hadj.ne
    · exact h12.isPath_toWalk
    · exact hP02_path.reverse
    · exact h12.symm.isPath_toWalk
    · exact absurd rfl hadj.ne
  · intro u v hadj
    fin_cases u <;> fin_cases v
    · exact absurd rfl hadj.ne
    · change Odd 1; decide
    · change Odd 3; decide
    · change Odd 1; decide
    · exact absurd rfl hadj.ne
    · change Odd 1; decide
    · change Odd 3; decide
    · change Odd 1; decide
    · exact absurd rfl hadj.ne
  · intro u v hadj w hw
    rcases hsupp_sub hadj (f w) hw with h1 | h2 | ⟨_, h3 | h4⟩
    · exact Or.inl (hf h1)
    · exact Or.inr (hf h2)
    · exact absurd (congrArg Fin.val h3) (by have := hf_lt w; omega)
    · exact absurd (congrArg Fin.val h4) (by have := hf_lt w; omega)
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne z hz₁ hz₂
    rcases hsupp_sub h₁ z hz₁ with rfl | rfl | ⟨hs1, h1int⟩
    · rcases hsupp_sub h₂ (f u₁) hz₂ with h2a | h2b | ⟨_, h2 | h2⟩
      · exact ⟨Or.inl rfl, Or.inl h2a⟩
      · exact ⟨Or.inl rfl, Or.inr h2b⟩
      · exact absurd (congrArg Fin.val h2) (by have := hf_lt u₁; omega)
      · exact absurd (congrArg Fin.val h2) (by have := hf_lt u₁; omega)
    · rcases hsupp_sub h₂ (f v₁) hz₂ with h2a | h2b | ⟨_, h2 | h2⟩
      · exact ⟨Or.inr rfl, Or.inl h2a⟩
      · exact ⟨Or.inr rfl, Or.inr h2b⟩
      · exact absurd (congrArg Fin.val h2) (by have := hf_lt v₁; omega)
      · exact absurd (congrArg Fin.val h2) (by have := hf_lt v₁; omega)
    · rcases hsupp_sub h₂ z hz₂ with rfl | rfl | ⟨hs2, _⟩
      · rcases h1int with h1 | h1 <;>
          exact absurd (congrArg Fin.val h1) (by have := hf_lt u₂; omega)
      · rcases h1int with h1 | h1 <;>
          exact absurd (congrArg Fin.val h1) (by have := hf_lt v₂; omega)
      · exact absurd (hs1.trans hs2.symm) hne

/-- Negative witness: `cycleGraph 3` is not an odd-path topological minor of the bipartite graph
`cycleGraph 4` (even though `cycleGraph 3` is an ordinary minor of `cycleGraph 4`). -/
theorem not_isOddPathTopologicalMinor_cycleGraph_three_four :
    ¬ IsOddPathTopologicalMinor (cycleGraph 3) (cycleGraph 4) := by
  intro h
  have hle : completeGraph (Fin 3) ≤ cycleGraph 3 := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | decide
  have hodd : (cycleGraph 4).HasOddCliqueMinor 3 :=
    h.isOddMinor.of_le_left hle
  exact (IsBipartite.cycleGraph_of_even (by decide)).not_hasOddCliqueMinor_three hodd

/-- Negative witness: `cycleGraph 3` is not an odd-path topological minor of the edgeless graph
`⊥ : SimpleGraph (Fin 3)`. -/
theorem not_isOddPathTopologicalMinor_cycleGraph_three_bot :
    ¬ IsOddPathTopologicalMinor (cycleGraph 3) (⊥ : SimpleGraph (Fin 3)) := by
  intro h
  rcases h with ⟨f, hinj, P, _, _, _, _, _⟩
  have h01 : (cycleGraph 3).Adj 0 1 := by decide
  have hbot : ∀ {a b : Fin 3}, (⊥ : SimpleGraph (Fin 3)).Walk a b → a ≠ b → False := by
    intro a b w
    cases w with
    | nil => exact fun hne ↦ hne rfl
    | cons hadj _ => exact fun _ ↦ hadj
  exact hbot (P h01) (hinj.ne (by decide))

/-- Positive witness: `{(0, 1), (0, 2)}` is a minimal edge-cut set of `cycleGraph 3`. -/
theorem isMinimalEdgeCutSet_cycleGraph_three_singleton :
    (cycleGraph 3).IsMinimalEdgeCutSet ((cycleGraph 3).edgeCutSet {0}) := by
  refine ⟨(cycleGraph 3).isEdgeCutSet_edgeCutSet {0}, ?_, ?_⟩
  · refine ⟨s(0, 1), sym2_mem_edgeCutSet_iff.mpr ⟨by decide, Or.inl ⟨rfl, by decide⟩⟩⟩
  · rintro F' ⟨X, rfl⟩ ⟨e, he⟩ hsub
    have h12_not : s((1 : Fin 3), 2) ∉ (cycleGraph 3).edgeCutSet X := by
      intro hmem
      have hmem' := hsub hmem
      simp only [sym2_mem_edgeCutSet_iff, Set.mem_singleton_iff] at hmem'
      rcases hmem' with ⟨_, (⟨h, _⟩ | ⟨h, _⟩)⟩ <;> exact absurd h (by decide)
    have h12_iff : (1 : Fin 3) ∈ X ↔ (2 : Fin 3) ∈ X := by
      by_contra hne
      apply h12_not
      refine sym2_mem_edgeCutSet_iff.mpr ⟨by decide, ?_⟩
      tauto
    have h0_ne_1 : ((0 : Fin 3) ∈ X) ↔ (1 : Fin 3) ∉ X := by
      rcases e with ⟨u, v⟩
      have he_sub := hsub he
      simp only [sym2_mem_edgeCutSet_iff, Set.mem_singleton_iff] at he he_sub
      rcases he with ⟨huv, hsep⟩
      fin_cases u <;> fin_cases v
      · exact absurd rfl huv.ne
      · tauto
      · tauto
      · tauto
      · exact absurd rfl huv.ne
      · tauto
      · tauto
      · tauto
      · exact absurd rfl huv.ne
    ext e'
    rcases e' with ⟨u, v⟩
    simp only [sym2_mem_edgeCutSet_iff, Set.mem_singleton_iff]
    by_cases h0X : (0 : Fin 3) ∈ X <;>
      fin_cases u <;> fin_cases v <;> simp_all

/-- Positive witness: `cycleGraph 3` is an odd minor of the subdivision of its edge-cut set
`(cycleGraph 3).edgeCutSet {0}`. -/
theorem isOddMinor_evenlySubdivideSet_cycleGraph_three :
    IsOddMinor (cycleGraph 3) ((cycleGraph 3).evenlySubdivideSet ((cycleGraph 3).edgeCutSet {0})) :=
  isOddMinor_evenlySubdivideSet (cycleGraph 3) {0}

end Witnesses

end SimpleGraph
