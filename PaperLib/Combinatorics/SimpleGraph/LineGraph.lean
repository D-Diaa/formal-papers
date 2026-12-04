module

public import PaperLib.Combinatorics.SimpleGraph.LineGraph.Krausz
public import PaperLib.Combinatorics.SimpleGraph.Chordal.LineGraphTree
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Line Graphs: Disjoint Unions, Paths, and Large Cliques

Structural decomposition theorems for `PaperLib.SimpleGraph.IsLineGraph` on canonical
`SimpleGraph` carriers: commuting isomorphisms with indexed disjoint unions and finite path graphs,
and the `incidentEdgeSet` characterization of cliques (and inclusion-maximal cliques) of
cardinality at least `4` in line graphs.

## Main declarations

- **Disjoint unions & paths**: `SimpleGraph.lineGraphDisjointUnionIso`,
  `SimpleGraph.isLineGraph_disjointUnion`, `SimpleGraph.lineGraphPathGraphSuccIso`,
  `SimpleGraph.isLineGraph_pathGraph`.
- **Large cliques in line graphs**:
  `SimpleGraph.IsClique.subset_incidentEdgeSet_of_four_le_encard`,
  `SimpleGraph.IsClique.subset_incidentEdgeSet_of_four_le_card`,
  `SimpleGraph.exists_eq_incidentEdgeSet_of_maximal_isClique`,
  `SimpleGraph.exists_eq_incidentEdgeSet_of_maximal_isClique_finset`.
-/

public section

namespace SimpleGraph

/-! ### 1. Disjoint Unions and Paths -/

section LineGraphFamilies

/-- The line graph of an indexed disjoint union `disjointUnion H` is isomorphic to the indexed
disjoint union of the component line graphs `disjointUnion (fun i ↦ (H i).lineGraph)`. -/
@[expose]
def lineGraphDisjointUnionIso {ι : Type*} {W : ι → Type*} (H : ∀ i, SimpleGraph (W i)) :
    (disjointUnion H).lineGraph ≃g disjointUnion (fun i ↦ (H i).lineGraph) where
  toFun := fun ⟨e, he⟩ ↦
    let f : ∀ x y : Σ i, W i, (disjointUnion H).Adj x y → Σ i, (H i).edgeSet :=
      fun x y h ↦ ⟨x.1, ⟨s(x.2, h.1 ▸ y.2), h.2⟩⟩
    have hsym : ∀ x y (h : (disjointUnion H).Adj x y), f x y h = f y x h.symm := by
      rintro ⟨i, u⟩ ⟨j, v⟩ h
      obtain rfl : i = j := h.1
      simp [f, Sym2.eq_swap]
    e.fromRelNdrec (sym := (disjointUnion H).symm) he f hsym
  invFun := fun ⟨i, ⟨e, he⟩⟩ ↦
    e.fromRelNdrec (sym := (H i).symm) he
      (fun u v hadj ↦ ⟨s(⟨i, u⟩, ⟨i, v⟩), ⟨rfl, hadj⟩⟩)
      (fun u v _ ↦ by simp only [Sym2.eq_swap])
  left_inv := by
    rintro ⟨⟨⟨i, u⟩, ⟨j, v⟩⟩, hadj⟩
    obtain rfl : i = j := hadj.1
    rfl
  right_inv := by
    rintro ⟨i, ⟨⟨u, v⟩, hadj⟩⟩
    rfl
  map_rel_iff' := by
    rintro ⟨⟨⟨i₁, u₁⟩, ⟨j₁, v₁⟩⟩, h₁⟩ ⟨⟨⟨i₂, u₂⟩, ⟨j₂, v₂⟩⟩, h₂⟩
    obtain rfl : i₁ = j₁ := h₁.1
    obtain rfl : i₂ = j₂ := h₂.1
    change (disjointUnion (fun i ↦ (H i).lineGraph)).Adj
      ⟨i₁, ⟨s(u₁, v₁), h₁.2⟩⟩ ⟨i₂, ⟨s(u₂, v₂), h₂.2⟩⟩ ↔
      (disjointUnion H).lineGraph.Adj
        ⟨s(⟨i₁, u₁⟩, ⟨i₁, v₁⟩), h₁⟩ ⟨s(⟨i₂, u₂⟩, ⟨i₂, v₂⟩), h₂⟩
    rw [disjointUnion_adj, lineGraph_adj_iff_exists]
    dsimp only
    by_cases hij : i₁ = i₂
    · subst hij
      have hex : (∃ h : i₁ = i₁, (H i₁).lineGraph.Adj
          ⟨s(u₁, v₁), h₁.2⟩ (h ▸ ⟨s(u₂, v₂), h₂.2⟩)) ↔
          (H i₁).lineGraph.Adj ⟨s(u₁, v₁), h₁.2⟩ ⟨s(u₂, v₂), h₂.2⟩ :=
        ⟨fun ⟨h, hadj⟩ ↦ by cases h; exact hadj, fun hadj ↦ ⟨rfl, hadj⟩⟩
      rw [hex, lineGraph_adj_iff_exists]
      simp only [ne_eq, Subtype.ext_iff]
      have hpair : s(Sigma.mk i₁ u₁, Sigma.mk i₁ v₁) = s(Sigma.mk i₁ u₂, Sigma.mk i₁ v₂) ↔
          s(u₁, v₁) = s(u₂, v₂) := by
        simp only [Sym2.eq_iff, Sigma.mk.inj_iff, heq_eq_eq, true_and]
      have hvert : (∃ w : Σ i, W i,
          w ∈ s(Sigma.mk i₁ u₁, Sigma.mk i₁ v₁) ∧ w ∈ s(Sigma.mk i₁ u₂, Sigma.mk i₁ v₂)) ↔
          (∃ w : W i₁, w ∈ s(u₁, v₁) ∧ w ∈ s(u₂, v₂)) := by
        constructor
        · rintro ⟨kw, hk1, hk2⟩
          rw [Sym2.mem_iff] at hk1 hk2
          rcases hk1 with rfl | rfl
          · refine ⟨u₁, by simp, ?_⟩
            rcases hk2 with h | h <;> simp [eq_of_heq (Sigma.mk.inj h).2]
          · refine ⟨v₁, by simp, ?_⟩
            rcases hk2 with h | h <;> simp [eq_of_heq (Sigma.mk.inj h).2]
        · rintro ⟨w, hw1, hw2⟩
          exact ⟨Sigma.mk i₁ w, by simpa using hw1, by simpa using hw2⟩
      rw [hpair, hvert]
    · simp only [hij, IsEmpty.exists_iff, false_iff, not_and]
      rintro _ ⟨⟨k, w⟩, hk1, hk2⟩
      simp only [Sym2.mem_iff, Sigma.mk.inj_iff] at hk1 hk2
      rcases hk1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hk2 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact hij h

@[simp]
theorem lineGraphDisjointUnionIso_apply {ι : Type*} {W : ι → Type*}
    (H : ∀ i, SimpleGraph (W i)) (i : ι) (u v : W i) (h : (H i).Adj u v) :
    lineGraphDisjointUnionIso H ⟨s(⟨i, u⟩, ⟨i, v⟩), ⟨rfl, h⟩⟩ = ⟨i, ⟨s(u, v), h⟩⟩ := rfl

@[simp]
theorem lineGraphDisjointUnionIso_symm_apply {ι : Type*} {W : ι → Type*}
    (H : ∀ i, SimpleGraph (W i)) (i : ι) (u v : W i) (h : (H i).Adj u v) :
    (lineGraphDisjointUnionIso H).symm ⟨i, ⟨s(u, v), h⟩⟩ = ⟨s(⟨i, u⟩, ⟨i, v⟩), ⟨rfl, h⟩⟩ := rfl

/-- The indexed disjoint union of line graphs is a line graph. -/
theorem isLineGraph_disjointUnion {ι : Type*} {W : ι → Type*} {G : ∀ i, SimpleGraph (W i)}
    (hG : ∀ i, PaperLib.SimpleGraph.IsLineGraph (G i)) :
    PaperLib.SimpleGraph.IsLineGraph (disjointUnion G) := by
  choose U H hiso using hG
  let iso1 : disjointUnion G ≃g disjointUnion (fun i ↦ (H i).lineGraph) :=
    { toEquiv := Equiv.sigmaCongrRight fun i ↦ (hiso i).some.toEquiv
      map_rel_iff' := by
        rintro ⟨i, u⟩ ⟨j, v⟩
        by_cases hij : i = j
        · subst hij
          simp [(hiso i).some.map_rel_iff]
        · simp [disjointUnion_adj, hij] }
  exact PaperLib.SimpleGraph.isLineGraph_of_iso_lineGraph
    (iso1.trans (lineGraphDisjointUnionIso H).symm)

/-- The line graph of `pathGraph (m + 1)` is isomorphic to `pathGraph m`. -/
@[expose]
def lineGraphPathGraphSuccIso (m : ℕ) : (pathGraph (m + 1)).lineGraph ≃g pathGraph m where
  toFun := fun ⟨e, he⟩ ↦
    e.fromRelNdrec (sym := (pathGraph (m + 1)).symm) he
      (fun u v h ↦ ⟨min u.1 v.1, by rw [pathGraph_adj] at h; omega⟩)
      (fun u v _ ↦ by simp only [Nat.min_comm])
  invFun j := ⟨s(⟨j.1, by omega⟩, ⟨j.1 + 1, by omega⟩), by simp [pathGraph_adj]⟩
  left_inv := by
    rintro ⟨⟨u, v⟩, hadj⟩
    have hadj' : (pathGraph (m + 1)).Adj u v := hadj
    rw [pathGraph_adj] at hadj'
    ext1
    change s(⟨min u.1 v.1, _⟩, ⟨min u.1 v.1 + 1, _⟩) = s(u, v)
    rw [Sym2.eq_iff]
    rcases hadj' with h | h
    · have hm : min u.1 v.1 = u.1 := Nat.min_eq_left (by omega)
      exact Or.inl ⟨Fin.ext (by simp [hm]), Fin.ext (by simp [hm, h])⟩
    · have hm : min u.1 v.1 = v.1 := Nat.min_eq_right (by omega)
      exact Or.inr ⟨Fin.ext (by simp [hm]), Fin.ext (by simp [hm, h])⟩
  right_inv j := by
    ext
    change min j.1 (j.1 + 1) = j.1
    omega
  map_rel_iff' := by
    rintro ⟨⟨u₁, v₁⟩, h₁⟩ ⟨⟨u₂, v₂⟩, h₂⟩
    have h₁₀ : s(u₁, v₁) ∈ (pathGraph (m + 1)).edgeSet := h₁
    have h₂₀ : s(u₂, v₂) ∈ (pathGraph (m + 1)).edgeSet := h₂
    change (pathGraph (m + 1)).Adj u₁ v₁ at h₁
    change (pathGraph (m + 1)).Adj u₂ v₂ at h₂
    rw [pathGraph_adj] at h₁ h₂
    have hu₁ := u₁.2
    have hv₁ := v₁.2
    have hu₂ := u₂.2
    have hv₂ := v₂.2
    change (pathGraph m).Adj ⟨min u₁.1 v₁.1, by omega⟩ ⟨min u₂.1 v₂.1, by omega⟩ ↔
      (pathGraph (m + 1)).lineGraph.Adj ⟨s(u₁, v₁), h₁₀⟩ ⟨s(u₂, v₂), h₂₀⟩
    rw [pathGraph_adj, lineGraph_adj_iff_exists]
    dsimp only
    generalize ha₁_eq : min u₁.1 v₁.1 = a₁
    generalize ha₂_eq : min u₂.1 v₂.1 = a₂
    have hs₁ : s(u₁, v₁) = s(⟨a₁, by omega⟩, ⟨a₁ + 1, by omega⟩) := by
      rw [Sym2.eq_iff]
      rcases h₁ with h | h
      · have hm : a₁ = u₁.1 := by omega
        exact Or.inl ⟨Fin.ext (by simp [hm]), Fin.ext (by simp [hm, h])⟩
      · have hm : a₁ = v₁.1 := by omega
        exact Or.inr ⟨Fin.ext (by simp [hm, h]), Fin.ext (by simp [hm])⟩
    have hs₂ : s(u₂, v₂) = s(⟨a₂, by omega⟩, ⟨a₂ + 1, by omega⟩) := by
      rw [Sym2.eq_iff]
      rcases h₂ with h | h
      · have hm : a₂ = u₂.1 := by omega
        exact Or.inl ⟨Fin.ext (by simp [hm]), Fin.ext (by simp [hm, h])⟩
      · have hm : a₂ = v₂.1 := by omega
        exact Or.inr ⟨Fin.ext (by simp [hm, h]), Fin.ext (by simp [hm])⟩
    simp only [ne_eq, Subtype.ext_iff, hs₁, hs₂, Sym2.eq_iff, Fin.ext_iff]
    constructor
    · rintro (h | h)
      · refine ⟨by omega, ⟨⟨a₁ + 1, by omega⟩, by simp, ?_⟩⟩
        rw [Sym2.mem_iff]
        exact Or.inl (Fin.ext h)
      · refine ⟨by omega, ⟨⟨a₁, by omega⟩, by simp, ?_⟩⟩
        rw [Sym2.mem_iff]
        exact Or.inr (Fin.ext h.symm)
    · rintro ⟨hne, ⟨w, hw1, hw2⟩⟩
      rw [Sym2.mem_iff] at hw1 hw2
      have hw1' : w.1 = a₁ ∨ w.1 = a₁ + 1 := by
        rcases hw1 with rfl | rfl <;> simp
      have hw2' : w.1 = a₂ ∨ w.1 = a₂ + 1 := by
        rcases hw2 with rfl | rfl <;> simp
      omega

@[simp]
theorem lineGraphPathGraphSuccIso_apply (m : ℕ) (u v : Fin (m + 1))
    (h : (pathGraph (m + 1)).Adj u v) :
    lineGraphPathGraphSuccIso m ⟨s(u, v), h⟩ =
      ⟨min u.1 v.1, by rw [pathGraph_adj] at h; omega⟩ := rfl

@[simp]
theorem lineGraphPathGraphSuccIso_symm_apply (m : ℕ) (j : Fin m) :
    (lineGraphPathGraphSuccIso m).symm j =
      ⟨s(⟨j.1, by omega⟩, ⟨j.1 + 1, by omega⟩), by simp [pathGraph_adj]⟩ := rfl

/-- Every finite path graph `pathGraph n` is a line graph. -/
theorem isLineGraph_pathGraph (n : ℕ) : PaperLib.SimpleGraph.IsLineGraph (pathGraph n) :=
  PaperLib.SimpleGraph.isLineGraph_of_iso_lineGraph (lineGraphPathGraphSuccIso n).symm

end LineGraphFamilies

/-! ### 2. Cliques of Size at Least Four in Line Graphs -/

section LineGraphCliques

/-- If `M : Set H.edgeSet` is a clique of extended cardinality at least `4` in the line graph
`H.lineGraph`, then there exists a vertex `v : W` incident to every edge in `M`
(`M ⊆ H.incidentEdgeSet v`). -/
theorem IsClique.subset_incidentEdgeSet_of_four_le_encard {W : Type*} {H : SimpleGraph W}
    {M : Set H.edgeSet} (hM : H.lineGraph.IsClique M) (hcard : 4 ≤ M.encard) :
    ∃ v : W, M ⊆ H.incidentEdgeSet v := by
  obtain ⟨v, hv⟩ := PaperLib.SimpleGraph.clique_lineGraph_subset_starEdges_of_four_le hM hcard
  refine ⟨v, fun e he ↦ ?_⟩
  rw [mem_incidentEdgeSet_iff]
  exact PaperLib.SimpleGraph.mem_starEdges_iff.mp (hv he)

/-- `Finset` specialization of `SimpleGraph.IsClique.subset_incidentEdgeSet_of_four_le_encard`. -/
theorem IsClique.subset_incidentEdgeSet_of_four_le_card {W : Type*} {H : SimpleGraph W}
    {M : Finset H.edgeSet} (hM : H.lineGraph.IsClique (M : Set H.edgeSet)) (hcard : 4 ≤ M.card) :
    ∃ v : W, (M : Set H.edgeSet) ⊆ H.incidentEdgeSet v := by
  refine hM.subset_incidentEdgeSet_of_four_le_encard ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast hcard

/-- If `M : Set H.edgeSet` is an inclusion-maximal clique of extended cardinality at least `4` in
`H.lineGraph`, then `M = H.incidentEdgeSet v` for some vertex `v : W`. -/
theorem exists_eq_incidentEdgeSet_of_maximal_isClique {W : Type*} {H : SimpleGraph W}
    {M : Set H.edgeSet} (hM : Maximal H.lineGraph.IsClique M) (hcard : 4 ≤ M.encard) :
    ∃ v : W, M = H.incidentEdgeSet v := by
  obtain ⟨v, hv⟩ := hM.prop.subset_incidentEdgeSet_of_four_le_encard hcard
  exact ⟨v, Set.Subset.antisymm hv (hM.le_of_ge (H.isClique_incidentEdgeSet v) hv)⟩

/-- `Finset` specialization of `SimpleGraph.exists_eq_incidentEdgeSet_of_maximal_isClique`. -/
theorem exists_eq_incidentEdgeSet_of_maximal_isClique_finset {W : Type*} {H : SimpleGraph W}
    {M : Finset H.edgeSet} (hM : Maximal H.lineGraph.IsClique (M : Set H.edgeSet))
    (hcard : 4 ≤ M.card) :
    ∃ v : W, (M : Set H.edgeSet) = H.incidentEdgeSet v := by
  refine exists_eq_incidentEdgeSet_of_maximal_isClique hM ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast hcard

end LineGraphCliques

end SimpleGraph
