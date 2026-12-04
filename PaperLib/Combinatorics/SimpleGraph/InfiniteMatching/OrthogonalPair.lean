/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.InfiniteMatching.CantorBernstein
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.SetTheory.Cardinal.Basic

/-!
# Bipartite Vertex Covers and Orthogonal Matching–Cover Pairs

This module develops matched/unmatched vertex sets, bipartite vertex covers, orthogonal
(complementary-slackness) matching–cover pairs, weak matching–cover duality, orthogonal bijections,
and canonical bridges between `BipartiteGraph A B` and `SimpleGraph V`, under standard Lean axioms.

## Main definitions

- `PaperLib.InfiniteMatching.topCovered`, `PaperLib.InfiniteMatching.botCovered`,
  `PaperLib.InfiniteMatching.topUncovered`, `PaperLib.InfiniteMatching.botUncovered`: matched and
  unmatched vertex sets of a matching `M : Set (A × B)`.
- `PaperLib.InfiniteMatching.IsVertexCover`: vertex covers `(CA, CB)` of `BipartiteGraph A B`.
- `PaperLib.InfiniteMatching.IsOrthogonalPair`,
  `PaperLib.InfiniteMatching.IsOrthogonalPairSimple`: orthogonal (complementary-slackness)
  matching–cover pairs on `BipartiteGraph` and `SimpleGraph`.
- `PaperLib.InfiniteMatching.matchingToSubgraph`, `PaperLib.InfiniteMatching.coloringToBipartite`:
  canonical bridges between `BipartiteGraph` and `SimpleGraph`.

## Main results

- `PaperLib.InfiniteMatching.card_le_sum_of_isVertexCover`: weak matching–cover duality
  `#↥M ≤ #(↥CA ⊕ ↥CB)`.
- `PaperLib.InfiniteMatching.IsOrthogonalPair.nonempty_equiv`,
  `PaperLib.InfiniteMatching.IsOrthogonalPair.card_eq`: incident-edge bijection and cardinality
  equality for orthogonal pairs on `BipartiteGraph`.
- `PaperLib.InfiniteMatching.IsOrthogonalPairSimple.singleton_inter_encard`,
  `PaperLib.InfiniteMatching.IsOrthogonalPairSimple.nonempty_equiv`,
  `PaperLib.InfiniteMatching.IsOrthogonalPairSimple.encard_eq`,
  `PaperLib.InfiniteMatching.IsOrthogonalPairSimple.vertexCoverNum_eq`: singleton intersection,
  bijection, extended-cardinality equality, and `vertexCoverNum` optimality on `SimpleGraph`.
- `PaperLib.InfiniteMatching.isMatching_matchingToSubgraph`,
  `PaperLib.InfiniteMatching.isVertexCover_toSimpleGraph_iff`,
  `PaperLib.InfiniteMatching.IsOrthogonalPair.toSimpleGraph`,
  `PaperLib.InfiniteMatching.exists_isOrthogonalPairSimple_of_coloringToBipartite`: functorial
  bridges between `BipartiteGraph` and `SimpleGraph`.

## References

- R. Aharoni, *König's duality theorem for infinite bipartite graphs*, J. London Math. Soc. (2)
  29 (1984), no. 1, 1–12, doi:10.1112/jlms/s2-29.1.1.
- R. Aharoni, *Infinite matching theory*, Discrete Math. 95 (1991), 5–22,
  doi:10.1016/0012-365x(91)90327-x.
- L. Lovász and M. D. Plummer, *Matching Theory*, AMS Chelsea Publishing, 2009,
  doi:10.1090/chel/367.
- R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics 173, Springer, 2017,
  Section 8.4, doi:10.1007/978-3-662-53622-3.
-/

public section

open Cardinal Set

namespace PaperLib.InfiniteMatching

universe u v

/-! ### 1. Covered and Uncovered Vertex Sets -/

section CoveredSets

variable {A : Type u} {B : Type v}

/-- The set of top vertices matched by `M : Set (A × B)`. -/
def topCovered (M : Set (A × B)) : Set A := {a | ∃ b : B, (a, b) ∈ M}

/-- The set of bottom vertices matched by `M : Set (A × B)`. -/
def botCovered (M : Set (A × B)) : Set B := {b | ∃ a : A, (a, b) ∈ M}

/-- The set of top vertices left unmatched by `M : Set (A × B)`. -/
def topUncovered (M : Set (A × B)) : Set A := (topCovered M)ᶜ

/-- The set of bottom vertices left unmatched by `M : Set (A × B)`. -/
def botUncovered (M : Set (A × B)) : Set B := (botCovered M)ᶜ

@[grind =]
theorem mem_topCovered_iff {M : Set (A × B)} {a : A} :
    a ∈ topCovered M ↔ ∃ b : B, (a, b) ∈ M := by rfl

@[grind =]
theorem mem_botCovered_iff {M : Set (A × B)} {b : B} :
    b ∈ botCovered M ↔ ∃ a : A, (a, b) ∈ M := by rfl

@[grind =]
theorem mem_topUncovered_iff {M : Set (A × B)} {a : A} :
    a ∈ topUncovered M ↔ ∀ b : B, (a, b) ∉ M := by
  simp [topUncovered, mem_topCovered_iff]

@[grind =]
theorem mem_botUncovered_iff {M : Set (A × B)} {b : B} :
    b ∈ botUncovered M ↔ ∀ a : A, (a, b) ∉ M := by
  simp [botUncovered, mem_botCovered_iff]

@[simp]
theorem topCovered_empty : topCovered (∅ : Set (A × B)) = ∅ := by
  ext a; simp [mem_topCovered_iff]

@[simp]
theorem botCovered_empty : botCovered (∅ : Set (A × B)) = ∅ := by
  ext b; simp [mem_botCovered_iff]

theorem topCovered_mono {M₁ M₂ : Set (A × B)} (h : M₁ ⊆ M₂) :
    topCovered M₁ ⊆ topCovered M₂ :=
  fun _ ⟨b, hb⟩ ↦ ⟨b, h hb⟩

theorem botCovered_mono {M₁ M₂ : Set (A × B)} (h : M₁ ⊆ M₂) :
    botCovered M₁ ⊆ botCovered M₂ :=
  fun _ ⟨a, ha⟩ ↦ ⟨a, h ha⟩

theorem coversTop_iff_subset_topCovered {M : Set (A × B)} {X : Set A} :
    BipartiteGraph.CoversTop M X ↔ X ⊆ topCovered M := by rfl

theorem coversBot_iff_subset_botCovered {M : Set (A × B)} {Y : Set B} :
    BipartiteGraph.CoversBot M Y ↔ Y ⊆ botCovered M := by rfl

@[simp]
theorem topCovered_swap (M : Set (A × B)) :
    topCovered (Prod.swap '' M) = botCovered M := by
  ext b
  simp only [mem_topCovered_iff, mem_botCovered_iff, Set.mem_image, Prod.exists, Prod.swap_prod_mk,
    Prod.mk.injEq]
  constructor
  · rintro ⟨a, a', b', hmem, rfl, rfl⟩
    exact ⟨a', hmem⟩
  · rintro ⟨a, hmem⟩
    exact ⟨a, a, b, hmem, rfl, rfl⟩

@[simp]
theorem botCovered_swap (M : Set (A × B)) :
    botCovered (Prod.swap '' M) = topCovered M := by
  ext a
  simp only [mem_botCovered_iff, mem_topCovered_iff, Set.mem_image, Prod.exists, Prod.swap_prod_mk,
    Prod.mk.injEq]
  constructor
  · rintro ⟨b, a', b', hmem, rfl, rfl⟩
    exact ⟨b', hmem⟩
  · rintro ⟨b, hmem⟩
    exact ⟨b, a, b, hmem, rfl, rfl⟩

end CoveredSets

/-! ### 2. Vertex Covers and Orthogonal Pairs on `BipartiteGraph` -/

section BipartiteOrthogonal

variable {A : Type u} {B : Type v}

/-- A pair `(CA, CB)` of subsets `CA ⊆ A` and `CB ⊆ B` is a *vertex cover* of a bipartite graph
`G : BipartiteGraph A B` if every edge `(a, b)` of `G` has `a ∈ CA` or `b ∈ CB`. -/
def IsVertexCover (G : BipartiteGraph A B) (CA : Set A) (CB : Set B) : Prop :=
  ∀ ⦃a : A⦄ ⦃b : B⦄, G.Adj a b → a ∈ CA ∨ b ∈ CB

@[grind =]
theorem isVertexCover_def (G : BipartiteGraph A B) (CA : Set A) (CB : Set B) :
    IsVertexCover G CA CB ↔ ∀ ⦃a : A⦄ ⦃b : B⦄, G.Adj a b → a ∈ CA ∨ b ∈ CB := by rfl

@[simp]
theorem isVertexCover_emptyGraph (CA : Set A) (CB : Set B) :
    IsVertexCover (BipartiteGraph.emptyGraph A B) CA CB :=
  fun _ _ h ↦ False.elim h

@[simp]
theorem isVertexCover_univ_left (G : BipartiteGraph A B) (CB : Set B) :
    IsVertexCover G Set.univ CB :=
  fun _ _ _ ↦ Or.inl trivial

@[simp]
theorem isVertexCover_univ_right (G : BipartiteGraph A B) (CA : Set A) :
    IsVertexCover G CA Set.univ :=
  fun _ _ _ ↦ Or.inr trivial

theorem IsVertexCover.mono {G : BipartiteGraph A B} {CA₁ CA₂ : Set A} {CB₁ CB₂ : Set B}
    (h : IsVertexCover G CA₁ CB₁) (hA : CA₁ ⊆ CA₂) (hB : CB₁ ⊆ CB₂) :
    IsVertexCover G CA₂ CB₂ :=
  fun _ _ hab ↦ (h hab).imp (fun ha ↦ hA ha) (fun hb ↦ hB hb)

@[simp]
theorem isVertexCover_swap_iff (G : BipartiteGraph A B) (CA : Set A) (CB : Set B) :
    IsVertexCover G.swap CB CA ↔ IsVertexCover G CA CB := by
  constructor
  · intro h a b hab
    exact (h hab).symm
  · intro h b a hab
    exact (h hab).symm

/-- A matching `M` and vertex cover `(CA, CB)` form an *orthogonal (complementary-slackness) pair*
in `G : BipartiteGraph A B` if `M` is a matching, `(CA, CB)` covers every edge of `G`, every vertex
of `CA ∪ CB` is matched by `M`, and `CA ∪ CB` picks precisely one endpoint of every edge of `M`. -/
def IsOrthogonalPair (G : BipartiteGraph A B) (M : Set (A × B)) (CA : Set A) (CB : Set B) : Prop :=
  G.IsMatching M ∧ IsVertexCover G CA CB ∧ CA ⊆ topCovered M ∧ CB ⊆ botCovered M ∧
    ∀ ⦃a : A⦄ ⦃b : B⦄, (a, b) ∈ M → (a ∈ CA ↔ b ∉ CB)

@[grind =]
theorem isOrthogonalPair_def (G : BipartiteGraph A B) (M : Set (A × B)) (CA : Set A) (CB : Set B) :
    IsOrthogonalPair G M CA CB ↔
      G.IsMatching M ∧ IsVertexCover G CA CB ∧ CA ⊆ topCovered M ∧ CB ⊆ botCovered M ∧
        ∀ ⦃a : A⦄ ⦃b : B⦄, (a, b) ∈ M → (a ∈ CA ↔ b ∉ CB) := by rfl

theorem IsOrthogonalPair.isMatching {G : BipartiteGraph A B} {M : Set (A × B)}
    {CA : Set A} {CB : Set B} (h : IsOrthogonalPair G M CA CB) : G.IsMatching M := h.1

theorem IsOrthogonalPair.isVertexCover {G : BipartiteGraph A B} {M : Set (A × B)}
    {CA : Set A} {CB : Set B} (h : IsOrthogonalPair G M CA CB) : IsVertexCover G CA CB := h.2.1

theorem IsOrthogonalPair.subset_topCovered {G : BipartiteGraph A B} {M : Set (A × B)}
    {CA : Set A} {CB : Set B} (h : IsOrthogonalPair G M CA CB) : CA ⊆ topCovered M := h.2.2.1

theorem IsOrthogonalPair.subset_botCovered {G : BipartiteGraph A B} {M : Set (A × B)}
    {CA : Set A} {CB : Set B} (h : IsOrthogonalPair G M CA CB) : CB ⊆ botCovered M := h.2.2.2.1

theorem IsOrthogonalPair.mem_left_iff_notMem_right {G : BipartiteGraph A B} {M : Set (A × B)}
    {CA : Set A} {CB : Set B} (h : IsOrthogonalPair G M CA CB) {a : A} {b : B}
    (hab : (a, b) ∈ M) : a ∈ CA ↔ b ∉ CB := h.2.2.2.2 hab

@[simp]
theorem isOrthogonalPair_swap_iff (G : BipartiteGraph A B) (M : Set (A × B))
    (CA : Set A) (CB : Set B) :
    IsOrthogonalPair G.swap (Prod.swap '' M) CB CA ↔ IsOrthogonalPair G M CA CB := by
  simp only [isOrthogonalPair_def, BipartiteGraph.isMatching_swap_iff, isVertexCover_swap_iff,
    topCovered_swap, botCovered_swap]
  constructor
  · rintro ⟨hM, hC, hCB, hCA, hxor⟩
    refine ⟨hM, hC, hCA, hCB, fun a b hab ↦ ?_⟩
    have hsw := hxor (⟨(a, b), hab, rfl⟩ : (b, a) ∈ Prod.swap '' M)
    tauto
  · rintro ⟨hM, hC, hCA, hCB, hxor⟩
    refine ⟨hM, hC, hCB, hCA, ?_⟩
    rintro b a ⟨⟨a', b'⟩, hab, heq⟩
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    have h1 := hxor hab
    tauto

/-- Weak matching–cover duality on `BipartiteGraph`: every matching `M` has cardinality at most
that of any vertex cover `CA ⊕ CB`. -/
theorem card_le_sum_of_isVertexCover {G : BipartiteGraph A B} {M : Set (A × B)}
    (hM : G.IsMatching M) {CA : Set A} {CB : Set B} (hC : IsVertexCover G CA CB) :
    #↥M ≤ #(↥CA ⊕ ↥CB) := by
  classical
  let φ : ↥M → ↥CA ⊕ ↥CB := fun e ↦
    if ha : e.val.fst ∈ CA then Sum.inl ⟨e.val.fst, ha⟩
    else Sum.inr ⟨e.val.snd, (hC (hM.adj e.property)).resolve_left ha⟩
  refine Cardinal.mk_le_of_injective (f := φ) ?_
  rintro ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ hEq
  dsimp only [φ] at hEq
  by_cases ha₁ : a₁ ∈ CA <;> by_cases ha₂ : a₂ ∈ CA <;> simp only [ha₁, ha₂, ↓reduceDIte] at hEq
  · injection hEq with hsub
    have ha : a₁ = a₂ := congrArg Subtype.val hsub
    subst ha
    exact Subtype.ext (Prod.ext rfl (hM.eq_of_left h₁ h₂))
  · exact False.elim (Sum.inl_ne_inr hEq)
  · exact False.elim (Sum.inr_ne_inl hEq)
  · injection hEq with hsub
    have hb : b₁ = b₂ := congrArg Subtype.val hsub
    subst hb
    exact Subtype.ext (Prod.ext (hM.eq_of_right h₁ h₂) rfl)

/-- Complementary-slackness bijection: for an orthogonal pair `(M, CA, CB)` in `G`, incident-edge
assignment yields an equivalence `(↥CA ⊕ ↥CB) ≃ ↥M`. -/
theorem IsOrthogonalPair.nonempty_equiv {G : BipartiteGraph A B} {M : Set (A × B)}
    {CA : Set A} {CB : Set B} (h : IsOrthogonalPair G M CA CB) :
    Nonempty ((↥CA ⊕ ↥CB) ≃ ↥M) := by
  classical
  let Φ : ↥CA ⊕ ↥CB → ↥M := fun v ↦
    match v with
    | Sum.inl ⟨a, ha⟩ =>
      let b := (h.subset_topCovered ha).choose
      ⟨(a, b), (h.subset_topCovered ha).choose_spec⟩
    | Sum.inr ⟨b, hb⟩ =>
      let a := (h.subset_botCovered hb).choose
      ⟨(a, b), (h.subset_botCovered hb).choose_spec⟩
  refine ⟨Equiv.ofBijective Φ ⟨?_, ?_⟩⟩
  · intro x y hxy
    rcases x with ⟨a₁, ha₁⟩ | ⟨b₁, hb₁⟩ <;> rcases y with ⟨a₂, ha₂⟩ | ⟨b₂, hb₂⟩
    · have h1 := congrArg (fun p : ↥M ↦ p.val.fst) hxy
      exact congrArg Sum.inl (Subtype.ext h1)
    · exfalso
      have hm₁ : (a₁, (h.subset_topCovered ha₁).choose) ∈ M := (h.subset_topCovered ha₁).choose_spec
      have heq := congrArg Subtype.val hxy
      simp only [Φ, Prod.mk.injEq] at heq
      have hmem : (a₁, b₂) ∈ M := by rw [← heq.2]; exact hm₁
      exact (h.mem_left_iff_notMem_right hmem).mp ha₁ hb₂
    · exfalso
      have hm₂ : (a₂, (h.subset_topCovered ha₂).choose) ∈ M := (h.subset_topCovered ha₂).choose_spec
      have heq := congrArg Subtype.val hxy
      simp only [Φ, Prod.mk.injEq] at heq
      have hmem : (a₂, b₁) ∈ M := by rw [heq.2]; exact hm₂
      exact (h.mem_left_iff_notMem_right hmem).mp ha₂ hb₁
    · have h1 := congrArg (fun p : ↥M ↦ p.val.snd) hxy
      exact congrArg Sum.inr (Subtype.ext h1)
  · rintro ⟨⟨a, b⟩, hab⟩
    by_cases ha : a ∈ CA
    · refine ⟨Sum.inl ⟨a, ha⟩, Subtype.ext ?_⟩
      dsimp only [Φ]
      have hb : (h.subset_topCovered ha).choose = b :=
        h.isMatching.eq_of_left (h.subset_topCovered ha).choose_spec hab
      exact Prod.ext rfl hb
    · have hb : b ∈ CB := by
        by_contra hnb
        exact ha ((h.mem_left_iff_notMem_right hab).mpr hnb)
      refine ⟨Sum.inr ⟨b, hb⟩, Subtype.ext ?_⟩
      dsimp only [Φ]
      have ha' : (h.subset_botCovered hb).choose = a :=
        h.isMatching.eq_of_right (h.subset_botCovered hb).choose_spec hab
      exact Prod.ext ha' rfl

/-- Cardinality equality for an orthogonal matching–cover pair on `BipartiteGraph`. -/
theorem IsOrthogonalPair.card_eq {G : BipartiteGraph A B} {M : Set (A × B)}
    {CA : Set A} {CB : Set B} (h : IsOrthogonalPair G M CA CB) :
    #(↥CA ⊕ ↥CB) = #↥M :=
  Cardinal.mk_congr h.nonempty_equiv.some

end BipartiteOrthogonal

/-! ### 3. Simple-Graph Orthogonal Pairs and Functorial Bridges -/

section SimpleGraphBridges

variable {A : Type u} {B : Type v}

/-- An *orthogonal (complementary-slackness) matching–cover pair* in an undirected simple graph
`G : SimpleGraph V`: `M` is a matching subgraph, `C` is a vertex cover of `G` contained in
`M.verts`, and every edge of `M` has precisely one endpoint in `C`. -/
def IsOrthogonalPairSimple {V : Type u} (G : SimpleGraph V) (M : G.Subgraph) (C : Set V) : Prop :=
  M.IsMatching ∧ G.IsVertexCover C ∧ C ⊆ M.verts ∧ ∀ ⦃u v : V⦄, M.Adj u v → (u ∈ C ↔ v ∉ C)

@[grind =]
theorem isOrthogonalPairSimple_def {V : Type u} (G : SimpleGraph V) (M : G.Subgraph) (C : Set V) :
    IsOrthogonalPairSimple G M C ↔
      M.IsMatching ∧ G.IsVertexCover C ∧ C ⊆ M.verts ∧
        ∀ ⦃u v : V⦄, M.Adj u v → (u ∈ C ↔ v ∉ C) := by rfl

/-- Every edge of the matching in an orthogonal simple-graph pair meets the cover in a singleton. -/
theorem IsOrthogonalPairSimple.singleton_inter_encard {V : Type u} {G : SimpleGraph V}
    {M : G.Subgraph} {C : Set V} (h : IsOrthogonalPairSimple G M C) :
    ∀ e ∈ M.edgeSet, ((e : Set V) ∩ C).encard = 1 := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    have huv : M.Adj u v := SimpleGraph.Subgraph.mem_edgeSet.mp he
    have hset : (s(u, v) : Set V) = {u, v} := by
      ext x; simp
    rw [hset]
    by_cases hu : u ∈ C
    · have hv : v ∉ C := (h.2.2.2 huv).mp hu
      have hinter : ({u, v} : Set V) ∩ C = {u} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl, hx⟩
          · rfl
          · exact False.elim (hv hx)
        · rintro rfl; exact ⟨Or.inl rfl, hu⟩
      rw [hinter, Set.encard_singleton]
    · have hv : v ∈ C := by
        by_contra hnv
        exact hu ((h.2.2.2 huv).mpr hnv)
      have hinter : ({u, v} : Set V) ∩ C = {v} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl, hx⟩
          · exact False.elim (hu hx)
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, hv⟩
      rw [hinter, Set.encard_singleton]

/-- Bijection between cover vertices and matching edges for an orthogonal simple-graph pair. -/
theorem IsOrthogonalPairSimple.nonempty_equiv {V : Type u} {G : SimpleGraph V}
    {M : G.Subgraph} {C : Set V} (h : IsOrthogonalPairSimple G M C) :
    Nonempty (↥C ≃ ↥M.edgeSet) := by
  let φ : ↥C → ↥M.edgeSet := fun c ↦ h.1.toEdge ⟨c.val, h.2.2.1 c.property⟩
  refine ⟨Equiv.ofBijective φ ⟨?_, ?_⟩⟩
  · intro x₁ x₂ hEq
    obtain ⟨w₁, hw₁, _⟩ := h.1 (h.2.2.1 x₁.property)
    have he₁ : φ x₁ = ⟨s(x₁.val, w₁), hw₁⟩ := h.1.toEdge_eq_of_adj hw₁
    have hmem₂ : x₂.val ∈ ((φ x₂ : ↥M.edgeSet).val : Sym2 V) :=
      h.1.mem_coe_toEdge (h.2.2.1 x₂.property)
    rw [← hEq, he₁] at hmem₂
    rcases Sym2.mem_iff.mp hmem₂ with hEqx | hEqx
    · exact Subtype.ext hEqx.symm
    · exact False.elim ((h.2.2.2 hw₁).mp x₁.property (hEqx ▸ x₂.property))
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.Subgraph.mem_edgeSet] at he
      by_cases hu : u ∈ C
      · exact ⟨⟨u, hu⟩, h.1.toEdge_eq_of_adj he⟩
      · have hv : v ∈ C := (h.2.2.2 he.symm).mpr hu
        refine ⟨⟨v, hv⟩, ?_⟩
        change h.1.toEdge ⟨v, h.2.2.1 hv⟩ = ⟨s(u, v), _⟩
        rw [h.1.toEdge_eq_of_adj he.symm]
        exact Subtype.ext Sym2.eq_swap

/-- Extended cardinality equality for an orthogonal simple-graph pair. -/
theorem IsOrthogonalPairSimple.encard_eq {V : Type u} {G : SimpleGraph V}
    {M : G.Subgraph} {C : Set V} (h : IsOrthogonalPairSimple G M C) :
    C.encard = M.edgeSet.encard :=
  Set.encard_congr h.nonempty_equiv.some

/-- Complementary-slackness optimality: an orthogonal simple-graph pair `(M, C)` certifies
`G.vertexCoverNum = M.edgeSet.encard`. -/
theorem IsOrthogonalPairSimple.vertexCoverNum_eq {V : Type u} {G : SimpleGraph V}
    {M : G.Subgraph} {C : Set V} (h : IsOrthogonalPairSimple G M C) :
    G.vertexCoverNum = M.edgeSet.encard := by
  classical
  apply le_antisymm
  · rw [← h.encard_eq]
    exact h.2.1.vertexCoverNum_le
  · obtain ⟨C', hC'_card, hC'⟩ := G.vertexCoverNum_exists
    rw [← hC'_card]
    have hex : ∀ e : ↥M.edgeSet, ∃ x : ↥C', x.val ∈ e.val := by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        rcases hC' (M.adj_sub (SimpleGraph.Subgraph.mem_edgeSet.mp he)) with hu | hv
        · exact ⟨⟨u, hu⟩, Sym2.mem_mk_left u v⟩
        · exact ⟨⟨v, hv⟩, Sym2.mem_mk_right u v⟩
    let ψ : ↥M.edgeSet → ↥C' := fun e ↦ (hex e).choose
    have hψ : Function.Injective ψ := by
      intro e₁ e₂ hEq
      have hx₁ : (ψ e₁).val ∈ e₁.val := (hex e₁).choose_spec
      have hx₂ : (ψ e₁).val ∈ e₂.val := hEq ▸ (hex e₂).choose_spec
      obtain ⟨y₁, hy₁⟩ := Sym2.mem_iff_exists.mp hx₁
      obtain ⟨y₂, hy₂⟩ := Sym2.mem_iff_exists.mp hx₂
      have hadj₁ : M.Adj (ψ e₁).val y₁ := SimpleGraph.Subgraph.mem_edgeSet.mp (hy₁ ▸ e₁.property)
      have hadj₂ : M.Adj (ψ e₁).val y₂ := SimpleGraph.Subgraph.mem_edgeSet.mp (hy₂ ▸ e₂.property)
      have hy : y₁ = y₂ := h.1.eq_of_adj_left hadj₁ hadj₂
      exact Subtype.ext (by rw [hy₁, hy₂, hy])
    exact Function.Embedding.encard_le ⟨ψ, hψ⟩

/-- The matching subgraph of `G.toSimpleGraph` associated to a bipartite matching `M`. -/
def matchingToSubgraph (G : BipartiteGraph A B) {M : Set (A × B)} (hM : G.IsMatching M) :
    G.toSimpleGraph.Subgraph where
  verts := (Sum.inl '' topCovered M) ∪ (Sum.inr '' botCovered M)
  Adj x y :=
    match x, y with
    | Sum.inl a, Sum.inr b => (a, b) ∈ M
    | Sum.inr b, Sum.inl a => (a, b) ∈ M
    | Sum.inl _, Sum.inl _ => False
    | Sum.inr _, Sum.inr _ => False
  adj_sub := by
    intro x y h
    rcases x with a | b <;> rcases y with a' | b'
    · exact False.elim h
    · exact hM.adj h
    · exact hM.adj h
    · exact False.elim h
  edge_vert := by
    intro x y h
    rcases x with a | b <;> rcases y with a' | b'
    · exact False.elim h
    · exact Or.inl ⟨a, ⟨b', h⟩, rfl⟩
    · exact Or.inr ⟨b, ⟨a', h⟩, rfl⟩
    · exact False.elim h
  symm := ⟨by
    intro x y h
    rcases x with a | b <;> rcases y with a' | b' <;> exact h⟩

@[simp, grind =]
theorem matchingToSubgraph_verts (G : BipartiteGraph A B) {M : Set (A × B)} (hM : G.IsMatching M) :
    (matchingToSubgraph G hM).verts =
      (Sum.inl '' topCovered M) ∪ (Sum.inr '' botCovered M) := by
  rfl

@[simp, grind =]
theorem matchingToSubgraph_adj_inl_inr (G : BipartiteGraph A B) {M : Set (A × B)}
    (hM : G.IsMatching M) (a : A) (b : B) :
    (matchingToSubgraph G hM).Adj (Sum.inl a) (Sum.inr b) ↔ (a, b) ∈ M := by
  rfl

@[simp, grind =]
theorem matchingToSubgraph_adj_inr_inl (G : BipartiteGraph A B) {M : Set (A × B)}
    (hM : G.IsMatching M) (b : B) (a : A) :
    (matchingToSubgraph G hM).Adj (Sum.inr b) (Sum.inl a) ↔ (a, b) ∈ M := by
  rfl

/-- `matchingToSubgraph G hM` is a matching subgraph of `G.toSimpleGraph`. -/
theorem isMatching_matchingToSubgraph (G : BipartiteGraph A B) {M : Set (A × B)}
    (hM : G.IsMatching M) : (matchingToSubgraph G hM).IsMatching := by
  intro v hv
  rcases hv with ⟨a, ⟨b, hab⟩, rfl⟩ | ⟨b, ⟨a, hab⟩, rfl⟩
  · refine ⟨Sum.inr b, hab, fun w hw ↦ ?_⟩
    rcases w with a' | b'
    · exact False.elim hw
    · exact congrArg Sum.inr (hM.eq_of_left hw hab)
  · refine ⟨Sum.inl a, hab, fun w hw ↦ ?_⟩
    rcases w with a' | b'
    · exact congrArg Sum.inl (hM.eq_of_right hw hab)
    · exact False.elim hw

/-- Vertex covers of `G.toSimpleGraph` of the form `Sum.inl '' CA ∪ Sum.inr '' CB` correspond
precisely to bipartite vertex covers `(CA, CB)` of `G`. -/
theorem isVertexCover_toSimpleGraph_iff (G : BipartiteGraph A B) (CA : Set A) (CB : Set B) :
    G.toSimpleGraph.IsVertexCover ((Sum.inl '' CA) ∪ (Sum.inr '' CB)) ↔ IsVertexCover G CA CB := by
  constructor
  · intro hC a b hab
    rcases hC (show G.toSimpleGraph.Adj (Sum.inl a) (Sum.inr b) from hab) with h | h
    · rcases h with ⟨a', ha', heq⟩ | ⟨b', _, heq⟩
      · exact Or.inl (Sum.inl.inj heq ▸ ha')
      · exact False.elim (Sum.inr_ne_inl heq)
    · rcases h with ⟨a', _, heq⟩ | ⟨b', hb', heq⟩
      · exact False.elim (Sum.inl_ne_inr heq)
      · exact Or.inr (Sum.inr.inj heq ▸ hb')
  · intro hC x y hxy
    rcases x with a | b <;> rcases y with a' | b'
    · exact False.elim hxy
    · rcases hC hxy with ha | hb
      · exact Or.inl (Or.inl ⟨a, ha, rfl⟩)
      · exact Or.inr (Or.inr ⟨b', hb, rfl⟩)
    · rcases hC hxy with ha | hb
      · exact Or.inr (Or.inl ⟨a', ha, rfl⟩)
      · exact Or.inl (Or.inr ⟨b, hb, rfl⟩)
    · exact False.elim hxy

/-- An orthogonal pair on `G : BipartiteGraph A B` induces an orthogonal pair on
`G.toSimpleGraph`. -/
theorem IsOrthogonalPair.toSimpleGraph {G : BipartiteGraph A B} {M : Set (A × B)}
    {CA : Set A} {CB : Set B} (h : IsOrthogonalPair G M CA CB) :
    IsOrthogonalPairSimple G.toSimpleGraph (matchingToSubgraph G h.isMatching)
      ((Sum.inl '' CA) ∪ (Sum.inr '' CB)) := by
  refine ⟨isMatching_matchingToSubgraph G h.isMatching,
    (isVertexCover_toSimpleGraph_iff G CA CB).mpr h.isVertexCover, ?_, ?_⟩
  · exact Set.union_subset_union (Set.image_mono h.subset_topCovered)
      (Set.image_mono h.subset_botCovered)
  · intro u v huv
    rcases u with a | b <;> rcases v with a' | b'
    · exact False.elim huv
    · simp only [Set.mem_union, Set.mem_image, Sum.inl.injEq, exists_eq_right,
        reduceCtorEq, and_false, exists_false, or_false, Sum.inr.injEq, false_or]
      exact h.mem_left_iff_notMem_right huv
    · simp only [Set.mem_union, Set.mem_image, reduceCtorEq, and_false, exists_false,
        Sum.inr.injEq, exists_eq_right, false_or, Sum.inl.injEq, or_false]
      have h1 := h.mem_left_iff_notMem_right huv
      tauto
    · exact False.elim huv

/-- The bipartite graph on color classes `{v // c v = false}` and `{v // c v = true}` induced by a
proper `Bool`-coloring `c : G.Coloring Bool` of a simple graph `G`. -/
def coloringToBipartite {V : Type u} {G : SimpleGraph V} (c : G.Coloring Bool) :
    BipartiteGraph {v : V // c v = false} {v : V // c v = true} :=
  BipartiteGraph.ofAdj fun a b ↦ G.Adj a.val b.val

@[simp, grind =]
theorem coloringToBipartite_adj {V : Type u} {G : SimpleGraph V} (c : G.Coloring Bool)
    (a : {v : V // c v = false}) (b : {v : V // c v = true}) :
    (coloringToBipartite c).Adj a b ↔ G.Adj a.val b.val := by
  rfl

/-- Transporting an orthogonal pair from `coloringToBipartite c` back to the simple graph `G`. -/
theorem exists_isOrthogonalPairSimple_of_coloringToBipartite {V : Type u} {G : SimpleGraph V}
    (c : G.Coloring Bool) {M : Set ({v : V // c v = false} × {v : V // c v = true})}
    {CA : Set {v : V // c v = false}} {CB : Set {v : V // c v = true}}
    (h : IsOrthogonalPair (coloringToBipartite c) M CA CB) :
    ∃ (M' : G.Subgraph) (C : Set V), IsOrthogonalPairSimple G M' C := by
  let M' : G.Subgraph :=
    { verts := (Subtype.val '' topCovered M) ∪ (Subtype.val '' botCovered M)
      Adj := fun u v ↦
        (∃ (hu : c u = false) (hv : c v = true), (⟨u, hu⟩, ⟨v, hv⟩) ∈ M) ∨
        (∃ (hv : c v = false) (hu : c u = true), (⟨v, hv⟩, ⟨u, hu⟩) ∈ M)
      adj_sub := by
        rintro u v (⟨hu, hv, hm⟩ | ⟨hv, hu, hm⟩)
        · exact h.isMatching.adj hm
        · exact (h.isMatching.adj hm).symm
      edge_vert := by
        rintro u v (⟨hu, hv, hm⟩ | ⟨hv, hu, hm⟩)
        · exact Or.inl ⟨⟨u, hu⟩, ⟨⟨v, hv⟩, hm⟩, rfl⟩
        · exact Or.inr ⟨⟨u, hu⟩, ⟨⟨v, hv⟩, hm⟩, rfl⟩
      symm := ⟨by
        rintro u v (h1 | h2)
        · exact Or.inr h1
        · exact Or.inl h2⟩ }
  let C : Set V := (Subtype.val '' CA) ∪ (Subtype.val '' CB)
  refine ⟨M', C, ?_, ?_, ?_, ?_⟩
  · intro u hu
    rcases hu with ⟨⟨u, hcu⟩, ⟨⟨v, hcv⟩, hm⟩, rfl⟩ | ⟨⟨u, hcu⟩, ⟨⟨v, hcv⟩, hm⟩, rfl⟩
    · refine ⟨v, Or.inl ⟨hcu, hcv, hm⟩, fun w hw ↦ ?_⟩
      rcases hw with ⟨hcu', hcw, hm'⟩ | ⟨_, hcu', _⟩
      · exact congrArg Subtype.val (h.isMatching.eq_of_left hm' hm)
      · rw [hcu] at hcu'; cases hcu'
    · refine ⟨v, Or.inr ⟨hcv, hcu, hm⟩, fun w hw ↦ ?_⟩
      rcases hw with ⟨hcu', _, _⟩ | ⟨hcw, hcu', hm'⟩
      · rw [hcu] at hcu'; cases hcu'
      · exact congrArg Subtype.val (h.isMatching.eq_of_right hm' hm)
  · intro u v huv
    have hne : c u ≠ c v := c.valid huv
    cases hcu : c u <;> cases hcv : c v
    · exact False.elim (hne (hcu.trans hcv.symm))
    · rcases h.isVertexCover (a := ⟨u, hcu⟩) (b := ⟨v, hcv⟩) huv with ha | hb
      · exact Or.inl (Or.inl ⟨⟨u, hcu⟩, ha, rfl⟩)
      · exact Or.inr (Or.inr ⟨⟨v, hcv⟩, hb, rfl⟩)
    · rcases h.isVertexCover (a := ⟨v, hcv⟩) (b := ⟨u, hcu⟩) huv.symm with ha | hb
      · exact Or.inr (Or.inl ⟨⟨v, hcv⟩, ha, rfl⟩)
      · exact Or.inl (Or.inr ⟨⟨u, hcu⟩, hb, rfl⟩)
    · exact False.elim (hne (hcu.trans hcv.symm))
  · exact Set.union_subset_union (Set.image_mono h.subset_topCovered)
      (Set.image_mono h.subset_botCovered)
  · rintro u v (⟨hcu, hcv, hm⟩ | ⟨hcv, hcu, hm⟩)
    · have hmem_u : u ∈ C ↔ ⟨u, hcu⟩ ∈ CA := by
        constructor
        · rintro (⟨⟨x, hx⟩, hxa, hxu⟩ | ⟨⟨x, hx⟩, _, hxu⟩)
          · subst hxu; exact hxa
          · subst hxu; rw [hcu] at hx; cases hx
        · intro ha; exact Or.inl ⟨⟨u, hcu⟩, ha, rfl⟩
      have hmem_v : v ∈ C ↔ ⟨v, hcv⟩ ∈ CB := by
        constructor
        · rintro (⟨⟨x, hx⟩, _, hxv⟩ | ⟨⟨x, hx⟩, hxb, hxv⟩)
          · subst hxv; rw [hcv] at hx; cases hx
          · subst hxv; exact hxb
        · intro hb; exact Or.inr ⟨⟨v, hcv⟩, hb, rfl⟩
      rw [hmem_u, hmem_v]
      exact h.mem_left_iff_notMem_right hm
    · have hmem_u : u ∈ C ↔ ⟨u, hcu⟩ ∈ CB := by
        constructor
        · rintro (⟨⟨x, hx⟩, _, hxu⟩ | ⟨⟨x, hx⟩, hxb, hxu⟩)
          · subst hxu; rw [hcu] at hx; cases hx
          · subst hxu; exact hxb
        · intro hb; exact Or.inr ⟨⟨u, hcu⟩, hb, rfl⟩
      have hmem_v : v ∈ C ↔ ⟨v, hcv⟩ ∈ CA := by
        constructor
        · rintro (⟨⟨x, hx⟩, hxa, hxv⟩ | ⟨⟨x, hx⟩, _, hxv⟩)
          · subst hxv; exact hxa
          · subst hxv; rw [hcv] at hx; cases hx
        · intro ha; exact Or.inl ⟨⟨v, hcv⟩, ha, rfl⟩
      rw [hmem_u, hmem_v]
      have h1 := h.mem_left_iff_notMem_right hm
      tauto

end SimpleGraphBridges

/-! ### 4. Private Non-Vacuity Witness -/

section PrivateWitnesses

/-- Concrete orthogonal matching–cover pair on `natShiftBipartiteGraph`: `natShiftBackwardMatching`
together with `CA = ∅`, `CB = Set.univ`. -/
private example :
    IsOrthogonalPair BipartiteGraph.natShiftBipartiteGraph BipartiteGraph.natShiftBackwardMatching
      ∅ Set.univ := by
  refine ⟨BipartiteGraph.isMatching_natShiftBackwardMatching,
    isVertexCover_univ_right _ _, Set.empty_subset _, ?_, fun a b _ ↦ by simp⟩
  intro b _
  exact ⟨b + 1, b, rfl⟩

end PrivateWitnesses

end PaperLib.InfiniteMatching
