module

public import PaperLib.Combinatorics.SimpleGraph.NormalGraph.Defs
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.Data.Set.Card

/-!
# Star Decompositions, Star Coverings, and Out-Sections

This module develops star decompositions, star coverings, associated center digraphs, and
out-sections for simple graphs, establishing the structural reduction of normal triangle-free
graphs to star coverings under standard Lean axioms.

## Main definitions

* `PaperLib.SimpleGraph.StarDecomposition`: A spanning decomposition of `V` into pairwise disjoint
  stars of `G`, parameterized by `centers : Set V` and `leaves : V → Set V`.
* `PaperLib.SimpleGraph.StarDecomposition.digraph`: The directed graph `Q*` on `V` (supported on
  `centers`) with arc `x → y` whenever `x, y ∈ centers`, `x ≠ y`, and some `w ∈ leaves x`
  satisfies `G.Adj w y`.
* `PaperLib.SimpleGraph.StarDecomposition.IsOutSection`: A subset `X ⊆ centers` reachable in `Q*`
  from a single root `v ∈ centers`.
* `PaperLib.SimpleGraph.starCoverGraph`: The spanning subgraph `E[𝒞]` formed by the 2-element
  cliques in `𝒞`.
* `PaperLib.SimpleGraph.IsStarCovering`: A normal covering `(𝒞, 𝒮)` of `G` by `K₁`/`K₂` cliques
  (with no `K₁` inside a `K₂`) whose 2-element cliques form the edge graph of a
  `StarDecomposition`.

## Main results

* `PaperLib.SimpleGraph.IsStarCovering.isNormal`: Every graph admitting a star covering is normal.
* `PaperLib.SimpleGraph.IsNormal.exists_isStarCovering_of_cliqueFree_three`: Every finite normal
  triangle-free graph `G` admits a star covering `(𝒞, 𝒮)` and associated star decomposition `D`
  with `D.centers.ncard ≤ G.indepNum`.
* `PaperLib.SimpleGraph.IsStarCovering.isIndepSet_biUnion_leaves_of_isOutSection`: For any star
  covering `(𝒞, 𝒮)` of `G`, associated star decomposition `D`, and out-section `X` of
  `(D.ofLE _).digraph`, the leaf union `⋃ x ∈ X, D.leaves x` is an independent set of `G`.

## References

* C. De Simone and J. Körner, *On the odd cycles of normal graphs*, Discrete Appl. Math.
  **94** (1999), no. 1--3, 161--169, doi:10.1016/s0166-218x(99)00018-9.
* L. Lovász, *Normal hypergraphs and the perfect graph conjecture*, Discrete Math. **2** (1972),
  no. 3, 253--267, doi:10.1016/0012-365x(72)90006-4.
* A. K. Wagler, *The Normal Graph Conjecture is True for Circulants*, in *Trends in Mathematics*,
  Birkhäuser Basel, 2006, 365--374, doi:10.1007/978-3-7643-7400-6_29.
* L. Lovász, *Combinatorial Problems and Exercises*, AMS Chelsea Publishing, 2007,
  doi:10.1090/chel/361.
* R. Diestel, *Graph Theory*, Graduate Texts in Mathematics, Springer, 2025,
  doi:10.1007/978-3-662-70107-2.
-/

public section

open scoped Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section StarDecomposition

variable {V : Type*}

/-- A spanning decomposition of `V` into pairwise vertex-disjoint stars of `G`: each `x ∈ centers`
is the center of the star with vertex set `insert x (leaves x)`, where every `y ∈ leaves x` is
adjacent to `x` in `G`. Trivial single-vertex stars have `leaves x = ∅`. -/
@[ext]
structure StarDecomposition (G : SimpleGraph V) where
  /-- The set of star center vertices of the decomposition. -/
  centers : Set V
  /-- Assignment sending each center `x` to the leaf set of its star (`∅` outside `centers`). -/
  leaves : V → Set V
  leaves_eq_empty_of_notMem : ∀ ⦃x : V⦄, x ∉ centers → leaves x = ∅
  notMem_leaves_self : ∀ x : V, x ∉ leaves x
  adj_of_mem_leaves : ∀ ⦃x y : V⦄, x ∈ centers → y ∈ leaves x → G.Adj x y
  pairwiseDisjoint_starVerts :
    centers.PairwiseDisjoint (fun x ↦ insert x (leaves x))
  biUnion_starVerts : ⋃ x ∈ centers, insert x (leaves x) = Set.univ

namespace StarDecomposition

/-- The vertex set `insert x (D.leaves x)` of the star centered at `x`. -/
def starVerts {G : SimpleGraph V} (D : StarDecomposition G) (x : V) : Set V :=
  insert x (D.leaves x)

/-- The vertex set `D.starVerts x` equals `insert x (D.leaves x)`. -/
theorem starVerts_def {G : SimpleGraph V} (D : StarDecomposition G) (x : V) :
    D.starVerts x = insert x (D.leaves x) := by
  rfl

/-- Every vertex `x` belongs to `D.starVerts x`. -/
theorem mem_centers_self_mem_starVerts {G : SimpleGraph V} (D : StarDecomposition G) (x : V) :
    x ∈ D.starVerts x :=
  Set.mem_insert x _

/-- The leaf set `D.leaves x` is contained in `D.starVerts x`. -/
theorem leaves_subset_starVerts {G : SimpleGraph V} (D : StarDecomposition G) (x : V) :
    D.leaves x ⊆ D.starVerts x :=
  Set.subset_insert x _

/-- For every center `x ∈ D.centers`, its leaf set `D.leaves x` lies in `G.neighborSet x`. -/
theorem leaves_subset_neighborSet {G : SimpleGraph V} (D : StarDecomposition G) {x : V}
    (hx : x ∈ D.centers) : D.leaves x ⊆ G.neighborSet x :=
  fun _ hy ↦ D.adj_of_mem_leaves hx hy

/-- Push a `StarDecomposition` forward along a spanning subgraph inclusion `G ≤ H`. -/
@[expose]
def ofLE {G H : SimpleGraph V} (D : StarDecomposition G) (h : G ≤ H) : StarDecomposition H where
  centers := D.centers
  leaves := D.leaves
  leaves_eq_empty_of_notMem := D.leaves_eq_empty_of_notMem
  notMem_leaves_self := D.notMem_leaves_self
  adj_of_mem_leaves _ _ hx hy := h (D.adj_of_mem_leaves hx hy)
  pairwiseDisjoint_starVerts := D.pairwiseDisjoint_starVerts
  biUnion_starVerts := D.biUnion_starVerts

/-- Pushing a star decomposition forward along `G ≤ H` preserves its set of centers. -/
@[simp]
theorem ofLE_centers {G H : SimpleGraph V} (D : StarDecomposition G) (h : G ≤ H) :
    (D.ofLE h).centers = D.centers := by
  rfl

/-- Pushing a star decomposition forward along `G ≤ H` preserves its leaf assignment. -/
@[simp]
theorem ofLE_leaves {G H : SimpleGraph V} (D : StarDecomposition G) (h : G ≤ H) :
    (D.ofLE h).leaves = D.leaves := by
  rfl

/-- Singleton star decomposition in which every vertex is an isolated center with no leaves. -/
@[expose]
def singletons (G : SimpleGraph V) : StarDecomposition G where
  centers := Set.univ
  leaves _ := ∅
  leaves_eq_empty_of_notMem _ _ := rfl
  notMem_leaves_self _ := Set.notMem_empty _
  adj_of_mem_leaves _ _ _ hy := (Set.notMem_empty _ hy).elim
  pairwiseDisjoint_starVerts _ _ _ _ hne := by simp [hne]
  biUnion_starVerts := by ext x; simp

example : Nontrivial (StarDecomposition (⊤ : _root_.SimpleGraph (Fin 2))) := by
  refine ⟨singletons ⊤,
    { centers := {0}
      leaves := fun x ↦ if x = 0 then {1} else ∅
      leaves_eq_empty_of_notMem := fun x hx ↦ by simp [Set.mem_singleton_iff.not.mp hx]
      notMem_leaves_self := fun x ↦ by fin_cases x <;> simp
      adj_of_mem_leaves := fun x y hx hy ↦ by
        have hx0 : x = 0 := Set.mem_singleton_iff.mp hx
        subst hx0
        have hy1 : y = 1 := by simpa using hy
        subst hy1
        decide
      pairwiseDisjoint_starVerts := fun x hx y hy hne ↦
        (hne ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm)).elim
      biUnion_starVerts := by
        ext v; fin_cases v <;> simp }, ?_⟩
  intro heq
  have h1 : (1 : Fin 2) ∈ (singletons (⊤ : _root_.SimpleGraph (Fin 2))).centers := Set.mem_univ _
  rw [heq] at h1
  revert h1
  decide

/-- Every vertex `v` belongs to `D.starVerts x` for at least one center `x ∈ D.centers`. -/
theorem exists_unique_center_starVerts {G : SimpleGraph V} (D : StarDecomposition G) (v : V) :
    ∃ x ∈ D.centers, v ∈ D.starVerts x := by
  have hv : v ∈ ⋃ x ∈ D.centers, insert x (D.leaves x) := D.biUnion_starVerts ▸ Set.mem_univ v
  simpa [starVerts_def] using hv

/-- Centers of stars containing a common vertex `v` are equal. -/
theorem center_eq_of_mem_starVerts {G : SimpleGraph V} (D : StarDecomposition G)
    {x y v : V} (hx : x ∈ D.centers) (hy : y ∈ D.centers)
    (hvx : v ∈ D.starVerts x) (hvy : v ∈ D.starVerts y) : x = y := by
  by_contra hne
  exact Set.disjoint_left.mp (D.pairwiseDisjoint_starVerts hx hy hne) hvx hvy

/-- No leaf of a center in `D` can itself belong to `D.centers`. -/
theorem notMem_centers_of_mem_leaves {G : SimpleGraph V} (D : StarDecomposition G)
    {x y : V} (hx : x ∈ D.centers) (hy : y ∈ D.leaves x) : y ∉ D.centers := by
  intro hyc
  have hxy : x = y :=
    D.center_eq_of_mem_starVerts hx hyc (Or.inr hy) (Set.mem_insert y _)
  subst hxy
  exact D.notMem_leaves_self x hy

/-- The set of centers `D.centers` is disjoint from the union of all leaf sets. -/
theorem disjoint_centers_biUnion_leaves {G : SimpleGraph V} (D : StarDecomposition G) :
    Disjoint D.centers (⋃ x ∈ D.centers, D.leaves x) := by
  rw [Set.disjoint_right]
  intro y hy hyc
  rcases Set.mem_iUnion₂.mp hy with ⟨x, hx, hyx⟩
  exact D.notMem_centers_of_mem_leaves hx hyx hyc

/-- The centers together with all leaf sets partition the entire vertex set `Set.univ`. -/
theorem centers_union_biUnion_leaves {G : SimpleGraph V} (D : StarDecomposition G) :
    D.centers ∪ (⋃ x ∈ D.centers, D.leaves x) = Set.univ := by
  ext v
  simp only [Set.mem_union, Set.mem_iUnion, exists_prop, Set.mem_univ, iff_true]
  rcases D.exists_unique_center_starVerts v with ⟨x, hx, rfl | hv⟩
  · exact Or.inl hx
  · exact Or.inr ⟨x, hx, hv⟩

/-- Leaf sets of distinct centers in `D.centers` are pairwise disjoint. -/
theorem pairwiseDisjoint_leaves {G : SimpleGraph V} (D : StarDecomposition G) :
    D.centers.PairwiseDisjoint D.leaves :=
  fun _ hx _ hy hne ↦ (D.pairwiseDisjoint_starVerts hx hy hne).mono
    (Set.subset_insert _ _) (Set.subset_insert _ _)

/-- The spanning star-forest subgraph formed by the star edges `{x, y}` (`x ∈ centers`,
`y ∈ leaves x`). -/
def edgeGraph {G : SimpleGraph V} (D : StarDecomposition G) : SimpleGraph V where
  Adj u v := (u ∈ D.centers ∧ v ∈ D.leaves u) ∨ (v ∈ D.centers ∧ u ∈ D.leaves v)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ h.elim (fun h1 ↦ D.notMem_leaves_self x h1.2)
    (fun h2 ↦ D.notMem_leaves_self x h2.2)⟩

/-- Two vertices are adjacent in `D.edgeGraph` iff one is a center in `D` and the other lies in
its leaf set. -/
@[simp]
theorem edgeGraph_adj {G : SimpleGraph V} (D : StarDecomposition G) {u v : V} :
    D.edgeGraph.Adj u v ↔
      (u ∈ D.centers ∧ v ∈ D.leaves u) ∨ (v ∈ D.centers ∧ u ∈ D.leaves v) := by
  rfl

/-- The star edge graph `D.edgeGraph` is a spanning subgraph of `G`. -/
theorem edgeGraph_le {G : SimpleGraph V} (D : StarDecomposition G) : D.edgeGraph ≤ G := by
  rintro u v (⟨hu, hv⟩ | ⟨hv, hu⟩)
  · exact D.adj_of_mem_leaves hu hv
  · exact (D.adj_of_mem_leaves hv hu).symm

/-- The associated directed graph `Q*` on `V` (supported on `D.centers`), with an arc `x → y`
whenever `x, y ∈ D.centers`, `x ≠ y`, and some leaf `w ∈ D.leaves x` is adjacent in `G` to `y`. -/
def digraph {G : SimpleGraph V} (D : StarDecomposition G) : Digraph V where
  Adj x y := x ∈ D.centers ∧ y ∈ D.centers ∧ x ≠ y ∧ ∃ w ∈ D.leaves x, G.Adj w y

/-- In `D.digraph`, there is a directed edge `x → y` iff `x, y ∈ D.centers` are distinct and some
leaf of `x` is `G`-adjacent to `y`. -/
theorem digraph_adj {G : SimpleGraph V} (D : StarDecomposition G) {x y : V} :
    D.digraph.Adj x y ↔ x ∈ D.centers ∧ y ∈ D.centers ∧ x ≠ y ∧ ∃ w ∈ D.leaves x, G.Adj w y := by
  rfl

/-- A subset `X ⊆ D.centers` is an out-section of `D` if there exists `v ∈ D.centers` from which
every `x ∈ X` is reachable by a directed path in `D.digraph`. -/
def IsOutSection {G : SimpleGraph V} (D : StarDecomposition G) (X : Set V) : Prop :=
  X ⊆ D.centers ∧ ∃ v ∈ D.centers, ∀ x ∈ X, Relation.ReflTransGen D.digraph.Adj v x

/-- Unfolded characterization of `D.IsOutSection X`. -/
theorem isOutSection_def {G : SimpleGraph V} (D : StarDecomposition G) (X : Set V) :
    D.IsOutSection X ↔
      X ⊆ D.centers ∧ ∃ v ∈ D.centers, ∀ x ∈ X, Relation.ReflTransGen D.digraph.Adj v x := by
  rfl

/-- Out-sections are preserved when expanding both the center set and the center digraph. -/
theorem IsOutSection.mono_digraph {G : SimpleGraph V} {D₁ D₂ : StarDecomposition G} {X : Set V}
    (hX : D₁.IsOutSection X) (hc : D₁.centers ⊆ D₂.centers) (hadj : D₁.digraph ≤ D₂.digraph) :
    D₂.IsOutSection X := by
  rcases hX with ⟨hXc, v, hv, hreach⟩
  refine ⟨hXc.trans hc, v, hc hv, fun x hx ↦ ?_⟩
  have hmono : ∀ a : V, Relation.ReflTransGen D₁.digraph.Adj v a →
      Relation.ReflTransGen D₂.digraph.Adj v a := by
    intro a hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact ih.tail (hadj hstep)
  exact hmono x (hreach x hx)

/-- Quiver structure on `D.centers` induced by `D.digraph`, enabling path reasoning and
strongly-connected-component condensation. -/
@[instance_reducible, expose]
def centerQuiver {G : SimpleGraph V} (D : StarDecomposition G) : Quiver D.centers where
  Hom x y := PLift (D.digraph.Adj x.1 y.1)

/-- Existence of a directed path in `D.centerQuiver` is equivalent to reflexive-transitive
reachability in `D.digraph`. -/
theorem nonempty_path_centerQuiver_iff {G : SimpleGraph V} (D : StarDecomposition G)
    (x y : D.centers) :
    @Nonempty (@Quiver.Path D.centers D.centerQuiver x y) ↔
      Relation.ReflTransGen D.digraph.Adj x.1 y.1 := by
  let _ : Quiver D.centers := D.centerQuiver
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact Relation.ReflTransGen.refl
    | cons _ e ih => exact ih.tail e.down
  · have lift_rt : ∀ {a b : V} (ha : a ∈ D.centers) (hb : b ∈ D.centers),
        Relation.ReflTransGen D.digraph.Adj a b →
        @Nonempty (@Quiver.Path D.centers D.centerQuiver ⟨a, ha⟩ ⟨b, hb⟩) := by
      intro a b ha hb h
      induction h with
      | refl => exact ⟨Quiver.Path.nil⟩
      | @tail c d _ hcd ih =>
        rcases ih hcd.1 with ⟨p⟩
        exact ⟨p.cons ⟨hcd⟩⟩
    exact lift_rt x.2 y.2

end StarDecomposition

/-! ### Star coverings of triangle-free normal graphs -/

/-- The spanning subgraph `E[𝒞]` on `V` whose edges are the 2-element sets in `𝒞`. -/
def starCoverGraph (𝒞 : Set (Set V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ {u, v} ∈ 𝒞
  symm := ⟨fun u v ⟨hne, hmem⟩ ↦ ⟨hne.symm, Set.pair_comm u v ▸ hmem⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Two vertices are adjacent in `starCoverGraph 𝒞` iff they are distinct and `{u, v} ∈ 𝒞`. -/
@[simp]
theorem starCoverGraph_adj {𝒞 : Set (Set V)} {u v : V} :
    (starCoverGraph 𝒞).Adj u v ↔ u ≠ v ∧ {u, v} ∈ 𝒞 := by
  rfl

/-- Whenever every set in `𝒞` is a clique of `G`, `starCoverGraph 𝒞` is a subgraph of `G`. -/
theorem starCoverGraph_le_of_isClique {G : SimpleGraph V} {𝒞 : Set (Set V)}
    (hcl : ∀ C ∈ 𝒞, G.IsClique C) : starCoverGraph 𝒞 ≤ G := by
  intro u v ⟨hne, hmem⟩
  exact hcl {u, v} hmem (Set.mem_insert u _) (Set.mem_insert_of_mem u rfl) hne

/-- A pair `(𝒞, 𝒮)` is a star covering of `G` if it is a normal covering of `G`, every `C ∈ 𝒞` has
cardinality `1` or `2` with no singleton `{x} ∈ 𝒞` contained in a 2-element `C ∈ 𝒞`, and
`starCoverGraph 𝒞` is the edge graph of a spanning `StarDecomposition`. -/
def IsStarCovering (G : SimpleGraph V) (𝒞 𝒮 : Set (Set V)) : Prop :=
  IsNormalCovering G 𝒞 𝒮 ∧
    (∀ C ∈ 𝒞, C.ncard = 1 ∨ C.ncard = 2) ∧
    (∀ x : V, {x} ∈ 𝒞 → ∀ C ∈ 𝒞, C.ncard = 2 → x ∉ C) ∧
    ∃ D : StarDecomposition (starCoverGraph 𝒞), D.edgeGraph = starCoverGraph 𝒞

/-- Unfolded characterization of `IsStarCovering G 𝒞 𝒮`. -/
theorem isStarCovering_def (G : SimpleGraph V) (𝒞 𝒮 : Set (Set V)) :
    IsStarCovering G 𝒞 𝒮 ↔
      IsNormalCovering G 𝒞 𝒮 ∧
        (∀ C ∈ 𝒞, C.ncard = 1 ∨ C.ncard = 2) ∧
        (∀ x : V, {x} ∈ 𝒞 → ∀ C ∈ 𝒞, C.ncard = 2 → x ∉ C) ∧
        ∃ D : StarDecomposition (starCoverGraph 𝒞), D.edgeGraph = starCoverGraph 𝒞 := by
  rfl

/-- Any graph admitting a star covering is normal. -/
theorem IsStarCovering.isNormal {G : SimpleGraph V} {𝒞 𝒮 : Set (Set V)}
    (h : IsStarCovering G 𝒞 𝒮) : IsNormal G :=
  (isNormal_def G).mpr ⟨𝒞, 𝒮, h.1⟩

/-- For any star covering `(𝒞, 𝒮)` of `G`, `starCoverGraph 𝒞` is a spanning subgraph of `G`. -/
theorem IsStarCovering.starCoverGraph_le {G : SimpleGraph V} {𝒞 𝒮 : Set (Set V)}
    (h : IsStarCovering G 𝒞 𝒮) : starCoverGraph 𝒞 ≤ G :=
  starCoverGraph_le_of_isClique ((isNormalCovering_def G 𝒞 𝒮).mp h.1).2.2.1

/-- Every isolated center `x ∈ D.centers` with `D.leaves x = ∅` appears as `{x} ∈ 𝒞`. -/
theorem IsStarCovering.singleton_mem_of_leaves_eq_empty {G : SimpleGraph V} {𝒞 𝒮 : Set (Set V)}
    (h : IsStarCovering G 𝒞 𝒮) {D : StarDecomposition (starCoverGraph 𝒞)}
    (hD : D.edgeGraph = starCoverGraph 𝒞) {x : V} (hx : x ∈ D.centers) (hleaf : D.leaves x = ∅) :
    {x} ∈ 𝒞 := by
  rcases (isNormalCovering_def G 𝒞 𝒮).mp h.1 with ⟨uC, _, _, _, _⟩
  rcases Set.mem_sUnion.mp (uC ▸ Set.mem_univ x) with ⟨C, hCm, hxC⟩
  rcases h.2.1 C hCm with h1 | h2
  · rcases Set.ncard_eq_one.mp h1 with ⟨z, rfl⟩
    have hxz : x = z := Set.mem_singleton_iff.mp hxC
    rwa [hxz]
  · exfalso
    rcases Set.ncard_eq_two.mp h2 with ⟨a, b, hab, rfl⟩
    have hadj : D.edgeGraph.Adj a b := by
      rw [hD, starCoverGraph_adj]
      exact ⟨hab, hCm⟩
    rcases hxC with rfl | hxb
    · rcases hadj with ⟨_, hb⟩ | ⟨hb, ha⟩
      · exact Set.notMem_empty b (hleaf ▸ hb)
      · exact D.notMem_centers_of_mem_leaves hb ha hx
    · have hxb' : x = b := Set.mem_singleton_iff.mp hxb
      subst hxb'
      rcases hadj.symm with ⟨_, ha⟩ | ⟨ha, hb⟩
      · exact Set.notMem_empty a (hleaf ▸ ha)
      · exact D.notMem_centers_of_mem_leaves ha hb hx

/-- Every star edge joining `x ∈ D.centers` to `y ∈ D.leaves x` belongs to `𝒞` whenever
`D.edgeGraph = starCoverGraph 𝒞`. -/
theorem StarDecomposition.pair_mem_of_mem_leaves {𝒞 : Set (Set V)}
    {D : StarDecomposition (starCoverGraph 𝒞)}
    (hD : D.edgeGraph = starCoverGraph 𝒞) {x y : V} (hx : x ∈ D.centers) (hy : y ∈ D.leaves x) :
    {x, y} ∈ 𝒞 := by
  have hadj : (starCoverGraph 𝒞).Adj x y := by
    rw [← hD, StarDecomposition.edgeGraph_adj]
    exact Or.inl ⟨hx, hy⟩
  exact hadj.2

/-- Given any star covering `(𝒞, 𝒮)` of `G`, any associated star
decomposition `D` of `starCoverGraph 𝒞`, and any out-section `X` of the lifted star decomposition
`D.ofLE h.starCoverGraph_le` on `G`, the union of leaves `⋃ x ∈ X, D.leaves x` is an independent
set of `G`. -/
theorem IsStarCovering.isIndepSet_biUnion_leaves_of_isOutSection {G : SimpleGraph V}
    {𝒞 𝒮 : Set (Set V)} (h : IsStarCovering G 𝒞 𝒮)
    {D : StarDecomposition (starCoverGraph 𝒞)} (hD : D.edgeGraph = starCoverGraph 𝒞)
    {X : Set V} (hX : (D.ofLE h.starCoverGraph_le).IsOutSection X) :
    G.IsIndepSet (⋃ x ∈ X, D.leaves x) := by
  let DG : StarDecomposition G := D.ofLE h.starCoverGraph_le
  rcases (isNormalCovering_def G 𝒞 𝒮).mp h.1 with ⟨_, uS, _, hind, hinter⟩
  rcases hX with ⟨hXc, v, hv, hreach⟩
  by_cases hleaf : (D.leaves v).Nonempty
  · rcases hleaf with ⟨w₀, hw₀⟩
    rcases Set.mem_sUnion.mp (uS ▸ Set.mem_univ w₀) with ⟨I, hIm, hw₀I⟩
    have hInd : G.IsIndepSet I := hind I hIm
    have hvNotI : v ∉ I := by
      intro hvI
      have hadj : G.Adj v w₀ := DG.adj_of_mem_leaves hv hw₀
      exact hInd hvI hw₀I hadj.ne hadj
    have hprop : ∀ x : V, Relation.ReflTransGen DG.digraph.Adj v x →
        x ∈ D.centers → x ∉ I ∧ D.leaves x ⊆ I := by
      intro x hx_reach
      induction hx_reach with
      | refl =>
        intro _
        refine ⟨hvNotI, fun u hu ↦ ?_⟩
        have hpair : {v, u} ∈ 𝒞 := D.pair_mem_of_mem_leaves hD hv hu
        rcases hinter {v, u} hpair I hIm with ⟨z, hzC, hzI⟩
        rcases hzC with rfl | hzu
        · exact (hvNotI hzI).elim
        · rwa [Set.mem_singleton_iff.mp hzu] at hzI
      | @tail a b _ hab ih =>
        intro hb_c
        rcases hab with ⟨ha_c, _, _, w, hw_a, hadj_wb⟩
        rcases ih ha_c with ⟨_, hleaves_a⟩
        have hwI : w ∈ I := hleaves_a hw_a
        have hbNotI : b ∉ I := fun hbI ↦ hInd hwI hbI hadj_wb.ne hadj_wb
        refine ⟨hbNotI, fun u hu ↦ ?_⟩
        have hpair : {b, u} ∈ 𝒞 := D.pair_mem_of_mem_leaves hD hb_c hu
        rcases hinter {b, u} hpair I hIm with ⟨z, hzC, hzI⟩
        rcases hzC with rfl | hzu
        · exact (hbNotI hzI).elim
        · rwa [Set.mem_singleton_iff.mp hzu] at hzI
    have hsub : (⋃ x ∈ X, D.leaves x) ⊆ I := by
      intro u hu
      rcases Set.mem_iUnion₂.mp hu with ⟨x, hxX, hux⟩
      exact (hprop x (hreach x hxX) (hXc hxX)).2 hux
    exact fun a ha b hb hne ↦ hInd (hsub ha) (hsub hb) hne
  · rw [Set.not_nonempty_iff_eq_empty] at hleaf
    have hsub : (⋃ x ∈ X, D.leaves x) = ∅ := by
      ext u
      simp only [Set.mem_iUnion, exists_prop, Set.mem_empty_iff_false, iff_false, not_exists,
        not_and]
      intro x hxX hux
      have hxv : x = v := by
        have honly : ∀ a : V, Relation.ReflTransGen DG.digraph.Adj v a → a = v := by
          intro a hr
          induction hr with
          | refl => rfl
          | @tail b c _ hbc ih =>
            subst ih
            rcases hbc with ⟨_, _, _, w, hw, _⟩
            exact (Set.notMem_empty w (hleaf ▸ hw)).elim
        exact honly x (hreach x hxX)
      subst hxv
      exact Set.notMem_empty u (hleaf ▸ hux)
    rw [hsub]
    intro x hx
    exact (Set.notMem_empty x hx).elim

private lemma eq_of_mem_of_ncard_le_one [Finite V] {S : Set V} (hS : S.ncard ≤ 1)
    {a b : V} (ha : a ∈ S) (hb : b ∈ S) : a = b := by
  have he : S.encard ≤ 1 := by
    rw [← S.toFinite.cast_ncard_eq]
    exact_mod_cast hS
  exact Set.encard_le_one_iff.mp he a b ha hb

private lemma starDecomposition_of_no_adj_deg_two [Finite V] (H : SimpleGraph V)
    (hTF : H.CliqueFree 3)
    (hdeg : ∀ u v : V, H.Adj u v → (H.neighborSet u).ncard ≤ 1 ∨ (H.neighborSet v).ncard ≤ 1) :
    ∃ D : StarDecomposition H, D.edgeGraph = H := by
  classical
  cases nonempty_fintype V
  have choose_center : ∀ K : H.ConnectedComponent,
      ∃ c ∈ K.supp, ∀ u v : V, u ∈ K.supp → v ∈ K.supp →
        (H.Adj u v ↔ (u = c ∧ H.Adj c v) ∨ (v = c ∧ H.Adj c u)) := by
    intro K
    by_cases hex : ∃ c ∈ K.supp, 2 ≤ (H.neighborSet c).ncard
    · rcases hex with ⟨c, hcK, hc2⟩
      have hnb_eq : ∀ w : V, H.Adj c w → H.neighborSet w = {c} := by
        intro w hcw
        have hw1 : (H.neighborSet w).ncard ≤ 1 := by
          rcases hdeg c w hcw with hc1 | hw1
          · omega
          · exact hw1
        have hcw' : c ∈ H.neighborSet w := hcw.symm
        ext z
        simp only [Set.mem_singleton_iff]
        exact ⟨fun hz ↦ eq_of_mem_of_ncard_le_one hw1 hz hcw', fun hzc ↦ hzc ▸ hcw'⟩
      have hsupp_rt : ∀ u : V, Relation.ReflTransGen H.Adj c u → u = c ∨ H.Adj c u := by
        intro u hrt
        induction hrt with
        | refl => exact Or.inl rfl
        | @tail x y _ hxy ih2 =>
          rcases ih2 with rfl | hcx
          · exact Or.inr hxy
          · have hyc : y ∈ ({c} : Set V) := hnb_eq x hcx ▸ hxy
            exact Or.inl (Set.mem_singleton_iff.mp hyc)
      have hsupp_sub : ∀ u ∈ K.supp, u = c ∨ H.Adj c u := fun u huK ↦
        hsupp_rt u ((reachable_iff_reflTransGen c u).mp (K.reachable_of_mem_supp hcK huK))
      refine ⟨c, hcK, fun u v huK hvK ↦ ⟨fun huv ↦ ?_, fun h ↦ ?_⟩⟩
      · rcases hsupp_sub u huK with rfl | hcu
        · exact Or.inl ⟨rfl, huv⟩
        · rcases hsupp_sub v hvK with rfl | hcv
          · exact Or.inr ⟨rfl, huv.symm⟩
          · exfalso
            refine hTF {c, u, v} ⟨?_, ?_⟩
            · simp only [Finset.coe_insert, Finset.coe_singleton]
              intro x hx y hy hne
              rcases hx with rfl | rfl | hx' <;> rcases hy with rfl | rfl | hy'
              all_goals
                try exact (hne rfl).elim
                try exact hcu
                try exact hcu.symm
              · rw [Set.mem_singleton_iff.mp hy']; exact hcv
              · rw [Set.mem_singleton_iff.mp hy']; exact huv
              · rw [Set.mem_singleton_iff.mp hx']; exact hcv.symm
              · rw [Set.mem_singleton_iff.mp hx']; exact huv.symm
              · exact (hne ((Set.mem_singleton_iff.mp hx').trans
                  (Set.mem_singleton_iff.mp hy').symm)).elim
            · have hcu_ne : c ≠ u := hcu.ne
              have hcv_ne : c ≠ v := hcv.ne
              have huv_ne : u ≠ v := huv.ne
              simp [hcu_ne, hcv_ne, huv_ne]
      · rcases h with ⟨rfl, hcv⟩ | ⟨rfl, hcu⟩
        · exact hcv
        · exact hcu.symm
    · push Not at hex
      let c := K.nonempty_supp.some
      have hcK : c ∈ K.supp := K.nonempty_supp.some_mem
      have hsupp_rt : ∀ u : V, Relation.ReflTransGen H.Adj c u → u = c ∨ H.Adj c u := by
        intro u hrt
        induction hrt with
        | refl => exact Or.inl rfl
        | @tail x y _ hxy ih =>
          rcases ih with rfl | hcx
          · exact Or.inr hxy
          · have hxK : x ∈ K.supp := K.mem_supp_of_adj_mem_supp hcK hcx
            have hx1 : (H.neighborSet x).ncard ≤ 1 := Nat.lt_succ_iff.mp (hex x hxK)
            exact Or.inl (eq_of_mem_of_ncard_le_one hx1 hxy hcx.symm)
      have hsupp_sub : ∀ u ∈ K.supp, u = c ∨ H.Adj c u := fun u huK ↦
        hsupp_rt u ((reachable_iff_reflTransGen c u).mp (K.reachable_of_mem_supp hcK huK))
      refine ⟨c, hcK, fun u v huK hvK ↦ ⟨fun huv ↦ ?_, fun h ↦ ?_⟩⟩
      · rcases hsupp_sub u huK with rfl | hcu
        · exact Or.inl ⟨rfl, huv⟩
        · rcases hsupp_sub v hvK with rfl | hcv
          · exact Or.inr ⟨rfl, huv.symm⟩
          · have hc1 : (H.neighborSet c).ncard ≤ 1 := Nat.lt_succ_iff.mp (hex c hcK)
            exact (huv.ne (eq_of_mem_of_ncard_le_one hc1 hcu hcv)).elim
      · rcases h with ⟨rfl, hcv⟩ | ⟨rfl, hcu⟩
        · exact hcv
        · exact hcu.symm
  choose center hc_mem hc_adj using choose_center
  have hc_comp : ∀ K : H.ConnectedComponent, H.connectedComponentMk (center K) = K :=
    fun K ↦ (K.mem_supp_iff _).mp (hc_mem K)
  let Cset : Set V := Set.range center
  let Lfun : V → Set V := fun x ↦ if x ∈ Cset then H.neighborSet x else ∅
  have hstar_eq_supp : ∀ K : H.ConnectedComponent,
      insert (center K) (Lfun (center K)) = K.supp := by
    intro K
    have hmemC : center K ∈ Cset := ⟨K, rfl⟩
    ext v
    simp only [Lfun, hmemC, ↓reduceIte, Set.mem_insert_iff, mem_neighborSet]
    constructor
    · rintro (rfl | hcv)
      · exact hc_mem K
      · exact K.mem_supp_of_adj_mem_supp (hc_mem K) hcv
    · intro hvK
      have hrt := (reachable_iff_reflTransGen (center K) v).mp
        (K.reachable_of_mem_supp (hc_mem K) hvK)
      cases hrt with
      | refl => exact Or.inl rfl
      | @tail a _ hca hav =>
        have haK : a ∈ K.supp := by
          rw [K.mem_supp_iff, ← hc_comp K]
          exact ConnectedComponent.sound ((reachable_iff_reflTransGen _ _).mpr hca).symm
        rcases (hc_adj K a v haK hvK).mp hav with ⟨rfl, hcv⟩ | ⟨rfl, _⟩
        · exact Or.inr hcv
        · exact Or.inl rfl
  let D : StarDecomposition H :=
    { centers := Cset
      leaves := Lfun
      leaves_eq_empty_of_notMem := fun x hx ↦ by simp [Lfun, hx]
      notMem_leaves_self := fun x ↦ by simp only [Lfun]; split_ifs <;> simp
      adj_of_mem_leaves := fun x y hx hy ↦ by simpa [Lfun, hx] using hy
      pairwiseDisjoint_starVerts := by
        rintro _ ⟨K₁, rfl⟩ _ ⟨K₂, rfl⟩ hne
        dsimp only [Function.onFun]
        rw [hstar_eq_supp K₁, hstar_eq_supp K₂, Set.disjoint_left]
        intro v hv1 hv2
        exact hne (congrArg center (ConnectedComponent.eq_of_common_vertex hv1 hv2))
      biUnion_starVerts := by
        ext v
        simp only [Set.mem_iUnion, exists_prop, Set.mem_univ, iff_true]
        refine ⟨center (H.connectedComponentMk v), ⟨H.connectedComponentMk v, rfl⟩, ?_⟩
        rw [hstar_eq_supp]
        exact ConnectedComponent.connectedComponentMk_mem }
  refine ⟨D, ?_⟩
  ext u v
  simp only [StarDecomposition.edgeGraph_adj, D, Lfun]
  constructor
  · rintro (⟨huC, hv⟩ | ⟨hvC, hu⟩)
    · simpa [huC] using hv
    · exact (by simpa [hvC] using hu : H.Adj v u).symm
  · intro huv
    have huK : u ∈ (H.connectedComponentMk u).supp := ConnectedComponent.connectedComponentMk_mem
    have hvK : v ∈ (H.connectedComponentMk u).supp :=
      (H.connectedComponentMk u).mem_supp_of_adj_mem_supp huK huv
    rcases (hc_adj (H.connectedComponentMk u) u v huK hvK).mp huv with ⟨hueq, hcv⟩ | ⟨hveq, hcu⟩
    · have hC : center (H.connectedComponentMk u) ∈ Cset := ⟨H.connectedComponentMk u, rfl⟩
      rw [hueq]
      exact Or.inl ⟨hC, by simpa [hC] using hcv⟩
    · have hC : center (H.connectedComponentMk u) ∈ Cset := ⟨H.connectedComponentMk u, rfl⟩
      rw [hveq]
      exact Or.inr ⟨hC, by simpa [hC] using hcu⟩

private lemma clique_ncard_one_or_two [Finite V] {G : SimpleGraph V} (hTF : G.CliqueFree 3)
    {C : Set V} (hcl : G.IsClique C) (hne : C.Nonempty) : C.ncard = 1 ∨ C.ncard = 2 := by
  classical
  cases nonempty_fintype V
  have hpos : 1 ≤ C.ncard := by
    have hlt : 0 < C.ncard := (Set.ncard_pos (Set.toFinite C)).mpr hne
    omega
  have hle2 : C.ncard ≤ 2 := by
    by_contra! hgt
    obtain ⟨T, hTC, hTcard⟩ := Set.exists_subset_encard_eq
      (show (3 : ℕ∞) ≤ C.encard by rw [← C.toFinite.cast_ncard_eq]; exact_mod_cast hgt)
    have hTn : T.ncard = 3 := by rw [Set.ncard_def, hTcard]; rfl
    refine hTF T.toFinset ⟨by simpa using hcl.subset hTC, ?_⟩
    rw [← Set.ncard_eq_toFinset_card', hTn]
  omega

private lemma exists_isStarCovering_of_isEmpty (G : SimpleGraph V) (hEmptyV : IsEmpty V) :
    ∃ (𝒞 𝒮 : Set (Set V)) (D : StarDecomposition (starCoverGraph 𝒞)),
      IsStarCovering G 𝒞 𝒮 ∧ D.edgeGraph = starCoverGraph 𝒞 ∧ D.centers.ncard ≤ G.indepNum := by
  let D : StarDecomposition (starCoverGraph (∅ : Set (Set V))) :=
    { centers := ∅
      leaves := fun _ ↦ ∅
      leaves_eq_empty_of_notMem := fun _ _ ↦ rfl
      notMem_leaves_self := fun _ ↦ Set.notMem_empty _
      adj_of_mem_leaves := fun x _ hx ↦ (Set.notMem_empty x hx).elim
      pairwiseDisjoint_starVerts := by simp
      biUnion_starVerts := by ext x; exact hEmptyV.elim x }
  have hD : D.edgeGraph = starCoverGraph ∅ := by ext x; exact hEmptyV.elim x
  have hNC : IsNormalCovering G ∅ ∅ := (isNormalCovering_def G ∅ ∅).mpr
    ⟨by ext x; exact hEmptyV.elim x, by ext x; exact hEmptyV.elim x, by simp, by simp, by simp⟩
  exact ⟨∅, ∅, D, ⟨hNC, by simp, by simp, D, hD⟩, hD, by simp [D]⟩

/-- Every finite normal triangle-free graph `G`
admits a star covering `(𝒞, 𝒮)` and an associated star decomposition `D` of `starCoverGraph 𝒞`
containing at most `G.indepNum` stars (`D.centers.ncard ≤ G.indepNum`). -/
theorem IsNormal.exists_isStarCovering_of_cliqueFree_three [Finite V] {G : SimpleGraph V}
    (hN : IsNormal G) (hTF : G.CliqueFree 3) :
    ∃ (𝒞 𝒮 : Set (Set V)) (D : StarDecomposition (starCoverGraph 𝒞)),
      IsStarCovering G 𝒞 𝒮 ∧ D.edgeGraph = starCoverGraph 𝒞 ∧ D.centers.ncard ≤ G.indepNum := by
  classical
  by_cases hV : Nonempty V
  · cases nonempty_fintype V
    rcases (isNormal_iff G).mp hN with ⟨𝒞₀, 𝒮, uC₀, uS, cl₀, ind, inter₀⟩
    obtain ⟨v₀⟩ := hV
    rcases Set.mem_sUnion.mp (uS ▸ Set.mem_univ v₀) with ⟨S₀, hS₀m, _⟩
    have hC₀_card : ∀ C ∈ 𝒞₀, C.ncard = 1 ∨ C.ncard = 2 := fun C hCm ↦
      let ⟨x, hxC⟩ := inter₀ C hCm S₀ hS₀m
      clique_ncard_one_or_two hTF (cl₀ C hCm) ⟨x, hxC.1⟩
    let 𝒞₁ : Set (Set V) := {C ∈ 𝒞₀ | C.ncard = 2 ∨
      (C.ncard = 1 ∧ ∀ C' ∈ 𝒞₀, C'.ncard = 2 → ¬ C ⊆ C')}
    let Good (𝒞' : Set (Set V)) : Prop :=
      IsNormalCovering G 𝒞' 𝒮 ∧
        (∀ C ∈ 𝒞', C.ncard = 1 ∨ C.ncard = 2) ∧
        (∀ x : V, {x} ∈ 𝒞' → ∀ C ∈ 𝒞', C.ncard = 2 → x ∉ C)
    have hGood₁ : Good 𝒞₁ := by
      refine ⟨(isNormalCovering_def G 𝒞₁ 𝒮).mpr
        ⟨?_, uS, fun C hC ↦ cl₀ C hC.1, ind, fun C hC ↦ inter₀ C hC.1⟩, ?_, ?_⟩
      · ext x
        simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
        by_cases hex2 : ∃ C' ∈ 𝒞₀, C'.ncard = 2 ∧ x ∈ C'
        · rcases hex2 with ⟨C', hC'm, hC'2, hxC'⟩
          exact ⟨C', ⟨hC'm, Or.inl hC'2⟩, hxC'⟩
        · push Not at hex2
          rcases Set.mem_sUnion.mp (uC₀ ▸ Set.mem_univ x) with ⟨C, hCm, hxC⟩
          rcases hC₀_card C hCm with h1 | h2
          · rcases Set.ncard_eq_one.mp h1 with ⟨z, rfl⟩
            have hxz : x = z := Set.mem_singleton_iff.mp hxC
            subst hxz
            refine ⟨{x}, ⟨hCm, Or.inr ⟨Set.ncard_singleton x, ?_⟩⟩, rfl⟩
            intro C' hC'm hC'2 hsub
            exact hex2 C' hC'm hC'2 (hsub rfl)
          · exact (hex2 C hCm h2 hxC).elim
      · intro C hC
        rcases hC.2 with h2 | ⟨h1, _⟩
        · exact Or.inr h2
        · exact Or.inl h1
      · intro x hx C hC hC2 hxC
        rcases hx.2 with h2 | ⟨_, hnot⟩
        · rw [Set.ncard_singleton] at h2; omega
        · exact hnot C hC.1 hC2 (Set.singleton_subset_iff.mpr hxC)
    let measure (𝒞' : Set (Set V)) : ℕ := (starCoverGraph 𝒞').edgeSet.ncard
    obtain ⟨𝒞, hGood, hmin⟩ := WellFounded.has_min
      (InvImage.wf measure Nat.lt_wfRel.wf) {𝒞' | Good 𝒞'} ⟨𝒞₁, hGood₁⟩
    rcases (isNormalCovering_def G 𝒞 𝒮).mp hGood.1 with ⟨uC, _, clC, _, interC⟩
    let H := starCoverGraph 𝒞
    have hH_le : H ≤ G := starCoverGraph_le_of_isClique clC
    have hH_tf : H.CliqueFree 3 := hTF.anti hH_le
    have hdeg : ∀ u v : V, H.Adj u v →
        (H.neighborSet u).ncard ≤ 1 ∨ (H.neighborSet v).ncard ≤ 1 := by
      intro u v huv
      by_contra! hboth
      have hu2 : 1 < (H.neighborSet u).ncard := hboth.1
      have hv2 : 1 < (H.neighborSet v).ncard := hboth.2
      obtain ⟨u', hu'n, hu'v⟩ := Set.exists_ne_of_one_lt_encard
        (by rw [← (H.neighborSet u).toFinite.cast_ncard_eq]; exact_mod_cast hu2) v
      obtain ⟨v', hv'n, hv'u⟩ := Set.exists_ne_of_one_lt_encard
        (by rw [← (H.neighborSet v).toFinite.cast_ncard_eq]; exact_mod_cast hv2) u
      let 𝒞' := 𝒞 \ {{u, v}}
      have hGood' : Good 𝒞' := by
        refine ⟨(isNormalCovering_def G 𝒞' 𝒮).mpr
          ⟨?_, uS, fun C hC ↦ clC C hC.1, ind, fun C hC ↦ interC C hC.1⟩,
          fun C hC ↦ hGood.2.1 C hC.1,
          fun x hx C hC hC2 ↦ hGood.2.2 x hx.1 C hC.1 hC2⟩
        ext z
        simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
        by_cases hzu : z = u
        · subst hzu
          refine ⟨{z, u'}, ⟨hu'n.2, ?_⟩, Set.mem_insert z _⟩
          intro heq
          have hu'mem : u' ∈ ({z, v} : Set V) := Set.mem_singleton_iff.mp heq ▸ by simp
          rcases hu'mem with rfl | h'
          · exact hu'n.1 rfl
          · exact hu'v (Set.mem_singleton_iff.mp h')
        · by_cases hzv : z = v
          · subst hzv
            refine ⟨{z, v'}, ⟨hv'n.2, ?_⟩, Set.mem_insert z _⟩
            intro heq
            have hv'mem : v' ∈ ({u, z} : Set V) := Set.mem_singleton_iff.mp heq ▸ by simp
            rcases hv'mem with rfl | h'
            · exact hv'u rfl
            · exact hv'n.1 (Set.mem_singleton_iff.mp h').symm
          · rcases Set.mem_sUnion.mp (uC ▸ Set.mem_univ z) with ⟨C, hCm, hzC⟩
            refine ⟨C, ⟨hCm, ?_⟩, hzC⟩
            intro heq
            rcases Set.mem_singleton_iff.mp heq ▸ hzC with rfl | h'
            · exact hzu rfl
            · exact hzv (Set.mem_singleton_iff.mp h')
      have hsub_edge : (starCoverGraph 𝒞').edgeSet ⊂ H.edgeSet := by
        refine ⟨?_, ?_⟩
        · intro e he
          induction e using Sym2.ind with | _ a b =>
          simp only [mem_edgeSet, starCoverGraph_adj] at he ⊢
          exact ⟨he.1, he.2.1⟩
        · intro hall
          have huv_mem : s(u, v) ∈ (starCoverGraph 𝒞').edgeSet :=
            hall (by simpa [mem_edgeSet] using huv)
          simp only [mem_edgeSet, starCoverGraph_adj, 𝒞', Set.mem_sdiff,
            Set.mem_singleton_iff, not_true_eq_false, and_false] at huv_mem
      have hlt : measure 𝒞' < measure 𝒞 := Set.Finite.encard_lt_encard (Set.toFinite _) hsub_edge
        |> fun h ↦ by
          rw [← (starCoverGraph 𝒞').edgeSet.toFinite.cast_ncard_eq,
            ← H.edgeSet.toFinite.cast_ncard_eq] at h
          exact_mod_cast h
      exact hmin 𝒞' hGood' hlt
    obtain ⟨D, hD⟩ := starDecomposition_of_no_adj_deg_two H hH_tf hdeg
    have hStar : IsStarCovering G 𝒞 𝒮 := ⟨hGood.1, hGood.2.1, hGood.2.2, D, hD⟩
    have hhit : ∀ x : D.centers, ∃ z : V, z ∈ D.starVerts x.1 ∧ z ∈ S₀ := by
      intro ⟨x, hx⟩
      by_cases hleaf : (D.leaves x).Nonempty
      · rcases hleaf with ⟨y, hy⟩
        have hpair : {x, y} ∈ 𝒞 := D.pair_mem_of_mem_leaves hD hx hy
        rcases interC {x, y} hpair S₀ hS₀m with ⟨z, hzC, hzS⟩
        refine ⟨z, ?_, hzS⟩
        rcases hzC with hzx | hzy
        · rw [hzx]; exact Set.mem_insert x _
        · exact Set.mem_insert_of_mem x ((Set.mem_singleton_iff.mp hzy) ▸ hy)
      · rw [Set.not_nonempty_iff_eq_empty] at hleaf
        have hsing : {x} ∈ 𝒞 := hStar.singleton_mem_of_leaves_eq_empty hD hx hleaf
        rcases interC {x} hsing S₀ hS₀m with ⟨z, hzC, hzS⟩
        rw [Set.mem_singleton_iff.mp hzC] at hzS
        exact ⟨x, Set.mem_insert x _, hzS⟩
    choose φ hφstar hφS using hhit
    have hφ_inj : Function.Injective φ := by
      intro x y hxy
      ext1
      exact D.center_eq_of_mem_starVerts x.2 y.2 (hφstar x) (hxy ▸ hφstar y)
    have hcard_le_S₀ : D.centers.ncard ≤ S₀.ncard := by
      have himg : Set.range φ ⊆ S₀ := by rintro _ ⟨x, rfl⟩; exact hφS x
      calc
        D.centers.ncard = Fintype.card D.centers := (Set.fintypeCard_eq_ncard _).symm
        _ = (Set.range φ).ncard := by
          rw [Set.ncard_range_of_injective hφ_inj, Nat.card_eq_fintype_card]
        _ ≤ S₀.ncard := Set.ncard_le_ncard himg
    have hS₀_le_alpha : S₀.ncard ≤ G.indepNum := by
      rw [Set.ncard_eq_toFinset_card']
      exact (show G.IsIndepSet (S₀.toFinset : Set V) by simpa using ind S₀ hS₀m).card_le_indepNum
    exact ⟨𝒞, 𝒮, D, hStar, hD, hcard_le_S₀.trans hS₀_le_alpha⟩
  · exact exists_isStarCovering_of_isEmpty G (not_nonempty_iff.mp hV)

end StarDecomposition

end PaperLib.SimpleGraph
