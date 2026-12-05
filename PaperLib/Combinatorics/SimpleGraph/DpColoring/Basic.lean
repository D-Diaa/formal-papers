module

public import PaperLib.Combinatorics.SimpleGraph.DPColoring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# DP-Coloring and Multiple DP-Coloring of Simple Graphs

Reusable foundations for DP-coloring (correspondence coloring) and multiple
`(f, g)`-DP-coloring of simple graphs (`SimpleGraph V`).

## Main declarations

* `SimpleGraph.DpCover`: DP-cover structure `(graph, list)` over `G : SimpleGraph V`.
* `SimpleGraph.DpCover.pairwise_disjoint`, `SimpleGraph.DpCover.iUnion_eq_univ`,
  `SimpleGraph.DpCover.partOf`, `SimpleGraph.DpCover.mem_list_partOf`,
  `SimpleGraph.DpCover.partOf_eq_iff`, `SimpleGraph.DpCover.partOf_adj`,
  `SimpleGraph.DpCover.equivSigma`.
* `SimpleGraph.DpCover.IsCoverSize`, `SimpleGraph.DpCover.IsQuasiIndep`,
  `SimpleGraph.DpCover.IsColoring`, `SimpleGraph.DpCover.IsVertexColoring`,
  `SimpleGraph.DpCover.IsColorable`, `SimpleGraph.DpCover.IsVertexColoring.toIsColoring`,
  `SimpleGraph.DpCover.IsColoring.toIsVertexColoring`,
  `SimpleGraph.DpCover.isColorable_iff_exists_isVertexColoring`.
* `SimpleGraph.IsMultiDpColorable`, `SimpleGraph.isMultiDpColorable_one_iff_isDPColorable`,
  `SimpleGraph.isMultiDpColorable_iff_forall_type`.
* `SimpleGraph.DpCover.mapEquiv`, `SimpleGraph.DpCover.comapIso`,
  `SimpleGraph.Iso.isMultiDpColorable_iff`, `SimpleGraph.DpCover.induce`,
  `SimpleGraph.DpCover.subcover`, `SimpleGraph.DpCover.deleteEdges`,
  `SimpleGraph.DpCover.monoGraph`, `SimpleGraph.IsMultiDpColorable.mono_graph`,
  `SimpleGraph.IsMultiDpColorable.mono_left`, `SimpleGraph.IsMultiDpColorable.mono_right`,
  `SimpleGraph.IsMultiDpColorable.of_isEmpty`, `SimpleGraph.IsMultiDpColorable.of_subsingleton`,
  `SimpleGraph.DpCover.exists_saturating_supercover`,
  `SimpleGraph.IsMultiDpColorable.cons_vertex_of_safe`,
  `SimpleGraph.isMultiDpColorable_single_of_induce_exists_degree_le`,
  `SimpleGraph.isMultiDpColorable_single_of_forall_degree_le`,
  `SimpleGraph.isDPColorable_of_forall_degree_le`.
* Witnesses: `SimpleGraph.isDPColorable_completeGraph_fin_two_two`,
  `SimpleGraph.not_isDPColorable_completeGraph_fin_two_one`,
  `SimpleGraph.not_isDPColorable_completeGraph_fin_three_two`,
  `SimpleGraph.isMultiDpColorable_completeGraph_fin_two_four_two`.
-/

universe u v w

@[expose] public section

namespace SimpleGraph

/-! ### DP-Covers and Basic Partition API -/

/-- A DP-cover (correspondence cover) of `G : SimpleGraph V` on color type `C`, assigning to each
vertex `v : V` a finite list `list v : Finset C` forming a partition of `C` into cliques of
`graph`, with at most a matching of cross-edges over each edge of `G` and none over non-edges. -/
@[ext]
structure DpCover {V : Type*} (G : SimpleGraph V) (C : Type*) where
  /-- The cover graph on the color set `C`. -/
  graph : SimpleGraph C
  /-- The finite color list assigned to each vertex of `G`. -/
  list : V → Finset C
  /-- Every color belongs to the list of a unique vertex of `G`. -/
  existsUnique_mem : ∀ x : C, ∃! u : V, x ∈ list u
  /-- Every edge in the cover graph joins colors in the same list or over an edge of `G`. -/
  adj_imp : ∀ ⦃x y : C⦄ ⦃u v : V⦄, graph.Adj x y → x ∈ list u → y ∈ list v → u = v ∨ G.Adj u v
  /-- Each vertex list induces a clique in the cover graph. -/
  complete_part : ∀ (u : V) ⦃x y : C⦄, x ∈ list u → y ∈ list u → x ≠ y → graph.Adj x y
  /-- Over each edge of `G`, every color in one list has at most one neighbor in the other. -/
  matching_between : ∀ ⦃u v : V⦄, G.Adj u v →
    ∀ ⦃x y₁ y₂ : C⦄, x ∈ list u → y₁ ∈ list v → y₂ ∈ list v →
      graph.Adj x y₁ → graph.Adj x y₂ → y₁ = y₂

namespace DpCover

section Basic
variable {V C : Type*} {G : SimpleGraph V}

/-- If a color lies in two vertex lists of a DP-cover, those vertices coincide. -/
theorem eq_of_mem_list (ℋ : DpCover G C) {x : C} {u v : V}
    (hu : x ∈ ℋ.list u) (hv : x ∈ ℋ.list v) : u = v := (ℋ.existsUnique_mem x).unique hu hv

/-- The vertex lists of a DP-cover are pairwise disjoint. -/
theorem pairwise_disjoint (ℋ : DpCover G C) : Pairwise fun u v ↦ Disjoint (ℋ.list u) (ℋ.list v) :=
  fun _ _ hne ↦ Finset.disjoint_left.mpr fun _ hxu hxv ↦ hne (ℋ.eq_of_mem_list hxu hxv)

/-- The union of all vertex lists in a DP-cover is the entire color type. -/
theorem iUnion_eq_univ (ℋ : DpCover G C) : ⋃ u, (ℋ.list u : Set C) = Set.univ := by
  ext x; simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
  exact (ℋ.existsUnique_mem x).exists

/-- A DP-cover over a finite vertex type has a finite color type. -/
theorem finite_of_finite [Finite V] (ℋ : DpCover G C) : Finite C := by
  classical
  have := Fintype.ofFinite V
  rw [← Set.finite_univ_iff]
  refine (Finset.univ.biUnion ℋ.list).finite_toSet.subset fun x _ ↦ ?_
  obtain ⟨u, hu⟩ := (ℋ.existsUnique_mem x).exists
  exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, hu⟩)

/-- The unique vertex of `G` whose list contains `x : C`. -/
noncomputable def partOf (ℋ : DpCover G C) (x : C) : V := (ℋ.existsUnique_mem x).choose

/-- Definitional expansion of `SimpleGraph.DpCover.partOf`. -/
theorem partOf_def (ℋ : DpCover G C) (x : C) : ℋ.partOf x = (ℋ.existsUnique_mem x).choose := rfl

/-- Every color `x : C` belongs to the list of `ℋ.partOf x`. -/
@[simp] theorem mem_list_partOf (ℋ : DpCover G C) (x : C) : x ∈ ℋ.list (ℋ.partOf x) :=
  (ℋ.existsUnique_mem x).choose_spec.1

@[simp] theorem partOf_eq_iff {ℋ : DpCover G C} {x : C} {u : V} : ℋ.partOf x = u ↔ x ∈ ℋ.list u :=
  ⟨fun h ↦ h ▸ ℋ.mem_list_partOf x,
    fun hx ↦ ((ℋ.existsUnique_mem x).choose_spec.2 u hx).symm⟩

/-- An edge in the cover graph projects to equality or adjacency of parts in `G`. -/
theorem partOf_adj {ℋ : DpCover G C} {x y : C} (hxy : ℋ.graph.Adj x y) :
    ℋ.partOf x = ℋ.partOf y ∨ G.Adj (ℋ.partOf x) (ℋ.partOf y) :=
  ℋ.adj_imp hxy (ℋ.mem_list_partOf x) (ℋ.mem_list_partOf y)

/-- Distinct colors in the same part are adjacent in the cover graph. -/
theorem adj_of_partOf_eq {ℋ : DpCover G C} {x y : C}
    (hpart : ℋ.partOf x = ℋ.partOf y) (hne : x ≠ y) : ℋ.graph.Adj x y :=
  ℋ.complete_part (ℋ.partOf x) (ℋ.mem_list_partOf x) (partOf_eq_iff.mp hpart.symm) hne

private lemma sigma_equivFin_mk_eq {V C : Type*} {G : SimpleGraph V} (ℋ : DpCover G C)
    {u v : V} (huv : u = v) {x : C} (hx : x ∈ ℋ.list u) (hy : x ∈ ℋ.list v) :
    (⟨u, (ℋ.list u).equivFin ⟨x, hx⟩⟩ : Σ w : V, Fin (ℋ.list w).card) =
      ⟨v, (ℋ.list v).equivFin ⟨x, hy⟩⟩ := by
  subst huv; rfl

/-- Canonical bijection from the color type `C` of a DP-cover `ℋ` to the disjoint union of
indexed finite fibers `Σ v : V, Fin (ℋ.list v).card`. -/
noncomputable def equivSigma (ℋ : DpCover G C) : C ≃ Σ v : V, Fin (ℋ.list v).card where
  toFun x := ⟨ℋ.partOf x, (ℋ.list (ℋ.partOf x)).equivFin ⟨x, ℋ.mem_list_partOf x⟩⟩
  invFun p := ((ℋ.list p.1).equivFin.symm p.2).1
  left_inv x := by simp
  right_inv p := by
    rcases p with ⟨v, i⟩
    set y := (ℋ.list v).equivFin.symm i
    have hv : ℋ.partOf y.1 = v := partOf_eq_iff.mpr y.2
    exact (sigma_equivFin_mk_eq ℋ hv (ℋ.mem_list_partOf y.1) y.2).trans
      (congrArg (Sigma.mk v) ((ℋ.list v).equivFin.apply_symm_apply i))

end Basic

/-! ### Cover Sizes, Quasi-Independent Sets, and DP-Colorings -/

section ColoringDefs
variable {V C : Type*} {G : SimpleGraph V}

/-- Predicate that a DP-cover `ℋ` assigns `f v` colors to each vertex `v : V`. -/
def IsCoverSize (ℋ : DpCover G C) (f : V → ℕ) : Prop := ∀ v : V, (ℋ.list v).card = f v

theorem isCoverSize_def (ℋ : DpCover G C) (f : V → ℕ) :
    ℋ.IsCoverSize f = ∀ v : V, (ℋ.list v).card = f v := rfl

@[simp, grind =] theorem isCoverSize_iff {ℋ : DpCover G C} {f : V → ℕ} :
    ℋ.IsCoverSize f ↔ ∀ v : V, (ℋ.list v).card = f v := Iff.rfl

/-- A set `S : Set C` is quasi-independent in `ℋ` if every edge of `ℋ.graph` inside `S` lies
within a single vertex list. -/
def IsQuasiIndep (ℋ : DpCover G C) (S : Set C) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ℋ.graph.Adj x y → ∃ v : V, x ∈ ℋ.list v ∧ y ∈ ℋ.list v

theorem isQuasiIndep_def (ℋ : DpCover G C) (S : Set C) :
    ℋ.IsQuasiIndep S =
      ∀ x ∈ S, ∀ y ∈ S, ℋ.graph.Adj x y → ∃ v : V, x ∈ ℋ.list v ∧ y ∈ ℋ.list v := rfl

@[simp, grind =] theorem isQuasiIndep_iff {ℋ : DpCover G C} {S : Set C} :
    ℋ.IsQuasiIndep S ↔
      ∀ x ∈ S, ∀ y ∈ S, ℋ.graph.Adj x y → ∃ v : V, x ∈ ℋ.list v ∧ y ∈ ℋ.list v := Iff.rfl

/-- Characterization of quasi-independence via `partOf`. -/
theorem isQuasiIndep_iff_partOf {ℋ : DpCover G C} {S : Set C} :
    ℋ.IsQuasiIndep S ↔ ∀ x ∈ S, ∀ y ∈ S, ℋ.graph.Adj x y → ℋ.partOf x = ℋ.partOf y := by
  simp only [isQuasiIndep_iff, ← partOf_eq_iff]
  exact ⟨fun h x hx y hy hxy ↦ let ⟨_, h₁, h₂⟩ := h x hx y hy hxy; h₁.trans h₂.symm,
    fun h x hx y hy hxy ↦ ⟨ℋ.partOf x, rfl, (h x hx y hy hxy).symm⟩⟩

/-- Quasi-independence is downward closed under set inclusion. -/
theorem IsQuasiIndep.mono {ℋ : DpCover G C} {S T : Set C}
    (hsub : T ⊆ S) (hS : ℋ.IsQuasiIndep S) : ℋ.IsQuasiIndep T :=
  fun x hx y hy hxy ↦ hS x (hsub hx) y (hsub hy) hxy

/-- Two elements of a quasi-independent set in distinct vertex lists are non-adjacent. -/
theorem IsQuasiIndep.not_adj_of_mem {ℋ : DpCover G C} {S : Set C}
    (hS : ℋ.IsQuasiIndep S) {x y : C} {u v : V}
    (hx : x ∈ S) (hy : y ∈ S) (hxu : x ∈ ℋ.list u) (hyv : y ∈ ℋ.list v) (hne : u ≠ v) :
    ¬ ℋ.graph.Adj x y := fun hadj ↦
  let ⟨_, hxw, hyw⟩ := hS x hx y hy hadj
  hne ((ℋ.eq_of_mem_list hxu hxw).trans (ℋ.eq_of_mem_list hyw hyv))

/-- An `(ℋ, g)`-coloring is a finite quasi-independent color set `S` selecting `g v` colors
from each vertex list `ℋ.list v`. -/
def IsColoring (ℋ : DpCover G C) (g : V → ℕ) (S : Finset C) : Prop :=
  by classical exact ℋ.IsQuasiIndep (S : Set C) ∧ ∀ v : V, (S ∩ ℋ.list v).card = g v

theorem isColoring_def (ℋ : DpCover G C) (g : V → ℕ) (S : Finset C) :
    ℋ.IsColoring g S =
      (by classical exact ℋ.IsQuasiIndep (S : Set C) ∧ ∀ v : V, (S ∩ ℋ.list v).card = g v) := rfl

@[simp, grind =] theorem isColoring_iff [DecidableEq C] {ℋ : DpCover G C} {g : V → ℕ}
    {S : Finset C} :
    ℋ.IsColoring g S ↔ ℋ.IsQuasiIndep (S : Set C) ∧ ∀ v : V, (S ∩ ℋ.list v).card = g v := by
  cases Subsingleton.elim ‹DecidableEq C› (Classical.decEq C); rfl

/-- A vertex-indexed `(ℋ, g)`-coloring assigns to each vertex `v` a subset `φ v ⊆ ℋ.list v`
of cardinality `g v` with no cover-graph edges between adjacent vertices of `G`. -/
def IsVertexColoring (ℋ : DpCover G C) (g : V → ℕ) (φ : V → Finset C) : Prop :=
  (∀ v, φ v ⊆ ℋ.list v) ∧ (∀ v, (φ v).card = g v) ∧
    ∀ ⦃u v : V⦄, G.Adj u v → ∀ x ∈ φ u, ∀ y ∈ φ v, ¬ ℋ.graph.Adj x y

theorem isVertexColoring_def (ℋ : DpCover G C) (g : V → ℕ) (φ : V → Finset C) :
    ℋ.IsVertexColoring g φ =
      ((∀ v, φ v ⊆ ℋ.list v) ∧ (∀ v, (φ v).card = g v) ∧
        ∀ ⦃u v : V⦄, G.Adj u v → ∀ x ∈ φ u, ∀ y ∈ φ v, ¬ ℋ.graph.Adj x y) := rfl

@[simp, grind =] theorem isVertexColoring_iff {ℋ : DpCover G C} {g : V → ℕ} {φ : V → Finset C} :
    ℋ.IsVertexColoring g φ ↔
      (∀ v, φ v ⊆ ℋ.list v) ∧ (∀ v, (φ v).card = g v) ∧
        ∀ ⦃u v : V⦄, G.Adj u v → ∀ x ∈ φ u, ∀ y ∈ φ v, ¬ ℋ.graph.Adj x y := Iff.rfl

/-- A DP-cover `ℋ` is `g`-colorable if it admits an `(ℋ, g)`-coloring. -/
def IsColorable (ℋ : DpCover G C) (g : V → ℕ) : Prop := ∃ S : Finset C, ℋ.IsColoring g S

theorem isColorable_def (ℋ : DpCover G C) (g : V → ℕ) :
    ℋ.IsColorable g = ∃ S : Finset C, ℋ.IsColoring g S := rfl

@[simp, grind =] theorem isColorable_iff {ℋ : DpCover G C} {g : V → ℕ} :
    ℋ.IsColorable g ↔ ∃ S : Finset C, ℋ.IsColoring g S := Iff.rfl

/-- An `(ℋ, g)`-coloring induces a vertex-indexed `(ℋ, g)`-coloring by restriction. -/
theorem IsColoring.toIsVertexColoring [DecidableEq C] {ℋ : DpCover G C} {g : V → ℕ}
    {S : Finset C} (hS : ℋ.IsColoring g S) : ℋ.IsVertexColoring g (fun v ↦ S ∩ ℋ.list v) := by
  rw [isColoring_iff] at hS
  refine ⟨fun _ ↦ Finset.inter_subset_right, hS.2, fun u v huv x hx y hy ↦ ?_⟩
  rw [Finset.mem_inter] at hx hy; exact hS.1.not_adj_of_mem hx.1 hy.1 hx.2 hy.2 huv.ne

/-- Over a finite vertex type, a vertex-indexed `(ℋ, g)`-coloring yields an `(ℋ, g)`-coloring. -/
theorem IsVertexColoring.toIsColoring [Finite V] {ℋ : DpCover G C} {g : V → ℕ}
    {φ : V → Finset C} (hφ : ℋ.IsVertexColoring g φ) : ∃ S : Finset C, ℋ.IsColoring g S := by
  classical
  have := Fintype.ofFinite V
  refine ⟨Finset.univ.biUnion φ, isColoring_iff.mpr ⟨?_, fun v ↦ ?_⟩⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_biUnion, Finset.mem_coe, Finset.mem_univ, Set.mem_iUnion,
      exists_true_left] at hx hy
    obtain ⟨u, hxu⟩ := hx; obtain ⟨v, hyv⟩ := hy
    rcases ℋ.adj_imp hxy (hφ.1 u hxu) (hφ.1 v hyv) with rfl | huv
    · exact ⟨u, hφ.1 u hxu, hφ.1 u hyv⟩
    · exact absurd hxy (hφ.2.2 huv x hxu y hyv)
  · have hEq : Finset.univ.biUnion φ ∩ ℋ.list v = φ v := by
      ext x; simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨u, hxu⟩, hxv⟩ ↦ ℋ.eq_of_mem_list (hφ.1 u hxu) hxv ▸ hxu,
        fun hx ↦ ⟨⟨v, hx⟩, hφ.1 v hx⟩⟩
    rw [hEq, hφ.2.1 v]

/-- Over a finite vertex type, a vertex-indexed `(ℋ, g)`-coloring witnesses `g`-colorability. -/
theorem IsVertexColoring.toIsColorable [Finite V] {ℋ : DpCover G C} {g : V → ℕ}
    {φ : V → Finset C} (hφ : ℋ.IsVertexColoring g φ) : ℋ.IsColorable g := hφ.toIsColoring

/-- Over a finite vertex type, `g`-colorability equals existence of a vertex-indexed coloring. -/
theorem isColorable_iff_exists_isVertexColoring [Finite V] {ℋ : DpCover G C} {g : V → ℕ} :
    ℋ.IsColorable g ↔ ∃ φ : V → Finset C, ℋ.IsVertexColoring g φ := by
  classical
  exact ⟨fun ⟨S, hS⟩ ↦ ⟨fun v ↦ S ∩ ℋ.list v, hS.toIsVertexColoring⟩,
    fun ⟨_, hφ⟩ ↦ hφ.toIsColorable⟩

end ColoringDefs
end DpCover

/-! ### Multi-DP-Colorability and DP-Colorability -/

section MultiDpColorable
variable {V : Type u}

/-- A graph `G` is `(f, g)`-DP-colorable if every `f`-cover of `G` (over any `C : Type u`) is
`g`-colorable. -/
def IsMultiDpColorable (G : SimpleGraph V) (f g : V → ℕ) : Prop :=
  ∀ {C : Type u} (ℋ : DpCover G C), ℋ.IsCoverSize f → ℋ.IsColorable g

theorem isMultiDpColorable_def (G : SimpleGraph V) (f g : V → ℕ) :
    G.IsMultiDpColorable f g =
      ∀ {C : Type u} (ℋ : DpCover G C), ℋ.IsCoverSize f → ℋ.IsColorable g := rfl

@[grind =] theorem isMultiDpColorable_iff {G : SimpleGraph V} {f g : V → ℕ} :
    G.IsMultiDpColorable f g ↔
      ∀ {C : Type u} (ℋ : DpCover G C), ℋ.IsCoverSize f → ℋ.IsColorable g := Iff.rfl

/-- For finite graphs, `(f, 1)`-DP-colorability coincides with `SimpleGraph.IsDPColorable f`
(`PaperLib.Combinatorics.SimpleGraph.DPColoring`). -/
theorem isMultiDpColorable_one_iff_isDPColorable [Finite V] {G : SimpleGraph V} {f : V → ℕ} :
    G.IsMultiDpColorable f (fun _ ↦ 1) ↔ G.IsDPColorable f := by
  classical
  constructor
  · intro h C
    let ℋ : DpCover G (Σ v : V, Fin (f v)) :=
      { graph :=
          { Adj p q := (p.1 = q.1 ∧ p.2.val ≠ q.2.val) ∨ C.graph.Adj p q
            symm := ⟨fun _ _ hpq ↦ hpq.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, h2.symm⟩)
              (fun hadj ↦ Or.inr hadj.symm)⟩
            loopless := ⟨fun p hp ↦ hp.elim (fun ⟨_, hne⟩ ↦ hne rfl)
              (fun hadj ↦ C.graph.loopless.irrefl p hadj)⟩ }
        list v := Finset.univ.map ⟨fun i ↦ ⟨v, i⟩, fun _ _ hi ↦ by cases hi; rfl⟩
        existsUnique_mem p := ⟨p.1, Finset.mem_map.mpr ⟨p.2, Finset.mem_univ p.2, rfl⟩,
          fun v hv ↦ by
            obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hv
            exact congrArg Sigma.fst hi⟩
        adj_imp p q u v hpq hpu hqv := by
          obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hpu
          obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hqv
          rcases hpq with ⟨huv, _⟩ | hadj
          · exact Or.inl huv
          · by_cases huv : u = v
            · exact Or.inl huv
            · refine Or.inr ?_
              by_contra hnadj
              exact C.not_adj_of_not_adj i j hnadj hadj
        complete_part u p q hpu hqu hne := by
          obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hpu
          obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hqu
          exact Or.inl ⟨rfl, fun hval ↦ hne (congrArg (Sigma.mk u) (Fin.ext hval))⟩
        matching_between u v huv p q₁ q₂ hpu hq₁ hq₂ hp₁ hp₂ := by
          obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hpu
          obtain ⟨j₁, _, rfl⟩ := Finset.mem_map.mp hq₁
          obtain ⟨j₂, _, rfl⟩ := Finset.mem_map.mp hq₂
          have hp₁' : C.graph.Adj ⟨u, i⟩ ⟨v, j₁⟩ :=
            hp₁.resolve_left fun ⟨huv', _⟩ ↦ huv.ne huv'
          have hp₂' : C.graph.Adj ⟨u, i⟩ ⟨v, j₂⟩ :=
            hp₂.resolve_left fun ⟨huv', _⟩ ↦ huv.ne huv'
          exact congrArg (Sigma.mk v) (C.adj_unique_right huv i j₁ j₂ hp₁' hp₂') }
    have hf : ℋ.IsCoverSize f := fun v ↦ by simp [ℋ]
    obtain ⟨φ, hφ⟩ := DpCover.isColorable_iff_exists_isVertexColoring.mp (h ℋ hf)
    rw [DpCover.isVertexColoring_iff] at hφ
    have hex : ∀ v : V, ∃ i : Fin (f v), (⟨v, i⟩ : Σ w : V, Fin (f w)) ∈ φ v := fun v ↦ by
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [hφ.2.1 v]; exact Nat.zero_lt_one)
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (hφ.1 v hp)
      exact ⟨i, hp⟩
    choose c hc using hex
    refine ⟨c, fun u v huv hadj ↦ hφ.2.2 huv _ (hc u) _ (hc v) (Or.inr hadj)⟩
  · intro h C ℋ hf
    let e : ∀ v : V, Fin (f v) ≃ ↥(ℋ.list v) := fun v ↦
      (finCongr (hf v).symm).trans (ℋ.list v).equivFin.symm
    let D : G.DPCover f :=
      { graph :=
          { Adj p q := p.1 ≠ q.1 ∧ ℋ.graph.Adj (e p.1 p.2).1 (e q.1 q.2).1
            symm := ⟨fun _ _ ⟨hne, hadj⟩ ↦ ⟨hne.symm, hadj.symm⟩⟩
            loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
        not_adj_same_fiber := fun v _ _ ⟨hne, _⟩ ↦ hne rfl
        not_adj_of_not_adj := fun {u v} i j hnadj ⟨hne, hadj⟩ ↦
          (ℋ.adj_imp hadj (e u i).2 (e v j).2).elim hne hnadj
        adj_unique_right := fun {u v} huv i j₁ j₂ ⟨_, h₁⟩ ⟨_, h₂⟩ ↦
          (e v).injective (Subtype.ext
            (ℋ.matching_between huv (e u i).2 (e v j₁).2 (e v j₂).2 h₁ h₂)) }
    obtain ⟨c, hc⟩ := h D
    refine DpCover.IsVertexColoring.toIsColorable
        (φ := fun v ↦ {(e v (c v)).1}) ⟨fun v x hx ↦ ?_, fun v ↦ Finset.card_singleton _, ?_⟩
    · rw [Finset.mem_singleton] at hx; exact hx ▸ (e v (c v)).2
    · intro u v huv x hx y hy hadj
      rw [Finset.mem_singleton] at hx hy; subst hx hy
      exact hc huv ⟨huv.ne, hadj⟩

end MultiDpColorable

/-! ### Constructions, Equivalence Transfers, and Universe Polymorphism -/

namespace DpCover
section MapAndIso
variable {V V' C D : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- Transport a DP-cover along a bijection `e : C ≃ D` of the color type. -/
def mapEquiv (ℋ : DpCover G C) (e : C ≃ D) : DpCover G D where
  graph := ℋ.graph.comap e.symm
  list v := (ℋ.list v).map e.toEmbedding
  existsUnique_mem y := by
    obtain ⟨u, hu, huniq⟩ := ℋ.existsUnique_mem (e.symm y)
    refine ⟨u, Finset.mem_map.mpr ⟨e.symm y, hu, e.apply_symm_apply y⟩, fun v hv ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv; exact huniq v (by simpa using hx)
  adj_imp x y u v hxy hxu hyv := by
    obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hxu; obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hyv
    simp only [comap_adj, Equiv.toEmbedding_apply, Equiv.symm_apply_apply] at hxy
    exact ℋ.adj_imp hxy hx' hy'
  complete_part u x y hxu hyv hne := by
    obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hxu; obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hyv
    simp only [comap_adj, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
    exact ℋ.complete_part u hx' hy' (fun h ↦ hne (congrArg e h))
  matching_between u v huv x y₁ y₂ hxu hy₁ hy₂ hx₁ hx₂ := by
    obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hxu; obtain ⟨y₁', hy₁', rfl⟩ := Finset.mem_map.mp hy₁
    obtain ⟨y₂', hy₂', rfl⟩ := Finset.mem_map.mp hy₂
    simp only [comap_adj, Equiv.toEmbedding_apply, Equiv.symm_apply_apply] at hx₁ hx₂
    exact congrArg e (ℋ.matching_between huv hx' hy₁' hy₂' hx₁ hx₂)

theorem mapEquiv_graph (ℋ : DpCover G C) (e : C ≃ D) :
    (ℋ.mapEquiv e).graph = ℋ.graph.comap e.symm := rfl

@[simp, grind =] theorem mapEquiv_adj {ℋ : DpCover G C} {e : C ≃ D} {x y : D} :
    (ℋ.mapEquiv e).graph.Adj x y ↔ ℋ.graph.Adj (e.symm x) (e.symm y) := Iff.rfl

theorem mapEquiv_list (ℋ : DpCover G C) (e : C ≃ D) (v : V) :
    (ℋ.mapEquiv e).list v = (ℋ.list v).map e.toEmbedding := rfl

@[simp, grind =] theorem mem_mapEquiv_list_iff {ℋ : DpCover G C} {e : C ≃ D} {v : V} {y : D} :
    y ∈ (ℋ.mapEquiv e).list v ↔ e.symm y ∈ ℋ.list v := by
  simp only [mapEquiv_list, Finset.mem_map, Equiv.toEmbedding_apply]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (e.symm_apply_apply x).symm ▸ hx,
    fun h ↦ ⟨e.symm y, h, e.apply_symm_apply y⟩⟩

@[simp] theorem partOf_mapEquiv (ℋ : DpCover G C) (e : C ≃ D) (y : D) :
    (ℋ.mapEquiv e).partOf y = ℋ.partOf (e.symm y) := by
  rw [partOf_eq_iff, mem_mapEquiv_list_iff, ← partOf_eq_iff]

theorem isCoverSize_mapEquiv_iff {ℋ : DpCover G C} {e : C ≃ D} {f : V → ℕ} :
    (ℋ.mapEquiv e).IsCoverSize f ↔ ℋ.IsCoverSize f := by simp [isCoverSize_iff, mapEquiv_list]

private lemma isColorable_mapEquiv_imp {ℋ : DpCover G C} {e : C ≃ D} {g : V → ℕ}
    (h : ℋ.IsColorable g) : (ℋ.mapEquiv e).IsColorable g := by
  classical
  obtain ⟨S, hS⟩ := h; rw [isColoring_iff] at hS
  refine ⟨S.map e.toEmbedding, isColoring_iff.mpr ⟨?_, fun v ↦ ?_⟩⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.toEmbedding_apply] at hx hy
    obtain ⟨x', hx', rfl⟩ := hx; obtain ⟨y', hy', rfl⟩ := hy
    obtain ⟨v, hxv, hyv⟩ := hS.1 x' hx' y' hy' (by simpa using hxy)
    exact ⟨v, mem_mapEquiv_list_iff.mpr (by simpa using hxv),
      mem_mapEquiv_list_iff.mpr (by simpa using hyv)⟩
  · have hEq : S.map e.toEmbedding ∩ (ℋ.mapEquiv e).list v = (S ∩ ℋ.list v).map e.toEmbedding := by
      ext y; simp [mapEquiv_list]
    rw [hEq, Finset.card_map, hS.2 v]

/-- Transporting a DP-cover along a color-set bijection preserves `g`-colorability. -/
theorem isColorable_mapEquiv_iff {ℋ : DpCover G C} {e : C ≃ D} {g : V → ℕ} :
    (ℋ.mapEquiv e).IsColorable g ↔ ℋ.IsColorable g := by
  refine ⟨fun h ↦ ?_, isColorable_mapEquiv_imp⟩
  have hcov : (ℋ.mapEquiv e).mapEquiv e.symm = ℋ := by
    ext x y <;> simp [mapEquiv_graph, mapEquiv_list]
  exact hcov ▸ isColorable_mapEquiv_imp (e := e.symm) h

/-- Pull back a DP-cover along a graph isomorphism `e : G' ≃g G`. -/
def comapIso (e : G' ≃g G) (ℋ : DpCover G C) : DpCover G' C where
  graph := ℋ.graph
  list v' := ℋ.list (e v')
  existsUnique_mem x := by
    obtain ⟨u, hu, huniq⟩ := ℋ.existsUnique_mem x
    exact ⟨e.symm u, by simpa using hu,
      fun v' hv' ↦ e.symm_apply_apply v' ▸ congrArg e.symm (huniq (e v') hv')⟩
  adj_imp _ _ _ _ hxy hxu hyv :=
    (ℋ.adj_imp hxy hxu hyv).elim (fun h ↦ Or.inl (e.injective h))
      (fun h ↦ Or.inr (e.map_adj_iff.mp h))
  complete_part u' := ℋ.complete_part (e u')
  matching_between _ _ huv := ℋ.matching_between (e.map_adj_iff.mpr huv)

@[simp] theorem comapIso_graph (e : G' ≃g G) (ℋ : DpCover G C) : (ℋ.comapIso e).graph = ℋ.graph :=
  rfl

@[simp] theorem comapIso_list (e : G' ≃g G) (ℋ : DpCover G C) (v' : V') :
    (ℋ.comapIso e).list v' = ℋ.list (e v') := rfl

theorem isCoverSize_comapIso_iff {e : G' ≃g G} {ℋ : DpCover G C} {f : V → ℕ} :
    (ℋ.comapIso e).IsCoverSize (f ∘ e) ↔ ℋ.IsCoverSize f := by
  simp only [isCoverSize_iff, comapIso_list, Function.comp_apply]
  exact ⟨fun h v ↦ by simpa using h (e.symm v), fun h v' ↦ h (e v')⟩

theorem isColorable_comapIso_iff {e : G' ≃g G} {ℋ : DpCover G C} {g : V → ℕ} :
    (ℋ.comapIso e).IsColorable (g ∘ e) ↔ ℋ.IsColorable g := by
  classical
  simp only [isColorable_iff, isColoring_iff, comapIso_graph, comapIso_list, isQuasiIndep_iff,
    Function.comp_apply]
  exact ⟨fun ⟨S, hqi, hcard⟩ ↦ ⟨S, fun x hx y hy hxy ↦
      let ⟨v', h₁, h₂⟩ := hqi x hx y hy hxy; ⟨e v', h₁, h₂⟩,
      fun v ↦ by simpa using hcard (e.symm v)⟩,
    fun ⟨S, hqi, hcard⟩ ↦ ⟨S, fun x hx y hy hxy ↦
      let ⟨v, h₁, h₂⟩ := hqi x hx y hy hxy; ⟨e.symm v, by simpa using h₁, by simpa using h₂⟩,
      fun v' ↦ hcard (e v')⟩⟩

end MapAndIso
end DpCover

section IsoAndUniverse

/-- Graph isomorphisms preserve `(f, g)`-DP-colorability. -/
theorem Iso.isMultiDpColorable_iff {V : Type u} {V' : Type v}
    {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G' ≃g G) {f g : V → ℕ} :
    G'.IsMultiDpColorable (f ∘ e) (g ∘ e) ↔ G.IsMultiDpColorable f g := by
  simp only [_root_.SimpleGraph.isMultiDpColorable_iff]
  constructor
  · intro h C ℋ hf
    let ℋ₁ := ℋ.comapIso e
    have hf₁ : (ℋ₁.mapEquiv ℋ₁.equivSigma).IsCoverSize (f ∘ e) :=
      DpCover.isCoverSize_mapEquiv_iff.mpr (DpCover.isCoverSize_comapIso_iff.mpr hf)
    rw [← DpCover.isColorable_comapIso_iff (e := e),
      ← DpCover.isColorable_mapEquiv_iff (e := ℋ₁.equivSigma)]
    exact h (ℋ₁.mapEquiv ℋ₁.equivSigma) hf₁
  · intro h C' ℋ' hf'
    let ℋ₂ := ℋ'.comapIso e.symm
    have hcov : (ℋ₂.mapEquiv ℋ₂.equivSigma).IsCoverSize f :=
      DpCover.isCoverSize_mapEquiv_iff.mpr fun v ↦ by simpa [ℋ₂] using hf' (e.symm v)
    have hcol : (ℋ₂.mapEquiv ℋ₂.equivSigma).IsColorable g := h (ℋ₂.mapEquiv ℋ₂.equivSigma) hcov
    rw [DpCover.isColorable_mapEquiv_iff] at hcol
    obtain ⟨S, hS⟩ := hcol
    classical
    rw [DpCover.isColorable_iff]; rw [DpCover.isColoring_iff] at hS
    refine ⟨S, DpCover.isColoring_iff.mpr ⟨fun x hx y hy hxy ↦ ?_,
      fun v' ↦ by simpa [ℋ₂] using hS.2 (e v')⟩⟩
    obtain ⟨v, hxv, hyv⟩ := hS.1 x hx y hy hxy; exact ⟨e.symm v, hxv, hyv⟩

/-- For a finite vertex type, `(f, g)`-DP-colorability extends from covers in `Type u` to covers
over an arbitrary universe `Type w`. -/
theorem isMultiDpColorable_iff_forall_type {V : Type u} [Finite V]
    {G : SimpleGraph V} {f g : V → ℕ} :
    G.IsMultiDpColorable f g ↔
      ∀ {C : Type w} (ℋ : DpCover G C), ℋ.IsCoverSize f → ℋ.IsColorable g := by
  rw [isMultiDpColorable_iff]
  constructor
  · intro h C ℋ hf
    rw [← DpCover.isColorable_mapEquiv_iff (e := ℋ.equivSigma)]
    exact h (ℋ.mapEquiv ℋ.equivSigma) (DpCover.isCoverSize_mapEquiv_iff.mpr hf)
  · intro h C ℋ hf
    have : Finite C := ℋ.finite_of_finite
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin C
    let e' : C ≃ ULift.{w, 0} (Fin n) := e.trans Equiv.ulift.symm
    rw [← DpCover.isColorable_mapEquiv_iff (e := e')]
    exact h (ℋ.mapEquiv e') (DpCover.isCoverSize_mapEquiv_iff.mpr hf)

end IsoAndUniverse

/-! ### Induced Covers, Subcovers, Edge Deletion, and Monotonicity -/

namespace DpCover
section Substructures
variable {V C : Type*} {G H : SimpleGraph V}

/-- Restrict a DP-cover `ℋ` of `G` to the induced subgraph `G.induce X`. -/
noncomputable def induce (ℋ : DpCover G C) (X : Set V) :
    DpCover (G.induce X) {c : C // ∃ u ∈ X, c ∈ ℋ.list u} where
  graph := ℋ.graph.comap Subtype.val
  list u := by classical exact (ℋ.list u.1).subtype (fun c ↦ ∃ w ∈ X, c ∈ ℋ.list w)
  existsUnique_mem x := by
    classical
    obtain ⟨u, huX, hxu⟩ := x.2
    exact ⟨⟨u, huX⟩, Finset.mem_subtype.mpr hxu,
      fun _ hv ↦ Subtype.ext (ℋ.eq_of_mem_list (Finset.mem_subtype.mp hv) hxu)⟩
  adj_imp _ _ _ _ hxy hxu hyv := by
    classical
    exact (ℋ.adj_imp hxy (Finset.mem_subtype.mp hxu) (Finset.mem_subtype.mp hyv)).elim
      (fun h ↦ Or.inl (Subtype.ext h)) Or.inr
  complete_part u _ _ hxu hyv hne := by
    classical
    exact ℋ.complete_part u.1 (Finset.mem_subtype.mp hxu) (Finset.mem_subtype.mp hyv)
      (fun h ↦ hne (Subtype.ext h))
  matching_between _ _ huv _ _ _ hxu hy₁ hy₂ hx₁ hx₂ := by
    classical
    exact Subtype.ext (ℋ.matching_between huv (Finset.mem_subtype.mp hxu)
      (Finset.mem_subtype.mp hy₁) (Finset.mem_subtype.mp hy₂) hx₁ hx₂)

@[simp, grind =] theorem induce_adj {ℋ : DpCover G C} {X : Set V}
    {x y : {c : C // ∃ u ∈ X, c ∈ ℋ.list u}} : (ℋ.induce X).graph.Adj x y ↔ ℋ.graph.Adj x.1 y.1 :=
  Iff.rfl

@[simp, grind =] theorem mem_induce_list_iff {ℋ : DpCover G C} {X : Set V}
    {u : X} {x : {c : C // ∃ w ∈ X, c ∈ ℋ.list w}} :
    x ∈ (ℋ.induce X).list u ↔ x.1 ∈ ℋ.list u.1 := by
  classical
  change x ∈ (ℋ.list u.1).subtype (fun c ↦ ∃ w ∈ X, c ∈ ℋ.list w) ↔ x.1 ∈ ℋ.list u.1
  exact Finset.mem_subtype

@[simp] theorem card_induce_list (ℋ : DpCover G C) (X : Set V) (u : X) :
    ((ℋ.induce X).list u).card = (ℋ.list u.1).card := by
  classical
  refine Finset.card_bij (fun x _ ↦ x.1) (fun _ hx ↦ mem_induce_list_iff.mp hx)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun c hc ↦ ⟨⟨c, u.1, u.2, hc⟩, mem_induce_list_iff.mpr hc, rfl⟩)

/-- Restricting an `f`-cover to an induced subgraph preserves the corresponding list sizes. -/
theorem IsCoverSize.induce {ℋ : DpCover G C} {f : V → ℕ} (hf : ℋ.IsCoverSize f) (X : Set V) :
    (ℋ.induce X).IsCoverSize (fun u : X ↦ f u.1) := fun u ↦ by rw [card_induce_list, hf u.1]

/-- Restrict a DP-cover `ℋ` to the complement of a color set `K : Set C`. -/
noncomputable def subcover (ℋ : DpCover G C) (K : Set C) : DpCover G {c : C // c ∉ K} where
  graph := ℋ.graph.comap Subtype.val
  list v := by classical exact (ℋ.list v).subtype (fun c ↦ c ∉ K)
  existsUnique_mem x := by
    classical
    obtain ⟨u, hu, huniq⟩ := ℋ.existsUnique_mem x.1
    exact ⟨u, Finset.mem_subtype.mpr hu, fun v hv ↦ huniq v (Finset.mem_subtype.mp hv)⟩
  adj_imp x y u v hxy hxu hyv := by
    classical exact ℋ.adj_imp hxy (Finset.mem_subtype.mp hxu) (Finset.mem_subtype.mp hyv)
  complete_part u x y hxu hyv hne := by
    classical
    exact ℋ.complete_part u (Finset.mem_subtype.mp hxu) (Finset.mem_subtype.mp hyv)
      (fun h ↦ hne (Subtype.ext h))
  matching_between u v huv x y₁ y₂ hxu hy₁ hy₂ hx₁ hx₂ := by
    classical
    exact Subtype.ext (ℋ.matching_between huv (Finset.mem_subtype.mp hxu)
      (Finset.mem_subtype.mp hy₁) (Finset.mem_subtype.mp hy₂) hx₁ hx₂)

@[simp, grind =] theorem subcover_adj {ℋ : DpCover G C} {K : Set C} {x y : {c : C // c ∉ K}} :
    (ℋ.subcover K).graph.Adj x y ↔ ℋ.graph.Adj x.1 y.1 := Iff.rfl

@[simp, grind =] theorem mem_subcover_list_iff {ℋ : DpCover G C} {K : Set C} {v : V}
    {x : {c : C // c ∉ K}} : x ∈ (ℋ.subcover K).list v ↔ x.1 ∈ ℋ.list v := by
  classical change x ∈ (ℋ.list v).subtype (fun c ↦ c ∉ K) ↔ x.1 ∈ ℋ.list v; exact Finset.mem_subtype

/-- Each vertex list in a subcover has size at most that of the ambient cover. -/
theorem card_subcover_list_le (ℋ : DpCover G C) (K : Set C) (v : V) :
    ((ℋ.subcover K).list v).card ≤ (ℋ.list v).card := by
  classical
  exact Finset.card_le_card_of_injOn Subtype.val (fun _ hx ↦ mem_subcover_list_iff.mp hx)
    (fun _ _ _ _ h ↦ Subtype.ext h)

/-- A `g`-coloring of a subcover `ℋ.subcover K` lifts to a `g`-coloring of `ℋ`. -/
theorem IsColorable.of_subcover {ℋ : DpCover G C} {K : Set C} {g : V → ℕ}
    (h : (ℋ.subcover K).IsColorable g) : ℋ.IsColorable g := by
  classical
  obtain ⟨S, hS⟩ := h; rw [isColoring_iff] at hS
  refine ⟨S.map ⟨Subtype.val, Subtype.val_injective⟩, isColoring_iff.mpr ⟨?_, fun v ↦ ?_⟩⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Function.Embedding.coeFn_mk] at hx hy
    obtain ⟨x', hx', rfl⟩ := hx; obtain ⟨y', hy', rfl⟩ := hy
    obtain ⟨v, hxv, hyv⟩ := hS.1 x' hx' y' hy' (subcover_adj.mpr hxy)
    exact ⟨v, mem_subcover_list_iff.mp hxv, mem_subcover_list_iff.mp hyv⟩
  · have hEq : S.map ⟨Subtype.val, Subtype.val_injective⟩ ∩ ℋ.list v =
        (S ∩ (ℋ.subcover K).list v).map ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext c; simp only [Finset.mem_inter, Finset.mem_map, Function.Embedding.coeFn_mk,
        mem_subcover_list_iff]
      exact ⟨fun ⟨⟨x, hx, hxc⟩, hcv⟩ ↦ ⟨x, ⟨hx, hxc ▸ hcv⟩, hxc⟩,
        fun ⟨x, ⟨hx, hcv⟩, hxc⟩ ↦ ⟨⟨x, hx, hxc⟩, hxc ▸ hcv⟩⟩
    rw [hEq, Finset.card_map, hS.2 v]

/-- Restrict a DP-cover `ℋ` of `G` to `G.deleteEdges E` by deleting cross-edges over `E`. -/
def deleteEdges (ℋ : DpCover G C) (E : Set (Sym2 V)) : DpCover (G.deleteEdges E) C where
  graph :=
    { Adj x y := ℋ.graph.Adj x y ∧
        ∀ ⦃u v : V⦄, x ∈ ℋ.list u → y ∈ ℋ.list v → u ≠ v → s(u, v) ∉ E
      symm := ⟨fun _ _ ⟨hxy, hE⟩ ↦ ⟨hxy.symm, fun _ _ hxu hyv hne ↦ by
        rw [Sym2.eq_swap]; exact hE hyv hxu hne.symm⟩⟩
      loopless := ⟨fun _ ⟨hxx, _⟩ ↦ ℋ.graph.loopless.irrefl _ hxx⟩ }
  list := ℋ.list
  existsUnique_mem := ℋ.existsUnique_mem
  adj_imp _ _ _ _ hxy hxu hyv := (ℋ.adj_imp hxy.1 hxu hyv).elim Or.inl
    (fun huv ↦ Or.inr (SimpleGraph.deleteEdges_adj.mpr ⟨huv, hxy.2 hxu hyv huv.ne⟩))
  complete_part u x y hxu hyu hne :=
    ⟨ℋ.complete_part u hxu hyu hne, fun _ _ hxu₁ hyu₂ hne' ↦
      absurd ((ℋ.eq_of_mem_list hxu₁ hxu).trans (ℋ.eq_of_mem_list hyu hyu₂)) hne'⟩
  matching_between _ _ huv _ _ _ hxu hy₁ hy₂ hx₁ hx₂ :=
    ℋ.matching_between (SimpleGraph.deleteEdges_adj.mp huv).1 hxu hy₁ hy₂ hx₁.1 hx₂.1

@[simp, grind =] theorem deleteEdges_adj_iff {ℋ : DpCover G C} {E : Set (Sym2 V)} {x y : C} :
    (ℋ.deleteEdges E).graph.Adj x y ↔
      ℋ.graph.Adj x y ∧ ∀ ⦃u v : V⦄, x ∈ ℋ.list u → y ∈ ℋ.list v → u ≠ v → s(u, v) ∉ E :=
  Iff.rfl

@[simp] theorem deleteEdges_list (ℋ : DpCover G C) (E : Set (Sym2 V)) :
    (ℋ.deleteEdges E).list = ℋ.list := rfl

/-- Deleting edges from a DP-cover yields a subgraph of the ambient cover graph. -/
theorem deleteEdges_graph_le (ℋ : DpCover G C) (E : Set (Sym2 V)) :
    (ℋ.deleteEdges E).graph ≤ ℋ.graph := fun _ _ h ↦ h.1

theorem isCoverSize_deleteEdges_iff {ℋ : DpCover G C} {E : Set (Sym2 V)} {f : V → ℕ} :
    (ℋ.deleteEdges E).IsCoverSize f ↔ ℋ.IsCoverSize f := Iff.rfl

/-- Any `g`-coloring of `ℋ` remains a `g`-coloring of `ℋ.deleteEdges E`. -/
theorem IsColorable.deleteEdges {ℋ : DpCover G C} {E : Set (Sym2 V)} {g : V → ℕ}
    (h : ℋ.IsColorable g) : (ℋ.deleteEdges E).IsColorable g := by
  classical
  obtain ⟨S, hS⟩ := h; rw [isColoring_iff] at hS
  exact ⟨S, isColoring_iff.mpr ⟨fun x hx y hy hxy ↦ hS.1 x hx y hy hxy.1, hS.2⟩⟩

/-- View a DP-cover of a subgraph `H ≤ G` as a DP-cover of `G`. -/
def monoGraph (hHG : H ≤ G) (ℋ : DpCover H C) : DpCover G C where
  graph := ℋ.graph
  list := ℋ.list
  existsUnique_mem := ℋ.existsUnique_mem
  adj_imp _ _ _ _ hxy hxu hyv := (ℋ.adj_imp hxy hxu hyv).elim Or.inl (fun huv ↦ Or.inr (hHG huv))
  complete_part := ℋ.complete_part
  matching_between _ _ huv _ _ _ hxu hy₁ hy₂ hx₁ hx₂ :=
    ℋ.matching_between ((ℋ.adj_imp hx₁ hxu hy₁).resolve_left huv.ne) hxu hy₁ hy₂ hx₁ hx₂

@[simp] theorem monoGraph_graph (hHG : H ≤ G) (ℋ : DpCover H C) :
    (ℋ.monoGraph hHG).graph = ℋ.graph := rfl

@[simp] theorem monoGraph_list (hHG : H ≤ G) (ℋ : DpCover H C) :
    (ℋ.monoGraph hHG).list = ℋ.list := rfl

theorem isCoverSize_monoGraph_iff {hHG : H ≤ G} {ℋ : DpCover H C} {f : V → ℕ} :
    (ℋ.monoGraph hHG).IsCoverSize f ↔ ℋ.IsCoverSize f := Iff.rfl

theorem isColorable_monoGraph_iff {hHG : H ≤ G} {ℋ : DpCover H C} {g : V → ℕ} :
    (ℋ.monoGraph hHG).IsColorable g ↔ ℋ.IsColorable g := Iff.rfl

end Substructures
end DpCover

section Monotonicity
variable {V : Type*} {G H : SimpleGraph V}

/-- Spanning subgraphs inherit `(f, g)`-DP-colorability. -/
theorem IsMultiDpColorable.mono_graph (hHG : H ≤ G) {f g : V → ℕ}
    (hG : G.IsMultiDpColorable f g) : H.IsMultiDpColorable f g :=
  fun ℋ hf ↦ DpCover.isColorable_monoGraph_iff.mp
    (hG (ℋ.monoGraph hHG) (DpCover.isCoverSize_monoGraph_iff.mpr hf))

/-- Enlarging list sizes preserves `(f, g)`-DP-colorability. -/
theorem IsMultiDpColorable.mono_left {f₁ f₂ g : V → ℕ} (hf : f₁ ≤ f₂)
    (hG : G.IsMultiDpColorable f₁ g) : G.IsMultiDpColorable f₂ g := by
  classical
  intro C ℋ hf₂
  have hex : ∀ v : V, ∃ s : Finset C, s ⊆ ℋ.list v ∧ s.card = f₁ v := fun v ↦
    Finset.exists_subset_card_eq ((hf v).trans_eq (hf₂ v).symm)
  let L' : V → Finset C := fun v ↦ (hex v).choose
  let K : Set C := {c : C | c ∉ L' (ℋ.partOf c)}
  let ℋ' : DpCover G {c : C // c ∉ K} := ℋ.subcover K
  have hf₁' : ℋ'.IsCoverSize f₁ := fun v ↦ by
    rw [← (hex v).choose_spec.2]
    refine Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun c hc ↦ ?_)
    · simpa [K, DpCover.partOf_eq_iff.mpr (DpCover.mem_subcover_list_iff.mp hx)] using x.2
    · have hcL := (hex v).choose_spec.1 hc
      exact ⟨⟨c, by simpa [K, DpCover.partOf_eq_iff.mpr hcL] using hc⟩,
        DpCover.mem_subcover_list_iff.mpr hcL, rfl⟩
  exact (hG ℋ' hf₁').of_subcover

/-- Shrinking target multiplicities preserves `(f, g)`-DP-colorability. -/
theorem IsMultiDpColorable.mono_right {f g₁ g₂ : V → ℕ} (hg : g₁ ≤ g₂)
    (hG : G.IsMultiDpColorable f g₂) : G.IsMultiDpColorable f g₁ := by
  classical
  intro C ℋ hf
  obtain ⟨S, hS⟩ := hG ℋ hf; rw [DpCover.isColoring_iff] at hS
  have hex : ∀ v : V, ∃ T : Finset C, T ⊆ S ∩ ℋ.list v ∧ T.card = g₁ v := fun v ↦
    Finset.exists_subset_card_eq ((hg v).trans_eq (hS.2 v).symm)
  let T : V → Finset C := fun v ↦ (hex v).choose
  let S' : Finset C := (S.image ℋ.partOf).biUnion T
  have hS'_sub : S' ⊆ S := fun c hc ↦
    let ⟨v, _, hcv⟩ := Finset.mem_biUnion.mp hc
    (Finset.mem_inter.mp ((hex v).choose_spec.1 hcv)).1
  refine ⟨S', DpCover.isColoring_iff.mpr ⟨hS.1.mono hS'_sub, fun v ↦ ?_⟩⟩
  by_cases hv : v ∈ S.image ℋ.partOf
  · have hEq : S' ∩ ℋ.list v = T v := by
      ext c; simp only [S', Finset.mem_inter, Finset.mem_biUnion]
      exact ⟨fun ⟨⟨u, _, hcu⟩, hcv⟩ ↦
          ℋ.eq_of_mem_list (Finset.mem_inter.mp ((hex u).choose_spec.1 hcu)).2 hcv ▸ hcu,
        fun hc ↦ ⟨⟨v, hv, hc⟩, (Finset.mem_inter.mp ((hex v).choose_spec.1 hc)).2⟩⟩
    rw [hEq, (hex v).choose_spec.2]
  · have hEmpty : S ∩ ℋ.list v = ∅ := Finset.eq_empty_of_forall_notMem fun c hc ↦
      hv (Finset.mem_image.mpr ⟨c, (Finset.mem_inter.mp hc).1,
        DpCover.partOf_eq_iff.mpr (Finset.mem_inter.mp hc).2⟩)
    have hg₁0 : g₁ v = 0 := Nat.le_zero.mp ((hg v).trans_eq (by rw [← hS.2 v, hEmpty]; rfl))
    have hEmpty' : S' ∩ ℋ.list v = ∅ :=
      Finset.subset_empty.mp (hEmpty ▸ Finset.inter_subset_inter hS'_sub Finset.Subset.rfl)
    rw [hEmpty', Finset.card_empty, hg₁0]

/-- Every graph on an empty vertex type is `(f, g)`-DP-colorable. -/
theorem IsMultiDpColorable.of_isEmpty [IsEmpty V] (G : SimpleGraph V) (f g : V → ℕ) :
    G.IsMultiDpColorable f g := by
  classical
  intro C ℋ _
  exact ⟨∅, DpCover.isColoring_iff.mpr ⟨by simp, fun v ↦ IsEmpty.elim ‹IsEmpty V› v⟩⟩

/-- Every graph on a subsingleton vertex type is `(f, g)`-DP-colorable whenever `g ≤ f`. -/
theorem IsMultiDpColorable.of_subsingleton [Subsingleton V] (G : SimpleGraph V) {f g : V → ℕ}
    (hgf : g ≤ f) : G.IsMultiDpColorable f g := by
  rcases isEmpty_or_nonempty V with _ | ⟨⟨v₀⟩⟩
  · exact IsMultiDpColorable.of_isEmpty G f g
  · classical
    intro C ℋ hf
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq ((hgf v₀).trans_eq (hf v₀).symm)
    refine ⟨S, DpCover.isColoring_iff.mpr ⟨fun x hx y hy _ ↦ ⟨v₀, hSsub hx, hSsub hy⟩, fun v ↦ ?_⟩⟩
    obtain rfl := Subsingleton.elim v₀ v; rw [Finset.inter_eq_left.mpr hSsub, hScard]

end Monotonicity

/-! ### Saturating Matching Edges, Safe-Vertex Extension, and Degeneracy Bounds -/

namespace DpCover
section Saturate
variable {V C : Type*} {G : SimpleGraph V}

private lemma card_matched_subset_le (ℋ : DpCover G C) {u v : V} (huv : G.Adj u v)
    {A B : Finset C} (hA : A ⊆ ℋ.list u) (hB : B ⊆ ℋ.list v) :
    (by classical exact (B.filter fun y ↦ ∃ x ∈ A, ℋ.graph.Adj x y).card) ≤ A.card := by
  classical
  refine Finset.card_le_card_of_injOn
    (fun y ↦ if hy : ∃ x ∈ A, ℋ.graph.Adj x y then hy.choose else y) ?_ ?_
  · intro y hy; rw [Finset.mem_coe, Finset.mem_filter] at hy
    have hex : ∃ x ∈ A, ℋ.graph.Adj x y := hy.2
    simp only [hex, ↓reduceDIte, Finset.mem_coe]; exact hex.choose_spec.1
  · intro y₁ hy₁ y₂ hy₂ heq; rw [Finset.mem_coe, Finset.mem_filter] at hy₁ hy₂
    have hex₁ : ∃ x ∈ A, ℋ.graph.Adj x y₁ := hy₁.2
    have hex₂ : ∃ x ∈ A, ℋ.graph.Adj x y₂ := hy₂.2
    simp only [hex₁, hex₂, ↓reduceDIte] at heq
    exact ℋ.matching_between huv (hA hex₁.choose_spec.1) (hB hy₁.1) (hB hy₂.1)
      hex₁.choose_spec.2 (heq ▸ hex₂.choose_spec.2)

private lemma card_matched_le (ℋ : DpCover G C) {u v : V} (huv : G.Adj u v) :
    (by classical exact ((ℋ.list v).filter fun y ↦ ∃ x ∈ ℋ.list u, ℋ.graph.Adj x y).card) ≤
    (by classical exact ((ℋ.list u).filter fun x ↦ ∃ y ∈ ℋ.list v, ℋ.graph.Adj x y).card) := by
  classical
  let A₀ := (ℋ.list u).filter fun x ↦ ∃ y ∈ ℋ.list v, ℋ.graph.Adj x y
  let B₀ := (ℋ.list v).filter fun y ↦ ∃ x ∈ ℋ.list u, ℋ.graph.Adj x y
  have hEq : B₀ = B₀.filter fun y ↦ ∃ x ∈ A₀, ℋ.graph.Adj x y := by
    ext y; simp only [B₀, A₀, Finset.mem_filter]
    exact ⟨fun ⟨hy, x, hx, hxy⟩ ↦ ⟨⟨hy, x, hx, hxy⟩, x, ⟨hx, y, hy, hxy⟩, hxy⟩, fun h ↦ h.1⟩
  change B₀.card ≤ A₀.card
  rw [hEq]; exact card_matched_subset_le ℋ huv (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private lemma card_matched_eq (ℋ : DpCover G C) {u v : V} (huv : G.Adj u v) :
    (by classical exact ((ℋ.list u).filter fun x ↦ ∃ y ∈ ℋ.list v, ℋ.graph.Adj x y).card) =
    (by classical exact ((ℋ.list v).filter fun y ↦ ∃ x ∈ ℋ.list u, ℋ.graph.Adj x y).card) := by
  classical
  refine le_antisymm ?_ (card_matched_le ℋ huv)
  simpa only [adj_comm] using card_matched_le ℋ huv.symm

private noncomputable def edgePair (ℋ : DpCover G C) (e : Sym2 V) : V × V :=
  let p := Quot.out e
  if (ℋ.list p.1).card ≤ (ℋ.list p.2).card then (p.1, p.2) else (p.2, p.1)

private lemma edgePair_mk (ℋ : DpCover G C) (e : Sym2 V) :
    s((edgePair ℋ e).1, (edgePair ℋ e).2) = e := by
  dsimp only [edgePair]; split_ifs
  · exact Quot.out_eq e
  · rw [Sym2.eq_swap]; exact Quot.out_eq e

private lemma edgePair_card_le (ℋ : DpCover G C) (e : Sym2 V) :
    (ℋ.list (edgePair ℋ e).1).card ≤ (ℋ.list (edgePair ℋ e).2).card := by
  dsimp only [edgePair]; split_ifs with h <;> [exact h; exact le_of_not_ge h]

private lemma edgePair_adj (ℋ : DpCover G C) (e : G.edgeSet) :
    G.Adj (edgePair ℋ e.1).1 (edgePair ℋ e.1).2 := by
  rw [← G.mem_edgeSet, edgePair_mk]; exact e.2

private noncomputable def unmatchedLeft (ℋ : DpCover G C) (e : G.edgeSet) : Finset C := by
  classical
  exact (ℋ.list (edgePair ℋ e.1).1).filter
    fun x ↦ ¬ ∃ y ∈ ℋ.list (edgePair ℋ e.1).2, ℋ.graph.Adj x y

private noncomputable def unmatchedRight (ℋ : DpCover G C) (e : G.edgeSet) : Finset C := by
  classical
  exact (ℋ.list (edgePair ℋ e.1).2).filter
    fun y ↦ ¬ ∃ x ∈ ℋ.list (edgePair ℋ e.1).1, ℋ.graph.Adj x y

private lemma mem_unmatchedLeft {ℋ : DpCover G C} {e : G.edgeSet} {x : C} :
    x ∈ unmatchedLeft ℋ e ↔
      x ∈ ℋ.list (edgePair ℋ e.1).1 ∧ ¬ ∃ y ∈ ℋ.list (edgePair ℋ e.1).2, ℋ.graph.Adj x y := by
  classical
  change x ∈ (ℋ.list (edgePair ℋ e.1).1).filter
    (fun a ↦ ¬ ∃ y ∈ ℋ.list (edgePair ℋ e.1).2, ℋ.graph.Adj a y) ↔ _
  exact Finset.mem_filter

private lemma mem_unmatchedRight {ℋ : DpCover G C} {e : G.edgeSet} {y : C} :
    y ∈ unmatchedRight ℋ e ↔
      y ∈ ℋ.list (edgePair ℋ e.1).2 ∧ ¬ ∃ x ∈ ℋ.list (edgePair ℋ e.1).1, ℋ.graph.Adj x y := by
  classical
  change y ∈ (ℋ.list (edgePair ℋ e.1).2).filter
    (fun b ↦ ¬ ∃ x ∈ ℋ.list (edgePair ℋ e.1).1, ℋ.graph.Adj x b) ↔ _
  exact Finset.mem_filter

private lemma card_unmatched_sub_left (ℋ : DpCover G C) (e : G.edgeSet) :
    (ℋ.list (edgePair ℋ e.1).1).card - (unmatchedLeft ℋ e).card =
      (ℋ.list (edgePair ℋ e.1).2).card - (unmatchedRight ℋ e).card ∧
    (unmatchedLeft ℋ e).card ≤ (ℋ.list (edgePair ℋ e.1).1).card ∧
    (unmatchedRight ℋ e).card ≤ (ℋ.list (edgePair ℋ e.1).2).card := by
  classical
  have hA₀B₀ := card_matched_eq ℋ (edgePair_adj ℋ e)
  have hsumA := Finset.card_filter_add_card_filter_not (s := ℋ.list (edgePair ℋ e.1).1)
    (p := fun x ↦ ∃ y ∈ ℋ.list (edgePair ℋ e.1).2, ℋ.graph.Adj x y)
  have hsumB := Finset.card_filter_add_card_filter_not (s := ℋ.list (edgePair ℋ e.1).2)
    (p := fun y ↦ ∃ x ∈ ℋ.list (edgePair ℋ e.1).1, ℋ.graph.Adj x y)
  have hL : (unmatchedLeft ℋ e).card = ((ℋ.list (edgePair ℋ e.1).1).filter
      fun x ↦ ¬ ∃ y ∈ ℋ.list (edgePair ℋ e.1).2, ℋ.graph.Adj x y).card := rfl
  have hR : (unmatchedRight ℋ e).card = ((ℋ.list (edgePair ℋ e.1).2).filter
      fun y ↦ ¬ ∃ x ∈ ℋ.list (edgePair ℋ e.1).1, ℋ.graph.Adj x y).card := rfl
  omega

private lemma card_unmatchedLeft_le_card_unmatchedRight (ℋ : DpCover G C) (e : G.edgeSet) :
    (unmatchedLeft ℋ e).card ≤ (unmatchedRight ℋ e).card := by
  have hcard := edgePair_card_le ℋ e.1
  have hsub := card_unmatched_sub_left ℋ e
  omega

private noncomputable def saturateEmbed (ℋ : DpCover G C) (e : G.edgeSet) :
    ↥(unmatchedLeft ℋ e) ↪ ↥(unmatchedRight ℋ e) :=
  (unmatchedLeft ℋ e).equivFin.toEmbedding.trans
    ((Fin.castLEEmb (card_unmatchedLeft_le_card_unmatchedRight ℋ e)).trans
      (unmatchedRight ℋ e).equivFin.symm.toEmbedding)

private noncomputable def saturateNewAdj (ℋ : DpCover G C) (e : G.edgeSet) (x y : C) : Prop :=
  ∃ hx : x ∈ unmatchedLeft ℋ e, (saturateEmbed ℋ e ⟨x, hx⟩).1 = y

private lemma saturateNewAdj_mem_left {ℋ : DpCover G C} {e : G.edgeSet} {x y : C}
    (h : saturateNewAdj ℋ e x y) : x ∈ ℋ.list (edgePair ℋ e.1).1 :=
  (mem_unmatchedLeft.mp h.1).1

private lemma saturateNewAdj_mem_right {ℋ : DpCover G C} {e : G.edgeSet} {x y : C}
    (h : saturateNewAdj ℋ e x y) : y ∈ ℋ.list (edgePair ℋ e.1).2 := by
  obtain ⟨hx, rfl⟩ := h; exact (mem_unmatchedRight.mp (saturateEmbed ℋ e ⟨x, hx⟩).2).1

private lemma saturateNewAdj_not_old_right {ℋ : DpCover G C} {e : G.edgeSet} {x y z : C}
    (h : saturateNewAdj ℋ e x y) (hz : z ∈ ℋ.list (edgePair ℋ e.1).2) :
    ¬ ℋ.graph.Adj x z := fun hadj ↦ (mem_unmatchedLeft.mp h.1).2 ⟨z, hz, hadj⟩

private lemma saturateNewAdj_not_old_left {ℋ : DpCover G C} {e : G.edgeSet} {x y z : C}
    (h : saturateNewAdj ℋ e x y) (hz : z ∈ ℋ.list (edgePair ℋ e.1).1) :
    ¬ ℋ.graph.Adj z y := by
  obtain ⟨hx, rfl⟩ := h
  exact fun hadj ↦ (mem_unmatchedRight.mp (saturateEmbed ℋ e ⟨x, hx⟩).2).2 ⟨z, hz, hadj⟩

/-- Any DP-cover `ℋ` extends to a DP-cover `ℋ'` on the same color lists (`ℋ.graph ≤ ℋ'.graph`)
whose matchings saturate the smaller list on every edge of `G`, and every `g`-coloring of `ℋ'`
is also a `g`-coloring of `ℋ`. -/
theorem exists_saturating_supercover (ℋ : DpCover G C) :
    ∃ ℋ' : DpCover G C,
      ℋ.graph ≤ ℋ'.graph ∧ ℋ'.list = ℋ.list ∧
      (∀ g : V → ℕ, ℋ'.IsColorable g → ℋ.IsColorable g) ∧
      (∀ ⦃u v : V⦄, G.Adj u v → (ℋ'.list u).card ≤ (ℋ'.list v).card →
        (∀ x ∈ ℋ'.list u, ∃ y ∈ ℋ'.list v, ℋ'.graph.Adj x y) ∧
        ((ℋ'.list v : Set C) ∩ {y | ∃ x ∈ ℋ'.list u, ℋ'.graph.Adj x y}).ncard =
          (ℋ'.list u).card) := by
  classical
  let G' : SimpleGraph C :=
    { Adj x y := ℋ.graph.Adj x y ∨ ∃ e : G.edgeSet, saturateNewAdj ℋ e x y ∨ saturateNewAdj ℋ e y x
      symm := ⟨fun _ _ h ↦ h.elim (fun hxy ↦ Or.inl hxy.symm) fun ⟨e, he⟩ ↦ Or.inr ⟨e, he.symm⟩⟩
      loopless := ⟨fun x hx ↦ hx.elim (fun hxx ↦ ℋ.graph.loopless.irrefl x hxx) fun ⟨e, he⟩ ↦
        (edgePair_adj ℋ e).ne (he.elim
          (fun h ↦ ℋ.eq_of_mem_list (saturateNewAdj_mem_left h) (saturateNewAdj_mem_right h))
          (fun h ↦ ℋ.eq_of_mem_list (saturateNewAdj_mem_left h) (saturateNewAdj_mem_right h)))⟩ }
  let ℋ' : DpCover G C :=
    { graph := G'
      list := ℋ.list
      existsUnique_mem := ℋ.existsUnique_mem
      adj_imp := fun x y u v hxy hxu hyv ↦ by
        rcases hxy with hxy | ⟨e, he | he⟩
        · exact ℋ.adj_imp hxy hxu hyv
        · obtain rfl := ℋ.eq_of_mem_list hxu (saturateNewAdj_mem_left he)
          obtain rfl := ℋ.eq_of_mem_list hyv (saturateNewAdj_mem_right he)
          exact Or.inr (edgePair_adj ℋ e)
        · obtain rfl := ℋ.eq_of_mem_list hxu (saturateNewAdj_mem_right he)
          obtain rfl := ℋ.eq_of_mem_list hyv (saturateNewAdj_mem_left he)
          exact Or.inr (edgePair_adj ℋ e).symm
      complete_part := fun u x y hxu hyu hne ↦ Or.inl (ℋ.complete_part u hxu hyu hne)
      matching_between := fun u v huv x y₁ y₂ hxu hy₁ hy₂ hx₁ hx₂ ↦ by
        have hed : ∀ {e : G.edgeSet} {a b : C}, a ∈ ℋ.list u → b ∈ ℋ.list v →
            (saturateNewAdj ℋ e a b ∨ saturateNewAdj ℋ e b a) →
            ((edgePair ℋ e.1).1 = u ∧ (edgePair ℋ e.1).2 = v ∧ saturateNewAdj ℋ e a b) ∨
            ((edgePair ℋ e.1).1 = v ∧ (edgePair ℋ e.1).2 = u ∧ saturateNewAdj ℋ e b a) := by
          intro e a b ha hb hab
          rcases hab with hab | hba
          · exact Or.inl ⟨ℋ.eq_of_mem_list (saturateNewAdj_mem_left hab) ha,
              ℋ.eq_of_mem_list (saturateNewAdj_mem_right hab) hb, hab⟩
          · exact Or.inr ⟨ℋ.eq_of_mem_list (saturateNewAdj_mem_left hba) hb,
              ℋ.eq_of_mem_list (saturateNewAdj_mem_right hba) ha, hba⟩
        have heEq : ∀ {e₁ e₂ : G.edgeSet} {a b c d : V},
            (edgePair ℋ e₁.1).1 = a → (edgePair ℋ e₁.1).2 = b →
            (edgePair ℋ e₂.1).1 = c → (edgePair ℋ e₂.1).2 = d →
            s(a, b) = s(c, d) → e₁ = e₂ := by
          intro e₁ e₂ a b c d h₁ h₂ h₃ h₄ hs
          exact Subtype.ext <| by
            rw [← edgePair_mk ℋ e₁.1, h₁, h₂, hs, ← h₃, ← h₄, edgePair_mk]
        rcases hx₁ with hx₁ | ⟨e₁, he₁⟩ <;> rcases hx₂ with hx₂ | ⟨e₂, he₂⟩
        · exact ℋ.matching_between huv hxu hy₁ hy₂ hx₁ hx₂
        · rcases hed hxu hy₂ he₂ with ⟨_, hv₁, hnew⟩ | ⟨hv₁, _, hnew⟩
          · exact absurd hx₁ (saturateNewAdj_not_old_right hnew (hv₁.symm ▸ hy₁))
          · exact absurd hx₁.symm (saturateNewAdj_not_old_left hnew (hv₁.symm ▸ hy₁))
        · rcases hed hxu hy₁ he₁ with ⟨_, hv₁, hnew⟩ | ⟨hv₁, _, hnew⟩
          · exact absurd hx₂ (saturateNewAdj_not_old_right hnew (hv₁.symm ▸ hy₂))
          · exact absurd hx₂.symm (saturateNewAdj_not_old_left hnew (hv₁.symm ▸ hy₂))
        · rcases hed hxu hy₁ he₁ with ⟨hu₁, hv₁, h₁, rfl⟩ | ⟨hv₁, hu₁, h₁, h₁eq⟩ <;>
            rcases hed hxu hy₂ he₂ with ⟨hu₂, hv₂, h₂, rfl⟩ | ⟨hv₂, hu₂, h₂, h₂eq⟩
          · obtain rfl := heEq hu₁ hv₁ hu₂ hv₂ rfl; rfl
          · obtain rfl := heEq hu₁ hv₁ hv₂ hu₂ Sym2.eq_swap
            exact absurd (hu₁.symm.trans hv₂) huv.ne
          · obtain rfl := heEq hv₁ hu₁ hu₂ hv₂ Sym2.eq_swap
            exact absurd (hv₁.symm.trans hu₂) huv.ne.symm
          · obtain rfl := heEq hv₁ hu₁ hv₂ hu₂ rfl
            exact congrArg Subtype.val ((saturateEmbed ℋ e₁).injective
              (Subtype.ext (h₁eq.trans h₂eq.symm))) }
  refine ⟨ℋ', fun _ _ h ↦ Or.inl h, rfl, fun g ⟨S, hS⟩ ↦ ?_, fun u v huv hcard ↦ ?_⟩
  · rw [isColoring_iff] at hS
    exact ⟨S, isColoring_iff.mpr ⟨fun x hx y hy hxy ↦ hS.1 x hx y hy (Or.inl hxy), hS.2⟩⟩
  · have hsat : ∀ x ∈ ℋ'.list u, ∃ y ∈ ℋ'.list v, ℋ'.graph.Adj x y := by
      intro x hx
      let e : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr huv⟩
      rcases Sym2.eq_iff.mp (edgePair_mk ℋ e.1) with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
      · by_cases hxold : ∃ y ∈ ℋ.list (edgePair ℋ e.1).2, ℋ.graph.Adj x y
        · obtain ⟨y, hy, hxy⟩ := hxold; exact ⟨y, hp2 ▸ hy, Or.inl hxy⟩
        · have hxu' : x ∈ unmatchedLeft ℋ e := mem_unmatchedLeft.mpr ⟨hp1 ▸ hx, hxold⟩
          exact ⟨(saturateEmbed ℋ e ⟨x, hxu'⟩).1,
            hp2 ▸ (mem_unmatchedRight.mp (saturateEmbed ℋ e ⟨x, hxu'⟩).2).1,
            Or.inr ⟨e, Or.inl ⟨hxu', rfl⟩⟩⟩
      · by_cases hxold : ∃ y ∈ ℋ.list (edgePair ℋ e.1).1, ℋ.graph.Adj y x
        · obtain ⟨y, hy, hyx⟩ := hxold; exact ⟨y, hp1 ▸ hy, Or.inl hyx.symm⟩
        · have hxu' : x ∈ unmatchedRight ℋ e := mem_unmatchedRight.mpr ⟨hp2 ▸ hx, hxold⟩
          have hcardEq : (ℋ.list (edgePair ℋ e.1).1).card = (ℋ.list (edgePair ℋ e.1).2).card :=
            le_antisymm (edgePair_card_le ℋ e.1) (by rw [hp1, hp2]; exact hcard)
          have hsub := card_unmatched_sub_left ℋ e
          have hunmEq : Fintype.card ↥(unmatchedLeft ℋ e) =
              Fintype.card ↥(unmatchedRight ℋ e) := by simp only [Fintype.card_coe]; omega
          have hsurj : Function.Surjective (saturateEmbed ℋ e) :=
            ((Fintype.bijective_iff_injective_and_card (saturateEmbed ℋ e)).mpr
              ⟨(saturateEmbed ℋ e).injective, hunmEq⟩).2
          obtain ⟨⟨y, hy_unm⟩, hyEq⟩ := hsurj ⟨x, hxu'⟩
          exact ⟨y, hp1 ▸ (mem_unmatchedLeft.mp hy_unm).1,
            Or.inr ⟨e, Or.inr ⟨hy_unm, congrArg Subtype.val hyEq⟩⟩⟩
    refine ⟨hsat, ?_⟩
    let M : Finset C := (ℋ'.list v).filter fun y ↦ ∃ x ∈ ℋ'.list u, ℋ'.graph.Adj x y
    have hM_coe : (M : Set C) =
        (ℋ'.list v : Set C) ∩ {y | ∃ x ∈ ℋ'.list u, ℋ'.graph.Adj x y} := by ext y; simp [M]
    rw [← hM_coe, Set.ncard_coe_finset]; symm
    refine Finset.card_bij (fun x hx ↦ (hsat x hx).choose)
      (fun x hx ↦ Finset.mem_filter.mpr
        ⟨(hsat x hx).choose_spec.1, x, hx, (hsat x hx).choose_spec.2⟩)
      (fun x₁ hx₁ x₂ hx₂ heq ↦ ℋ'.matching_between huv.symm
        (hsat x₁ hx₁).choose_spec.1 hx₁ hx₂
        (hsat x₁ hx₁).choose_spec.2.symm (heq ▸ (hsat x₂ hx₂).choose_spec.2.symm))
      (fun y hy ↦ by
        obtain ⟨hyv, x, hxu, hxy⟩ := Finset.mem_filter.mp hy
        exact ⟨x, hxu, ℋ'.matching_between huv hxu
          (hsat x hxu).choose_spec.1 hyv (hsat x hxu).choose_spec.2 hxy⟩)

end Saturate
end DpCover

section SafeAndDegeneracy
variable {V : Type*}

/-- Extending an `(f, g)`-DP-coloring from `G - v₀` to `G` whenever the safety bound
`∑ u ∈ G.neighborFinset v₀, g u + g v₀ ≤ f v₀` holds. -/
theorem IsMultiDpColorable.cons_vertex_of_safe [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v₀ : V} {f g : V → ℕ}
    (hInd : (G.induce ({v₀}ᶜ : Set V)).IsMultiDpColorable (fun u ↦ f u.1) (fun u ↦ g u.1))
    (hsafe : ∑ u ∈ G.neighborFinset v₀, g u + g v₀ ≤ f v₀) : G.IsMultiDpColorable f g := by
  classical
  intro C ℋ hf
  obtain ⟨φ', hφ'⟩ := DpCover.isColorable_iff_exists_isVertexColoring.mp
    (hInd (ℋ.induce ({v₀}ᶜ : Set V)) (hf.induce ({v₀}ᶜ : Set V)))
  let ψ : ∀ u : V, u ≠ v₀ → Finset C := fun u hu ↦
    (φ' ⟨u, hu⟩).map ⟨Subtype.val, Subtype.val_injective⟩
  have hψ_sub : ∀ u (hu : u ≠ v₀), ψ u hu ⊆ ℋ.list u := fun u hu c hc ↦
    let ⟨_, hx, hEq⟩ := Finset.mem_map.mp hc
    hEq ▸ DpCover.mem_induce_list_iff.mp (hφ'.1 ⟨u, hu⟩ hx)
  have hψ_card : ∀ u (hu : u ≠ v₀), (ψ u hu).card = g u := fun u hu ↦ by
    simp [ψ, hφ'.2.1 ⟨u, hu⟩]
  let forbAt : (G.neighborFinset v₀) → Finset C := fun u ↦
    (ℋ.list v₀).filter fun y ↦
      ∃ x ∈ ψ u.1 ((mem_neighborFinset G v₀ u.1).mp u.2).ne.symm, ℋ.graph.Adj x y
  have hforb_card : ∀ u ∈ (G.neighborFinset v₀).attach, (forbAt u).card ≤ g u.1 := fun u _ ↦ by
    have huv : G.Adj u.1 v₀ := ((mem_neighborFinset G v₀ u.1).mp u.2).symm
    have hne : u.1 ≠ v₀ := huv.ne
    simpa only [← hψ_card u.1 hne] using
      DpCover.card_matched_subset_le ℋ huv (hψ_sub u.1 hne) Finset.Subset.rfl
  let Forb : Finset C := (G.neighborFinset v₀).attach.biUnion forbAt
  have hForb_le : Forb.card ≤ ∑ u ∈ G.neighborFinset v₀, g u := by
    calc Forb.card ≤ ∑ u ∈ (G.neighborFinset v₀).attach, (forbAt u).card := Finset.card_biUnion_le
      _ ≤ ∑ u ∈ (G.neighborFinset v₀).attach, g u.1 := Finset.sum_le_sum hforb_card
      _ = ∑ u ∈ G.neighborFinset v₀, g u := Finset.sum_attach _ g
  have hrem : g v₀ ≤ (ℋ.list v₀ \ Forb).card := by
    have h1 := Finset.card_le_card_sdiff_add_card (s := ℋ.list v₀) (t := Forb)
    rw [hf v₀] at h1; omega
  obtain ⟨φ₀, hφ₀_sub, hφ₀_card⟩ := Finset.exists_subset_card_eq hrem
  let φ : V → Finset C := fun v ↦ if hv : v = v₀ then φ₀ else ψ v hv
  refine DpCover.IsVertexColoring.toIsColorable (φ := φ) ⟨fun v ↦ ?_, fun v ↦ ?_, ?_⟩
  · by_cases hv : v = v₀
    · simp only [φ, hv, ↓reduceDIte]; exact hφ₀_sub.trans Finset.sdiff_subset
    · simp only [φ, hv, ↓reduceDIte]; exact hψ_sub v hv
  · by_cases hv : v = v₀
    · simp only [φ, hv, ↓reduceDIte, hφ₀_card]
    · simp only [φ, hv, ↓reduceDIte, hψ_card v hv]
  · intro u v huv x hx y hy hxy
    by_cases hu : u = v₀
    · subst u; have hv : v ≠ v₀ := huv.ne.symm
      have hx' : x ∈ φ₀ := by simpa [φ] using hx
      have hy' : y ∈ ψ v hv := by simpa [φ, hv] using hy
      have hx_sdiff := hφ₀_sub hx'
      refine (Finset.mem_sdiff.mp hx_sdiff).2 (Finset.mem_biUnion.mpr
        ⟨⟨v, (mem_neighborFinset G v₀ v).mpr huv⟩, Finset.mem_attach _ _,
          Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx_sdiff).1, y, hy', hxy.symm⟩⟩)
    · by_cases hv : v = v₀
      · subst v
        have hx' : x ∈ ψ u hu := by simpa [φ, hu] using hx
        have hy' : y ∈ φ₀ := by simpa [φ] using hy
        have hy_sdiff := hφ₀_sub hy'
        refine (Finset.mem_sdiff.mp hy_sdiff).2 (Finset.mem_biUnion.mpr
          ⟨⟨u, (mem_neighborFinset G v₀ u).mpr huv.symm⟩, Finset.mem_attach _ _,
            Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy_sdiff).1, x, hx', hxy⟩⟩)
      · simp only [φ, hu, hv, ↓reduceDIte, ψ, Finset.mem_map,
          Function.Embedding.coeFn_mk] at hx hy
        obtain ⟨x', hx', rfl⟩ := hx; obtain ⟨y', hy', rfl⟩ := hy
        exact hφ'.2.2 (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) huv x' hx' y' hy' (DpCover.induce_adj.mpr hxy)

private theorem isMultiDpColorable_single_of_induce_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ},
      Fintype.card V = n →
      (∀ X : Set V, X.Nonempty → ∃ v ∈ X, {w ∈ X | G.Adj v w}.ncard ≤ d) →
      G.IsMultiDpColorable (fun _ ↦ d + 1) (fun _ ↦ 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    classical
    intro V _ G d hcard hdeg
    rcases isEmpty_or_nonempty V with _ | _
    · exact IsMultiDpColorable.of_isEmpty G _ _
    · obtain ⟨v₀, _, hv₀⟩ := hdeg Set.univ Set.univ_nonempty
      have hdeg_v₀ : G.degree v₀ ≤ d := by
        have hEq : {w ∈ (Set.univ : Set V) | G.Adj v₀ w} = G.neighborSet v₀ := by
          ext w; simp [mem_neighborSet]
        rwa [hEq, ncard_neighborSet] at hv₀
      have hsafe : ∑ _u ∈ G.neighborFinset v₀, (1 : ℕ) + 1 ≤ d + 1 := by
        simpa [Finset.sum_const, smul_eq_mul, mul_one, card_neighborFinset_eq_degree] using
          Nat.add_le_add_right hdeg_v₀ 1
      have hlt : Fintype.card ({v₀}ᶜ : Set V) < n := by
        rw [← hcard, ← Set.toFinset_card, ← Finset.card_univ]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩)
        intro hEq; have hv₀_mem : v₀ ∈ ({v₀}ᶜ : Set V).toFinset := hEq ▸ Finset.mem_univ v₀
        simp at hv₀_mem
      have hIndDeg : ∀ Y : Set ({v₀}ᶜ : Set V), Y.Nonempty →
          ∃ v ∈ Y, {w ∈ Y | (G.induce ({v₀}ᶜ : Set V)).Adj v w}.ncard ≤ d := by
        intro Y ⟨y₀, hy₀⟩
        obtain ⟨u, ⟨v, hvY, rfl⟩, huDeg⟩ := hdeg (Subtype.val '' Y) ⟨y₀.1, y₀, hy₀, rfl⟩
        refine ⟨v, hvY, le_trans ?_ huDeg⟩
        exact Set.ncard_le_ncard_of_injOn Subtype.val
          (fun w ⟨hwY, hvw⟩ ↦ ⟨⟨w, hwY, rfl⟩, hvw⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
          ((Subtype.val '' Y).toFinite.subset fun _ h ↦ h.1)
      intro C ℋ hf
      exact IsMultiDpColorable.cons_vertex_of_safe (f := fun _ ↦ d + 1) (g := fun _ ↦ 1)
        (ih _ hlt rfl hIndDeg) hsafe ℋ hf

/-- Every finite `d`-degenerate graph is `(d + 1, 1)`-DP-colorable. -/
theorem isMultiDpColorable_single_of_induce_exists_degree_le [Finite V] {G : SimpleGraph V}
    {d : ℕ} (hdeg : ∀ X : Set V, X.Nonempty → ∃ v ∈ X, {w ∈ X | G.Adj v w}.ncard ≤ d) :
    G.IsMultiDpColorable (fun _ ↦ d + 1) (fun _ ↦ 1) := by
  have := Fintype.ofFinite V
  intro C ℋ hf
  exact isMultiDpColorable_single_of_induce_aux (Fintype.card V) rfl hdeg ℋ hf

/-- Every finite graph of maximum degree at most `d` is `(d + 1, 1)`-DP-colorable. -/
theorem isMultiDpColorable_single_of_forall_degree_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hdeg : ∀ v : V, G.degree v ≤ d) :
    G.IsMultiDpColorable (fun _ ↦ d + 1) (fun _ ↦ 1) := by
  refine isMultiDpColorable_single_of_induce_exists_degree_le fun X ⟨v, hv⟩ ↦ ⟨v, hv, ?_⟩
  refine le_trans ?_ (hdeg v)
  rw [← ncard_neighborSet G v]
  exact Set.ncard_le_ncard (fun _ hw ↦ hw.2) (G.neighborSet v).toFinite

/-- Every finite graph of maximum degree at most `d` is `(d + 1)`-DP-colorable. -/
theorem isDPColorable_of_forall_degree_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hdeg : ∀ v : V, G.degree v ≤ d) : G.IsDPColorable (fun _ ↦ d + 1) :=
  isMultiDpColorable_one_iff_isDPColorable.mp (isMultiDpColorable_single_of_forall_degree_le hdeg)

end SafeAndDegeneracy

/-! ### Nontrivial Witnesses -/

section Witnesses

/-- `K₂` is `(2, 1)`-DP-colorable. -/
theorem isDPColorable_completeGraph_fin_two_two :
    (completeGraph (Fin 2)).IsDPColorable (fun _ ↦ 2) := by
  refine isDPColorable_of_forall_degree_le (d := 1) fun v ↦ ?_
  rw [← card_neighborFinset_eq_degree, neighborFinset_top, Finset.card_compl,
    Finset.card_singleton, Fintype.card_fin]

/-- `K₂` is not `(1, 1)`-DP-colorable. -/
theorem not_isDPColorable_completeGraph_fin_two_one :
    ¬ (completeGraph (Fin 2)).IsDPColorable (fun _ ↦ 1) := by
  classical
  rw [← isMultiDpColorable_one_iff_isDPColorable, isMultiDpColorable_iff]
  intro hcol
  let ℋ : DpCover (completeGraph (Fin 2)) (Fin 2) :=
    { graph := completeGraph (Fin 2)
      list := fun u ↦ {u}
      existsUnique_mem := fun x ↦ ⟨x, Finset.mem_singleton_self x,
        fun _ hu ↦ (Finset.mem_singleton.mp hu).symm⟩
      adj_imp := fun _ _ _ _ hxy hxu hyv ↦ by
        rw [Finset.mem_singleton] at hxu hyv; subst hxu hyv; exact Or.inr hxy
      complete_part := fun _ _ _ hxu hyu hne ↦ by
        rw [Finset.mem_singleton] at hxu hyu; exact absurd (hxu.trans hyu.symm) hne
      matching_between := fun _ _ _ _ _ _ _ hy₁ hy₂ _ _ ↦ by
        rw [Finset.mem_singleton] at hy₁ hy₂; exact hy₁.trans hy₂.symm }
  obtain ⟨S, hS⟩ := hcol ℋ (fun v ↦ Finset.card_singleton v)
  rw [DpCover.isColoring_iff] at hS
  have hmem : ∀ u : Fin 2, u ∈ S := fun u ↦ by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hS.2 u]; omega)
    rw [Finset.mem_inter, Finset.mem_singleton] at hx; exact hx.2 ▸ hx.1
  obtain ⟨v, hv0, hv1⟩ := hS.1 0 (hmem 0) 1 (hmem 1) (by decide : ℋ.graph.Adj (0 : Fin 2) 1)
  have h01 : (0 : Fin 2) = 1 :=
    (Finset.mem_singleton.mp hv0).trans (Finset.mem_singleton.mp hv1).symm
  omega

/-- `K₃` is not `(2, 1)`-DP-colorable. -/
theorem not_isDPColorable_completeGraph_fin_three_two :
    ¬ (completeGraph (Fin 3)).IsDPColorable (fun _ ↦ 2) := by
  classical
  rw [← isMultiDpColorable_one_iff_isDPColorable, isMultiDpColorable_iff]
  intro hcol
  let ℋ : DpCover (completeGraph (Fin 3)) (Fin 3 × Fin 2) :=
    { graph := {
        Adj a b := a ≠ b ∧ (a.1 = b.1 ∨ a.2 = b.2)
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.elim (fun h1 ↦ Or.inl h1.symm)
          (fun h2 ↦ Or.inr h2.symm)⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
      list u := { (u, 0), (u, 1) }
      existsUnique_mem := fun ⟨u, i⟩ ↦ ⟨u, by
        rcases i with ⟨_ | _ | _, hi⟩ <;> [simp; simp; omega], fun v hv ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hv
          rcases hv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl⟩
      adj_imp := fun _ _ u v _ ha hb ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases eq_or_ne u v with rfl | huv <;> [exact Or.inl rfl; exact Or.inr huv]
      complete_part := fun u a b ha hb hne ↦ ⟨hne, Or.inl (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rfl)⟩
      matching_between := fun u v huv x y₁ y₂ hx hy₁ hy₂ hx₁ hx₂ ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy₁ hy₂
        have hxu : x.1 = u := by rcases hx with rfl | rfl <;> rfl
        have hy₁v : y₁.1 = v := by rcases hy₁ with rfl | rfl <;> rfl
        have hy₂v : y₂.1 = v := by rcases hy₂ with rfl | rfl <;> rfl
        exact Prod.ext (hy₁v.trans hy₂v.symm)
          ((hx₁.2.resolve_left (by rw [hxu, hy₁v]; exact huv)).symm.trans
            (hx₂.2.resolve_left (by rw [hxu, hy₂v]; exact huv))) }
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  obtain ⟨S, hS⟩ := hcol ℋ (fun _ ↦ Finset.card_pair fun h ↦ h01 (congrArg Prod.snd h))
  rw [DpCover.isColoring_iff] at hS
  have hex : ∀ u : Fin 3, ∃ i : Fin 2, (u, i) ∈ S := fun u ↦ by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [hS.2 u]; omega)
    rw [Finset.mem_inter] at hp
    have hpL : p ∈ ({ (u, 0), (u, 1) } : Finset (Fin 3 × Fin 2)) := hp.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpL
    have hpu : p.1 = u := by rcases hpL with rfl | rfl <;> rfl
    exact ⟨p.2, hpu ▸ hp.1⟩
  let φ : Fin 3 → Fin 2 := fun u ↦ (hex u).choose
  have hinj : Function.Injective φ := fun u v huv ↦ by
    by_contra hne
    obtain ⟨w, hwu, hwv⟩ := hS.1 (u, φ u) (hex u).choose_spec (v, φ v) (hex v).choose_spec
      ⟨fun h ↦ hne (congrArg Prod.fst h), Or.inr huv⟩
    have hmem : ∀ (z : Fin 3) (i : Fin 2),
        (z, i) ∈ ({ (w, 0), (w, 1) } : Finset (Fin 3 × Fin 2)) → z = w := fun z i h ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
    exact hne ((hmem u (φ u) hwu).trans (hmem v (φ v) hwv).symm)
  have hle : Fintype.card (Fin 3) ≤ Fintype.card (Fin 2) := Fintype.card_le_of_injective φ hinj
  simp at hle

/-- `K₂` is `(4, 2)`-DP-colorable. -/
theorem isMultiDpColorable_completeGraph_fin_two_four_two :
    (completeGraph (Fin 2)).IsMultiDpColorable (fun _ ↦ 4) (fun _ ↦ 2) := by
  have hsub : Subsingleton ({(0 : Fin 2)}ᶜ : Set (Fin 2)) := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
    rcases a with ⟨_ | _ | _, haLt⟩ <;> rcases b with ⟨_ | _ | _, hbLt⟩ <;>
      first | exact absurd rfl ha | exact absurd rfl hb | rfl | omega⟩
  have hdeg : (completeGraph (Fin 2)).degree 0 = 1 := by
    rw [← card_neighborFinset_eq_degree]
    have hnb : (completeGraph (Fin 2)).neighborFinset 0 = {1} := by
      ext v; simp only [mem_neighborFinset, completeGraph_eq_top, top_adj, Finset.mem_singleton]
      rcases v with ⟨_ | _ | _, hLt⟩ <;> [simp; simp; omega]
    rw [hnb, Finset.card_singleton]
  intro C ℋ hf
  refine IsMultiDpColorable.cons_vertex_of_safe (v₀ := (0 : Fin 2))
    (f := fun _ ↦ 4) (g := fun _ ↦ 2)
    (@IsMultiDpColorable.of_subsingleton _ hsub _ (fun _ ↦ 4) (fun _ ↦ 2)
      fun _ ↦ Nat.le_add_left 2 2) ?_ ℋ hf
  rw [Finset.sum_const, smul_eq_mul, card_neighborFinset_eq_degree, hdeg]

end Witnesses

end SimpleGraph
