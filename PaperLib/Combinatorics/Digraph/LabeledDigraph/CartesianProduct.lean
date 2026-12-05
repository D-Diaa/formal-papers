module

public import PaperLib.Combinatorics.Digraph.LabeledDigraph.Basic

/-!
# Cartesian Box Product of Edge-Labelled Directed Multigraphs

This module develops the classical Cartesian (box) product `G₁.boxProd G₂` of edge-labelled directed
multigraphs over a common label alphabet `L`:

1. **Cartesian box product and horizontal/vertical steps**: `boxProd`, `vertexSet_boxProd`,
   `hasArc_boxProd_mk`, `hasArc_boxProd`, `HasArc.boxProd_right`, `HasArc.boxProd_left`,
   `Adj.boxProd_right`, and `Adj.boxProd_left`.
2. **Commutativity, associativity, label sets, and fibre slices**: `boxProdCommIso`,
   `boxProdAssocIso`, `labelSet_boxProd_subset`, `labelSet_boxProd`, `boxProdLeftSliceIso`, and
   `boxProdRightSliceIso`.
3. **Source factorization**: `isSource_boxProd_iff` and `setOf_isSource_boxProd`.
4. **Finiteness, looplessness, walk decomposition, acyclicity, and topological levels**:
   `IsFinite.boxProd`, `ncard_vertexSet_boxProd`, `IsLoopless.boxProd`, `ncard_arcSet_boxProd`,
   `DirWalk.fstBoxProd`, `DirWalk.sndBoxProd`,
   `DirWalk.length_fstBoxProd_add_length_sndBoxProd`, `DirWalk.liftLeft`, `DirWalk.liftRight`,
   `IsAcyclic.boxProd`, `level_boxProd`, and `boxProd_tournamentFin3_simplePathFin3_benchmark`.

## Main declarations

- `PaperLib.Digraph.LabeledDigraph.boxProd`, `PaperLib.Digraph.LabeledDigraph.boxProd_def`,
  `PaperLib.Digraph.LabeledDigraph.vertexSet_boxProd`,
  `PaperLib.Digraph.LabeledDigraph.hasArc_boxProd_mk`,
  `PaperLib.Digraph.LabeledDigraph.hasArc_boxProd`,
  `PaperLib.Digraph.LabeledDigraph.HasArc.boxProd_right`,
  `PaperLib.Digraph.LabeledDigraph.HasArc.boxProd_left`,
  `PaperLib.Digraph.LabeledDigraph.Adj.boxProd_right`,
  `PaperLib.Digraph.LabeledDigraph.Adj.boxProd_left`
- `PaperLib.Digraph.LabeledDigraph.boxProdCommIso`,
  `PaperLib.Digraph.LabeledDigraph.val_vertexEquiv_boxProdCommIso`,
  `PaperLib.Digraph.LabeledDigraph.boxProdCommIso_symm`,
  `PaperLib.Digraph.LabeledDigraph.boxProdAssocIso`,
  `PaperLib.Digraph.LabeledDigraph.val_vertexEquiv_boxProdAssocIso`,
  `PaperLib.Digraph.LabeledDigraph.val_vertexEquiv_symm_boxProdAssocIso`,
  `PaperLib.Digraph.LabeledDigraph.labelSet_boxProd_subset`,
  `PaperLib.Digraph.LabeledDigraph.labelSet_boxProd`,
  `PaperLib.Digraph.LabeledDigraph.boxProdLeftSliceIso`,
  `PaperLib.Digraph.LabeledDigraph.val_vertexEquiv_boxProdLeftSliceIso`,
  `PaperLib.Digraph.LabeledDigraph.boxProdRightSliceIso`,
  `PaperLib.Digraph.LabeledDigraph.val_vertexEquiv_boxProdRightSliceIso`
- `PaperLib.Digraph.LabeledDigraph.isSource_boxProd_iff`,
  `PaperLib.Digraph.LabeledDigraph.setOf_isSource_boxProd`
- `PaperLib.Digraph.LabeledDigraph.IsFinite.boxProd`,
  `PaperLib.Digraph.LabeledDigraph.ncard_vertexSet_boxProd`,
  `PaperLib.Digraph.LabeledDigraph.IsLoopless.boxProd`,
  `PaperLib.Digraph.LabeledDigraph.ncard_arcSet_boxProd`,
  `PaperLib.Digraph.LabeledDigraph.DirWalk.fstBoxProd`,
  `PaperLib.Digraph.LabeledDigraph.DirWalk.sndBoxProd`,
  `PaperLib.Digraph.LabeledDigraph.DirWalk.length_fstBoxProd_add_length_sndBoxProd`,
  `PaperLib.Digraph.LabeledDigraph.DirWalk.liftLeft`,
  `PaperLib.Digraph.LabeledDigraph.DirWalk.liftRight`,
  `PaperLib.Digraph.LabeledDigraph.IsAcyclic.boxProd`,
  `PaperLib.Digraph.LabeledDigraph.level_boxProd`,
  `PaperLib.Digraph.LabeledDigraph.boxProd_tournamentFin3_simplePathFin3_benchmark`
-/

public section

open Function Relation Set

namespace PaperLib.Digraph.LabeledDigraph

/-! ### Definition and arc-incidence API of the Cartesian box product -/

section Defs
variable {α β L : Type*}

/-- The Cartesian (box) product of two edge-labelled directed multigraphs `G₁` and `G₂` over a
common label alphabet `L`, with vertex set `G₁.vertexSet ×ˢ G₂.vertexSet`, horizontal arcs fixing an
active `G₁`-coordinate, and vertical arcs fixing an active `G₂`-coordinate. -/
@[expose] def boxProd (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L) :
    LabeledDigraph (α × β) L where
  vertexSet := G₁.vertexSet ×ˢ G₂.vertexSet
  arcSet :=
    {e | (e.1.1 ∈ G₁.vertexSet ∧ e.1.1 = e.2.1.1 ∧ G₂.HasArc e.1.2 e.2.1.2 e.2.2) ∨
      (G₁.HasArc e.1.1 e.2.1.1 e.2.2 ∧ e.1.2 ∈ G₂.vertexSet ∧ e.1.2 = e.2.1.2)}
  tail_mem_of_hasArc
    | _, _, _, Or.inl ⟨hu, _, ha⟩ => ⟨hu, G₂.tail_mem_of_hasArc ha⟩
    | _, _, _, Or.inr ⟨ha, hv, _⟩ => ⟨G₁.tail_mem_of_hasArc ha, hv⟩
  head_mem_of_hasArc
    | _, _, _, Or.inl ⟨hu, hpq, ha⟩ => ⟨hpq ▸ hu, G₂.head_mem_of_hasArc ha⟩
    | _, _, _, Or.inr ⟨ha, hv, hpq⟩ => ⟨G₁.head_mem_of_hasArc ha, hpq ▸ hv⟩

/-- Unfolding characterization of `PaperLib.Digraph.LabeledDigraph.boxProd`. -/
theorem boxProd_def (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L) :
    G₁.boxProd G₂ =
      ⟨G₁.vertexSet ×ˢ G₂.vertexSet,
        {e | (e.1.1 ∈ G₁.vertexSet ∧ e.1.1 = e.2.1.1 ∧ G₂.HasArc e.1.2 e.2.1.2 e.2.2) ∨
          (G₁.HasArc e.1.1 e.2.1.1 e.2.2 ∧ e.1.2 ∈ G₂.vertexSet ∧ e.1.2 = e.2.1.2)},
        fun _ _ _ h ↦ h.elim (fun ⟨hu, _, ha⟩ ↦ ⟨hu, G₂.tail_mem_of_hasArc ha⟩)
          (fun ⟨ha, hv, _⟩ ↦ ⟨G₁.tail_mem_of_hasArc ha, hv⟩),
        fun _ _ _ h ↦ h.elim (fun ⟨hu, hpq, ha⟩ ↦ ⟨hpq ▸ hu, G₂.head_mem_of_hasArc ha⟩)
          (fun ⟨ha, hv, hpq⟩ ↦ ⟨G₁.head_mem_of_hasArc ha, hpq ▸ hv⟩)⟩ := rfl

/-- The active vertex set of `G₁.boxProd G₂` is `G₁.vertexSet ×ˢ G₂.vertexSet`. -/
@[simp, grind =] theorem vertexSet_boxProd (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L) :
    (G₁.boxProd G₂).vertexSet = G₁.vertexSet ×ˢ G₂.vertexSet := rfl

/-- Labelled arc incidence in `G₁.boxProd G₂` on explicit coordinate pairs `(u₁, v₁)` and
`(u₂, v₂)`. -/
@[simp, grind =] theorem hasArc_boxProd_mk {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    {u₁ u₂ : α} {v₁ v₂ : β} {l : L} :
    (G₁.boxProd G₂).HasArc (u₁, v₁) (u₂, v₂) l ↔
      (u₁ ∈ G₁.vertexSet ∧ u₁ = u₂ ∧ G₂.HasArc v₁ v₂ l) ∨
        (G₁.HasArc u₁ u₂ l ∧ v₁ ∈ G₂.vertexSet ∧ v₁ = v₂) := Iff.rfl

/-- Labelled arc incidence in `G₁.boxProd G₂` between arbitrary pairs `p, q : α × β`. -/
theorem hasArc_boxProd {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L} {p q : α × β} {l : L} :
    (G₁.boxProd G₂).HasArc p q l ↔
      (p.1 ∈ G₁.vertexSet ∧ p.1 = q.1 ∧ G₂.HasArc p.2 q.2 l) ∨
        (G₁.HasArc p.1 q.1 l ∧ p.2 ∈ G₂.vertexSet ∧ p.2 = q.2) := Iff.rfl

/-- Horizontal step in `G₁.boxProd G₂`: an arc `G₂.HasArc v₁ v₂ l` lifts along any active vertex
`hu : u ∈ G₁.vertexSet` to `(G₁.boxProd G₂).HasArc (u, v₁) (u, v₂) l`. -/
theorem HasArc.boxProd_right {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L} {u : α}
    {v₁ v₂ : β} {l : L} (ha : G₂.HasArc v₁ v₂ l) (hu : u ∈ G₁.vertexSet) :
    (G₁.boxProd G₂).HasArc (u, v₁) (u, v₂) l :=
  Or.inl ⟨hu, rfl, ha⟩

/-- Vertical step in `G₁.boxProd G₂`: an arc `G₁.HasArc u₁ u₂ l` lifts along any active vertex
`hv : v ∈ G₂.vertexSet` to `(G₁.boxProd G₂).HasArc (u₁, v) (u₂, v) l`. -/
theorem HasArc.boxProd_left {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L} {u₁ u₂ : α}
    {v : β} {l : L} (ha : G₁.HasArc u₁ u₂ l) (hv : v ∈ G₂.vertexSet) :
    (G₁.boxProd G₂).HasArc (u₁, v) (u₂, v) l :=
  Or.inr ⟨ha, hv, rfl⟩

/-- Horizontal adjacency lift in `G₁.boxProd G₂` along an active vertex `hu : u ∈ G₁.vertexSet`. -/
theorem Adj.boxProd_right {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L} {u : α} {v₁ v₂ : β}
    (hadj : G₂.Adj v₁ v₂) (hu : u ∈ G₁.vertexSet) :
    (G₁.boxProd G₂).Adj (u, v₁) (u, v₂) :=
  let ⟨_, ha⟩ := (adj_def G₂ v₁ v₂).mp hadj; (ha.boxProd_right hu).adj

/-- Vertical adjacency lift in `G₁.boxProd G₂` along an active vertex `hv : v ∈ G₂.vertexSet`. -/
theorem Adj.boxProd_left {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L} {u₁ u₂ : α} {v : β}
    (hadj : G₁.Adj u₁ u₂) (hv : v ∈ G₂.vertexSet) :
    (G₁.boxProd G₂).Adj (u₁, v) (u₂, v) :=
  let ⟨_, ha⟩ := (adj_def G₁ u₁ u₂).mp hadj; (ha.boxProd_left hv).adj

end Defs

/-! ### Commutativity, associativity, label sets, and fibre slices -/

section AlgebraAndSlices
variable {α β γ L : Type*}

/-- Coordinate-swap isomorphism between `G₁.boxProd G₂` and `G₂.boxProd G₁`. -/
@[expose] def boxProdCommIso (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L) :
    (G₁.boxProd G₂).Iso (G₂.boxProd G₁) where
  vertexEquiv :=
    { toFun := fun p ↦ ⟨p.1.swap, p.2.2, p.2.1⟩
      invFun := fun p ↦ ⟨p.1.swap, p.2.2, p.2.1⟩
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl }
  hasArc_iff {p q l} := by
    rcases p with ⟨⟨u₁, v₁⟩, _⟩; rcases q with ⟨⟨u₂, v₂⟩, _⟩
    simp only [Equiv.coe_fn_mk, Prod.swap_prod_mk, hasArc_boxProd_mk]
    tauto

/-- `boxProdCommIso` acts on active vertices by `Prod.swap`. -/
@[grind =] theorem val_vertexEquiv_boxProdCommIso (G₁ : LabeledDigraph α L)
    (G₂ : LabeledDigraph β L) (p : (G₁.boxProd G₂).vertexSet) :
    ((G₁.boxProdCommIso G₂).vertexEquiv p : β × α) = p.1.swap := rfl

/-- The inverse of `G₁.boxProdCommIso G₂` is `G₂.boxProdCommIso G₁`. -/
@[simp, grind =] theorem boxProdCommIso_symm (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L) :
    (G₁.boxProdCommIso G₂).symm = G₂.boxProdCommIso G₁ := rfl

/-- Reassociation isomorphism between `(G₁.boxProd G₂).boxProd G₃` and
`G₁.boxProd (G₂.boxProd G₃)`. -/
@[expose]
def boxProdAssocIso (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L) (G₃ : LabeledDigraph γ L) :
    ((G₁.boxProd G₂).boxProd G₃).Iso (G₁.boxProd (G₂.boxProd G₃)) where
  vertexEquiv :=
    { toFun := fun p ↦ ⟨(p.1.1.1, p.1.1.2, p.1.2), p.2.1.1, p.2.1.2, p.2.2⟩
      invFun := fun p ↦ ⟨((p.1.1, p.1.2.1), p.1.2.2), ⟨p.2.1, p.2.2.1⟩, p.2.2.2⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _, _⟩, _, _⟩ ↦ rfl }
  hasArc_iff {p q l} := by
    rcases p with ⟨⟨⟨u₁, v₁⟩, w₁⟩, ⟨hu₁, hv₁⟩, hw₁⟩
    rcases q with ⟨⟨⟨u₂, v₂⟩, w₂⟩, ⟨_, _⟩, _⟩
    change u₁ ∈ G₁.vertexSet at hu₁
    change v₁ ∈ G₂.vertexSet at hv₁
    change w₁ ∈ G₃.vertexSet at hw₁
    change ((G₁.boxProd G₂).boxProd G₃).HasArc ((u₁, v₁), w₁) ((u₂, v₂), w₂) l ↔
      (G₁.boxProd (G₂.boxProd G₃)).HasArc (u₁, v₁, w₁) (u₂, v₂, w₂) l
    simp only [hasArc_boxProd_mk, vertexSet_boxProd, mem_prod, Prod.mk.injEq, hu₁, hv₁, hw₁,
      true_and]
    tauto

/-- `boxProdAssocIso` reassociates active vertex triples `((u, v), w) ↦ (u, (v, w))`. -/
@[grind =] theorem val_vertexEquiv_boxProdAssocIso (G₁ : LabeledDigraph α L)
    (G₂ : LabeledDigraph β L) (G₃ : LabeledDigraph γ L)
    (p : ((G₁.boxProd G₂).boxProd G₃).vertexSet) :
    ((G₁.boxProdAssocIso G₂ G₃).vertexEquiv p : α × β × γ) = (p.1.1.1, p.1.1.2, p.1.2) := rfl

/-- The inverse of `boxProdAssocIso` sends `(u, (v, w))` to `((u, v), w)`. -/
@[grind =] theorem val_vertexEquiv_symm_boxProdAssocIso (G₁ : LabeledDigraph α L)
    (G₂ : LabeledDigraph β L) (G₃ : LabeledDigraph γ L)
    (p : (G₁.boxProd (G₂.boxProd G₃)).vertexSet) :
    ((G₁.boxProdAssocIso G₂ G₃).symm.vertexEquiv p : (α × β) × γ) =
      ((p.1.1, p.1.2.1), p.1.2.2) := rfl

/-- Every label occurring in `G₁.boxProd G₂` belongs to `G₁.labelSet ∪ G₂.labelSet`. -/
theorem labelSet_boxProd_subset (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L) :
    (G₁.boxProd G₂).labelSet ⊆ G₁.labelSet ∪ G₂.labelSet := by
  rintro l ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩, ha⟩
  rw [hasArc_boxProd_mk] at ha
  rcases ha with ⟨_, _, ha₂⟩ | ⟨ha₁, _, _⟩
  · exact Or.inr ⟨v₁, v₂, ha₂⟩
  · exact Or.inl ⟨u₁, u₂, ha₁⟩

/-- When both factor vertex sets are nonempty, the label set of `G₁.boxProd G₂` equals
`G₁.labelSet ∪ G₂.labelSet`. -/
@[simp, grind =] theorem labelSet_boxProd {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    (h₁ : G₁.vertexSet.Nonempty) (h₂ : G₂.vertexSet.Nonempty) :
    (G₁.boxProd G₂).labelSet = G₁.labelSet ∪ G₂.labelSet := by
  refine Subset.antisymm (labelSet_boxProd_subset G₁ G₂) ?_
  rcases h₁ with ⟨u₀, hu₀⟩; rcases h₂ with ⟨v₀, hv₀⟩
  rintro l (⟨u₁, u₂, ha₁⟩ | ⟨v₁, v₂, ha₂⟩)
  · exact ⟨(u₁, v₀), (u₂, v₀), ha₁.boxProd_left hv₀⟩
  · exact ⟨(u₀, v₁), (u₀, v₂), ha₂.boxProd_right hu₀⟩

/-- Vertical fibre-slice isomorphism: for any active vertex `hv : v ∈ G₂.vertexSet` of a loopless
digraph `G₂`, `G₁` is isomorphic to the subgraph of `G₁.boxProd G₂` induced on `univ ×ˢ {v}`. -/
@[expose] def boxProdLeftSliceIso (G₁ : LabeledDigraph α L) {G₂ : LabeledDigraph β L} {v : β}
    (hv : v ∈ G₂.vertexSet) (hl₂ : G₂.IsLoopless) :
    G₁.Iso ((G₁.boxProd G₂).induce (univ ×ˢ {v})) where
  vertexEquiv :=
    { toFun := fun u ↦ ⟨(u.1, v), ⟨u.2, hv⟩, trivial, rfl⟩
      invFun := fun p ↦ ⟨p.1.1, p.2.1.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, w⟩, _, _, hw⟩ ↦ by
        simp only [mem_singleton_iff] at hw; subst hw; rfl }
  hasArc_iff {u₁ u₂ l} := by
    simp only [Equiv.coe_fn_mk, hasArc_induce, hasArc_boxProd_mk, mem_prod, mem_univ,
      mem_singleton_iff, and_true, hv]
    exact ⟨fun ha ↦ Or.inr ha,
      fun h ↦ h.elim (fun ⟨_, _, ha₂⟩ ↦ absurd ha₂ ((isLoopless_def G₂).mp hl₂ v l)) id⟩

/-- `boxProdLeftSliceIso` embeds `u : G₁.vertexSet` as `(u.1, v)`. -/
@[grind =] theorem val_vertexEquiv_boxProdLeftSliceIso (G₁ : LabeledDigraph α L)
    {G₂ : LabeledDigraph β L} {v : β} (hv : v ∈ G₂.vertexSet) (hl₂ : G₂.IsLoopless)
    (u : G₁.vertexSet) :
    ((G₁.boxProdLeftSliceIso hv hl₂).vertexEquiv u : α × β) = (u.1, v) := rfl

/-- Horizontal fibre-slice isomorphism: for any active vertex `hu : u ∈ G₁.vertexSet` of a loopless
digraph `G₁`, `G₂` is isomorphic to the subgraph of `G₁.boxProd G₂` induced on `{u} ×ˢ univ`. -/
@[expose] def boxProdRightSliceIso (G₂ : LabeledDigraph β L) {G₁ : LabeledDigraph α L} {u : α}
    (hu : u ∈ G₁.vertexSet) (hl₁ : G₁.IsLoopless) :
    G₂.Iso ((G₁.boxProd G₂).induce ({u} ×ˢ univ)) where
  vertexEquiv :=
    { toFun := fun v ↦ ⟨(u, v.1), ⟨hu, v.2⟩, rfl, trivial⟩
      invFun := fun p ↦ ⟨p.1.2, p.2.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨w, _⟩, _, hw, _⟩ ↦ by
        simp only [mem_singleton_iff] at hw; subst hw; rfl }
  hasArc_iff {v₁ v₂ l} := by
    simp only [Equiv.coe_fn_mk, hasArc_induce, hasArc_boxProd_mk, mem_prod, mem_singleton_iff,
      mem_univ, and_true, true_and, hu]
    exact ⟨fun ha ↦ Or.inl ha,
      fun h ↦ h.elim id (fun ⟨ha₁, _, _⟩ ↦ absurd ha₁ ((isLoopless_def G₁).mp hl₁ u l))⟩

/-- `boxProdRightSliceIso` embeds `v : G₂.vertexSet` as `(u, v.1)`. -/
@[grind =] theorem val_vertexEquiv_boxProdRightSliceIso (G₂ : LabeledDigraph β L)
    {G₁ : LabeledDigraph α L} {u : α} (hu : u ∈ G₁.vertexSet) (hl₁ : G₁.IsLoopless)
    (v : G₂.vertexSet) :
    ((G₂.boxProdRightSliceIso hu hl₁).vertexEquiv v : α × β) = (u, v.1) := rfl

end AlgebraAndSlices

/-! ### Source factorization -/

section Sources
variable {α β L : Type*}

/-- A pair `p : α × β` is a source of `G₁.boxProd G₂` if and only if `p.1` is a source of `G₁` and
`p.2` is a source of `G₂`. -/
@[simp, grind =] theorem isSource_boxProd_iff {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    {p : α × β} :
    (G₁.boxProd G₂).IsSource p ↔ G₁.IsSource p.1 ∧ G₂.IsSource p.2 := by
  rcases p with ⟨u, v⟩
  refine ⟨fun hs ↦ ⟨(isSource_def _ _).mpr ⟨hs.mem_vertexSet.1, fun u' l ha₁ ↦ ?_⟩,
      (isSource_def _ _).mpr ⟨hs.mem_vertexSet.2, fun v' l ha₂ ↦ ?_⟩⟩,
    fun ⟨hs₁, hs₂⟩ ↦ (isSource_def _ _).mpr
      ⟨⟨hs₁.mem_vertexSet, hs₂.mem_vertexSet⟩, fun ⟨u', v'⟩ l ha ↦ ?_⟩⟩
  · exact hs.not_hasArc (u', v) l (ha₁.boxProd_left hs.mem_vertexSet.2)
  · exact hs.not_hasArc (u, v') l (ha₂.boxProd_right hs.mem_vertexSet.1)
  · rw [hasArc_boxProd_mk] at ha
    exact ha.elim (fun ⟨_, _, ha₂⟩ ↦ hs₂.not_hasArc v' l ha₂)
      (fun ⟨ha₁, _, _⟩ ↦ hs₁.not_hasArc u' l ha₁)

/-- The set of source vertices of `G₁.boxProd G₂` factors as the Cartesian product of the source
sets of `G₁` and `G₂`. -/
theorem setOf_isSource_boxProd (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L) :
    {p | (G₁.boxProd G₂).IsSource p} = {u | G₁.IsSource u} ×ˢ {v | G₂.IsSource v} := by
  ext p; exact isSource_boxProd_iff

end Sources

/-! ### Preservation of finiteness, looplessness, walk decomposition, acyclicity, and levels -/

section Preservation
variable {α β L : Type*}

private def horArcMap (α β L : Type*) : α × (β × β × L) → (α × β) × (α × β) × L :=
  fun ⟨u, v₁, v₂, l⟩ ↦ ((u, v₁), (u, v₂), l)

private def verArcMap (α β L : Type*) : (α × α × L) × β → (α × β) × (α × β) × L :=
  fun ⟨⟨u₁, u₂, l⟩, v⟩ ↦ ((u₁, v), (u₂, v), l)

private lemma horArcMap_injective : Injective (horArcMap α β L) := by
  rintro ⟨u, v₁, v₂, l⟩ ⟨u', v₁', v₂', l'⟩ h
  simp only [horArcMap, Prod.mk.injEq] at h
  rcases h with ⟨⟨rfl, rfl⟩, ⟨_, rfl⟩, rfl⟩; rfl

private lemma verArcMap_injective : Injective (verArcMap α β L) := by
  rintro ⟨⟨u₁, u₂, l⟩, v⟩ ⟨⟨u₁', u₂', l'⟩, v'⟩ h
  simp only [verArcMap, Prod.mk.injEq] at h
  rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, _⟩, rfl⟩; rfl

private lemma arcSet_boxProd_eq_union (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L) :
    (G₁.boxProd G₂).arcSet =
      horArcMap α β L '' (G₁.vertexSet ×ˢ G₂.arcSet) ∪
        verArcMap α β L '' (G₁.arcSet ×ˢ G₂.vertexSet) := by
  ext ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩, l⟩
  simp only [mem_arcSet_iff, hasArc_boxProd_mk, mem_union, mem_image, Prod.exists, mem_prod]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨hu₁, rfl, ha₂⟩ | ⟨ha₁, hv₁, rfl⟩
    · exact Or.inl ⟨u₁, v₁, v₂, l, ⟨hu₁, ha₂⟩, rfl⟩
    · exact Or.inr ⟨u₁, u₂, l, v₁, ⟨ha₁, hv₁⟩, rfl⟩
  · rcases h with ⟨u, v₁', v₂', l', ⟨hu, ha₂⟩, heq⟩ | ⟨u₁', u₂', l', v, ⟨ha₁, hv⟩, heq⟩
    · simp only [horArcMap, Prod.mk.injEq] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
      exact Or.inl ⟨hu, rfl, ha₂⟩
    · simp only [verArcMap, Prod.mk.injEq] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
      exact Or.inr ⟨ha₁, hv, rfl⟩

/-- The Cartesian box product of two finite edge-labelled directed multigraphs is finite. -/
theorem IsFinite.boxProd {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    (h₁ : G₁.IsFinite) (h₂ : G₂.IsFinite) : (G₁.boxProd G₂).IsFinite := by
  rw [isFinite_def] at h₁ h₂ ⊢
  refine ⟨h₁.1.prod h₂.1, ?_⟩
  rw [arcSet_boxProd_eq_union]
  exact ((h₁.1.prod h₂.2).image _).union ((h₁.2.prod h₂.1).image _)

/-- The vertex cardinality `ncard` of `G₁.boxProd G₂` equals the product of the factor vertex
cardinalities. -/
theorem ncard_vertexSet_boxProd (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L) :
    (G₁.boxProd G₂).vertexSet.ncard = G₁.vertexSet.ncard * G₂.vertexSet.ncard :=
  ncard_prod

/-- The Cartesian box product of two loopless edge-labelled directed multigraphs is loopless. -/
theorem IsLoopless.boxProd {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    (h₁ : G₁.IsLoopless) (h₂ : G₂.IsLoopless) : (G₁.boxProd G₂).IsLoopless := by
  rw [isLoopless_def] at h₁ h₂ ⊢
  rintro ⟨u, v⟩ l ha
  rw [hasArc_boxProd_mk] at ha
  exact ha.elim (fun ⟨_, _, ha₂⟩ ↦ h₂ v l ha₂) (fun ⟨ha₁, _, _⟩ ↦ h₁ u l ha₁)

/-- For finite loopless multigraphs `G₁` and `G₂`, the horizontal and vertical arc families of
`G₁.boxProd G₂` are disjoint, giving
`|A(G₁ □ G₂)| = |V(G₁)| * |A(G₂)| + |A(G₁)| * |V(G₂)|`. -/
theorem ncard_arcSet_boxProd {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    (hfin₁ : G₁.IsFinite) (hfin₂ : G₂.IsFinite) (hl₁ : G₁.IsLoopless) (hl₂ : G₂.IsLoopless) :
    (G₁.boxProd G₂).arcSet.ncard =
      G₁.vertexSet.ncard * G₂.arcSet.ncard + G₁.arcSet.ncard * G₂.vertexSet.ncard := by
  let S₁ : Set ((α × β) × (α × β) × L) := {e ∈ (G₁.boxProd G₂).arcSet | e.1.1 = e.2.1.1}
  let S₂ : Set ((α × β) × (α × β) × L) := {e ∈ (G₁.boxProd G₂).arcSet | e.1.2 = e.2.1.2}
  have hS₁ : S₁ = horArcMap α β L '' (G₁.vertexSet ×ˢ G₂.arcSet) := by
    ext ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩, l⟩
    simp only [S₁, mem_arcSet_iff, mem_image, Prod.exists, mem_prod]
    refine ⟨fun ⟨ha, hu⟩ ↦ ?_, fun ⟨u, v₁', v₂', l', ⟨hu, ha₂⟩, heq⟩ ↦ ?_⟩
    · change u₁ = u₂ at hu; subst hu
      exact ha.elim (fun ⟨hu₁, _, ha₂⟩ ↦ ⟨u₁, v₁, v₂, l, ⟨hu₁, ha₂⟩, rfl⟩)
        (fun ⟨ha₁, _, _⟩ ↦ absurd ha₁ ((isLoopless_def G₁).mp hl₁ u₁ l))
    · simp only [horArcMap, Prod.mk.injEq] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
      exact ⟨Or.inl ⟨hu, rfl, ha₂⟩, rfl⟩
  have hS₂ : S₂ = verArcMap α β L '' (G₁.arcSet ×ˢ G₂.vertexSet) := by
    ext ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩, l⟩
    simp only [S₂, mem_arcSet_iff, mem_image, Prod.exists, mem_prod]
    refine ⟨fun ⟨ha, hv⟩ ↦ ?_, fun ⟨u₁', u₂', l', v, ⟨ha₁, hv⟩, heq⟩ ↦ ?_⟩
    · change v₁ = v₂ at hv; subst hv
      exact ha.elim (fun ⟨_, _, ha₂⟩ ↦ absurd ha₂ ((isLoopless_def G₂).mp hl₂ v₁ l))
        (fun ⟨ha₁, hv₁, _⟩ ↦ ⟨u₁, u₂, l, v₁, ⟨ha₁, hv₁⟩, rfl⟩)
    · simp only [verArcMap, Prod.mk.injEq] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
      exact ⟨Or.inr ⟨ha₁, hv, rfl⟩, rfl⟩
  have hunion : (G₁.boxProd G₂).arcSet = S₁ ∪ S₂ := by
    rw [hS₁, hS₂, arcSet_boxProd_eq_union]
  have hdisj : Disjoint S₁ S₂ := by
    rw [disjoint_left]
    rintro ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩, l⟩ ⟨ha, hu⟩ ⟨_, hv⟩
    dsimp only at hu hv; subst hu; subst hv
    exact (isLoopless_def _).mp (hl₁.boxProd hl₂) (u₁, v₁) l ha
  have hfin : (G₁.boxProd G₂).arcSet.Finite := ((isFinite_def _).mp (hfin₁.boxProd hfin₂)).2
  rw [hunion, ncard_union_eq hdisj (hfin.subset (sep_subset _ _)) (hfin.subset (sep_subset _ _)),
    hS₁, hS₂, ncard_image_of_injective _ horArcMap_injective,
    ncard_image_of_injective _ verArcMap_injective, ncard_prod, ncard_prod]

namespace DirWalk
/-- Projection of a directed walk in `G₁.boxProd G₂` onto its vertical steps as a directed walk in
`G₁` (collapsing horizontal steps along coordinate equalities). -/
@[expose] noncomputable def fstBoxProd {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L} :
    ∀ {p q : α × β}, (G₁.boxProd G₂).DirWalk p q → G₁.DirWalk p.1 q.1
  | _, _, .nil hp => .nil hp.1
  | p, _, @DirWalk.cons _ _ _ _ r _ l h w => by
    classical
    exact if h₁ : p.1 ∈ G₁.vertexSet ∧ p.1 = r.1 ∧ G₂.HasArc p.2 r.2 l then
      w.fstBoxProd.copy h₁.2.1.symm rfl
    else
      .cons (h.resolve_left h₁).1 w.fstBoxProd

/-- Projection of a directed walk in `G₁.boxProd G₂` onto its horizontal steps as a directed walk
in `G₂` (collapsing vertical steps along coordinate equalities). -/
@[expose] noncomputable def sndBoxProd {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L} :
    ∀ {p q : α × β}, (G₁.boxProd G₂).DirWalk p q → G₂.DirWalk p.2 q.2
  | _, _, .nil hp => .nil hp.2
  | p, _, @DirWalk.cons _ _ _ _ r _ l h w => by
    classical
    exact if h₁ : p.1 ∈ G₁.vertexSet ∧ p.1 = r.1 ∧ G₂.HasArc p.2 r.2 l then
      .cons h₁.2.2 w.sndBoxProd
    else
      w.sndBoxProd.copy (h.resolve_left h₁).2.2.symm rfl

/-- Projecting the zero-arc walk at `p` onto `G₁` gives the zero-arc walk at `p.1`. -/
@[simp, grind =] theorem fstBoxProd_nil {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    {p : α × β} (hp : p ∈ (G₁.boxProd G₂).vertexSet) :
    (DirWalk.nil hp : (G₁.boxProd G₂).DirWalk p p).fstBoxProd = .nil hp.1 := rfl

/-- Projecting the zero-arc walk at `p` onto `G₂` gives the zero-arc walk at `p.2`. -/
@[simp, grind =] theorem sndBoxProd_nil {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    {p : α × β} (hp : p ∈ (G₁.boxProd G₂).vertexSet) :
    (DirWalk.nil hp : (G₁.boxProd G₂).DirWalk p p).sndBoxProd = .nil hp.2 := rfl

/-- Every directed walk in `G₁.boxProd G₂` partitions its length into the lengths of its vertical
projection `fstBoxProd` in `G₁` and its horizontal projection `sndBoxProd` in `G₂`. -/
@[simp, grind =] theorem length_fstBoxProd_add_length_sndBoxProd {G₁ : LabeledDigraph α L}
    {G₂ : LabeledDigraph β L} {p q : α × β} (w : (G₁.boxProd G₂).DirWalk p q) :
    w.fstBoxProd.length + w.sndBoxProd.length = w.length := by
  induction w with
  | nil _ => rfl
  | @cons p r q l h w ih =>
    classical
    simp only [fstBoxProd, sndBoxProd, length_cons]
    split_ifs with h₁
    · simp only [length_copy, length_cons, ← ih]; omega
    · simp only [length_cons, length_copy, ← ih]; omega

/-- Vertical lift of a directed walk `p : G₁.DirWalk u₁ u₂` along an active vertex
`hv : v ∈ G₂.vertexSet` to a directed walk in `G₁.boxProd G₂` from `(u₁, v)` to `(u₂, v)`. -/
@[expose] def liftLeft {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L} {u₁ u₂ : α} {v : β}
    (p : G₁.DirWalk u₁ u₂) (hv : v ∈ G₂.vertexSet) :
    (G₁.boxProd G₂).DirWalk (u₁, v) (u₂, v) :=
  match p with
  | .nil hu => .nil ⟨hu, hv⟩
  | .cons h q => .cons (h.boxProd_left hv) (q.liftLeft hv)

/-- Vertical lift of a zero-arc walk in `G₁`. -/
@[simp, grind =] theorem liftLeft_nil {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    {u : α} {v : β} (hu : u ∈ G₁.vertexSet) (hv : v ∈ G₂.vertexSet) :
    (DirWalk.nil hu : G₁.DirWalk u u).liftLeft hv = .nil ⟨hu, hv⟩ := rfl

/-- Vertical lift of a `cons` walk in `G₁`. -/
@[simp, grind =] theorem liftLeft_cons {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    {u₁ u₂ u₃ : α} {v : β} {l : L} (h : G₁.HasArc u₁ u₂ l) (q : G₁.DirWalk u₂ u₃)
    (hv : v ∈ G₂.vertexSet) :
    (DirWalk.cons h q).liftLeft hv = .cons (h.boxProd_left hv) (q.liftLeft hv) := rfl

/-- Vertical lifting preserves directed walk length. -/
@[simp, grind =] theorem length_liftLeft {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    {u₁ u₂ : α} {v : β} (p : G₁.DirWalk u₁ u₂) (hv : v ∈ G₂.vertexSet) :
    (p.liftLeft hv).length = p.length := by
  induction p with
  | nil _ => rfl
  | cons _ _ ih => simp only [liftLeft_cons, length_cons, ih]

/-- Horizontal lift of a directed walk `p : G₂.DirWalk v₁ v₂` along an active vertex
`hu : u ∈ G₁.vertexSet` to a directed walk in `G₁.boxProd G₂` from `(u, v₁)` to `(u, v₂)`. -/
@[expose] def liftRight {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L} {u : α} {v₁ v₂ : β}
    (p : G₂.DirWalk v₁ v₂) (hu : u ∈ G₁.vertexSet) :
    (G₁.boxProd G₂).DirWalk (u, v₁) (u, v₂) :=
  match p with
  | .nil hv => .nil ⟨hu, hv⟩
  | .cons h q => .cons (h.boxProd_right hu) (q.liftRight hu)

/-- Horizontal lift of a zero-arc walk in `G₂`. -/
@[simp, grind =] theorem liftRight_nil {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    {u : α} {v : β} (hv : v ∈ G₂.vertexSet) (hu : u ∈ G₁.vertexSet) :
    (DirWalk.nil hv : G₂.DirWalk v v).liftRight hu = .nil ⟨hu, hv⟩ := rfl

/-- Horizontal lift of a `cons` walk in `G₂`. -/
@[simp, grind =] theorem liftRight_cons {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    {u : α} {v₁ v₂ v₃ : β} {l : L} (h : G₂.HasArc v₁ v₂ l) (q : G₂.DirWalk v₂ v₃)
    (hu : u ∈ G₁.vertexSet) :
    (DirWalk.cons h q).liftRight hu = .cons (h.boxProd_right hu) (q.liftRight hu) := rfl

/-- Horizontal lifting preserves directed walk length. -/
@[simp, grind =] theorem length_liftRight {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    {u : α} {v₁ v₂ : β} (p : G₂.DirWalk v₁ v₂) (hu : u ∈ G₁.vertexSet) :
    (p.liftRight hu).length = p.length := by
  induction p with
  | nil _ => rfl
  | cons _ _ ih => simp only [liftRight_cons, length_cons, ih]
end DirWalk

/-- The Cartesian box product of two directed acyclic multigraphs is directed acyclic. -/
theorem IsAcyclic.boxProd {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    (h₁ : G₁.IsAcyclic) (h₂ : G₂.IsAcyclic) : (G₁.boxProd G₂).IsAcyclic := by
  rw [isAcyclic_def] at h₁ h₂ ⊢
  intro p ht
  rcases exists_dirWalk_length_pos_iff.mpr ht with ⟨w, hw⟩
  rw [← w.length_fstBoxProd_add_length_sndBoxProd] at hw
  rcases Nat.add_pos_iff_pos_or_pos.mp hw with hp₁ | hp₂
  · exact h₁ p.1 (w.fstBoxProd.transGen_of_length_pos hp₁)
  · exact h₂ p.2 (w.sndBoxProd.transGen_of_length_pos hp₂)

/-- For every pair of active vertices `u ∈ G₁.vertexSet` and `v ∈ G₂.vertexSet`, the extended
topological level in `G₁.boxProd G₂` equals the sum of the topological levels in `G₁` and `G₂`. -/
theorem level_boxProd {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L} {u : α} {v : β}
    (hu : u ∈ G₁.vertexSet) (hv : v ∈ G₂.vertexSet) :
    (G₁.boxProd G₂).level (u, v) = G₁.level u + G₂.level v := by
  refine le_antisymm (iSup₂_le fun _ p ↦ ?_) ?_
  · rw [← p.length_fstBoxProd_add_length_sndBoxProd, Nat.cast_add]
    exact add_le_add p.fstBoxProd.length_le_level p.sndBoxProd.length_le_level
  · have hne₁ : Nonempty (Σ u₀ : α, G₁.DirWalk u₀ u) := ⟨⟨u, .nil hu⟩⟩
    have hne₂ : Nonempty (Σ v₀ : β, G₂.DirWalk v₀ v) := ⟨⟨v, .nil hv⟩⟩
    have hl₁ : G₁.level u = ⨆ x : Σ u₀ : α, G₁.DirWalk u₀ u, (x.2.length : ℕ∞) := by
      rw [iSup_sigma, ← level_def]
    have hl₂ : G₂.level v = ⨆ y : Σ v₀ : β, G₂.DirWalk v₀ v, (y.2.length : ℕ∞) := by
      rw [iSup_sigma, ← level_def]
    rw [hl₁, hl₂]
    refine ENat.iSup_add_iSup_le fun ⟨_, p₁⟩ ⟨_, p₂⟩ ↦ ?_
    let q := (p₁.liftLeft p₂.start_mem).append (p₂.liftRight hu)
    have hlen : (p₁.length : ℕ∞) + p₂.length = q.length := by
      simp only [q, DirWalk.length_append, DirWalk.length_liftLeft, DirWalk.length_liftRight,
        Nat.cast_add]
    exact hlen ▸ q.length_le_level

end Preservation

/-! ### Benchmark sanity check on `Fin 3 × Fin 3` -/

section Benchmarks

/-- Non-vacuity benchmark on `tournamentFin3.boxProd simplePathFin3`: the Cartesian product is a
finite directed acyclic multigraph on `9` vertices and `15` arcs with unique source `(0, 0)` and
topological level `4` at `(2, 2)`. -/
theorem boxProd_tournamentFin3_simplePathFin3_benchmark :
    (tournamentFin3.boxProd simplePathFin3).IsFinite ∧
      (tournamentFin3.boxProd simplePathFin3).IsAcyclic ∧
      (tournamentFin3.boxProd simplePathFin3).vertexSet.ncard = 9 ∧
      (tournamentFin3.boxProd simplePathFin3).arcSet.ncard = 15 ∧
      (∀ p : Fin 3 × Fin 3, (tournamentFin3.boxProd simplePathFin3).IsSource p ↔ p = (0, 0)) ∧
      (tournamentFin3.boxProd simplePathFin3).level (2, 2) = 4 := by
  rcases isAcyclic_and_isConnected_tournamentFin3 with ⟨hfinT, _, hlT, hacycT⟩
  rcases parallelPathFin3_not_iso_simplePathFin3 with ⟨_, hvS, _, haS, _⟩
  rcases parallelPathFin3_not_iso_tournamentFin3 with ⟨_, hvT, _, haT, _⟩
  have hfinS : simplePathFin3.IsFinite := isFinite_of_finite simplePathFin3
  have ha01 : simplePathFin3.HasArc 0 1 false := by
    rw [simplePathFin3_def]; exact Or.inl ⟨rfl, rfl, rfl⟩
  have ha12 : simplePathFin3.HasArc 1 2 false := by
    rw [simplePathFin3_def]; exact Or.inr ⟨rfl, rfl, rfl⟩
  have hacycS : simplePathFin3.IsAcyclic := by
    refine isAcyclic_of_strict_pot ⟨Fin.val, fun u v l ha ↦ ?_⟩
    simp only [simplePathFin3_def, hasArc_sup, hasArc_singleArc] at ha
    rcases ha with (⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩) <;> decide
  have hsrcS : ∀ j : Fin 3, simplePathFin3.IsSource j ↔ j = 0 := by
    intro j; refine ⟨fun hs ↦ ?_, fun hj ↦ ?_⟩
    · match j with
      | 0 => rfl
      | 1 => exact absurd ha01 (hs.not_hasArc 0 false)
      | 2 => exact absurd ha12 (hs.not_hasArc 1 false)
    · subst hj
      rw [isSource_def]
      refine ⟨hvS.symm ▸ mem_univ 0, fun _ _ ha ↦ ?_⟩
      simp only [simplePathFin3_def, hasArc_sup, hasArc_singleArc] at ha
      rcases ha with (⟨-, h, -⟩ | ⟨-, h, -⟩) <;> exact absurd h (by decide)
  have hfinSv : simplePathFin3.vertexSet.Finite := ((isFinite_def _).mp hfinS).1
  have hlevS2 : simplePathFin3.level 2 = 2 := by
    let pS : simplePathFin3.DirWalk 0 2 := DirWalk.cons ha01 (DirWalk.single ha12)
    have hp : pS.length = 2 := rfl
    have hge : (2 : ℕ∞) ≤ simplePathFin3.level 2 := by
      simpa only [hp, Nat.cast_ofNat] using pS.length_le_level
    have hlt : simplePathFin3.level 2 < 3 := by
      have hnc : simplePathFin3.vertexSet.ncard = 3 := by
        rw [hvS, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
      simpa only [hnc, Nat.cast_ofNat] using hacycS.level_lt_ncard hfinSv (hvS.symm ▸ mem_univ 2)
    rcases hacycS.exists_dirWalk_length_eq_level hfinSv (hvS.symm ▸ mem_univ 2) with ⟨_, q, hq⟩
    rw [← hq] at hge hlt ⊢
    norm_cast at hge hlt ⊢; omega
  refine ⟨hfinT.boxProd hfinS, hacycT.boxProd hacycS, ?_, ?_, ?_, ?_⟩
  · rw [ncard_vertexSet_boxProd, hvT, hvS, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  · rw [ncard_arcSet_boxProd hfinT hfinS hlT hacycS.isLoopless, hvT, haS, haT, hvS, ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  · rintro ⟨i, j⟩
    rw [isSource_boxProd_iff, isSource_tournamentFin3_iff, hsrcS, Prod.mk.injEq]
  · rw [level_boxProd (hvT.symm ▸ mem_univ 2) (hvS.symm ▸ mem_univ 2), level_tournamentFin3.2.2,
      hlevS2]
    rfl
end Benchmarks
end PaperLib.Digraph.LabeledDigraph
