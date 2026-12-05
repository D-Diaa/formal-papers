module

public import PaperLib.Combinatorics.Digraph.LabeledDigraph.CartesianProduct

/-!
# Wöhrle–Thomas Intermediate and Vertex-Removing Synchronised Products

This module develops the Wöhrle–Thomas intermediate synchronised product `G₁.syncInterProd G₂` and
the Boode–Broersma vertex-removing synchronised product `G₁.vrsp G₂` of edge-labelled directed
multigraphs over a common label alphabet `L`:

1. **Synchronising arcs and the intermediate synchronised product**: `IsSyncArc`, `syncLabels`,
   `syncInterProd`, `IsSynchronousArc`, `IsAsynchronousArc`, `syncInterProdCommIso`,
   `isSource_syncInterProd_of_isSource`, `ncard_vertexSet_syncInterProd`,
   `IsFinite.syncInterProd`, `IsLoopless.syncInterProd`, `IsAcyclic.syncInterProd`, and
   `syncInterProd_eq_boxProd_of_disjoint`.
2. **One-by-one vertex-removal steps and the VRSP**: `IsRemovableVertex`,
   `isRemovableVertex_iff_isSource`, `VRStep`, `IsVRIrreducible`, `vrspReachableSet`, `vrsp`,
   `vrspCommIso`, `IsFinite.vrsp`, `IsLoopless.vrsp`, `IsAcyclic.vrsp`, `isSource_vrsp_iff`, and
   `setOf_isSource_vrsp`.
3. **Strong normalization, confluence, and disjoint-label Cartesian reduction**:
   `vrStep_induce_and_subset`, `vrStep_chain_length_bound`, `reflTransGen_vrStep_to_vrsp`,
   `reflTransGen_vrStep_vrsp`, `isVRIrreducible_iff_eq_vrsp`, `vrsp_eq_boxProd_of_disjoint`, and
   `boxProd_eq_syncInterProd_and_vrsp_of_disjoint`.
4. **Concrete pruning and multi-round cascading examples**: internal verification of `6`-vertex
   to `4`-vertex pruning and two-round cascading vertex removal.

## Main declarations

- `PaperLib.Digraph.LabeledDigraph.IsSyncArc`, `PaperLib.Digraph.LabeledDigraph.isSyncArc_def`,
  `PaperLib.Digraph.LabeledDigraph.isSyncArc_iff`,
  `PaperLib.Digraph.LabeledDigraph.isSyncArc_iff_exists_arc`,
  `PaperLib.Digraph.LabeledDigraph.syncLabels`, `PaperLib.Digraph.LabeledDigraph.syncLabels_def`,
  `PaperLib.Digraph.LabeledDigraph.mem_syncLabels_iff`
- `PaperLib.Digraph.LabeledDigraph.syncInterProd`,
  `PaperLib.Digraph.LabeledDigraph.syncInterProd_def`,
  `PaperLib.Digraph.LabeledDigraph.vertexSet_syncInterProd`,
  `PaperLib.Digraph.LabeledDigraph.hasArc_syncInterProd_mk`,
  `PaperLib.Digraph.LabeledDigraph.hasArc_syncInterProd`,
  `PaperLib.Digraph.LabeledDigraph.IsSynchronousArc`,
  `PaperLib.Digraph.LabeledDigraph.isSynchronousArc_iff`,
  `PaperLib.Digraph.LabeledDigraph.IsAsynchronousArc`,
  `PaperLib.Digraph.LabeledDigraph.isAsynchronousArc_iff_not_isSynchronousArc`
- `PaperLib.Digraph.LabeledDigraph.syncInterProdCommIso`,
  `PaperLib.Digraph.LabeledDigraph.isSource_syncInterProd_of_isSource`,
  `PaperLib.Digraph.LabeledDigraph.ncard_vertexSet_syncInterProd`,
  `PaperLib.Digraph.LabeledDigraph.IsFinite.syncInterProd`,
  `PaperLib.Digraph.LabeledDigraph.IsLoopless.syncInterProd`,
  `PaperLib.Digraph.LabeledDigraph.IsAcyclic.syncInterProd`,
  `PaperLib.Digraph.LabeledDigraph.syncInterProd_eq_boxProd_of_disjoint`
- `PaperLib.Digraph.LabeledDigraph.IsRemovableVertex`,
  `PaperLib.Digraph.LabeledDigraph.isRemovableVertex_iff_isSource`,
  `PaperLib.Digraph.LabeledDigraph.VRStep`, `PaperLib.Digraph.LabeledDigraph.IsVRIrreducible`,
  `PaperLib.Digraph.LabeledDigraph.vrspReachableSet`, `PaperLib.Digraph.LabeledDigraph.vrsp`,
  `PaperLib.Digraph.LabeledDigraph.vrspCommIso`, `PaperLib.Digraph.LabeledDigraph.IsFinite.vrsp`,
  `PaperLib.Digraph.LabeledDigraph.IsLoopless.vrsp`,
  `PaperLib.Digraph.LabeledDigraph.IsAcyclic.vrsp`,
  `PaperLib.Digraph.LabeledDigraph.isSource_vrsp_iff`,
  `PaperLib.Digraph.LabeledDigraph.setOf_isSource_vrsp`
- `PaperLib.Digraph.LabeledDigraph.vrStep_induce_and_subset`,
  `PaperLib.Digraph.LabeledDigraph.vrStep_chain_length_bound`,
  `PaperLib.Digraph.LabeledDigraph.reflTransGen_vrStep_to_vrsp`,
  `PaperLib.Digraph.LabeledDigraph.reflTransGen_vrStep_vrsp`,
  `PaperLib.Digraph.LabeledDigraph.isVRIrreducible_iff_eq_vrsp`,
  `PaperLib.Digraph.LabeledDigraph.vrsp_eq_boxProd_of_disjoint`,
  `PaperLib.Digraph.LabeledDigraph.boxProd_eq_syncInterProd_and_vrsp_of_disjoint`
-/

public section

open Function Relation Set

namespace PaperLib.Digraph.LabeledDigraph

/-! ### Synchronising arcs and the Wöhrle–Thomas intermediate synchronised product -/

section SyncInterProd
variable {α β L : Type*}

/-- An arc `e : G₁.arcSet` is a synchronising arc of `G₁` with respect to `G₂` when its label
`G₁.arcLabel e` also occurs on at least one arc of `G₂`. -/
def IsSyncArc (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L) (e : G₁.arcSet) : Prop :=
  G₁.arcLabel e ∈ G₂.labelSet

/-- Unfolding characterization of `PaperLib.Digraph.LabeledDigraph.IsSyncArc`. -/
theorem isSyncArc_def (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L) (e : G₁.arcSet) :
    G₁.IsSyncArc G₂ e ↔ G₁.arcLabel e ∈ G₂.labelSet := Iff.rfl

/-- `e : G₁.arcSet` is a synchronising arc with respect to `G₂` iff `G₂` has an arc carrying label
`G₁.arcLabel e`. -/
@[grind =] theorem isSyncArc_iff {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    {e : G₁.arcSet} :
    G₁.IsSyncArc G₂ e ↔ ∃ u₂ v₂, G₂.HasArc u₂ v₂ (G₁.arcLabel e) := Iff.rfl

/-- `e : G₁.arcSet` is a synchronising arc with respect to `G₂` iff there exists an arc
`e₂ : G₂.arcSet` carrying the same label as `e`. -/
theorem isSyncArc_iff_exists_arc {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    {e : G₁.arcSet} :
    G₁.IsSyncArc G₂ e ↔ ∃ e₂ : G₂.arcSet, G₁.arcLabel e = G₂.arcLabel e₂ := by
  rw [isSyncArc_def, labelSet_eq_range_arcLabel, mem_range]
  exact exists_congr fun _ ↦ eq_comm

/-- The set `G₁.labelSet ∩ G₂.labelSet` of synchronising labels shared by `G₁` and `G₂`. -/
@[expose] def syncLabels (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L) : Set L :=
  G₁.labelSet ∩ G₂.labelSet

/-- Unfolding characterization of `PaperLib.Digraph.LabeledDigraph.syncLabels`. -/
theorem syncLabels_def (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L) :
    G₁.syncLabels G₂ = G₁.labelSet ∩ G₂.labelSet := rfl

/-- Membership in `G₁.syncLabels G₂` holds iff the label occurs in both `G₁.labelSet` and
`G₂.labelSet`. -/
@[simp, grind =] theorem mem_syncLabels_iff {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    {l : L} :
    l ∈ G₁.syncLabels G₂ ↔ l ∈ G₁.labelSet ∧ l ∈ G₂.labelSet := Iff.rfl

/-- The Wöhrle–Thomas intermediate synchronised product `G₁.syncInterProd G₂` on active vertex set
`G₁.vertexSet ×ˢ G₂.vertexSet`, combining diagonal synchronous arcs on shared labels with vertical
and horizontal asynchronous arcs on private labels. -/
@[expose] def syncInterProd (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L) :
    LabeledDigraph (α × β) L where
  vertexSet := G₁.vertexSet ×ˢ G₂.vertexSet
  arcSet :=
    {e | (G₁.HasArc e.1.1 e.2.1.1 e.2.2 ∧ G₂.HasArc e.1.2 e.2.1.2 e.2.2) ∨
      (G₁.HasArc e.1.1 e.2.1.1 e.2.2 ∧ e.2.2 ∉ G₂.labelSet ∧
        e.1.2 ∈ G₂.vertexSet ∧ e.1.2 = e.2.1.2) ∨
      (e.1.1 ∈ G₁.vertexSet ∧ e.1.1 = e.2.1.1 ∧
        G₂.HasArc e.1.2 e.2.1.2 e.2.2 ∧ e.2.2 ∉ G₁.labelSet)}
  tail_mem_of_hasArc
    | _, _, _, Or.inl ⟨ha₁, ha₂⟩ => ⟨G₁.tail_mem_of_hasArc ha₁, G₂.tail_mem_of_hasArc ha₂⟩
    | _, _, _, Or.inr (Or.inl ⟨ha₁, _, hv, _⟩) => ⟨G₁.tail_mem_of_hasArc ha₁, hv⟩
    | _, _, _, Or.inr (Or.inr ⟨hu, _, ha₂, _⟩) => ⟨hu, G₂.tail_mem_of_hasArc ha₂⟩
  head_mem_of_hasArc
    | _, _, _, Or.inl ⟨ha₁, ha₂⟩ => ⟨G₁.head_mem_of_hasArc ha₁, G₂.head_mem_of_hasArc ha₂⟩
    | _, _, _, Or.inr (Or.inl ⟨ha₁, _, hv, hpq⟩) => ⟨G₁.head_mem_of_hasArc ha₁, hpq ▸ hv⟩
    | _, _, _, Or.inr (Or.inr ⟨hu, hpq, ha₂, _⟩) => ⟨hpq ▸ hu, G₂.head_mem_of_hasArc ha₂⟩

/-- Unfolding characterization of `PaperLib.Digraph.LabeledDigraph.syncInterProd`. -/
theorem syncInterProd_def (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L) :
    G₁.syncInterProd G₂ =
      ⟨G₁.vertexSet ×ˢ G₂.vertexSet,
        {e | (G₁.HasArc e.1.1 e.2.1.1 e.2.2 ∧ G₂.HasArc e.1.2 e.2.1.2 e.2.2) ∨
          (G₁.HasArc e.1.1 e.2.1.1 e.2.2 ∧ e.2.2 ∉ G₂.labelSet ∧
            e.1.2 ∈ G₂.vertexSet ∧ e.1.2 = e.2.1.2) ∨
          (e.1.1 ∈ G₁.vertexSet ∧ e.1.1 = e.2.1.1 ∧
            G₂.HasArc e.1.2 e.2.1.2 e.2.2 ∧ e.2.2 ∉ G₁.labelSet)},
        fun _ _ _ h ↦ h.elim
          (fun ⟨ha₁, ha₂⟩ ↦ ⟨G₁.tail_mem_of_hasArc ha₁, G₂.tail_mem_of_hasArc ha₂⟩)
          (fun h' ↦ h'.elim (fun ⟨ha₁, _, hv, _⟩ ↦ ⟨G₁.tail_mem_of_hasArc ha₁, hv⟩)
            (fun ⟨hu, _, ha₂, _⟩ ↦ ⟨hu, G₂.tail_mem_of_hasArc ha₂⟩)),
        fun _ _ _ h ↦ h.elim
          (fun ⟨ha₁, ha₂⟩ ↦ ⟨G₁.head_mem_of_hasArc ha₁, G₂.head_mem_of_hasArc ha₂⟩)
          (fun h' ↦ h'.elim (fun ⟨ha₁, _, hv, hpq⟩ ↦ ⟨G₁.head_mem_of_hasArc ha₁, hpq ▸ hv⟩)
            (fun ⟨hu, hpq, ha₂, _⟩ ↦ ⟨hpq ▸ hu, G₂.head_mem_of_hasArc ha₂⟩))⟩ := rfl

/-- The active vertex set of `G₁.syncInterProd G₂` is `G₁.vertexSet ×ˢ G₂.vertexSet`. -/
@[simp, grind =] theorem vertexSet_syncInterProd (G₁ : LabeledDigraph α L)
    (G₂ : LabeledDigraph β L) :
    (G₁.syncInterProd G₂).vertexSet = G₁.vertexSet ×ˢ G₂.vertexSet := rfl

/-- Labelled arc incidence in `G₁.syncInterProd G₂` on explicit coordinate pairs `(u₁, v₁)` and
`(u₂, v₂)`. -/
@[simp, grind =] theorem hasArc_syncInterProd_mk {G₁ : LabeledDigraph α L}
    {G₂ : LabeledDigraph β L} {u₁ u₂ : α} {v₁ v₂ : β} {l : L} :
    (G₁.syncInterProd G₂).HasArc (u₁, v₁) (u₂, v₂) l ↔
      (G₁.HasArc u₁ u₂ l ∧ G₂.HasArc v₁ v₂ l) ∨
        (G₁.HasArc u₁ u₂ l ∧ l ∉ G₂.labelSet ∧ v₁ ∈ G₂.vertexSet ∧ v₁ = v₂) ∨
        (u₁ ∈ G₁.vertexSet ∧ u₁ = u₂ ∧ G₂.HasArc v₁ v₂ l ∧ l ∉ G₁.labelSet) := Iff.rfl

/-- Labelled arc incidence in `G₁.syncInterProd G₂` between arbitrary pairs `p, q : α × β`. -/
theorem hasArc_syncInterProd {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L} {p q : α × β}
    {l : L} :
    (G₁.syncInterProd G₂).HasArc p q l ↔
      (G₁.HasArc p.1 q.1 l ∧ G₂.HasArc p.2 q.2 l) ∨
        (G₁.HasArc p.1 q.1 l ∧ l ∉ G₂.labelSet ∧ p.2 ∈ G₂.vertexSet ∧ p.2 = q.2) ∨
        (p.1 ∈ G₁.vertexSet ∧ p.1 = q.1 ∧ G₂.HasArc p.2 q.2 l ∧ l ∉ G₁.labelSet) := Iff.rfl

/-- Diagonal synchronous step in `G₁.syncInterProd G₂` from matching `l`-arcs in `G₁` and `G₂`. -/
theorem HasArc.syncInterProd_sync {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    {u₁ u₂ : α} {v₁ v₂ : β} {l : L} (ha₁ : G₁.HasArc u₁ u₂ l) (ha₂ : G₂.HasArc v₁ v₂ l) :
    (G₁.syncInterProd G₂).HasArc (u₁, v₁) (u₂, v₂) l := Or.inl ⟨ha₁, ha₂⟩

/-- Vertical asynchronous step in `G₁.syncInterProd G₂` along a private label
`l ∉ G₂.labelSet`. -/
theorem HasArc.syncInterProd_left {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    {u₁ u₂ : α} {v : β} {l : L} (ha₁ : G₁.HasArc u₁ u₂ l) (hl : l ∉ G₂.labelSet)
    (hv : v ∈ G₂.vertexSet) :
    (G₁.syncInterProd G₂).HasArc (u₁, v) (u₂, v) l := Or.inr (Or.inl ⟨ha₁, hl, hv, rfl⟩)

/-- Horizontal asynchronous step in `G₁.syncInterProd G₂` along a private label
`l ∉ G₁.labelSet`. -/
theorem HasArc.syncInterProd_right {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    {u : α} {v₁ v₂ : β} {l : L} (ha₂ : G₂.HasArc v₁ v₂ l) (hl : l ∉ G₁.labelSet)
    (hu : u ∈ G₁.vertexSet) :
    (G₁.syncInterProd G₂).HasArc (u, v₁) (u, v₂) l := Or.inr (Or.inr ⟨hu, rfl, ha₂, hl⟩)

/-- An arc `e` of a product multigraph `H` is synchronous with respect to `(G₁, G₂)` if there
exist arcs `e₁ : G₁.arcSet` and `e₂ : G₂.arcSet` sharing the label of `e`. -/
def IsSynchronousArc (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L)
    {H : LabeledDigraph (α × β) L} (e : H.arcSet) : Prop :=
  ∃ (e₁ : G₁.arcSet) (e₂ : G₂.arcSet), H.arcLabel e = G₁.arcLabel e₁ ∧
    G₁.arcLabel e₁ = G₂.arcLabel e₂

/-- Unfolding characterization of `PaperLib.Digraph.LabeledDigraph.IsSynchronousArc`. -/
theorem isSynchronousArc_def (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L)
    {H : LabeledDigraph (α × β) L} (e : H.arcSet) :
    IsSynchronousArc G₁ G₂ e ↔
      ∃ (e₁ : G₁.arcSet) (e₂ : G₂.arcSet), H.arcLabel e = G₁.arcLabel e₁ ∧
        G₁.arcLabel e₁ = G₂.arcLabel e₂ := Iff.rfl

/-- An arc `e : H.arcSet` is synchronous with respect to `(G₁, G₂)` iff its label belongs to
`G₁.labelSet ∩ G₂.labelSet`. -/
@[simp, grind =] theorem isSynchronousArc_iff {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    {H : LabeledDigraph (α × β) L} {e : H.arcSet} :
    IsSynchronousArc G₁ G₂ e ↔ H.arcLabel e ∈ G₁.labelSet ∩ G₂.labelSet :=
  ⟨fun ⟨e₁, e₂, h₁, h₂⟩ ↦ ⟨h₁ ▸ G₁.arcLabel_mem_labelSet e₁,
      (h₁.trans h₂) ▸ G₂.arcLabel_mem_labelSet e₂⟩,
    fun ⟨⟨u₁, v₁, ha₁⟩, ⟨u₂, v₂, ha₂⟩⟩ ↦
      ⟨⟨(u₁, v₁, H.arcLabel e), ha₁⟩, ⟨(u₂, v₂, H.arcLabel e), ha₂⟩, rfl, rfl⟩⟩

/-- An arc `e` of a product multigraph `H` is asynchronous with respect to `(G₁, G₂)` if its label
is absent from `G₁.labelSet` or absent from `G₂.labelSet`. -/
def IsAsynchronousArc (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L)
    {H : LabeledDigraph (α × β) L} (e : H.arcSet) : Prop :=
  H.arcLabel e ∉ G₁.labelSet ∨ H.arcLabel e ∉ G₂.labelSet

/-- Unfolding characterization of `PaperLib.Digraph.LabeledDigraph.IsAsynchronousArc`. -/
theorem isAsynchronousArc_def (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L)
    {H : LabeledDigraph (α × β) L} (e : H.arcSet) :
    IsAsynchronousArc G₁ G₂ e ↔
      H.arcLabel e ∉ G₁.labelSet ∨ H.arcLabel e ∉ G₂.labelSet := Iff.rfl

/-- An arc `e : H.arcSet` is asynchronous with respect to `(G₁, G₂)` iff it is not synchronous. -/
theorem isAsynchronousArc_iff_not_isSynchronousArc {G₁ : LabeledDigraph α L}
    {G₂ : LabeledDigraph β L} {H : LabeledDigraph (α × β) L} {e : H.arcSet} :
    IsAsynchronousArc G₁ G₂ e ↔ ¬ IsSynchronousArc G₁ G₂ e := by
  rw [isAsynchronousArc_def, isSynchronousArc_iff, mem_inter_iff]; tauto

/-- Coordinate-swap isomorphism between `G₁.syncInterProd G₂` and `G₂.syncInterProd G₁`. -/
def syncInterProdCommIso (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L) :
    (G₁.syncInterProd G₂).Iso (G₂.syncInterProd G₁) where
  vertexEquiv :=
    { toFun := fun p ↦ ⟨p.1.swap, p.2.2, p.2.1⟩
      invFun := fun p ↦ ⟨p.1.swap, p.2.2, p.2.1⟩
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl }
  hasArc_iff {p q l} := by
    rcases p with ⟨⟨u₁, v₁⟩, _⟩; rcases q with ⟨⟨u₂, v₂⟩, _⟩
    simp only [Equiv.coe_fn_mk, Prod.swap_prod_mk, hasArc_syncInterProd_mk]
    tauto

/-- `syncInterProdCommIso` acts on active vertices by `Prod.swap`. -/
@[grind =] theorem val_vertexEquiv_syncInterProdCommIso (G₁ : LabeledDigraph α L)
    (G₂ : LabeledDigraph β L) (p : (G₁.syncInterProd G₂).vertexSet) :
    ((G₁.syncInterProdCommIso G₂).vertexEquiv p : β × α) = p.1.swap := by rfl

/-- The inverse of `G₁.syncInterProdCommIso G₂` is `G₂.syncInterProdCommIso G₁`. -/
@[simp, grind =] theorem syncInterProdCommIso_symm (G₁ : LabeledDigraph α L)
    (G₂ : LabeledDigraph β L) :
    (G₁.syncInterProdCommIso G₂).symm = G₂.syncInterProdCommIso G₁ := by rfl

/-- Every pair `(u, v) ∈ Src(G₁) × Src(G₂)` of factor sources is a source of
`G₁.syncInterProd G₂`. -/
theorem isSource_syncInterProd_of_isSource {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    {p : α × β} (h₁ : G₁.IsSource p.1) (h₂ : G₂.IsSource p.2) :
    (G₁.syncInterProd G₂).IsSource p := by
  rcases p with ⟨u, v⟩
  rw [isSource_def]
  refine ⟨⟨h₁.mem_vertexSet, h₂.mem_vertexSet⟩, fun ⟨u', v'⟩ l ha ↦ ?_⟩
  exact ha.elim (fun h ↦ h₁.not_hasArc u' l h.1)
    (fun h ↦ h.elim (fun h' ↦ h₁.not_hasArc u' l h'.1) (fun h' ↦ h₂.not_hasArc v' l h'.2.2.1))

/-- The vertex cardinality `ncard` of `G₁.syncInterProd G₂` equals the product of the factor
vertex cardinalities. -/
theorem ncard_vertexSet_syncInterProd (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L) :
    (G₁.syncInterProd G₂).vertexSet.ncard = G₁.vertexSet.ncard * G₂.vertexSet.ncard := ncard_prod

private def syncDiagArcMap (α β L : Type*) :
    (α × α × L) × (β × β × L) → (α × β) × (α × β) × L :=
  fun ⟨⟨u₁, u₂, l⟩, ⟨v₁, v₂, _⟩⟩ ↦ ((u₁, v₁), (u₂, v₂), l)

private def syncVerArcMap (α β L : Type*) : (α × α × L) × β → (α × β) × (α × β) × L :=
  fun ⟨⟨u₁, u₂, l⟩, v⟩ ↦ ((u₁, v), (u₂, v), l)

private def syncHorArcMap (α β L : Type*) : α × (β × β × L) → (α × β) × (α × β) × L :=
  fun ⟨u, v₁, v₂, l⟩ ↦ ((u, v₁), (u, v₂), l)

/-- The intermediate synchronised product of two finite edge-labelled directed multigraphs is
finite. -/
theorem IsFinite.syncInterProd {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    (h₁ : G₁.IsFinite) (h₂ : G₂.IsFinite) : (G₁.syncInterProd G₂).IsFinite := by
  rw [isFinite_def] at h₁ h₂ ⊢
  refine ⟨h₁.1.prod h₂.1, ((((h₁.2.prod h₂.2).image (syncDiagArcMap α β L)).union
    ((h₁.2.prod h₂.1).image (syncVerArcMap α β L))).union
    ((h₁.1.prod h₂.2).image (syncHorArcMap α β L))).subset ?_⟩
  rintro ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩, l⟩ ha
  rw [mem_arcSet_iff, hasArc_syncInterProd_mk] at ha
  rcases ha with ⟨ha₁, ha₂⟩ | ⟨ha₁, _, hv₁, rfl⟩ | ⟨hu₁, rfl, ha₂, _⟩
  · exact Or.inl (Or.inl ⟨((u₁, u₂, l), (v₁, v₂, l)), ⟨ha₁, ha₂⟩, rfl⟩)
  · exact Or.inl (Or.inr ⟨((u₁, u₂, l), v₁), ⟨ha₁, hv₁⟩, rfl⟩)
  · exact Or.inr ⟨(u₁, (v₁, v₂, l)), ⟨hu₁, ha₂⟩, rfl⟩

/-- The intermediate synchronised product of two loopless edge-labelled directed multigraphs is
loopless. -/
theorem IsLoopless.syncInterProd {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    (h₁ : G₁.IsLoopless) (h₂ : G₂.IsLoopless) : (G₁.syncInterProd G₂).IsLoopless :=
  (isLoopless_def _).mpr fun ⟨u, v⟩ l ha ↦
    ha.elim (fun h ↦ (isLoopless_def G₁).mp h₁ u l h.1)
      (fun h ↦ h.elim (fun h' ↦ (isLoopless_def G₁).mp h₁ u l h'.1)
        (fun h' ↦ (isLoopless_def G₂).mp h₂ v l h'.2.2.1))

private noncomputable def fstSyncWalk {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L} :
    ∀ {p q : α × β}, (G₁.syncInterProd G₂).DirWalk p q → G₁.DirWalk p.1 q.1
  | _, _, .nil hp => .nil hp.1
  | p, _, @DirWalk.cons _ _ _ _ r _ l h w => by
    classical
    refine if h₁ : G₁.HasArc p.1 r.1 l then .cons h₁ (fstSyncWalk w)
      else (fstSyncWalk w).copy ?_ rfl
    exact h.elim (fun h' ↦ absurd h'.1 h₁)
      (fun h' ↦ h'.elim (fun h'' ↦ absurd h''.1 h₁) (fun h'' ↦ h''.2.1.symm))

private noncomputable def sndSyncWalk {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L} :
    ∀ {p q : α × β}, (G₁.syncInterProd G₂).DirWalk p q → G₂.DirWalk p.2 q.2
  | _, _, .nil hp => .nil hp.2
  | p, _, @DirWalk.cons _ _ _ _ r _ l h w => by
    classical
    refine if h₂ : G₂.HasArc p.2 r.2 l then .cons h₂ (sndSyncWalk w)
      else (sndSyncWalk w).copy ?_ rfl
    exact h.elim (fun h' ↦ absurd h'.2 h₂)
      (fun h' ↦ h'.elim (fun h'' ↦ h''.2.2.2.symm) (fun h'' ↦ absurd h''.2.2.1 h₂))

private lemma length_le_fstSyncWalk_add_sndSyncWalk {G₁ : LabeledDigraph α L}
    {G₂ : LabeledDigraph β L} {p q : α × β} (w : (G₁.syncInterProd G₂).DirWalk p q) :
    w.length ≤ (fstSyncWalk w).length + (sndSyncWalk w).length := by
  induction w with
  | nil _ => simp [fstSyncWalk, sndSyncWalk]
  | @cons p r q l h w ih =>
    classical
    simp only [fstSyncWalk, sndSyncWalk, DirWalk.length_cons]
    split_ifs with h₁ h₂ h₂ <;> simp only [DirWalk.length_cons, DirWalk.length_copy]
    · omega
    · omega
    · omega
    · exact False.elim (h.elim (fun h' ↦ h₁ h'.1)
        (fun h' ↦ h'.elim (fun h'' ↦ h₁ h''.1) (fun h'' ↦ h₂ h''.2.2.1)))

/-- The intermediate synchronised product of two directed acyclic multigraphs is directed
acyclic. -/
theorem IsAcyclic.syncInterProd {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    (h₁ : G₁.IsAcyclic) (h₂ : G₂.IsAcyclic) : (G₁.syncInterProd G₂).IsAcyclic := by
  rw [isAcyclic_def] at h₁ h₂ ⊢
  intro p ht
  rcases exists_dirWalk_length_pos_iff.mpr ht with ⟨w, hw⟩
  have hlen := Nat.lt_of_lt_of_le hw (length_le_fstSyncWalk_add_sndSyncWalk w)
  rcases Nat.add_pos_iff_pos_or_pos.mp hlen with hp₁ | hp₂
  · exact h₁ p.1 ((fstSyncWalk w).transGen_of_length_pos hp₁)
  · exact h₂ p.2 ((sndSyncWalk w).transGen_of_length_pos hp₂)

/-- Disjoint-label collapse: when `Disjoint G₁.labelSet G₂.labelSet`, the intermediate
synchronised product `G₁.syncInterProd G₂` equals the Cartesian box product `G₁.boxProd G₂`. -/
theorem syncInterProd_eq_boxProd_of_disjoint {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    (hDisj : Disjoint G₁.labelSet G₂.labelSet) :
    G₁.syncInterProd G₂ = G₁.boxProd G₂ := by
  refine ext_of_eq rfl fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ l ↦ ?_
  rw [hasArc_syncInterProd_mk, hasArc_boxProd_mk]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨ha₁, ha₂⟩ | ⟨ha₁, _, hv₁, hv⟩ | ⟨hu₁, hu, ha₂, _⟩
    · exact absurd ⟨v₁, v₂, ha₂⟩ (disjoint_left.mp hDisj ⟨u₁, u₂, ha₁⟩)
    · exact Or.inr ⟨ha₁, hv₁, hv⟩
    · exact Or.inl ⟨hu₁, hu, ha₂⟩
  · rcases h with ⟨hu₁, hu, ha₂⟩ | ⟨ha₁, hv₁, hv⟩
    · exact Or.inr (Or.inr ⟨hu₁, hu, ha₂, disjoint_right.mp hDisj ⟨v₁, v₂, ha₂⟩⟩)
    · exact Or.inr (Or.inl ⟨ha₁, disjoint_left.mp hDisj ⟨u₁, u₂, ha₁⟩, hv₁, hv⟩)

end SyncInterProd

/-! ### One-by-one vertex removal and the Vertex-Removing Synchronised Product (VRSP) -/

section VRSP
variable {α β L : Type*}

/-- A vertex `w ∈ H.vertexSet` is removable in `H` with respect to `(G₁, G₂)` when it has positive
topological level in `G₁.boxProd G₂` and topological level `0` in `H`. -/
def IsRemovableVertex (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L)
    (H : LabeledDigraph (α × β) L) (w : α × β) : Prop :=
  w ∈ H.vertexSet ∧ 0 < (G₁.boxProd G₂).level w ∧ H.level w = 0

/-- Unfolding characterization of `PaperLib.Digraph.LabeledDigraph.IsRemovableVertex`. -/
theorem isRemovableVertex_def (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L)
    (H : LabeledDigraph (α × β) L) (w : α × β) :
    IsRemovableVertex G₁ G₂ H w ↔
      w ∈ H.vertexSet ∧ 0 < (G₁.boxProd G₂).level w ∧ H.level w = 0 := Iff.rfl

/-- Whenever `H.vertexSet ⊆ (G₁.boxProd G₂).vertexSet`, `w` is removable in `H` iff `w` is not a
source of `G₁.boxProd G₂` and `w` is a source of `H`. -/
theorem isRemovableVertex_iff_isSource {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    {H : LabeledDigraph (α × β) L} {w : α × β} (hSub : H.vertexSet ⊆ (G₁.boxProd G₂).vertexSet) :
    IsRemovableVertex G₁ G₂ H w ↔ ¬ (G₁.boxProd G₂).IsSource w ∧ H.IsSource w := by
  refine ⟨fun ⟨hwH, hpos, hzero⟩ ↦ ?_, fun ⟨hnotC, hsrcH⟩ ↦ ?_⟩
  · exact ⟨((G₁.boxProd G₂).level_pos_iff_not_isSource (hSub hwH)).mp hpos,
      (H.level_eq_zero_iff_isSource hwH).mp hzero⟩
  · have hwH := hsrcH.mem_vertexSet
    exact ⟨hwH, ((G₁.boxProd G₂).level_pos_iff_not_isSource (hSub hwH)).mpr hnotC,
      (H.level_eq_zero_iff_isSource hwH).mpr hsrcH⟩

/-- One-by-one vertex-removal step `H →_vr H'`: deleting a single removable vertex `w` from
`H`. -/
def VRStep (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L)
    (H H' : LabeledDigraph (α × β) L) : Prop :=
  ∃ w, IsRemovableVertex G₁ G₂ H w ∧ H' = H.deleteVertices {w}

/-- Unfolding characterization of `PaperLib.Digraph.LabeledDigraph.VRStep`. -/
theorem vrStep_def (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L)
    (H H' : LabeledDigraph (α × β) L) :
    VRStep G₁ G₂ H H' ↔ ∃ w, IsRemovableVertex G₁ G₂ H w ∧ H' = H.deleteVertices {w} := Iff.rfl

/-- A subgraph `H` is `VRStep`-irreducible (in normal form) when no `H'` satisfies
`VRStep G₁ G₂ H H'`. -/
def IsVRIrreducible (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L)
    (H : LabeledDigraph (α × β) L) : Prop :=
  ¬ ∃ H', VRStep G₁ G₂ H H'

/-- Unfolding characterization of `PaperLib.Digraph.LabeledDigraph.IsVRIrreducible`. -/
theorem isVRIrreducible_def (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L)
    (H : LabeledDigraph (α × β) L) :
    IsVRIrreducible G₁ G₂ H ↔ ¬ ∃ H', VRStep G₁ G₂ H H' := Iff.rfl

/-- The set `R(G₁, G₂)` of active vertices of `G₁.syncInterProd G₂` reachable by a directed walk
in `G₁.syncInterProd G₂` from at least one source of `G₁.boxProd G₂`. -/
@[expose] def vrspReachableSet (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L) :
    Set (α × β) :=
  {x | x ∈ (G₁.syncInterProd G₂).vertexSet ∧
    ∃ s, (G₁.boxProd G₂).IsSource s ∧ Nonempty ((G₁.syncInterProd G₂).DirWalk s x)}

/-- Unfolding characterization of `PaperLib.Digraph.LabeledDigraph.vrspReachableSet`. -/
theorem vrspReachableSet_def (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L) :
    vrspReachableSet G₁ G₂ =
      {x | x ∈ (G₁.syncInterProd G₂).vertexSet ∧
        ∃ s, (G₁.boxProd G₂).IsSource s ∧ Nonempty ((G₁.syncInterProd G₂).DirWalk s x)} := rfl

/-- Membership characterization for `vrspReachableSet G₁ G₂`. -/
@[grind =] theorem mem_vrspReachableSet_iff {G₁ : LabeledDigraph α L}
    {G₂ : LabeledDigraph β L} {x : α × β} :
    x ∈ vrspReachableSet G₁ G₂ ↔
      x ∈ (G₁.syncInterProd G₂).vertexSet ∧
        ∃ s, (G₁.boxProd G₂).IsSource s ∧ Nonempty ((G₁.syncInterProd G₂).DirWalk s x) := Iff.rfl

/-- The Boode–Broersma vertex-removing synchronised product `G₁.vrsp G₂`, defined as the subgraph
of `G₁.syncInterProd G₂` induced on `vrspReachableSet G₁ G₂`. -/
@[expose] def vrsp (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L) :
    LabeledDigraph (α × β) L :=
  (G₁.syncInterProd G₂).induce (vrspReachableSet G₁ G₂)

/-- Unfolding characterization of `PaperLib.Digraph.LabeledDigraph.vrsp`. -/
theorem vrsp_def (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L) :
    G₁.vrsp G₂ = (G₁.syncInterProd G₂).induce (vrspReachableSet G₁ G₂) := rfl

/-- The active vertex set of `G₁.vrsp G₂` equals `vrspReachableSet G₁ G₂`. -/
@[simp, grind =] theorem vertexSet_vrsp (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L) :
    (G₁.vrsp G₂).vertexSet = vrspReachableSet G₁ G₂ := by
  rw [vrsp_def, vertexSet_induce, inter_eq_right]; exact fun _ h ↦ h.1

/-- Labelled arc incidence in `G₁.vrsp G₂`. -/
@[simp, grind =] theorem hasArc_vrsp {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    {p q : α × β} {l : L} :
    (G₁.vrsp G₂).HasArc p q l ↔
      (G₁.syncInterProd G₂).HasArc p q l ∧
        p ∈ vrspReachableSet G₁ G₂ ∧ q ∈ vrspReachableSet G₁ G₂ := Iff.rfl

/-- `G₁.vrsp G₂` is an induced subgraph of `G₁.syncInterProd G₂`. -/
theorem vrsp_le_syncInterProd (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L) :
    G₁.vrsp G₂ ≤ G₁.syncInterProd G₂ :=
  (G₁.syncInterProd G₂).induce_le (vrspReachableSet G₁ G₂)

private lemma swap_mem_vrspReachableSet {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    {x : α × β} (hx : x ∈ vrspReachableSet G₁ G₂) :
    x.swap ∈ vrspReachableSet G₂ G₁ := by
  rcases hx with ⟨hxM, s, hs, ⟨p⟩⟩
  have hsM : s ∈ (G₁.syncInterProd G₂).vertexSet := hs.mem_vertexSet
  have hs' : (G₂.boxProd G₁).IsSource s.swap := by
    rw [isSource_boxProd_iff] at hs ⊢; exact ⟨hs.2, hs.1⟩
  let φ : (G₁.syncInterProd G₂).Hom (G₂.syncInterProd G₁) :=
    ⟨(G₁.syncInterProdCommIso G₂).vertexEquiv,
      fun h ↦ (G₁.syncInterProdCommIso G₂).hasArc_iff.mp h⟩
  exact ⟨⟨hxM.2, hxM.1⟩, s.swap, hs', ⟨φ.mapDirWalk hsM hxM p⟩⟩

/-- Coordinate-swap isomorphism between `G₁.vrsp G₂` and `G₂.vrsp G₁`. -/
def vrspCommIso (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L) :
    (G₁.vrsp G₂).Iso (G₂.vrsp G₁) where
  vertexEquiv :=
    { toFun := fun p ↦ ⟨p.1.swap, ⟨p.2.1.2, p.2.1.1⟩, swap_mem_vrspReachableSet p.2.2⟩
      invFun := fun p ↦ ⟨p.1.swap, ⟨p.2.1.2, p.2.1.1⟩, swap_mem_vrspReachableSet p.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  hasArc_iff {p q l} := by
    rcases p with ⟨⟨u₁, v₁⟩, _, hp⟩; rcases q with ⟨⟨u₂, v₂⟩, _, hq⟩
    have hp' : (v₁, u₁) ∈ G₂.vrspReachableSet G₁ := swap_mem_vrspReachableSet hp
    have hq' : (v₂, u₂) ∈ G₂.vrspReachableSet G₁ := swap_mem_vrspReachableSet hq
    simp only [Equiv.coe_fn_mk, Prod.swap_prod_mk, hasArc_vrsp, hp, hq, hp', hq', and_self,
      and_true, hasArc_syncInterProd_mk]
    tauto

/-- `vrspCommIso` acts on active vertices by `Prod.swap`. -/
@[grind =] theorem val_vertexEquiv_vrspCommIso (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L)
    (p : (G₁.vrsp G₂).vertexSet) :
    ((G₁.vrspCommIso G₂).vertexEquiv p : β × α) = p.1.swap := by rfl

/-- The inverse of `G₁.vrspCommIso G₂` is `G₂.vrspCommIso G₁`. -/
@[simp, grind =] theorem vrspCommIso_symm (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L) :
    (G₁.vrspCommIso G₂).symm = G₂.vrspCommIso G₁ := by rfl

/-- The vertex-removing synchronised product of two finite multigraphs is finite. -/
theorem IsFinite.vrsp {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    (h₁ : G₁.IsFinite) (h₂ : G₂.IsFinite) : (G₁.vrsp G₂).IsFinite :=
  (h₁.syncInterProd h₂).mono (vrsp_le_syncInterProd G₁ G₂)

/-- The vertex-removing synchronised product of two loopless multigraphs is loopless. -/
theorem IsLoopless.vrsp {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    (h₁ : G₁.IsLoopless) (h₂ : G₂.IsLoopless) : (G₁.vrsp G₂).IsLoopless :=
  (isLoopless_def _).mpr fun p l ha ↦ (isLoopless_def _).mp (h₁.syncInterProd h₂) p l ha.1

/-- The vertex-removing synchronised product of two directed acyclic multigraphs is directed
acyclic. -/
theorem IsAcyclic.vrsp {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    (h₁ : G₁.IsAcyclic) (h₂ : G₂.IsAcyclic) : (G₁.vrsp G₂).IsAcyclic :=
  (h₁.syncInterProd h₂).mono (vrsp_le_syncInterProd G₁ G₂)

end VRSP

/-! ### Strong normalization, confluence, source preservation, and disjoint-label reduction -/

section ConfluenceAndReduction
variable {α β L : Type*}

private lemma eq_or_exists_dirWalk_hasArc {γ : Type*} {G : LabeledDigraph γ L} {u v : γ}
    (p : G.DirWalk u v) :
    u = v ∨ ∃ z l, ∃ _ : G.DirWalk u z, G.HasArc z v l := by
  induction p with
  | nil _ => exact Or.inl rfl
  | @cons x _ _ l₀ h q ih =>
    rcases ih with rfl | ⟨z, l, q', ha⟩
    · exact Or.inr ⟨x, l₀, .nil (G.tail_mem_of_hasArc h), h⟩
    · exact Or.inr ⟨z, l, .cons h q', ha⟩

private lemma isSource_boxProd_mem_vrspReachableSet {G₁ : LabeledDigraph α L}
    {G₂ : LabeledDigraph β L} {s : α × β} (hs : (G₁.boxProd G₂).IsSource s) :
    s ∈ vrspReachableSet G₁ G₂ :=
  ⟨hs.mem_vertexSet, s, hs, ⟨.nil hs.mem_vertexSet⟩⟩

private lemma vrspReachableSet_closed_hasArc {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    {x y : α × β} {l : L} (hx : x ∈ vrspReachableSet G₁ G₂)
    (ha : (G₁.syncInterProd G₂).HasArc x y l) :
    y ∈ vrspReachableSet G₁ G₂ := by
  rcases hx with ⟨_, s, hs, ⟨p⟩⟩
  exact ⟨(G₁.syncInterProd G₂).head_mem_of_hasArc ha, s, hs, ⟨p.append (.single ha)⟩⟩

private lemma not_mem_vrspReachableSet_of_isRemovable {G₁ : LabeledDigraph α L}
    {G₂ : LabeledDigraph β L} {H : LabeledDigraph (α × β) L} {w : α × β}
    (hInd : H = (G₁.syncInterProd G₂).induce H.vertexSet)
    (hSub : vrspReachableSet G₁ G₂ ⊆ H.vertexSet)
    (hRem : IsRemovableVertex G₁ G₂ H w) :
    w ∉ vrspReachableSet G₁ G₂ := by
  have hSubC : H.vertexSet ⊆ (G₁.boxProd G₂).vertexSet := fun x hx ↦
    ((hInd ▸ hx : x ∈ ((G₁.syncInterProd G₂).induce H.vertexSet).vertexSet)).1
  rcases (isRemovableVertex_iff_isSource hSubC).mp hRem with ⟨hnotC, hsrcH⟩
  rintro ⟨_, s, hs, ⟨p⟩⟩
  rcases eq_or_exists_dirWalk_hasArc p with rfl | ⟨z, l, q, ha⟩
  · exact hnotC hs
  · have hzR : z ∈ vrspReachableSet G₁ G₂ := ⟨q.end_mem, s, hs, ⟨q⟩⟩
    have haH : H.HasArc z w l := by
      rw [hInd, hasArc_induce]; exact ⟨ha, hSub hzR, hsrcH.mem_vertexSet⟩
    exact hsrcH.not_hasArc z l haH

/-- A pair `p` is a source of `G₁.vrsp G₂` iff `p.1` is a source of `G₁` and `p.2` is a source of
`G₂`. -/
@[simp, grind =] theorem isSource_vrsp_iff {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    {p : α × β} :
    (G₁.vrsp G₂).IsSource p ↔ G₁.IsSource p.1 ∧ G₂.IsSource p.2 := by
  rw [← isSource_boxProd_iff]
  refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
  · rcases hs.mem_vertexSet.2 with ⟨_, s, hsC, ⟨q⟩⟩
    rcases eq_or_exists_dirWalk_hasArc q with rfl | ⟨z, l, q', ha⟩
    · exact hsC
    · exact absurd ⟨ha, ⟨q'.end_mem, s, hsC, ⟨q'⟩⟩, hs.mem_vertexSet.2⟩ (hs.not_hasArc z l)
  · have hpR := isSource_boxProd_mem_vrspReachableSet hs
    have hsM := isSource_syncInterProd_of_isSource (isSource_boxProd_iff.mp hs).1
      (isSource_boxProd_iff.mp hs).2
    exact (isSource_def _ _).mpr ⟨⟨hpR.1, hpR⟩, fun u l ha ↦ hsM.not_hasArc u l ha.1⟩

/-- The source set of `G₁.vrsp G₂` factors as `{u | G₁.IsSource u} ×ˢ {v | G₂.IsSource v}`. -/
theorem setOf_isSource_vrsp (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L) :
    {p | (G₁.vrsp G₂).IsSource p} = {u | G₁.IsSource u} ×ˢ {v | G₂.IsSource v} := by
  ext p; exact isSource_vrsp_iff

/-- Every multigraph `H` reachable from `G₁.syncInterProd G₂` by one-by-one vertex-removal steps
equals the induced subgraph `(G₁.syncInterProd G₂).induce H.vertexSet` and retains all of
`vrspReachableSet G₁ G₂`. -/
theorem vrStep_induce_and_subset {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    {H : LabeledDigraph (α × β) L}
    (h : ReflTransGen (VRStep G₁ G₂) (G₁.syncInterProd G₂) H) :
    H = (G₁.syncInterProd G₂).induce H.vertexSet ∧ vrspReachableSet G₁ G₂ ⊆ H.vertexSet := by
  induction h with
  | refl => exact ⟨(induce_eq_self_of_subset Subset.rfl).symm, fun _ hx ↦ hx.1⟩
  | @tail H₁ H₂ _ hstep ih =>
    rcases ih with ⟨hInd₁, hSub₁⟩
    rcases hstep with ⟨w, hRem, rfl⟩
    have hwR := not_mem_vrspReachableSet_of_isRemovable hInd₁ hSub₁ hRem
    have hInd₂ : H₁.deleteVertices {w} =
        (G₁.syncInterProd G₂).induce (H₁.deleteVertices {w}).vertexSet := by
      conv_lhs => rw [deleteVertices_def, hInd₁, induce_induce]
      rfl
    exact ⟨hInd₂, fun x hx ↦ ⟨hSub₁ hx, fun hxw ↦ hwR (mem_singleton_iff.mp hxw ▸ hx)⟩⟩

/-- Strong normalization bound: for finite `G₁` and `G₂`, every `t`-step chain of `VRStep`
reductions starting at `G₁.syncInterProd G₂` has length at most
`G₁.vertexSet.ncard * G₂.vertexSet.ncard - (vrspReachableSet G₁ G₂).ncard`. -/
theorem vrStep_chain_length_bound {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    (hfin₁ : G₁.IsFinite) (hfin₂ : G₂.IsFinite) {t : ℕ}
    (H : Fin (t + 1) → LabeledDigraph (α × β) L) (h₀ : H 0 = G₁.syncInterProd G₂)
    (hstep : ∀ i : Fin t, VRStep G₁ G₂ (H i.castSucc) (H i.succ)) :
    t ≤ G₁.vertexSet.ncard * G₂.vertexSet.ncard - (vrspReachableSet G₁ G₂).ncard := by
  have hfinM : (G₁.syncInterProd G₂).vertexSet.Finite :=
    ((isFinite_def G₁).mp hfin₁).1.prod ((isFinite_def G₂).mp hfin₂).1
  have hchain : ∀ (k : ℕ) (hk : k ≤ t),
      ReflTransGen (VRStep G₁ G₂) (G₁.syncInterProd G₂) (H ⟨k, Nat.lt_succ_of_le hk⟩) ∧
        (H ⟨k, Nat.lt_succ_of_le hk⟩).vertexSet.ncard + k =
          (G₁.syncInterProd G₂).vertexSet.ncard := by
    intro k hk
    induction k with
    | zero =>
      have h0eq : (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (t + 1)) = 0 := rfl
      rw [h0eq, h₀, Nat.add_zero]; exact ⟨.refl, rfl⟩
    | succ k ih =>
      have hk' : k ≤ t := Nat.le_of_succ_le hk
      rcases ih hk' with ⟨hrt, hnc⟩
      have hst : VRStep G₁ G₂ (H ⟨k, Nat.lt_succ_of_le hk'⟩) (H ⟨k + 1, Nat.lt_succ_of_le hk⟩) :=
        hstep ⟨k, hk⟩
      refine ⟨hrt.tail hst, ?_⟩
      rcases vrStep_induce_and_subset hrt with ⟨hInd, _⟩
      have hfinH : (H ⟨k, Nat.lt_succ_of_le hk'⟩).vertexSet.Finite :=
        hfinM.subset fun x hx ↦ ((hInd ▸ hx : x ∈ ((G₁.syncInterProd G₂).induce _).vertexSet)).1
      rcases hst with ⟨w, hRem, hdel⟩
      have hnot : w ∉ (H ⟨k, Nat.lt_succ_of_le hk'⟩).vertexSet \ {w} := fun h ↦ h.2 rfl
      have hdec : (H ⟨k + 1, Nat.lt_succ_of_le hk⟩).vertexSet.ncard + 1 =
          (H ⟨k, Nat.lt_succ_of_le hk'⟩).vertexSet.ncard := by
        rw [hdel, vertexSet_deleteVertices, ← ncard_insert_of_notMem hnot hfinH.sdiff,
          insert_sdiff_self_of_mem hRem.1]
      omega
  rcases hchain t le_rfl with ⟨hrt_t, hnc_t⟩
  rcases vrStep_induce_and_subset hrt_t with ⟨hInd_t, hSub_t⟩
  have hfin_t : (H ⟨t, Nat.lt_succ_self t⟩).vertexSet.Finite :=
    hfinM.subset fun x hx ↦ ((hInd_t ▸ hx : x ∈ ((G₁.syncInterProd G₂).induce _).vertexSet)).1
  have hle_R := ncard_le_ncard hSub_t hfin_t
  rw [ncard_vertexSet_syncInterProd] at hnc_t
  omega

private lemma reflTransGen_vrStep_induce_aux {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    (hfin₁ : G₁.IsFinite) (hfin₂ : G₂.IsFinite) (hacyc₁ : G₁.IsAcyclic) (hacyc₂ : G₂.IsAcyclic) :
    ∀ (n : ℕ) {S : Set (α × β)},
      vrspReachableSet G₁ G₂ ⊆ S →
      S ⊆ (G₁.syncInterProd G₂).vertexSet →
      (S \ vrspReachableSet G₁ G₂).ncard = n →
      ReflTransGen (VRStep G₁ G₂) ((G₁.syncInterProd G₂).induce S) (G₁.vrsp G₂)
  | 0, S, hRS, hSM, hnc => by
    have hfinD : (S \ vrspReachableSet G₁ G₂).Finite :=
      (((isFinite_def G₁).mp hfin₁).1.prod ((isFinite_def G₂).mp hfin₂).1).subset
        (sdiff_subset.trans hSM)
    have hSR : S ⊆ vrspReachableSet G₁ G₂ := sdiff_eq_empty.mp ((ncard_eq_zero hfinD).mp hnc)
    rw [Subset.antisymm hSR hRS, ← vrsp_def]
  | n + 1, S, hRS, hSM, hnc => by
    have hfinD : (S \ vrspReachableSet G₁ G₂).Finite :=
      (((isFinite_def G₁).mp hfin₁).1.prod ((isFinite_def G₂).mp hfin₂).1).subset
        (sdiff_subset.trans hSM)
    have hne0 : (S \ vrspReachableSet G₁ G₂).ncard ≠ 0 := by omega
    rcases nonempty_of_ncard_ne_zero hne0 with ⟨x, hx⟩
    let K := (G₁.syncInterProd G₂).induce (S \ vrspReachableSet G₁ G₂)
    have hKV : K.vertexSet = S \ vrspReachableSet G₁ G₂ :=
      inter_eq_right.mpr (sdiff_subset.trans hSM)
    have hacycK : K.IsAcyclic :=
      (hacyc₁.syncInterProd hacyc₂).mono ((G₁.syncInterProd G₂).induce_le _)
    have hxK : x ∈ K.vertexSet := ⟨hSM hx.1, hx⟩
    rcases hacycK.exists_isSource_dirWalk (hKV ▸ hfinD) hxK with ⟨w, hwK, _⟩
    have hwD : w ∈ S \ vrspReachableSet G₁ G₂ := hKV ▸ hwK.mem_vertexSet
    have hSubC : ((G₁.syncInterProd G₂).induce S).vertexSet ⊆ (G₁.boxProd G₂).vertexSet :=
      inter_subset_left
    have hRem : IsRemovableVertex G₁ G₂ ((G₁.syncInterProd G₂).induce S) w := by
      rw [isRemovableVertex_iff_isSource hSubC]
      refine ⟨fun hsC ↦ hwD.2 (isSource_boxProd_mem_vrspReachableSet hsC),
        (isSource_def _ _).mpr ⟨⟨hSM hwD.1, hwD.1⟩, fun z l ha ↦ ?_⟩⟩
      rw [hasArc_induce] at ha
      by_cases hzR : z ∈ vrspReachableSet G₁ G₂
      · exact hwD.2 (vrspReachableSet_closed_hasArc hzR ha.1)
      · exact hwK.not_hasArc z l ⟨ha.1, ⟨ha.2.1, hzR⟩, hwD⟩
    have hdel : (G₁.syncInterProd G₂).induce (S \ {w}) =
        ((G₁.syncInterProd G₂).induce S).deleteVertices {w} := by
      rw [deleteVertices_def, induce_induce]; rfl
    have hstep : VRStep G₁ G₂ ((G₁.syncInterProd G₂).induce S)
        ((G₁.syncInterProd G₂).induce (S \ {w})) := ⟨w, hRem, hdel⟩
    have hRS' : vrspReachableSet G₁ G₂ ⊆ S \ {w} :=
      fun y hy ↦ ⟨hRS hy, fun hyw ↦ hwD.2 (mem_singleton_iff.mp hyw ▸ hy)⟩
    have hSM' : S \ {w} ⊆ (G₁.syncInterProd G₂).vertexSet := sdiff_subset.trans hSM
    have hdiff_eq : (S \ {w}) \ vrspReachableSet G₁ G₂ = (S \ vrspReachableSet G₁ G₂) \ {w} := by
      ext z; simp only [mem_sdiff, and_right_comm]
    have hnot : w ∉ (S \ vrspReachableSet G₁ G₂) \ {w} := fun h ↦ h.2 rfl
    have hnc' : ((S \ {w}) \ vrspReachableSet G₁ G₂).ncard = n := by
      rw [hdiff_eq]
      have hins : ((S \ vrspReachableSet G₁ G₂) \ {w}).ncard + 1 =
          (S \ vrspReachableSet G₁ G₂).ncard := by
        rw [← ncard_insert_of_notMem hnot hfinD.sdiff, insert_sdiff_self_of_mem hwD]
      omega
    exact .head hstep
      (reflTransGen_vrStep_induce_aux hfin₁ hfin₂ hacyc₁ hacyc₂ n hRS' hSM' hnc')

/-- Confluence to canonical normal form: for finite directed acyclic `G₁` and `G₂`, every `H`
reachable from `G₁.syncInterProd G₂` via `VRStep` reduces to `G₁.vrsp G₂`. -/
theorem reflTransGen_vrStep_to_vrsp {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    (hfin₁ : G₁.IsFinite) (hfin₂ : G₂.IsFinite) (hacyc₁ : G₁.IsAcyclic) (hacyc₂ : G₂.IsAcyclic)
    {H : LabeledDigraph (α × β) L}
    (h : ReflTransGen (VRStep G₁ G₂) (G₁.syncInterProd G₂) H) :
    ReflTransGen (VRStep G₁ G₂) H (G₁.vrsp G₂) := by
  rcases vrStep_induce_and_subset h with ⟨hInd, hRS⟩
  have hHM : H.vertexSet ⊆ (G₁.syncInterProd G₂).vertexSet := fun x hx ↦
    ((hInd ▸ hx : x ∈ ((G₁.syncInterProd G₂).induce H.vertexSet).vertexSet)).1
  rw [hInd]
  exact reflTransGen_vrStep_induce_aux hfin₁ hfin₂ hacyc₁ hacyc₂ _ hRS hHM rfl

/-- For finite directed acyclic `G₁` and `G₂`, `G₁.syncInterProd G₂` reduces in zero or more
one-by-one vertex-removal steps to `G₁.vrsp G₂`. -/
theorem reflTransGen_vrStep_vrsp {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    (hfin₁ : G₁.IsFinite) (hfin₂ : G₂.IsFinite) (hacyc₁ : G₁.IsAcyclic) (hacyc₂ : G₂.IsAcyclic) :
    ReflTransGen (VRStep G₁ G₂) (G₁.syncInterProd G₂) (G₁.vrsp G₂) :=
  reflTransGen_vrStep_to_vrsp hfin₁ hfin₂ hacyc₁ hacyc₂ .refl

/-- Unique normal form: for finite directed acyclic `G₁` and `G₂` and any `H` reachable from
`G₁.syncInterProd G₂` via `VRStep`, `H` is `VRStep`-irreducible iff `H = G₁.vrsp G₂`. -/
theorem isVRIrreducible_iff_eq_vrsp {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    (hfin₁ : G₁.IsFinite) (hfin₂ : G₂.IsFinite) (hacyc₁ : G₁.IsAcyclic) (hacyc₂ : G₂.IsAcyclic)
    {H : LabeledDigraph (α × β) L}
    (h : ReflTransGen (VRStep G₁ G₂) (G₁.syncInterProd G₂) H) :
    IsVRIrreducible G₁ G₂ H ↔ H = G₁.vrsp G₂ := by
  refine ⟨fun hirr ↦ ?_, fun heq ↦ ?_⟩
  · rcases (reflTransGen_vrStep_to_vrsp hfin₁ hfin₂ hacyc₁ hacyc₂ h).cases_head with
      heq | ⟨H', hstep, _⟩
    · exact heq
    · exact absurd ⟨H', hstep⟩ hirr
  · subst heq
    rintro ⟨_, w, hRem, _⟩
    exact not_mem_vrspReachableSet_of_isRemovable
      ((vrStep_induce_and_subset h).1) ((vrStep_induce_and_subset h).2) hRem hRem.1.2

/-- Disjoint-label Cartesian reduction: for finite-vertex directed acyclic `G₁` and `G₂` with
disjoint label sets, `G₁.vrsp G₂` equals `G₁.boxProd G₂`. -/
theorem vrsp_eq_boxProd_of_disjoint {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    (hfin₁ : G₁.vertexSet.Finite) (hfin₂ : G₂.vertexSet.Finite)
    (hacyc₁ : G₁.IsAcyclic) (hacyc₂ : G₂.IsAcyclic)
    (hDisj : Disjoint G₁.labelSet G₂.labelSet) :
    G₁.vrsp G₂ = G₁.boxProd G₂ := by
  have hMB := syncInterProd_eq_boxProd_of_disjoint hDisj
  have hR : vrspReachableSet G₁ G₂ = (G₁.boxProd G₂).vertexSet := by
    refine Subset.antisymm (fun _ hx ↦ hMB ▸ hx.1) fun x hx ↦ ?_
    rcases (hacyc₁.boxProd hacyc₂).exists_isSource_dirWalk (hfin₁.prod hfin₂) hx with
      ⟨s, hs, ⟨p⟩⟩
    exact ⟨hMB.symm ▸ hx, s, hs, ⟨hMB.symm ▸ p⟩⟩
  rw [vrsp_def, hMB, hR, induce_eq_self_of_subset Subset.rfl]

/-- Full disjoint-label identity chain: for finite-vertex directed acyclic `G₁` and `G₂` with
`Disjoint G₁.labelSet G₂.labelSet`, `G₁.boxProd G₂ = G₁.syncInterProd G₂` and
`G₁.syncInterProd G₂ = G₁.vrsp G₂`. -/
theorem boxProd_eq_syncInterProd_and_vrsp_of_disjoint {G₁ : LabeledDigraph α L}
    {G₂ : LabeledDigraph β L} (hfin₁ : G₁.vertexSet.Finite) (hfin₂ : G₂.vertexSet.Finite)
    (hacyc₁ : G₁.IsAcyclic) (hacyc₂ : G₂.IsAcyclic)
    (hDisj : Disjoint G₁.labelSet G₂.labelSet) :
    G₁.boxProd G₂ = G₁.syncInterProd G₂ ∧ G₁.syncInterProd G₂ = G₁.vrsp G₂ := by
  have h₁ := (syncInterProd_eq_boxProd_of_disjoint hDisj).symm
  have h₂ := vrsp_eq_boxProd_of_disjoint hfin₁ hfin₂ hacyc₁ hacyc₂ hDisj
  exact ⟨h₁, h₁.symm.trans h₂.symm⟩

end ConfluenceAndReduction

/-! ### Concrete pruning and multi-round cascading vertex-removal witnesses -/

section Witnesses

/-- Concrete `6`-vertex to `4`-vertex pruning witness on `Fin 3` and `Fin 2` over `Bool` with
nonempty synchronising label set `{false}`: `G₁.syncInterProd G₂` has `6` vertices and `5` arcs,
while `G₁.vrsp G₂` prunes `(0, 1)` and `(1, 0)` to leave `4` vertices and `3` arcs. -/
private theorem vrsp_pruning_six_to_four_witness :
    let G₁ : LabeledDigraph (Fin 3) Bool :=
      singleArc 0 1 false ⊔ singleArc 0 2 true ⊔ singleArc 1 2 true
    let G₂ : LabeledDigraph (Fin 2) Bool := singleArc 0 1 false
    G₁.IsFinite ∧ G₁.IsAcyclic ∧ G₂.IsFinite ∧ G₂.IsAcyclic ∧
      G₁.syncLabels G₂ = {false} ∧
      (G₁.syncInterProd G₂).vertexSet.ncard = 6 ∧
      (G₁.syncInterProd G₂).arcSet.ncard = 5 ∧
      (G₁.vrsp G₂).vertexSet = {(0, 0), (1, 1), (2, 0), (2, 1)} ∧
      (G₁.vrsp G₂).vertexSet.ncard = 4 ∧
      (G₁.vrsp G₂).arcSet.ncard = 3 := by
  intro G₁ G₂
  have hV₁ : G₁.vertexSet = univ := by ext u; revert u; simp [G₁, Fin.forall_fin_succ]
  have hV₂ : G₂.vertexSet = univ := by ext v; revert v; simp [G₂, Fin.forall_fin_succ]
  have hL₁ : G₁.labelSet = {false, true} := by
    simp only [G₁, labelSet_sup, labelSet_singleArc]; ext b; cases b <;> simp
  have hL₂ : G₂.labelSet = {false} := labelSet_singleArc 0 1 false
  have hAcyc₁ : G₁.IsAcyclic := isAcyclic_of_strict_pot ⟨Fin.val, by
    intro u v _ ha; simp only [G₁, hasArc_sup, hasArc_singleArc] at ha
    rcases ha with (⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩) | ⟨rfl, rfl, -⟩ <;> decide⟩
  have hAcyc₂ : G₂.IsAcyclic := isAcyclic_of_strict_pot ⟨Fin.val, by
    intro u v _ ha; simp only [G₂, hasArc_singleArc] at ha; rcases ha with ⟨rfl, rfl, -⟩; decide⟩
  have hSyncL : G₁.syncLabels G₂ = {false} := by
    rw [syncLabels_def, hL₁, hL₂]; ext b; cases b <;> simp
  have hNcardVM : (G₁.syncInterProd G₂).vertexSet.ncard = 6 := by
    rw [ncard_vertexSet_syncInterProd, hV₁, hV₂, ncard_univ, ncard_univ,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin]
  let A_M : Finset ((Fin 3 × Fin 2) × (Fin 3 × Fin 2) × Bool) :=
    {((0, 0), (1, 1), false), ((0, 0), (2, 0), true), ((0, 1), (2, 1), true),
      ((1, 0), (2, 0), true), ((1, 1), (2, 1), true)}
  have hHasArcM : ∀ (u₁ u₂ : Fin 3) (v₁ v₂ : Fin 2) (l : Bool),
      (G₁.syncInterProd G₂).HasArc (u₁, v₁) (u₂, v₂) l ↔ ((u₁, v₁), (u₂, v₂), l) ∈ A_M := by
    simp [G₁, G₂, hL₁, hL₂, hV₁, A_M, Fin.forall_fin_succ, Bool.forall_bool]
  have hArcM : (G₁.syncInterProd G₂).arcSet = (A_M : Set _) := by
    ext ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩, l⟩; exact hHasArcM u₁ u₂ v₁ v₂ l
  have hSrc00 : (G₁.boxProd G₂).IsSource (0, 0) := by
    simp [isSource_def, G₁, G₂, hV₁, Bool.forall_bool]
  have hR00 : (0, 0) ∈ vrspReachableSet G₁ G₂ := isSource_boxProd_mem_vrspReachableSet hSrc00
  have hR11 : (1, 1) ∈ vrspReachableSet G₁ G₂ := vrspReachableSet_closed_hasArc hR00
    (HasArc.syncInterProd_sync (Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)) ⟨rfl, rfl, rfl⟩)
  have hR20 : (2, 0) ∈ vrspReachableSet G₁ G₂ := vrspReachableSet_closed_hasArc hR00
    (HasArc.syncInterProd_left (Or.inl (Or.inr ⟨rfl, rfl, rfl⟩)) (by simp [hL₂])
      (hV₂.symm ▸ mem_univ 0))
  have hR21 : (2, 1) ∈ vrspReachableSet G₁ G₂ := vrspReachableSet_closed_hasArc hR11
    (HasArc.syncInterProd_left (Or.inr ⟨rfl, rfl, rfl⟩) (by simp [hL₂]) (hV₂.symm ▸ mem_univ 1))
  let M := G₁.syncInterProd G₂
  let H₁ := M.deleteVertices {(0, 1)}
  let H₂ := H₁.deleteVertices {(1, 0)}
  have hNoIn01 : ∀ (u : Fin 3) (v : Fin 2) (l : Bool), ((u, v), (0, 1), l) ∉ A_M := by simp [A_M]
  have hNoIn10 : ∀ (u : Fin 3) (v : Fin 2) (l : Bool), ((u, v), (1, 0), l) ∉ A_M := by simp [A_M]
  have hRem01 : IsRemovableVertex G₁ G₂ M (0, 1) :=
    (isRemovableVertex_iff_isSource (G₁ := G₁) (G₂ := G₂) (H := M) Subset.rfl).mpr
      ⟨fun hs ↦ (isSource_boxProd_iff.mp hs).2.not_hasArc 0 false ⟨rfl, rfl, rfl⟩,
        (isSource_def _ _).mpr ⟨⟨hV₁.symm ▸ mem_univ 0, hV₂.symm ▸ mem_univ 1⟩,
          fun ⟨u, v⟩ l ha ↦ hNoIn01 u v l ((hHasArcM u 0 v 1 l).mp ha)⟩⟩
  have hRem10 : IsRemovableVertex G₁ G₂ H₁ (1, 0) :=
    (isRemovableVertex_iff_isSource (G₁ := G₁) (G₂ := G₂) (H := H₁) (M.deleteVertices_le _).1).mpr
      ⟨fun hs ↦ (isSource_boxProd_iff.mp hs).1.not_hasArc 0 false
          (Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)),
        (isSource_def _ _).mpr ⟨⟨⟨hV₁.symm ▸ mem_univ 1, hV₂.symm ▸ mem_univ 0⟩, by decide⟩,
          fun ⟨u, v⟩ l ha ↦ hNoIn10 u v l ((hHasArcM u 1 v 0 l).mp ha.1)⟩⟩
  have hrt : ReflTransGen (VRStep G₁ G₂) M H₂ :=
    .tail (.single ⟨(0, 1), hRem01, rfl⟩) ⟨(1, 0), hRem10, rfl⟩
  have hVH₂ : H₂.vertexSet = {(0, 0), (1, 1), (2, 0), (2, 1)} := by
    ext ⟨u, v⟩; simp only [H₂, H₁, M, vertexSet_deleteVertices, vertexSet_syncInterProd, hV₁, hV₂,
      univ_prod_univ, mem_sdiff, mem_univ, mem_insert_iff, mem_singleton_iff, true_and]
    revert u v; simp [Fin.forall_fin_succ]
  have hR_eq : vrspReachableSet G₁ G₂ = {(0, 0), (1, 1), (2, 0), (2, 1)} := by
    refine Subset.antisymm (hVH₂ ▸ (vrStep_induce_and_subset hrt).2) ?_
    rintro _ (rfl | rfl | rfl | rfl) <;> assumption
  let V_vrsp : Finset (Fin 3 × Fin 2) := {(0, 0), (1, 1), (2, 0), (2, 1)}
  have hV_vrsp : (G₁.vrsp G₂).vertexSet = (V_vrsp : Set _) := by
    rw [vertexSet_vrsp, hR_eq]; simp [V_vrsp]
  let A_vrsp : Finset ((Fin 3 × Fin 2) × (Fin 3 × Fin 2) × Bool) :=
    {((0, 0), (1, 1), false), ((0, 0), (2, 0), true), ((1, 1), (2, 1), true)}
  have hA_vrsp : (G₁.vrsp G₂).arcSet = (A_vrsp : Set _) := by
    ext ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩, l⟩
    simp only [mem_arcSet_iff, hasArc_vrsp, hHasArcM, hR_eq, mem_insert_iff, mem_singleton_iff,
      Finset.mem_coe]
    revert u₁ v₁ u₂ v₂ l; simp [A_M, A_vrsp, Fin.forall_fin_succ, Bool.forall_bool]
  exact ⟨isFinite_of_finite G₁, hAcyc₁, isFinite_of_finite G₂, hAcyc₂, hSyncL, hNcardVM,
    by rw [hArcM, ncard_coe_finset]; decide, by rw [vertexSet_vrsp, hR_eq],
    by rw [hV_vrsp, ncard_coe_finset]; decide, by rw [hA_vrsp, ncard_coe_finset]; decide⟩

/-- Two-round cascading removal witness on `Fin 2` and `Fin 3` over `Fin 3`: `(0, 2)` is not a
source of `G₁.syncInterProd G₂` at step `0`, becomes a removable source after removing `(0, 1)` at
step `1`, and is removed at step `2` to yield the `4`-vertex normal form `G₁.vrsp G₂`. -/
private theorem vrsp_cascading_two_round_witness :
    let G₁ : LabeledDigraph (Fin 2) (Fin 3) := singleArc 0 1 0 ⊔ singleArc 0 1 1
    let G₂ : LabeledDigraph (Fin 3) (Fin 3) := singleArc 0 1 0 ⊔ singleArc 1 2 2
    let M := G₁.syncInterProd G₂
    let H₁ := M.deleteVertices {(0, 1)}
    let H₂ := H₁.deleteVertices {(0, 2)}
    G₁.IsFinite ∧ G₁.IsAcyclic ∧ G₂.IsFinite ∧ G₂.IsAcyclic ∧
      M.vertexSet.ncard = 6 ∧
      ¬ M.IsSource (0, 2) ∧ ¬ IsRemovableVertex G₁ G₂ M (0, 2) ∧
      IsRemovableVertex G₁ G₂ M (0, 1) ∧ VRStep G₁ G₂ M H₁ ∧
      IsRemovableVertex G₁ G₂ H₁ (0, 2) ∧ VRStep G₁ G₂ H₁ H₂ ∧
      H₂ = G₁.vrsp G₂ ∧
      (G₁.vrsp G₂).vertexSet = {(0, 0), (1, 0), (1, 1), (1, 2)} ∧
      (G₁.vrsp G₂).vertexSet.ncard = 4 := by
  intro G₁ G₂ M H₁ H₂
  have hV₁ : G₁.vertexSet = univ := by ext u; revert u; simp [G₁, Fin.forall_fin_succ]
  have hV₂ : G₂.vertexSet = univ := by ext v; revert v; simp [G₂, Fin.forall_fin_succ]
  have hL₁ : G₁.labelSet = {0, 1} := by
    simp only [G₁, labelSet_sup, labelSet_singleArc]; ext l; revert l; decide
  have hL₂ : G₂.labelSet = {0, 2} := by
    simp only [G₂, labelSet_sup, labelSet_singleArc]; ext l; revert l; decide
  have hAcyc₁ : G₁.IsAcyclic := isAcyclic_of_strict_pot ⟨Fin.val, by
    intro u v _ ha; simp only [G₁, hasArc_sup, hasArc_singleArc] at ha
    rcases ha with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> decide⟩
  have hAcyc₂ : G₂.IsAcyclic := isAcyclic_of_strict_pot ⟨Fin.val, by
    intro u v _ ha; simp only [G₂, hasArc_sup, hasArc_singleArc] at ha
    rcases ha with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> decide⟩
  have hNcardVM : M.vertexSet.ncard = 6 := by
    rw [ncard_vertexSet_syncInterProd, hV₁, hV₂, ncard_univ, ncard_univ,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin]
  let A_M : Finset ((Fin 2 × Fin 3) × (Fin 2 × Fin 3) × Fin 3) :=
    {((0, 0), (1, 1), 0), ((0, 0), (1, 0), 1), ((0, 1), (1, 1), 1), ((0, 2), (1, 2), 1),
      ((0, 1), (0, 2), 2), ((1, 1), (1, 2), 2)}
  have hHasArcM : ∀ (u₁ u₂ : Fin 2) (v₁ v₂ : Fin 3) (l : Fin 3),
      M.HasArc (u₁, v₁) (u₂, v₂) l ↔ ((u₁, v₁), (u₂, v₂), l) ∈ A_M := by
    simp [M, G₁, G₂, hL₁, hL₂, hV₁, hV₂, A_M, Fin.forall_fin_succ]
  have hArc01_02 : M.HasArc (0, 1) (0, 2) 2 :=
    HasArc.syncInterProd_right (Or.inr ⟨rfl, rfl, rfl⟩) (by rw [hL₁]; decide)
      (hV₁.symm ▸ mem_univ 0)
  have hNotSrc02 : ¬ M.IsSource (0, 2) := fun hs ↦ hs.not_hasArc (0, 1) 2 hArc01_02
  have hNotRem02 : ¬ IsRemovableVertex G₁ G₂ M (0, 2) := fun hrem ↦
    hNotSrc02 ((isRemovableVertex_iff_isSource
      (show M.vertexSet ⊆ (G₁.boxProd G₂).vertexSet from Subset.rfl)).mp hrem).2
  have hNoIn01 : ∀ (u : Fin 2) (v l : Fin 3), ((u, v), (0, 1), l) ∉ A_M := by simp [A_M]
  have hOnlyIn02 : ∀ (u : Fin 2) (v l : Fin 3), ((u, v), (0, 2), l) ∈ A_M → (u, v) = (0, 1) := by
    simp [A_M, Fin.forall_fin_succ]
  have hRem01 : IsRemovableVertex G₁ G₂ M (0, 1) :=
    (isRemovableVertex_iff_isSource (G₁ := G₁) (G₂ := G₂) (H := M) Subset.rfl).mpr
      ⟨fun hs ↦ (isSource_boxProd_iff.mp hs).2.not_hasArc 0 0 (Or.inl ⟨rfl, rfl, rfl⟩),
        (isSource_def _ _).mpr ⟨⟨hV₁.symm ▸ mem_univ 0, hV₂.symm ▸ mem_univ 1⟩,
          fun ⟨u, v⟩ l ha ↦ hNoIn01 u v l ((hHasArcM u 0 v 1 l).mp ha)⟩⟩
  have hStep1 : VRStep G₁ G₂ M H₁ := ⟨(0, 1), hRem01, rfl⟩
  have hRem02_H₁ : IsRemovableVertex G₁ G₂ H₁ (0, 2) :=
    (isRemovableVertex_iff_isSource (G₁ := G₁) (G₂ := G₂) (H := H₁) (M.deleteVertices_le _).1).mpr
      ⟨fun hs ↦ (isSource_boxProd_iff.mp hs).2.not_hasArc 1 2 (Or.inr ⟨rfl, rfl, rfl⟩),
        (isSource_def _ _).mpr ⟨⟨⟨hV₁.symm ▸ mem_univ 0, hV₂.symm ▸ mem_univ 2⟩, by decide⟩,
          fun ⟨u, v⟩ l ha ↦
            ha.2.1 (mem_singleton_iff.mpr (hOnlyIn02 u v l ((hHasArcM u 0 v 2 l).mp ha.1)))⟩⟩
  have hStep2 : VRStep G₁ G₂ H₁ H₂ := ⟨(0, 2), hRem02_H₁, rfl⟩
  have hrt : ReflTransGen (VRStep G₁ G₂) M H₂ := .tail (.single hStep1) hStep2
  have hSrc00 : (G₁.boxProd G₂).IsSource (0, 0) := by
    simp [isSource_def, G₁, G₂, hV₁, hV₂, Fin.forall_fin_succ]
  have hR00 : (0, 0) ∈ vrspReachableSet G₁ G₂ := isSource_boxProd_mem_vrspReachableSet hSrc00
  have hR10 : (1, 0) ∈ vrspReachableSet G₁ G₂ := vrspReachableSet_closed_hasArc hR00
    (HasArc.syncInterProd_left (Or.inr ⟨rfl, rfl, rfl⟩) (by rw [hL₂]; decide)
      (hV₂.symm ▸ mem_univ 0))
  have hR11 : (1, 1) ∈ vrspReachableSet G₁ G₂ := vrspReachableSet_closed_hasArc hR00
    (HasArc.syncInterProd_sync (Or.inl ⟨rfl, rfl, rfl⟩) (Or.inl ⟨rfl, rfl, rfl⟩))
  have hR12 : (1, 2) ∈ vrspReachableSet G₁ G₂ := vrspReachableSet_closed_hasArc hR11
    (HasArc.syncInterProd_right (Or.inr ⟨rfl, rfl, rfl⟩) (by rw [hL₁]; decide)
      (hV₁.symm ▸ mem_univ 1))
  rcases vrStep_induce_and_subset hrt with ⟨hInd₂, hSub₂⟩
  have hVH₂ : H₂.vertexSet = {(0, 0), (1, 0), (1, 1), (1, 2)} := by
    ext ⟨u, v⟩; simp only [H₂, H₁, M, vertexSet_deleteVertices, vertexSet_syncInterProd, hV₁, hV₂,
      univ_prod_univ, mem_sdiff, mem_univ, mem_insert_iff, mem_singleton_iff, true_and]
    revert u v; simp [Fin.forall_fin_succ]
  have hR_eq : vrspReachableSet G₁ G₂ = {(0, 0), (1, 0), (1, 1), (1, 2)} := by
    refine Subset.antisymm (hVH₂ ▸ hSub₂) ?_
    rintro _ (rfl | rfl | rfl | rfl) <;> assumption
  have hH₂_eq : H₂ = G₁.vrsp G₂ := by rw [hInd₂, hVH₂, ← hR_eq, ← vrsp_def]
  let V_vrsp : Finset (Fin 2 × Fin 3) := {(0, 0), (1, 0), (1, 1), (1, 2)}
  have hV_vrsp : (G₁.vrsp G₂).vertexSet = (V_vrsp : Set _) := by
    rw [vertexSet_vrsp, hR_eq]; simp [V_vrsp]
  exact ⟨isFinite_of_finite G₁, hAcyc₁, isFinite_of_finite G₂, hAcyc₂, hNcardVM,
    hNotSrc02, hNotRem02, hRem01, hStep1, hRem02_H₁, hStep2, hH₂_eq,
    by rw [vertexSet_vrsp, hR_eq], by rw [hV_vrsp, ncard_coe_finset]; decide⟩

end Witnesses

end PaperLib.Digraph.LabeledDigraph
