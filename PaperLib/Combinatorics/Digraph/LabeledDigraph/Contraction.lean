module

public import PaperLib.Combinatorics.Digraph.LabeledDigraph.Basic

/-!
# Vertex-Subset Contraction and Iterated Disjoint Quotients of Edge-Labelled Digraphs

This module develops single-subset and iterated step-by-step vertex contractions on edge-labelled
directed multigraphs (`PaperLib.Digraph.LabeledDigraph α L`):

1. **Ambient single-subset contraction**: `contractMap` collapses a subset `X : Set α` into a chosen
   target vertex `x₀ : α`, and `contractInto` deletes internal arcs in `X × X` while redirecting
   boundary arcs across `X` and `G.vertexSet \ X` to `x₀`.
2. **Canonical disjoint-union contraction**: `contract` forms `G / X` on `α ⊕ Unit` by adjoining a
   fresh vertex `Sum.inr ()`, isomorphic to `G.contractInto X x₀` via `contractIsoContractInto`
   whenever `x₀ ∉ G.vertexSet \ X`, with active-label inclusion and finite-cardinality formulas.
3. **Commutativity on disjoint subsets**: `contractInto_comm` proves strict equality of ambient
   contractions on disjoint subsets, and `contractCommIso` lifts commutativity to canonical
   disjoint-union contractions.
4. **Iterated step-by-step contraction**: `contractSeqAux` and `contractSeq` recursively contract an
   `m`-tuple `X : Fin m → Set α` inside `α ⊕ Fin m`, with closed-form quotient characterization via
   `contractSeqProj`, permutation invariance `contractSeqPermIso`, and unconditional looplessness of
   pairwise-disjoint covering quotients (`isLoopless_contractSeq_of_subset_iUnion`).
5. **Sharpness witnesses**: `contractSeq_not_isLoopless_without_cover` shows covering is necessary
   for looplessness, and `contractSeq_loopless_not_isAcyclic_witness` shows a pairwise-disjoint
   covering quotient of a finite acyclic path is loopless yet need not remain acyclic.

## Main declarations

- `PaperLib.Digraph.LabeledDigraph.contractMap`, `PaperLib.Digraph.LabeledDigraph.contractInto`,
  `PaperLib.Digraph.LabeledDigraph.mapVertices_contractInto_of_injective`,
  `PaperLib.Digraph.LabeledDigraph.labelSet_contractInto_subset`,
  `PaperLib.Digraph.LabeledDigraph.IsFinite.contractInto`
- `PaperLib.Digraph.LabeledDigraph.contract`,
  `PaperLib.Digraph.LabeledDigraph.contractIsoContractInto`,
  `PaperLib.Digraph.LabeledDigraph.labelSet_contract_subset`,
  `PaperLib.Digraph.LabeledDigraph.labelSet_contractInto_eq_labelSet_contract`,
  `PaperLib.Digraph.LabeledDigraph.IsFinite.contract`,
  `PaperLib.Digraph.LabeledDigraph.ncard_vertexSet_contract`,
  `PaperLib.Digraph.LabeledDigraph.ncard_vertexSet_contract_of_subset`,
  `PaperLib.Digraph.LabeledDigraph.ncard_arcSet_contract_le`
- `PaperLib.Digraph.LabeledDigraph.contractInto_comm`,
  `PaperLib.Digraph.LabeledDigraph.contractCommIso`
- `PaperLib.Digraph.LabeledDigraph.contractSeqAux`, `PaperLib.Digraph.LabeledDigraph.contractSeq`,
  `PaperLib.Digraph.LabeledDigraph.contractSeqProj`,
  `PaperLib.Digraph.LabeledDigraph.vertexSet_contractSeq`,
  `PaperLib.Digraph.LabeledDigraph.vertexSet_contractSeq_of_subset_iUnion`,
  `PaperLib.Digraph.LabeledDigraph.ncard_vertexSet_contractSeq_of_subset_iUnion`,
  `PaperLib.Digraph.LabeledDigraph.hasArc_contractSeq`,
  `PaperLib.Digraph.LabeledDigraph.hasArc_contractSeq_inr_iff`,
  `PaperLib.Digraph.LabeledDigraph.contractSeqPermIso`,
  `PaperLib.Digraph.LabeledDigraph.labelSet_contractSeq_subset`,
  `PaperLib.Digraph.LabeledDigraph.IsFinite.contractSeq`,
  `PaperLib.Digraph.LabeledDigraph.isLoopless_contractSeq_of_subset_iUnion`
- `PaperLib.Digraph.LabeledDigraph.contractSeq_not_isLoopless_without_cover`
-/

public section

open Function Relation Set

namespace PaperLib.Digraph.LabeledDigraph

/-! ### Single-subset ambient vertex contraction -/

section AmbientContraction
/-- Ambient vertex-contraction map collapsing every `u ∈ X` to `x₀` and fixing `u ∉ X`. -/
@[expose] noncomputable def contractMap {α : Type*} (X : Set α) (x₀ : α) (u : α) : α :=
  @ite _ (u ∈ X) (Classical.propDecidable _) x₀ u

/-- Unfolding identity for `contractMap`. -/
theorem contractMap_def {α : Type*} (X : Set α) (x₀ : α) (u : α) :
    contractMap X x₀ u = @ite _ (u ∈ X) (Classical.propDecidable _) x₀ u := rfl

@[simp, grind =] theorem contractMap_of_mem {α : Type*} {X : Set α} {x₀ u : α} (hu : u ∈ X) :
    contractMap X x₀ u = x₀ := ite_eq_left hu

@[simp, grind =] theorem contractMap_of_notMem {α : Type*} {X : Set α} {x₀ u : α} (hu : u ∉ X) :
    contractMap X x₀ u = u := ite_eq_right hu

private lemma comp_contractMap_of_injective {α β : Type*} {f : α → β} (hf : Injective f)
    (X : Set α) (x₀ u : α) :
    contractMap (f '' X) (f x₀) (f u) = f (contractMap X x₀ u) := by
  by_cases hu : u ∈ X
  · rw [contractMap_of_mem hu, contractMap_of_mem (mem_image_of_mem f hu)]
  · rw [contractMap_of_notMem hu, contractMap_of_notMem fun h ↦ hu ((hf.mem_set_image).mp h)]

variable {α β L : Type*}
/-- Contraction of an edge-labelled directed multigraph `G` along `X : Set α` into a target vertex
`x₀ : α` in the same ambient type `α`, deleting arcs with both endpoints in `X` and redirecting
endpoints in `X` of remaining arcs to `x₀`. -/
@[expose] def contractInto (G : LabeledDigraph α L) (X : Set α) (x₀ : α) : LabeledDigraph α L where
  vertexSet := (G.vertexSet \ X) ∪ {x₀}
  arcSet := {e | ∃ u v, G.HasArc u v e.2.2 ∧ ¬(u ∈ X ∧ v ∈ X) ∧
    contractMap X x₀ u = e.1 ∧ contractMap X x₀ v = e.2.1}
  tail_mem_of_hasArc := by
    rintro _ _ _ ⟨u, _, ha, _, rfl, _⟩
    by_cases hX : u ∈ X
    · rw [contractMap_of_mem hX]; exact Or.inr (mem_singleton x₀)
    · rw [contractMap_of_notMem hX]; exact Or.inl ⟨G.tail_mem_of_hasArc ha, hX⟩
  head_mem_of_hasArc := by
    rintro _ _ _ ⟨_, v, ha, _, _, rfl⟩
    by_cases hX : v ∈ X
    · rw [contractMap_of_mem hX]; exact Or.inr (mem_singleton x₀)
    · rw [contractMap_of_notMem hX]; exact Or.inl ⟨G.head_mem_of_hasArc ha, hX⟩

/-- Structural characterization of `G.contractInto X x₀` via vertex set and `HasArc`. -/
theorem contractInto_def (G : LabeledDigraph α L) (X : Set α) (x₀ : α) :
    (G.contractInto X x₀).vertexSet = (G.vertexSet \ X) ∪ {x₀} ∧
      ∀ x y l, (G.contractInto X x₀).HasArc x y l ↔
        ∃ u v, G.HasArc u v l ∧ ¬(u ∈ X ∧ v ∈ X) ∧
          contractMap X x₀ u = x ∧ contractMap X x₀ v = y := ⟨rfl, fun _ _ _ ↦ Iff.rfl⟩

@[simp, grind =] theorem vertexSet_contractInto (G : LabeledDigraph α L) (X : Set α) (x₀ : α) :
    (G.contractInto X x₀).vertexSet = (G.vertexSet \ X) ∪ {x₀} := rfl

@[simp, grind =] theorem hasArc_contractInto (G : LabeledDigraph α L) (X : Set α) (x₀ x y : α)
    (l : L) :
    (G.contractInto X x₀).HasArc x y l ↔
      ∃ u v, G.HasArc u v l ∧ ¬(u ∈ X ∧ v ∈ X) ∧
        contractMap X x₀ u = x ∧ contractMap X x₀ v = y := Iff.rfl

/-- An outgoing boundary arc `(u, v, l)` with `u ∈ X` and `v ∉ X` becomes `(x₀, v, l)` in
`G.contractInto X x₀`. -/
theorem hasArc_contractInto_of_mem_of_notMem {G : LabeledDigraph α L} {X : Set α} {x₀ u v : α}
    {l : L} (ha : G.HasArc u v l) (hu : u ∈ X) (hv : v ∉ X) :
    (G.contractInto X x₀).HasArc x₀ v l :=
  ⟨u, v, ha, fun h ↦ hv h.2, contractMap_of_mem hu, contractMap_of_notMem hv⟩

/-- An incoming boundary arc `(u, v, l)` with `u ∉ X` and `v ∈ X` becomes `(u, x₀, l)` in
`G.contractInto X x₀`. -/
theorem hasArc_contractInto_of_notMem_of_mem {G : LabeledDigraph α L} {X : Set α} {x₀ u v : α}
    {l : L} (ha : G.HasArc u v l) (hu : u ∉ X) (hv : v ∈ X) :
    (G.contractInto X x₀).HasArc u x₀ l :=
  ⟨u, v, ha, fun h ↦ hu h.1, contractMap_of_notMem hu, contractMap_of_mem hv⟩

/-- An external arc `(u, v, l)` with `u ∉ X` and `v ∉ X` is preserved unchanged in
`G.contractInto X x₀`. -/
theorem hasArc_contractInto_of_notMem_of_notMem {G : LabeledDigraph α L} {X : Set α} {x₀ u v : α}
    {l : L} (ha : G.HasArc u v l) (hu : u ∉ X) (hv : v ∉ X) :
    (G.contractInto X x₀).HasArc u v l :=
  ⟨u, v, ha, fun h ↦ hu h.1, contractMap_of_notMem hu, contractMap_of_notMem hv⟩

/-- Three-way decomposition of arcs in `G.contractInto X x₀` into outgoing boundary arcs, incoming
boundary arcs, and surviving external arcs. -/
theorem hasArc_contractInto_iff (G : LabeledDigraph α L) (X : Set α) (x₀ x y : α) (l : L) :
    (G.contractInto X x₀).HasArc x y l ↔
      (x = x₀ ∧ y ∉ X ∧ ∃ u ∈ X, G.HasArc u y l) ∨
        (x ∉ X ∧ y = x₀ ∧ ∃ v ∈ X, G.HasArc x v l) ∨
        (G.HasArc x y l ∧ x ∉ X ∧ y ∉ X) := by
  constructor
  · rintro ⟨u, v, ha, hnot, rfl, rfl⟩
    by_cases hu : u ∈ X
    · have hv : v ∉ X := fun hv ↦ hnot ⟨hu, hv⟩
      rw [contractMap_of_mem hu, contractMap_of_notMem hv]; exact Or.inl ⟨rfl, hv, u, hu, ha⟩
    · rw [contractMap_of_notMem hu]
      by_cases hv : v ∈ X
      · rw [contractMap_of_mem hv]; exact Or.inr (Or.inl ⟨hu, rfl, v, hv, ha⟩)
      · rw [contractMap_of_notMem hv]; exact Or.inr (Or.inr ⟨ha, hu, hv⟩)
  · rintro (⟨rfl, hy, u, hu, ha⟩ | ⟨hx, rfl, v, hv, ha⟩ | ⟨ha, hx, hy⟩)
    · exact hasArc_contractInto_of_mem_of_notMem ha hu hy
    · exact hasArc_contractInto_of_notMem_of_mem ha hx hv
    · exact hasArc_contractInto_of_notMem_of_notMem ha hx hy

/-- Between vertices distinct from `x₀`, `G.contractInto X x₀` has an arc iff `G` has the external
arc with both endpoints outside `X`. -/
theorem hasArc_contractInto_of_ne_iff {G : LabeledDigraph α L} {X : Set α} {x₀ x y : α}
    (hx : x ≠ x₀) (hy : y ≠ x₀) (l : L) :
    (G.contractInto X x₀).HasArc x y l ↔ G.HasArc x y l ∧ x ∉ X ∧ y ∉ X := by
  rw [hasArc_contractInto_iff]
  exact ⟨fun h ↦ h.elim (fun h₁ ↦ absurd h₁.1 hx)
    (fun h₂ ↦ h₂.elim (fun h₂' ↦ absurd h₂'.2.1 hy) id), fun h ↦ Or.inr (Or.inr h)⟩

/-- When `x₀ ∉ G.vertexSet \ X`, arcs leaving `x₀` toward `v ≠ x₀` in `G.contractInto X x₀`
correspond precisely to boundary arcs of `G` from `X` to `v ∉ X`. -/
theorem hasArc_contractInto_left_iff {G : LabeledDigraph α L} {X : Set α} {x₀ v : α}
    (hx₀ : x₀ ∉ G.vertexSet \ X) (hv : v ≠ x₀) (l : L) :
    (G.contractInto X x₀).HasArc x₀ v l ↔ v ∉ X ∧ ∃ u ∈ X, G.HasArc u v l := by
  rw [hasArc_contractInto_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hvX, u, hu, ha⟩ ↦ Or.inl ⟨rfl, hvX, u, hu, ha⟩⟩
  rcases h with ⟨-, hvX, u, hu, ha⟩ | ⟨_, hv₀, _⟩ | ⟨ha, hxX, _⟩
  · exact ⟨hvX, u, hu, ha⟩
  · exact absurd hv₀ hv
  · exact absurd ⟨G.tail_mem_of_hasArc ha, hxX⟩ hx₀

/-- When `x₀ ∉ G.vertexSet \ X`, arcs entering `x₀` from `u ≠ x₀` in `G.contractInto X x₀`
correspond precisely to boundary arcs of `G` from `u ∉ X` into `X`. -/
theorem hasArc_contractInto_right_iff {G : LabeledDigraph α L} {X : Set α} {x₀ u : α}
    (hx₀ : x₀ ∉ G.vertexSet \ X) (hu : u ≠ x₀) (l : L) :
    (G.contractInto X x₀).HasArc u x₀ l ↔ u ∉ X ∧ ∃ v ∈ X, G.HasArc u v l := by
  rw [hasArc_contractInto_iff]
  refine ⟨fun h ↦ ?_, fun ⟨huX, v, hv, ha⟩ ↦ Or.inr (Or.inl ⟨huX, rfl, v, hv, ha⟩)⟩
  rcases h with ⟨hu₀, _⟩ | ⟨huX, -, v, hv, ha⟩ | ⟨ha, _, hxX⟩
  · exact absurd hu₀ hu
  · exact ⟨huX, v, hv, ha⟩
  · exact absurd ⟨G.head_mem_of_hasArc ha, hxX⟩ hx₀

/-- When `x₀ ∉ G.vertexSet \ X`, the contracted vertex `x₀` carries no self-loop in
`G.contractInto X x₀`. -/
theorem not_hasArc_contractInto_self {G : LabeledDigraph α L} {X : Set α} {x₀ : α}
    (hx₀ : x₀ ∉ G.vertexSet \ X) (l : L) :
    ¬ (G.contractInto X x₀).HasArc x₀ x₀ l := by
  rw [hasArc_contractInto_iff]
  rintro (⟨-, hxX, _, _, ha⟩ | ⟨hxX, -, _, _, ha⟩ | ⟨ha, hxX, _⟩)
  · exact hx₀ ⟨G.head_mem_of_hasArc ha, hxX⟩
  · exact hx₀ ⟨G.tail_mem_of_hasArc ha, hxX⟩
  · exact hx₀ ⟨G.tail_mem_of_hasArc ha, hxX⟩

/-- Pushing an ambient contraction forward along an injective map `f` commutes with `contractInto`.
-/
theorem mapVertices_contractInto_of_injective {f : α → β} (hf : Injective f)
    (G : LabeledDigraph α L) (X : Set α) (x₀ : α) :
    (G.contractInto X x₀).mapVertices f = (G.mapVertices f).contractInto (f '' X) (f x₀) := by
  refine ext_of_eq ?_ fun x y l ↦ ?_
  · rw [vertexSet_mapVertices, vertexSet_contractInto, vertexSet_contractInto,
      vertexSet_mapVertices, image_union, image_singleton, image_sdiff hf]
  · simp only [hasArc_mapVertices, hasArc_contractInto]
    constructor
    · rintro ⟨_, _, ⟨u, v, ha, hnot, rfl, rfl⟩, rfl, rfl⟩
      exact ⟨f u, f v, ⟨u, v, ha, rfl, rfl⟩,
        fun ⟨hfu, hfv⟩ ↦ hnot ⟨(hf.mem_set_image).mp hfu, (hf.mem_set_image).mp hfv⟩,
        comp_contractMap_of_injective hf X x₀ u, comp_contractMap_of_injective hf X x₀ v⟩
    · rintro ⟨_, _, ⟨u, v, ha, rfl, rfl⟩, hnot, hx, hy⟩
      rw [comp_contractMap_of_injective hf X x₀ u] at hx
      rw [comp_contractMap_of_injective hf X x₀ v] at hy
      exact ⟨contractMap X x₀ u, contractMap X x₀ v,
        ⟨u, v, ha, fun ⟨hu, hv⟩ ↦ hnot ⟨mem_image_of_mem f hu, mem_image_of_mem f hv⟩, rfl, rfl⟩,
        hx, hy⟩

/-- Active labels of `G.contractInto X x₀` form a subset of `G.labelSet`. -/
theorem labelSet_contractInto_subset (G : LabeledDigraph α L) (X : Set α) (x₀ : α) :
    (G.contractInto X x₀).labelSet ⊆ G.labelSet :=
  fun _ ⟨_, _, u, v, ha, _, _, _⟩ ↦ ⟨u, v, ha⟩

private lemma arcSet_contractInto_subset_image (G : LabeledDigraph α L) (X : Set α) (x₀ : α) :
    (G.contractInto X x₀).arcSet ⊆
      (fun e : α × α × L ↦ (contractMap X x₀ e.1, contractMap X x₀ e.2.1, e.2.2)) '' G.arcSet := by
  rintro ⟨_, _, _⟩ ⟨u, v, ha, _, rfl, rfl⟩; exact ⟨(u, v, _), ha, rfl⟩

/-- Ambient contraction does not increase arc cardinality on a digraph with finite arc set. -/
theorem ncard_arcSet_contractInto_le {G : LabeledDigraph α L} (hfin : G.arcSet.Finite)
    (X : Set α) (x₀ : α) :
    (G.contractInto X x₀).arcSet.ncard ≤ G.arcSet.ncard := by
  let φ : α × α × L → α × α × L := fun e ↦ (contractMap X x₀ e.1, contractMap X x₀ e.2.1, e.2.2)
  exact (ncard_le_ncard (arcSet_contractInto_subset_image G X x₀) (hfin.image φ)).trans
    (ncard_image_le hfin)

/-- Pushing a finite labelled digraph forward along any vertex map preserves finiteness. -/
theorem IsFinite.mapVertices {G : LabeledDigraph α L} (hG : G.IsFinite) (f : α → β) :
    (G.mapVertices f).IsFinite := by
  rw [isFinite_def] at hG ⊢
  refine ⟨hG.1.image f, (hG.2.image fun e : α × α × L ↦ (f e.1, f e.2.1, e.2.2)).subset ?_⟩
  rintro ⟨_, _, _⟩ ⟨u, v, ha, rfl, rfl⟩; exact ⟨(u, v, _), ha, rfl⟩

/-- Ambient contraction preserves finiteness of an edge-labelled directed multigraph. -/
theorem IsFinite.contractInto {G : LabeledDigraph α L} (hG : G.IsFinite) (X : Set α) (x₀ : α) :
    (G.contractInto X x₀).IsFinite := by
  rw [isFinite_def] at hG ⊢
  exact ⟨hG.1.sdiff.union (finite_singleton x₀),
    (hG.2.image fun e : α × α × L ↦ (contractMap X x₀ e.1, contractMap X x₀ e.2.1, e.2.2)).subset
      (arcSet_contractInto_subset_image G X x₀)⟩
end AmbientContraction

/-! ### Canonical disjoint-union single contraction -/

section CanonicalContraction
variable {α L : Type*}
private lemma inr_notMem_mapVertices_inl_diff (G : LabeledDigraph α L) (X : Set α) {β : Type*}
    (b : β) :
    (Sum.inr b : α ⊕ β) ∉ (G.mapVertices Sum.inl).vertexSet \ (Sum.inl '' X) :=
  fun ⟨⟨_, _, hu⟩, _⟩ ↦ Sum.inl_ne_inr hu

/-- Canonical single-subset vertex contraction `G / X` on `α ⊕ Unit`, adjoining `Sum.inr ()` as a
fresh contracted vertex without choosing a target inside `α`. -/
@[expose] def contract (G : LabeledDigraph α L) (X : Set α) : LabeledDigraph (α ⊕ Unit) L :=
  (G.mapVertices Sum.inl).contractInto (Sum.inl '' X) (Sum.inr ())

/-- Unfolding identity for `contract`. -/
theorem contract_def (G : LabeledDigraph α L) (X : Set α) :
    G.contract X = (G.mapVertices Sum.inl).contractInto (Sum.inl '' X) (Sum.inr ()) := rfl

@[simp, grind =] theorem vertexSet_contract (G : LabeledDigraph α L) (X : Set α) :
    (G.contract X).vertexSet = Sum.inl '' (G.vertexSet \ X) ∪ {Sum.inr ()} := by
  rw [contract_def, vertexSet_contractInto, vertexSet_mapVertices, image_sdiff Sum.inl_injective]

@[simp, grind =] theorem hasArc_contract_inl_inl (G : LabeledDigraph α L) (X : Set α) (u v : α)
    (l : L) :
    (G.contract X).HasArc (Sum.inl u) (Sum.inl v) l ↔ G.HasArc u v l ∧ u ∉ X ∧ v ∉ X := by
  rw [contract_def, hasArc_contractInto_of_ne_iff Sum.inl_ne_inr Sum.inl_ne_inr,
    hasArc_mapVertices_of_injective Sum.inl_injective, Sum.inl_injective.mem_set_image,
    Sum.inl_injective.mem_set_image]

@[simp, grind =] theorem hasArc_contract_inr_inl (G : LabeledDigraph α L) (X : Set α) (v : α)
    (l : L) :
    (G.contract X).HasArc (Sum.inr ()) (Sum.inl v) l ↔ v ∉ X ∧ ∃ u ∈ X, G.HasArc u v l := by
  rw [contract_def,
    hasArc_contractInto_left_iff (inr_notMem_mapVertices_inl_diff G X ()) Sum.inl_ne_inr,
    Sum.inl_injective.mem_set_image]
  exact and_congr_right' ⟨fun ⟨_, ⟨u, hu, rfl⟩, ha⟩ ↦
    ⟨u, hu, (hasArc_mapVertices_of_injective Sum.inl_injective G u v l).mp ha⟩,
    fun ⟨u, hu, ha⟩ ↦ ⟨Sum.inl u, mem_image_of_mem Sum.inl hu,
      (hasArc_mapVertices_of_injective Sum.inl_injective G u v l).mpr ha⟩⟩

@[simp, grind =] theorem hasArc_contract_inl_inr (G : LabeledDigraph α L) (X : Set α) (u : α)
    (l : L) :
    (G.contract X).HasArc (Sum.inl u) (Sum.inr ()) l ↔ u ∉ X ∧ ∃ v ∈ X, G.HasArc u v l := by
  rw [contract_def,
    hasArc_contractInto_right_iff (inr_notMem_mapVertices_inl_diff G X ()) Sum.inl_ne_inr,
    Sum.inl_injective.mem_set_image]
  exact and_congr_right' ⟨fun ⟨_, ⟨v, hv, rfl⟩, ha⟩ ↦
    ⟨v, hv, (hasArc_mapVertices_of_injective Sum.inl_injective G u v l).mp ha⟩,
    fun ⟨v, hv, ha⟩ ↦ ⟨Sum.inl v, mem_image_of_mem Sum.inl hv,
      (hasArc_mapVertices_of_injective Sum.inl_injective G u v l).mpr ha⟩⟩

@[simp] theorem not_hasArc_contract_inr_inr (G : LabeledDigraph α L) (X : Set α) (l : L) :
    ¬ (G.contract X).HasArc (Sum.inr ()) (Sum.inr ()) l :=
  not_hasArc_contractInto_self (inr_notMem_mapVertices_inl_diff G X ()) l

/-- Canonical isomorphism `(G.contract X).Iso (G.contractInto X x₀)` identifying `Sum.inr ()` with
an ambient target vertex `x₀ ∉ G.vertexSet \ X`. -/
@[expose] noncomputable def contractIsoContractInto {G : LabeledDigraph α L} {X : Set α} {x₀ : α}
    (hx₀ : x₀ ∉ G.vertexSet \ X) :
    (G.contract X).Iso (G.contractInto X x₀) where
  vertexEquiv :=
    { toFun := fun z ↦ ⟨Sum.elim id (fun _ ↦ x₀) z.1, by
        obtain ⟨u | ⟨⟩, hz⟩ := z
        · have hz' : Sum.inl u ∈ Sum.inl '' (G.vertexSet \ X) ∪ {Sum.inr ()} :=
            vertexSet_contract G X ▸ hz
          rcases hz' with ⟨u', hu', heq⟩ | h
          · exact Or.inl (Sum.inl.inj heq ▸ hu')
          · exact absurd (mem_singleton_iff.mp h) Sum.inl_ne_inr
        · exact Or.inr (mem_singleton x₀)⟩
      invFun := fun y ↦
        @dite _ (y.1 = x₀) (Classical.propDecidable _)
          (fun _ ↦ ⟨Sum.inr (), by rw [vertexSet_contract]; exact Or.inr (mem_singleton _)⟩)
          (fun hne ↦ ⟨Sum.inl y.1, by
            have hy : y.1 ∈ (G.vertexSet \ X) ∪ {x₀} := y.2
            rw [vertexSet_contract]
            exact Or.inl (mem_image_of_mem Sum.inl
              (hy.resolve_right fun hx ↦ hne (mem_singleton_iff.mp hx)))⟩)
      left_inv := fun z ↦ by
        rcases z with ⟨u | ⟨⟩, hz⟩
        · have hz' : Sum.inl u ∈ Sum.inl '' (G.vertexSet \ X) ∪ {Sum.inr ()} :=
            vertexSet_contract G X ▸ hz
          have hu : u ≠ x₀ := by
            rcases hz' with ⟨u', hu', heq⟩ | h
            · exact fun h0 ↦ hx₀ (h0 ▸ Sum.inl.inj heq ▸ hu')
            · exact absurd (mem_singleton_iff.mp h) Sum.inl_ne_inr
          exact Subtype.ext (congrArg Subtype.val (dite_eq_right hu))
        · exact Subtype.ext (congrArg Subtype.val (dite_eq_left (rfl : x₀ = x₀)))
      right_inv := fun ⟨y, hy⟩ ↦ by
        by_cases hy₀ : y = x₀
        · exact Subtype.ext ((congrArg (fun w : (G.contract X).vertexSet ↦
            Sum.elim id (fun _ ↦ x₀) w.1) (dite_eq_left hy₀)).trans hy₀.symm)
        · exact Subtype.ext (congrArg (fun w : (G.contract X).vertexSet ↦
            Sum.elim id (fun _ ↦ x₀) w.1) (dite_eq_right hy₀)) }
  hasArc_iff {z₁ z₂ l} := by
    have hmem : ∀ {w : α}, Sum.inl w ∈ (G.contract X).vertexSet → w ≠ x₀ := fun hw h0 ↦ by
      have hw' : Sum.inl _ ∈ Sum.inl '' (G.vertexSet \ X) ∪ {Sum.inr ()} :=
        vertexSet_contract G X ▸ hw
      rcases hw' with ⟨w', hw', heq⟩ | h
      · exact hx₀ (h0 ▸ Sum.inl.inj heq ▸ hw')
      · exact Sum.inl_ne_inr (mem_singleton_iff.mp h)
    rcases z₁ with ⟨u | ⟨⟩, hz₁⟩ <;> rcases z₂ with ⟨v | ⟨⟩, hz₂⟩
    · exact (hasArc_contract_inl_inl G X u v l).trans
        (hasArc_contractInto_of_ne_iff (hmem hz₁) (hmem hz₂) l).symm
    · exact (hasArc_contract_inl_inr G X u l).trans
        (hasArc_contractInto_right_iff hx₀ (hmem hz₁) l).symm
    · exact (hasArc_contract_inr_inl G X v l).trans
        (hasArc_contractInto_left_iff hx₀ (hmem hz₂) l).symm
    · exact iff_of_false (not_hasArc_contract_inr_inr G X l) (not_hasArc_contractInto_self hx₀ l)

/-- `contractIsoContractInto` sends an uncontracted vertex `Sum.inl u` to `u`. -/
@[grind =] theorem val_vertexEquiv_contractIsoContractInto_inl {G : LabeledDigraph α L}
    {X : Set α} {x₀ : α} (hx₀ : x₀ ∉ G.vertexSet \ X) {u : α}
    (hu : Sum.inl u ∈ (G.contract X).vertexSet) :
    ((G.contractIsoContractInto hx₀).vertexEquiv ⟨Sum.inl u, hu⟩ : α) = u := rfl

/-- `contractIsoContractInto` sends the fresh contracted vertex `Sum.inr ()` to `x₀`. -/
@[grind =] theorem val_vertexEquiv_contractIsoContractInto_inr {G : LabeledDigraph α L}
    {X : Set α} {x₀ : α} (hx₀ : x₀ ∉ G.vertexSet \ X)
    (hr : Sum.inr () ∈ (G.contract X).vertexSet) :
    ((G.contractIsoContractInto hx₀).vertexEquiv ⟨Sum.inr (), hr⟩ : α) = x₀ := rfl

/-- Active labels of `G.contract X` form a subset of `G.labelSet`. -/
theorem labelSet_contract_subset (G : LabeledDigraph α L) (X : Set α) :
    (G.contract X).labelSet ⊆ G.labelSet :=
  (labelSet_contractInto_subset _ _ _).trans (by rw [labelSet_mapVertices])

/-- Whenever `x₀ ∉ G.vertexSet \ X`, ambient contraction into `x₀` and canonical contraction `G / X`
carry the exact same active label set. -/
theorem labelSet_contractInto_eq_labelSet_contract {G : LabeledDigraph α L} {X : Set α} {x₀ : α}
    (hx₀ : x₀ ∉ G.vertexSet \ X) :
    (G.contractInto X x₀).labelSet = (G.contract X).labelSet :=
  (G.contractIsoContractInto hx₀).symm.labelSet_eq

/-- Contracting `X = {0, 1}` in the single-arc digraph `singleArc (0 : Fin 2) 1 l` deletes the
internal arc, witnessing strict label-set inclusion `(G.contract X).labelSet = ∅ ⊂ G.labelSet`. -/
private theorem strict_labelSet_contract_witness (l : L) :
    ((singleArc (0 : Fin 2) 1 l).contract {(0 : Fin 2), 1}).labelSet = ∅ ∧
      (singleArc (0 : Fin 2) 1 l).labelSet = {l} ∧
      ((singleArc (0 : Fin 2) 1 l).contract {(0 : Fin 2), 1}).labelSet ⊂
        (singleArc (0 : Fin 2) 1 l).labelSet := by
  have h₁ : ((singleArc (0 : Fin 2) 1 l).contract {(0 : Fin 2), 1}).labelSet = ∅ := by
    ext m; simp only [mem_labelSet_iff, mem_empty_iff_false, iff_false]
    rintro ⟨u | ⟨⟩, v | ⟨⟩, ha⟩
    · rw [hasArc_contract_inl_inl, hasArc_singleArc] at ha; exact ha.2.1 (Or.inl ha.1.1)
    · rw [hasArc_contract_inl_inr] at ha
      rcases ha with ⟨hu, _, _, ha'⟩; rw [hasArc_singleArc] at ha'; exact hu (Or.inl ha'.1)
    · rw [hasArc_contract_inr_inl] at ha
      rcases ha with ⟨hv, _, _, ha'⟩; rw [hasArc_singleArc] at ha'
      exact hv (Or.inr (mem_singleton_iff.mpr ha'.2.1))
    · exact not_hasArc_contract_inr_inr _ _ _ ha
  have h₂ : (singleArc (0 : Fin 2) 1 l).labelSet = {l} := labelSet_singleArc 0 1 l
  exact ⟨h₁, h₂, h₁ ▸ h₂ ▸ empty_ssubset.mpr (singleton_nonempty l)⟩

/-- Canonical single-subset contraction preserves finiteness of an edge-labelled digraph. -/
theorem IsFinite.contract {G : LabeledDigraph α L} (hG : G.IsFinite) (X : Set α) :
    (G.contract X).IsFinite :=
  (hG.mapVertices Sum.inl).contractInto (Sum.inl '' X) (Sum.inr ())

/-- Vertex cardinality of `G.contract X` for a digraph with finite vertex set. -/
theorem ncard_vertexSet_contract {G : LabeledDigraph α L} (hfin : G.vertexSet.Finite)
    (X : Set α) :
    (G.contract X).vertexSet.ncard = (G.vertexSet \ X).ncard + 1 := by
  have hnotMem : (Sum.inr () : α ⊕ Unit) ∉ Sum.inl '' (G.vertexSet \ X) :=
    fun ⟨_, _, h⟩ ↦ Sum.inl_ne_inr h
  rw [vertexSet_contract, union_singleton,
    ncard_insert_of_notMem hnotMem (hfin.sdiff.image Sum.inl),
    ncard_image_of_injective _ Sum.inl_injective]

/-- Vertex cardinality `|V(G / X)| = |V(G)| - |X| + 1` when `X ⊆ G.vertexSet` and `G.vertexSet` is
finite. -/
theorem ncard_vertexSet_contract_of_subset {G : LabeledDigraph α L} {X : Set α}
    (hfin : G.vertexSet.Finite) (hX : X ⊆ G.vertexSet) :
    (G.contract X).vertexSet.ncard = G.vertexSet.ncard - X.ncard + 1 := by
  rw [ncard_vertexSet_contract hfin X, ncard_sdiff hX (hfin.subset hX)]

/-- Canonical single-subset contraction does not increase arc cardinality when `G.arcSet` is
finite. -/
theorem ncard_arcSet_contract_le {G : LabeledDigraph α L} (hfin : G.arcSet.Finite) (X : Set α) :
    (G.contract X).arcSet.ncard ≤ G.arcSet.ncard := by
  let ψ : α × α × L → (α ⊕ Unit) × (α ⊕ Unit) × L := fun e ↦ (Sum.inl e.1, Sum.inl e.2.1, e.2.2)
  have hsub : (G.mapVertices Sum.inl).arcSet ⊆ ψ '' G.arcSet := by
    rintro ⟨_, _, _⟩ ⟨u, v, ha, rfl, rfl⟩; exact ⟨(u, v, _), ha, rfl⟩
  have hfinMap : (G.mapVertices Sum.inl).arcSet.Finite := (hfin.image ψ).subset hsub
  exact (ncard_arcSet_contractInto_le hfinMap (Sum.inl '' X) (Sum.inr ())).trans
    ((ncard_le_ncard hsub (hfin.image ψ)).trans (ncard_image_le hfin))
end CanonicalContraction

/-! ### Commutativity of contractions on disjoint vertex subsets -/

section Commutativity
variable {α L : Type*}
private lemma contractMap_mem_iff_of_disjoint {X₁ X₂ : Set α} {x₁ : α}
    (hDisj : Disjoint X₁ X₂) (hx₁ : x₁ ∉ X₂) (w : α) :
    contractMap X₁ x₁ w ∈ X₂ ↔ w ∈ X₂ := by
  by_cases hw : w ∈ X₁
  · rw [contractMap_of_mem hw]; exact iff_of_false hx₁ (hDisj.notMem_of_mem_left hw)
  · rw [contractMap_of_notMem hw]

private lemma contractMap_comm {X₁ X₂ : Set α} {x₁ x₂ : α} (hDisj : Disjoint X₁ X₂)
    (hx₁ : x₁ ∉ X₂) (hx₂ : x₂ ∉ X₁) (w : α) :
    contractMap X₂ x₂ (contractMap X₁ x₁ w) = contractMap X₁ x₁ (contractMap X₂ x₂ w) := by
  by_cases hw₁ : w ∈ X₁
  · rw [contractMap_of_mem hw₁, contractMap_of_notMem hx₁,
      contractMap_of_notMem (hDisj.notMem_of_mem_left hw₁), contractMap_of_mem hw₁]
  · rw [contractMap_of_notMem hw₁]
    by_cases hw₂ : w ∈ X₂
    · rw [contractMap_of_mem hw₂, contractMap_of_notMem hx₂]
    · rw [contractMap_of_notMem hw₂, contractMap_of_notMem hw₁]

/-- Ambient vertex contractions along disjoint subsets `X₁` and `X₂` commute whenever `x₁ ∉ X₂`
and `x₂ ∉ X₁`. -/
theorem contractInto_comm {G : LabeledDigraph α L} {X₁ X₂ : Set α} {x₁ x₂ : α}
    (hDisj : Disjoint X₁ X₂) (hx₁ : x₁ ∉ X₂) (hx₂ : x₂ ∉ X₁) :
    (G.contractInto X₁ x₁).contractInto X₂ x₂ = (G.contractInto X₂ x₂).contractInto X₁ x₁ := by
  refine ext_of_eq ?_ fun x y l ↦ ?_
  · ext w; simp only [vertexSet_contractInto, mem_union, mem_sdiff, mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro (⟨hw | rfl, hw₂⟩ | rfl)
      · exact Or.inl ⟨Or.inl ⟨hw.1, hw₂⟩, hw.2⟩
      · exact Or.inr rfl
      · exact Or.inl ⟨Or.inr rfl, hx₂⟩
    · rintro (⟨hw | rfl, hw₁⟩ | rfl)
      · exact Or.inl ⟨Or.inl ⟨hw.1, hw₁⟩, hw.2⟩
      · exact Or.inr rfl
      · exact Or.inl ⟨Or.inr rfl, hx₁⟩
  · simp only [hasArc_contractInto]
    constructor
    · rintro ⟨_, _, ⟨u, v, ha, h₁, rfl, rfl⟩, h₂, hx, hy⟩
      rw [contractMap_mem_iff_of_disjoint hDisj hx₁,
        contractMap_mem_iff_of_disjoint hDisj hx₁] at h₂
      rw [contractMap_comm hDisj hx₁ hx₂ u] at hx; rw [contractMap_comm hDisj hx₁ hx₂ v] at hy
      refine ⟨contractMap X₂ x₂ u, contractMap X₂ x₂ v, ⟨u, v, ha, h₂, rfl, rfl⟩, ?_, hx, hy⟩
      rwa [contractMap_mem_iff_of_disjoint hDisj.symm hx₂,
        contractMap_mem_iff_of_disjoint hDisj.symm hx₂]
    · rintro ⟨_, _, ⟨u, v, ha, h₂, rfl, rfl⟩, h₁, hx, hy⟩
      rw [contractMap_mem_iff_of_disjoint hDisj.symm hx₂,
        contractMap_mem_iff_of_disjoint hDisj.symm hx₂] at h₁
      rw [← contractMap_comm hDisj hx₁ hx₂ u] at hx; rw [← contractMap_comm hDisj hx₁ hx₂ v] at hy
      refine ⟨contractMap X₁ x₁ u, contractMap X₁ x₁ v, ⟨u, v, ha, h₁, rfl, rfl⟩, ?_, hx, hy⟩
      rwa [contractMap_mem_iff_of_disjoint hDisj hx₁,
        contractMap_mem_iff_of_disjoint hDisj hx₁]

/-- Canonical isomorphism `((G.contract X₁).contract (Sum.inl '' X₂)).Iso ((G.contract X₂).contract
(Sum.inl '' X₁))` witnessing commutativity of canonical contractions on disjoint subsets. -/
noncomputable def contractCommIso {G : LabeledDigraph α L} {X₁ X₂ : Set α}
    (hDisj : Disjoint X₁ X₂) :
    ((G.contract X₁).contract (Sum.inl '' X₂)).Iso ((G.contract X₂).contract (Sum.inl '' X₁)) :=
  let e : (α ⊕ Unit) ⊕ Unit ≃ (α ⊕ Unit) ⊕ Unit :=
    (Equiv.sumAssoc α Unit Unit).trans
      ((Equiv.sumCongr (.refl α) (Equiv.sumComm Unit Unit)).trans (Equiv.sumAssoc α Unit Unit).symm)
  (Iso.mapVerticesOfInjective e.injective).trans <| Iso.ofEq <| by
    have hι : Injective (fun u : α ↦ (Sum.inl (Sum.inl u) : (α ⊕ Unit) ⊕ Unit)) :=
      Sum.inl_injective.comp Sum.inl_injective
    have hcomp : (e : (α ⊕ Unit) ⊕ Unit → (α ⊕ Unit) ⊕ Unit) ∘ (Sum.inl ∘ Sum.inl) =
        Sum.inl ∘ Sum.inl := funext fun _ ↦ rfl
    have hcomp' : (fun u : α ↦ e (Sum.inl (Sum.inl u))) = fun u ↦ Sum.inl (Sum.inl u) :=
      funext fun _ ↦ rfl
    have hnot₁ : (Sum.inr () : (α ⊕ Unit) ⊕ Unit) ∉
        (fun u : α ↦ Sum.inl (Sum.inl u)) '' X₂ := fun ⟨_, _, h⟩ ↦ Sum.inl_ne_inr h
    have hnot₂ : (Sum.inl (Sum.inr ()) : (α ⊕ Unit) ⊕ Unit) ∉
        (fun u : α ↦ Sum.inl (Sum.inl u)) '' X₁ :=
      fun ⟨_, _, h⟩ ↦ Sum.inl_ne_inr (Sum.inl.inj h)
    have hDisj' : Disjoint ((fun u : α ↦ (Sum.inl (Sum.inl u) : (α ⊕ Unit) ⊕ Unit)) '' X₁)
        ((fun u : α ↦ Sum.inl (Sum.inl u)) '' X₂) := by
      rw [Set.disjoint_iff]
      rintro _ ⟨⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, heq⟩⟩
      exact Set.disjoint_iff.mp hDisj ⟨hu₁, hι heq ▸ hu₂⟩
    rw [contract_def, contract_def, mapVertices_contractInto_of_injective Sum.inl_injective,
      mapVertices_comp, image_image, image_image,
      mapVertices_contractInto_of_injective e.injective,
      mapVertices_contractInto_of_injective e.injective, mapVertices_comp,
      image_image, image_image, hcomp, hcomp']
    change (((G.mapVertices (Sum.inl ∘ Sum.inl)).contractInto
        ((fun u ↦ Sum.inl (Sum.inl u)) '' X₁) (Sum.inr ())).contractInto
          ((fun u ↦ Sum.inl (Sum.inl u)) '' X₂) (Sum.inl (Sum.inr ()))) = _
    rw [contractInto_comm hDisj' hnot₁ hnot₂]; symm
    rw [contract_def, contract_def, mapVertices_contractInto_of_injective Sum.inl_injective,
      mapVertices_comp, image_image, image_image]
end Commutativity

/-! ### Iterated step-by-step contraction and closed-form quotient characterization -/

section SequentialContraction
variable {α L : Type*}
/-- Auxiliary `k`-step iterated vertex contraction (`k ≤ m`) inside `α ⊕ Fin m`, starting from
`G.mapVertices Sum.inl` at `k = 0` and contracting `Sum.inl '' X ⟨j, _⟩` into `Sum.inr ⟨j, _⟩`
at each step `j + 1`. -/
@[expose] def contractSeqAux (G : LabeledDigraph α L) {m : ℕ} (X : Fin m → Set α) :
    (k : ℕ) → k ≤ m → LabeledDigraph (α ⊕ Fin m) L
  | 0, _ => G.mapVertices Sum.inl
  | k + 1, hk =>
    (contractSeqAux G X k (Nat.le_of_succ_le hk)).contractInto
      (Sum.inl '' X ⟨k, hk⟩) (Sum.inr ⟨k, hk⟩)

@[simp, grind =] theorem contractSeqAux_zero (G : LabeledDigraph α L) {m : ℕ}
    (X : Fin m → Set α) (h₀ : 0 ≤ m) :
    contractSeqAux G X 0 h₀ = G.mapVertices Sum.inl := rfl

@[simp, grind =] theorem contractSeqAux_succ (G : LabeledDigraph α L) {m : ℕ}
    (X : Fin m → Set α) (k : ℕ) (hk : k + 1 ≤ m) :
    contractSeqAux G X (k + 1) hk =
      (contractSeqAux G X k (Nat.le_of_succ_le hk)).contractInto
        (Sum.inl '' X ⟨k, hk⟩) (Sum.inr ⟨k, hk⟩) := rfl

/-- Iterated step-by-step vertex contraction `G / X₀ / ⋯ / X_{m-1}` inside `α ⊕ Fin m` along an
`m`-tuple of vertex subsets `X : Fin m → Set α`. -/
@[expose] def contractSeq (G : LabeledDigraph α L) {m : ℕ} (X : Fin m → Set α) :
    LabeledDigraph (α ⊕ Fin m) L := contractSeqAux G X m le_rfl

/-- Unfolding identity for `contractSeq`. -/
theorem contractSeq_def (G : LabeledDigraph α L) {m : ℕ} (X : Fin m → Set α) :
    G.contractSeq X = contractSeqAux G X m le_rfl := rfl

/-- Canonical quotient map `α → α ⊕ Fin m` associated to `X : Fin m → Set α`, sending `u` to
`Sum.inr k` when `u ∈ X k` for some `k` and to `Sum.inl u` outside `⋃ k, X k`. -/
@[expose] noncomputable def contractSeqProj {m : ℕ} (X : Fin m → Set α) (u : α) : α ⊕ Fin m :=
  @dite _ (∃ k, u ∈ X k) (Classical.propDecidable _)
    (fun h ↦ Sum.inr (Classical.choose h)) (fun _ ↦ Sum.inl u)

/-- Unfolding identity for `contractSeqProj`. -/
theorem contractSeqProj_def {m : ℕ} (X : Fin m → Set α) (u : α) :
    contractSeqProj X u = @dite _ (∃ k, u ∈ X k) (Classical.propDecidable _)
      (fun h ↦ Sum.inr (Classical.choose h)) (fun _ ↦ Sum.inl u) := rfl

private lemma eq_of_mem_of_pairwise_disjoint {m : ℕ} {X : Fin m → Set α}
    (hDisj : Pairwise fun j k ↦ Disjoint (X j) (X k)) {j k : Fin m} {u : α}
    (hj : u ∈ X j) (hk : u ∈ X k) : j = k := by
  by_contra hne; exact (hDisj hne).notMem_of_mem_left hj hk

/-- On pairwise disjoint blocks, `contractSeqProj X` maps every `u ∈ X k` to `Sum.inr k`. -/
theorem contractSeqProj_of_mem {m : ℕ} {X : Fin m → Set α}
    (hDisj : Pairwise fun j k ↦ Disjoint (X j) (X k)) {k : Fin m} {u : α} (hu : u ∈ X k) :
    contractSeqProj X u = Sum.inr k := by
  have hex : ∃ j, u ∈ X j := ⟨k, hu⟩
  exact (dite_eq_left hex).trans (congrArg Sum.inr
    (eq_of_mem_of_pairwise_disjoint hDisj (Classical.choose_spec hex) hu))

@[simp, grind =] theorem contractSeqProj_of_notMem_iUnion {m : ℕ} {X : Fin m → Set α} {u : α}
    (hu : u ∉ ⋃ k, X k) : contractSeqProj X u = Sum.inl u :=
  dite_eq_right fun hex ↦ hu (mem_iUnion.mpr hex)

@[simp, grind =] theorem contractSeqProj_eq_inr_iff {m : ℕ} {X : Fin m → Set α}
    (hDisj : Pairwise fun j k ↦ Disjoint (X j) (X k)) {u : α} {k : Fin m} :
    contractSeqProj X u = Sum.inr k ↔ u ∈ X k := by
  refine ⟨fun h ↦ ?_, contractSeqProj_of_mem hDisj⟩
  by_cases hex : ∃ j, u ∈ X j
  · rcases hex with ⟨j, hj⟩; rw [contractSeqProj_of_mem hDisj hj] at h; exact Sum.inr.inj h ▸ hj
  · rw [contractSeqProj_of_notMem_iUnion fun hu ↦ hex (mem_iUnion.mp hu)] at h
    exact absurd h Sum.inl_ne_inr

@[simp, grind =] theorem contractSeqProj_eq_inl_iff {m : ℕ} {X : Fin m → Set α} {u v : α} :
    contractSeqProj X u = Sum.inl v ↔ u = v ∧ u ∉ ⋃ k, X k := by
  by_cases hex : ∃ k, u ∈ X k
  · rw [contractSeqProj_def, dite_eq_left hex]
    exact iff_of_false Sum.inr_ne_inl fun h ↦ h.2 (mem_iUnion.mpr hex)
  · have hnot : u ∉ ⋃ k, X k := fun hu ↦ hex (mem_iUnion.mp hu)
    rw [contractSeqProj_of_notMem_iUnion hnot, Sum.inl.injEq]
    exact ⟨fun h ↦ ⟨h, hnot⟩, fun h ↦ h.1⟩

private lemma vertexSet_contractSeqAux (G : LabeledDigraph α L) {m : ℕ} (X : Fin m → Set α)
    (k : ℕ) (hk : k ≤ m) :
    (contractSeqAux G X k hk).vertexSet =
      Sum.inl '' (G.vertexSet \ ⋃ (j : Fin m) (_ : j.1 < k), X j) ∪
        {z | ∃ j : Fin m, j.1 < k ∧ z = Sum.inr j} := by
  induction k with
  | zero =>
    ext z; simp only [contractSeqAux_zero, vertexSet_mapVertices, Nat.not_lt_zero, iUnion_false,
      iUnion_empty, sdiff_empty, false_and, exists_false, ofPred_false, union_empty]
  | succ k ih =>
    rw [contractSeqAux_succ, vertexSet_contractInto, ih (Nat.le_of_succ_le hk)]
    ext (u | j)
    · simp only [mem_union, mem_sdiff, mem_image, Sum.inl.injEq, exists_eq_right, mem_iUnion,
        exists_prop, mem_ofPred_eq, reduceCtorEq, and_false, exists_false, or_false,
        mem_singleton_iff]
      refine ⟨fun ⟨⟨hu, hlt⟩, hne⟩ ↦ ⟨hu, fun ⟨i, hi, hui⟩ ↦ ?_⟩, fun ⟨hu, hlt⟩ ↦
        ⟨⟨hu, fun ⟨i, hi, hui⟩ ↦ hlt ⟨i, Nat.lt_succ_of_lt hi, hui⟩⟩,
          fun huk ↦ hlt ⟨⟨k, hk⟩, Nat.lt_succ_self k, huk⟩⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | hik
      · exact hlt ⟨i, hik, hui⟩
      · have hieq : i = ⟨k, hk⟩ := Fin.ext hik; exact hne (hieq ▸ hui)
    · simp only [mem_union, mem_sdiff, mem_image, reduceCtorEq, and_false, exists_false, false_or,
        mem_ofPred_eq, Sum.inr.injEq, not_false_eq_true, and_true, mem_singleton_iff]
      refine ⟨fun h ↦ h.elim (fun ⟨i, hi, hij⟩ ↦ ⟨i, Nat.lt_succ_of_lt hi, hij⟩)
        (fun hjk ↦ ⟨⟨k, hk⟩, Nat.lt_succ_self k, hjk⟩), fun ⟨i, hi, hij⟩ ↦ ?_⟩
      rw [hij]
      exact (Nat.lt_succ_iff_lt_or_eq.mp hi).imp (fun hik ↦ ⟨i, hik, rfl⟩) Fin.ext

/-- Closed-form vertex set of the iterated step-by-step contraction `G.contractSeq X`. -/
@[simp, grind =] theorem vertexSet_contractSeq (G : LabeledDigraph α L) {m : ℕ}
    (X : Fin m → Set α) :
    (G.contractSeq X).vertexSet = Sum.inl '' (G.vertexSet \ ⋃ k, X k) ∪ range Sum.inr := by
  rw [contractSeq_def, vertexSet_contractSeqAux]; congr 1
  · congr 2; ext u; simp only [mem_iUnion, exists_prop]
    exact ⟨fun ⟨j, _, hj⟩ ↦ ⟨j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨j, j.2, hj⟩⟩
  · ext z; simp only [mem_ofPred_eq, mem_range]
    exact ⟨fun ⟨j, _, hz⟩ ↦ ⟨j, hz.symm⟩, fun ⟨j, hz⟩ ↦ ⟨j, j.2, hz.symm⟩⟩

/-- When `G.vertexSet ⊆ ⋃ k, X k`, the vertex set of `G.contractSeq X` equals `range Sum.inr`. -/
theorem vertexSet_contractSeq_of_subset_iUnion {G : LabeledDigraph α L} {m : ℕ}
    {X : Fin m → Set α} (hCov : G.vertexSet ⊆ ⋃ k, X k) :
    (G.contractSeq X).vertexSet = range Sum.inr := by
  rw [vertexSet_contractSeq, sdiff_eq_empty.mpr hCov, image_empty, empty_union]

/-- When `(⋃ k, X k) = G.vertexSet`, the vertex set of `G.contractSeq X` equals `range Sum.inr`. -/
theorem vertexSet_contractSeq_of_iUnion_eq {G : LabeledDigraph α L} {m : ℕ}
    {X : Fin m → Set α} (hCov : (⋃ k, X k) = G.vertexSet) :
    (G.contractSeq X).vertexSet = range Sum.inr :=
  vertexSet_contractSeq_of_subset_iUnion hCov.symm.subset

/-- When `G.vertexSet ⊆ ⋃ k, X k`, `G.contractSeq X` has finite vertex cardinality `m`. -/
theorem ncard_vertexSet_contractSeq_of_subset_iUnion {G : LabeledDigraph α L} {m : ℕ}
    {X : Fin m → Set α} (hCov : G.vertexSet ⊆ ⋃ k, X k) :
    (G.contractSeq X).vertexSet.ncard = m := by
  rw [vertexSet_contractSeq_of_subset_iUnion hCov, ncard_range_of_injective Sum.inr_injective,
    Nat.card_eq_fintype_card, Fintype.card_fin]

private noncomputable def contractSeqProjAux {m : ℕ} (X : Fin m → Set α) (k : ℕ) (u : α) :
    α ⊕ Fin m :=
  @dite _ (∃ j : Fin m, j.1 < k ∧ u ∈ X j) (Classical.propDecidable _)
    (fun h ↦ Sum.inr (Classical.choose h)) (fun _ ↦ Sum.inl u)

private lemma contractSeqProjAux_zero {m : ℕ} (X : Fin m → Set α) (u : α) :
    contractSeqProjAux X 0 u = Sum.inl u :=
  dite_eq_right fun ⟨_, hj, _⟩ ↦ Nat.not_lt_zero _ hj

private lemma contractSeqProjAux_of_mem {m : ℕ} {X : Fin m → Set α}
    (hDisj : Pairwise fun j k ↦ Disjoint (X j) (X k)) {k : ℕ} {j : Fin m} (hj : j.1 < k)
    {u : α} (hu : u ∈ X j) : contractSeqProjAux X k u = Sum.inr j := by
  have hex : ∃ i : Fin m, i.1 < k ∧ u ∈ X i := ⟨j, hj, hu⟩
  exact (dite_eq_left hex).trans (congrArg Sum.inr
    (eq_of_mem_of_pairwise_disjoint hDisj (Classical.choose_spec hex).2 hu))

private lemma contractSeqProjAux_self {m : ℕ} {X : Fin m → Set α}
    (hDisj : Pairwise fun j k ↦ Disjoint (X j) (X k)) (u : α) :
    contractSeqProjAux X m u = contractSeqProj X u := by
  by_cases hex : ∃ j : Fin m, u ∈ X j
  · rcases hex with ⟨j, hj⟩
    rw [contractSeqProjAux_of_mem hDisj j.2 hj, contractSeqProj_of_mem hDisj hj]
  · rw [contractSeqProjAux, dite_eq_right fun ⟨j, _, hj⟩ ↦ hex ⟨j, hj⟩,
      contractSeqProj_of_notMem_iUnion fun hu ↦ hex (mem_iUnion.mp hu)]

private lemma contractSeqProjAux_mem_image_inl_iff {m : ℕ} {X : Fin m → Set α}
    (hDisj : Pairwise fun j k ↦ Disjoint (X j) (X k)) {k : ℕ} (hk : k + 1 ≤ m) (u : α) :
    contractSeqProjAux X k u ∈ Sum.inl '' X ⟨k, hk⟩ ↔ u ∈ X ⟨k, hk⟩ := by
  by_cases hex : ∃ j : Fin m, j.1 < k ∧ u ∈ X j
  · rcases hex with ⟨j, hjk, huj⟩
    rw [contractSeqProjAux_of_mem hDisj hjk huj]
    have hne : j ≠ ⟨k, hk⟩ := fun h ↦ Nat.ne_of_lt hjk (congrArg Fin.val h)
    exact iff_of_false (fun ⟨_, _, h⟩ ↦ Sum.inl_ne_inr h) ((hDisj hne).notMem_of_mem_left huj)
  · rw [contractSeqProjAux, dite_eq_right hex, Sum.inl_injective.mem_set_image]

private lemma contractMap_contractSeqProjAux {m : ℕ} {X : Fin m → Set α}
    (hDisj : Pairwise fun j k ↦ Disjoint (X j) (X k)) {k : ℕ} (hk : k + 1 ≤ m) (u : α) :
    contractMap (Sum.inl '' X ⟨k, hk⟩) (Sum.inr ⟨k, hk⟩) (contractSeqProjAux X k u) =
      contractSeqProjAux X (k + 1) u := by
  by_cases huk : u ∈ X ⟨k, hk⟩
  · rw [contractMap_of_mem ((contractSeqProjAux_mem_image_inl_iff hDisj hk u).mpr huk),
      contractSeqProjAux_of_mem hDisj (Nat.lt_succ_self k) huk]
  · rw [contractMap_of_notMem (mt (contractSeqProjAux_mem_image_inl_iff hDisj hk u).mp huk)]
    by_cases hex : ∃ j : Fin m, j.1 < k ∧ u ∈ X j
    · rcases hex with ⟨j, hjk, huj⟩
      rw [contractSeqProjAux_of_mem hDisj hjk huj,
        contractSeqProjAux_of_mem hDisj (Nat.lt_succ_of_lt hjk) huj]
    · have hex' : ¬ ∃ j : Fin m, j.1 < k + 1 ∧ u ∈ X j := by
        rintro ⟨j, hjk, huj⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | heq
        · exact hex ⟨j, hlt, huj⟩
        · have hjeq : j = ⟨k, hk⟩ := Fin.ext heq; exact huk (hjeq ▸ huj)
      rw [contractSeqProjAux, dite_eq_right hex, contractSeqProjAux, dite_eq_right hex']

private lemma hasArc_contractSeqAux {G : LabeledDigraph α L} {m : ℕ} {X : Fin m → Set α}
    (hDisj : Pairwise fun j k ↦ Disjoint (X j) (X k)) (k : ℕ) (hk : k ≤ m)
    (x y : α ⊕ Fin m) (l : L) :
    (contractSeqAux G X k hk).HasArc x y l ↔
      ∃ u v, G.HasArc u v l ∧ (∀ j : Fin m, j.1 < k → ¬(u ∈ X j ∧ v ∈ X j)) ∧
        contractSeqProjAux X k u = x ∧ contractSeqProjAux X k v = y := by
  induction k generalizing x y with
  | zero =>
    simp only [contractSeqAux_zero, hasArc_mapVertices, Nat.not_lt_zero, IsEmpty.forall_iff,
      implies_true, true_and, contractSeqProjAux_zero]
  | succ k ih =>
    have hk' := Nat.le_of_succ_le hk
    rw [contractSeqAux_succ, hasArc_contractInto]
    constructor
    · rintro ⟨x', y', ha', hnot, hx, hy⟩
      rcases (ih hk' x' y').mp ha' with ⟨u, v, ha, hprev, rfl, rfl⟩
      rw [contractSeqProjAux_mem_image_inl_iff hDisj hk,
        contractSeqProjAux_mem_image_inl_iff hDisj hk] at hnot
      rw [contractMap_contractSeqProjAux hDisj hk u] at hx
      rw [contractMap_contractSeqProjAux hDisj hk v] at hy
      refine ⟨u, v, ha, fun j hj ↦ ?_, hx, hy⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact hprev j hlt
      · have hjeq : j = ⟨k, hk⟩ := Fin.ext heq; exact hjeq ▸ hnot
    · rintro ⟨u, v, ha, hall, hx, hy⟩
      rw [← contractMap_contractSeqProjAux hDisj hk u] at hx
      rw [← contractMap_contractSeqProjAux hDisj hk v] at hy
      refine ⟨contractSeqProjAux X k u, contractSeqProjAux X k v,
        (ih hk' _ _).mpr ⟨u, v, ha, fun j hj ↦ hall j (Nat.lt_succ_of_lt hj), rfl, rfl⟩,
        ?_, hx, hy⟩
      rw [contractSeqProjAux_mem_image_inl_iff hDisj hk,
        contractSeqProjAux_mem_image_inl_iff hDisj hk]
      exact hall ⟨k, hk⟩ (Nat.lt_succ_self k)

/-- Closed-form arc characterization of `G.contractSeq X` for pairwise disjoint vertex subsets `X`:
arcs of `G.contractSeq X` are precisely the `contractSeqProj X`-images of arcs of `G` with no two
endpoints in a common block `X k`. -/
theorem hasArc_contractSeq {G : LabeledDigraph α L} {m : ℕ} {X : Fin m → Set α}
    (hDisj : Pairwise fun j k ↦ Disjoint (X j) (X k)) (x y : α ⊕ Fin m) (l : L) :
    (G.contractSeq X).HasArc x y l ↔
      ∃ u v, G.HasArc u v l ∧ (∀ k, ¬(u ∈ X k ∧ v ∈ X k)) ∧
        contractSeqProj X u = x ∧ contractSeqProj X v = y := by
  rw [contractSeq_def, hasArc_contractSeqAux hDisj m le_rfl]
  refine exists_congr fun u ↦ exists_congr fun v ↦ ?_
  rw [contractSeqProjAux_self hDisj u, contractSeqProjAux_self hDisj v]
  exact and_congr_right fun _ ↦ and_congr_left fun _ ↦ ⟨fun h k ↦ h k k.2, fun h k _ ↦ h k⟩

/-- Between contracted vertices `Sum.inr j₁` and `Sum.inr j₂`, `G.contractSeq X` has an `l`-labelled
arc iff `j₁ ≠ j₂` and `G` has an `l`-labelled arc from `X j₁` to `X j₂`. -/
theorem hasArc_contractSeq_inr_iff {G : LabeledDigraph α L} {m : ℕ} {X : Fin m → Set α}
    (hDisj : Pairwise fun j k ↦ Disjoint (X j) (X k)) (j₁ j₂ : Fin m) (l : L) :
    (G.contractSeq X).HasArc (Sum.inr j₁) (Sum.inr j₂) l ↔
      j₁ ≠ j₂ ∧ ∃ u ∈ X j₁, ∃ v ∈ X j₂, G.HasArc u v l := by
  rw [hasArc_contractSeq hDisj]
  constructor
  · rintro ⟨u, v, ha, hno, hu, hv⟩
    have hu' : u ∈ X j₁ := (contractSeqProj_eq_inr_iff hDisj).mp hu
    have hv' : v ∈ X j₂ := (contractSeqProj_eq_inr_iff hDisj).mp hv
    exact ⟨fun heq ↦ hno j₁ ⟨hu', heq ▸ hv'⟩, u, hu', v, hv', ha⟩
  · rintro ⟨hne, u, hu, v, hv, ha⟩
    refine ⟨u, v, ha, fun k ⟨huk, hvk⟩ ↦ hne ?_,
      contractSeqProj_of_mem hDisj hu, contractSeqProj_of_mem hDisj hv⟩
    exact (eq_of_mem_of_pairwise_disjoint hDisj hu huk).trans
      (eq_of_mem_of_pairwise_disjoint hDisj hv hvk).symm

private lemma sumMap_contractSeqProj_comp {m : ℕ} {X : Fin m → Set α}
    (hDisj : Pairwise fun j k ↦ Disjoint (X j) (X k)) (σ : Equiv.Perm (Fin m)) (u : α) :
    Sum.map id σ (contractSeqProj (X ∘ σ) u) = contractSeqProj X u := by
  have hDisjσ : Pairwise fun j k ↦ Disjoint ((X ∘ σ) j) ((X ∘ σ) k) :=
    fun _ _ hne ↦ hDisj (σ.injective.ne hne)
  by_cases hex : ∃ k, u ∈ X (σ k)
  · rcases hex with ⟨k, hk⟩
    rw [contractSeqProj_of_mem hDisjσ hk, Sum.map_inr, contractSeqProj_of_mem hDisj hk]
  · have hnotσ : u ∉ ⋃ k, (X ∘ σ) k := fun hu ↦ hex (mem_iUnion.mp hu)
    have hnot : u ∉ ⋃ k, X k := fun hu ↦ by
      rcases mem_iUnion.mp hu with ⟨j, hj⟩
      exact hex ⟨σ.symm j, by simpa only [comp_apply, σ.apply_symm_apply] using hj⟩
    rw [contractSeqProj_of_notMem_iUnion hnotσ, Sum.map_inl, id_eq,
      contractSeqProj_of_notMem_iUnion hnot]

/-- Canonical isomorphism `(G.contractSeq (X ∘ σ)).Iso (G.contractSeq X)` expressing permutation
invariance of iterated contractions along pairwise disjoint vertex subsets. -/
@[expose] def contractSeqPermIso {G : LabeledDigraph α L} {m : ℕ} {X : Fin m → Set α}
    (hDisj : Pairwise fun j k ↦ Disjoint (X j) (X k)) (σ : Equiv.Perm (Fin m)) :
    (G.contractSeq (X ∘ σ)).Iso (G.contractSeq X) where
  vertexEquiv :=
    { toFun := fun z ↦ ⟨Sum.map id σ z.1, by
        obtain ⟨z₀, hz⟩ := z; rw [vertexSet_contractSeq] at hz ⊢
        rcases hz with ⟨u, ⟨huG, huX⟩, rfl⟩ | ⟨k, rfl⟩
        · refine Or.inl ⟨u, ⟨huG, fun hu ↦ huX ?_⟩, rfl⟩
          rcases mem_iUnion.mp hu with ⟨j, hj⟩
          exact mem_iUnion.mpr ⟨σ.symm j, by simpa only [comp_apply, σ.apply_symm_apply] using hj⟩
        · exact Or.inr ⟨σ k, rfl⟩⟩
      invFun := fun z ↦ ⟨Sum.map id σ.symm z.1, by
        obtain ⟨z₀, hz⟩ := z; rw [vertexSet_contractSeq] at hz ⊢
        rcases hz with ⟨u, ⟨huG, huX⟩, rfl⟩ | ⟨k, rfl⟩
        · refine Or.inl ⟨u, ⟨huG, fun hu ↦ huX ?_⟩, rfl⟩
          rcases mem_iUnion.mp hu with ⟨j, hj⟩; exact mem_iUnion.mpr ⟨σ j, hj⟩
        · exact Or.inr ⟨σ.symm k, rfl⟩⟩
      left_inv := fun z ↦ by
        rcases z with ⟨u | k, _⟩
        · rfl
        · exact Subtype.ext (congrArg Sum.inr (σ.symm_apply_apply k))
      right_inv := fun z ↦ by
        rcases z with ⟨u | k, _⟩
        · rfl
        · exact Subtype.ext (congrArg Sum.inr (σ.apply_symm_apply k)) }
  hasArc_iff {z₁ z₂ l} := by
    have hDisjσ : Pairwise fun j k ↦ Disjoint ((X ∘ σ) j) ((X ∘ σ) k) :=
      fun _ _ hne ↦ hDisj (σ.injective.ne hne)
    have hinj : Injective (Sum.map (id : α → α) σ) := (Equiv.sumCongr (.refl α) σ).injective
    rw [hasArc_contractSeq hDisjσ, hasArc_contractSeq hDisj]
    refine exists_congr fun u ↦ exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
    dsimp only [Equiv.coe_fn_mk]
    rw [← sumMap_contractSeqProj_comp hDisj σ u, ← sumMap_contractSeqProj_comp hDisj σ v,
      hinj.eq_iff, hinj.eq_iff]
    exact and_congr_left fun _ ↦
      ⟨fun h k ↦ by simpa only [comp_apply, σ.apply_symm_apply] using h (σ.symm k),
        fun h k ↦ h (σ k)⟩

@[simp, grind =] theorem val_vertexEquiv_contractSeqPermIso_inl {G : LabeledDigraph α L} {m : ℕ}
    {X : Fin m → Set α} (hDisj : Pairwise fun j k ↦ Disjoint (X j) (X k))
    (σ : Equiv.Perm (Fin m)) {u : α} (hu : Sum.inl u ∈ (G.contractSeq (X ∘ σ)).vertexSet) :
    ((G.contractSeqPermIso hDisj σ).vertexEquiv ⟨Sum.inl u, hu⟩ : α ⊕ Fin m) = Sum.inl u := rfl

@[simp, grind =] theorem val_vertexEquiv_contractSeqPermIso_inr {G : LabeledDigraph α L} {m : ℕ}
    {X : Fin m → Set α} (hDisj : Pairwise fun j k ↦ Disjoint (X j) (X k))
    (σ : Equiv.Perm (Fin m)) {k : Fin m} (hk : Sum.inr k ∈ (G.contractSeq (X ∘ σ)).vertexSet) :
    ((G.contractSeqPermIso hDisj σ).vertexEquiv ⟨Sum.inr k, hk⟩ : α ⊕ Fin m) = Sum.inr (σ k) := rfl

private lemma labelSet_contractSeqAux_subset (G : LabeledDigraph α L) {m : ℕ}
    (X : Fin m → Set α) (k : ℕ) (hk : k ≤ m) :
    (contractSeqAux G X k hk).labelSet ⊆ G.labelSet := by
  induction k with
  | zero => rw [contractSeqAux_zero, labelSet_mapVertices]
  | succ k ih => exact (labelSet_contractInto_subset _ _ _).trans (ih (Nat.le_of_succ_le hk))

/-- Active labels of the iterated contraction `G.contractSeq X` form a subset of `G.labelSet`. -/
theorem labelSet_contractSeq_subset (G : LabeledDigraph α L) {m : ℕ} (X : Fin m → Set α) :
    (G.contractSeq X).labelSet ⊆ G.labelSet := labelSet_contractSeqAux_subset G X m le_rfl

private lemma isFinite_contractSeqAux {G : LabeledDigraph α L} (hG : G.IsFinite) {m : ℕ}
    (X : Fin m → Set α) (k : ℕ) (hk : k ≤ m) :
    (contractSeqAux G X k hk).IsFinite := by
  induction k with
  | zero => exact hG.mapVertices Sum.inl
  | succ k ih => exact (ih (Nat.le_of_succ_le hk)).contractInto _ _

/-- Iterated step-by-step contraction unconditionally preserves finiteness of `G`. -/
theorem IsFinite.contractSeq {G : LabeledDigraph α L} (hG : G.IsFinite) {m : ℕ}
    (X : Fin m → Set α) : (G.contractSeq X).IsFinite := isFinite_contractSeqAux hG X m le_rfl

/-- Every iterated contraction along pairwise disjoint subsets covering `G.vertexSet` is
unconditionally loopless, even if `G` itself contains self-loops or directed cycles. -/
theorem isLoopless_contractSeq_of_subset_iUnion {G : LabeledDigraph α L} {m : ℕ}
    {X : Fin m → Set α} (hDisj : Pairwise fun j k ↦ Disjoint (X j) (X k))
    (hCov : G.vertexSet ⊆ ⋃ k, X k) :
    (G.contractSeq X).IsLoopless := by
  rw [isLoopless_def]; intro z l ha
  rcases (hasArc_contractSeq hDisj z z l).mp ha with ⟨u, v, haG, hno, hpu, hpv⟩
  rcases mem_iUnion.mp (hCov (G.tail_mem_of_hasArc haG)) with ⟨j₁, hu⟩
  rcases mem_iUnion.mp (hCov (G.head_mem_of_hasArc haG)) with ⟨j₂, hv⟩
  rw [contractSeqProj_of_mem hDisj hu] at hpu; rw [contractSeqProj_of_mem hDisj hv] at hpv
  exact hno j₁ ⟨hu, Sum.inr.inj (hpu.trans hpv.symm) ▸ hv⟩

/-- Corollary of `isLoopless_contractSeq_of_subset_iUnion` when `(⋃ k, X k) = G.vertexSet`. -/
theorem isLoopless_contractSeq_of_iUnion_eq {G : LabeledDigraph α L} {m : ℕ}
    {X : Fin m → Set α} (hDisj : Pairwise fun j k ↦ Disjoint (X j) (X k))
    (hCov : (⋃ k, X k) = G.vertexSet) :
    (G.contractSeq X).IsLoopless :=
  isLoopless_contractSeq_of_subset_iUnion hDisj hCov.symm.subset
end SequentialContraction

/-! ### Sharpness witnesses for covering looplessness and acyclicity -/

section Sharpness
/-- Without the covering hypothesis `G.vertexSet ⊆ ⋃ k, X k`, `G.contractSeq X` need not be
loopless: on `Fin 2`, an uncontracted self-loop at `0` outside `X 0 = {1}` survives. -/
theorem contractSeq_not_isLoopless_without_cover :
    let G : LabeledDigraph (Fin 2) Unit := singleArc 0 0 () ⊔ singleArc 0 1 ()
    let X : Fin 1 → Set (Fin 2) := fun _ ↦ {1}
    G.IsFinite ∧ (∀ k, X k ⊆ G.vertexSet) ∧ (Pairwise fun j k ↦ Disjoint (X j) (X k)) ∧
      ¬ (G.vertexSet ⊆ ⋃ k, X k) ∧ ¬ (G.contractSeq X).IsLoopless := by
  intro G X
  have hDisj : Pairwise fun j k ↦ Disjoint (X j) (X k) :=
    fun j k hne ↦ absurd (Subsingleton.elim j k) hne
  have h0not : (0 : Fin 2) ∉ ⋃ k, X k := by
    simp only [X, mem_iUnion, mem_singleton_iff, Fin.zero_ne_one, exists_false, not_false_eq_true]
  refine ⟨isFinite_of_finite G, fun _ _ hx ↦ Or.inr (Or.inr hx), hDisj,
    fun hcov ↦ h0not (hcov (Or.inl (Or.inl rfl))), fun hloop ↦ ?_⟩
  have ha : (G.contractSeq X).HasArc (Sum.inl 0) (Sum.inl 0) () :=
    (hasArc_contractSeq hDisj _ _ ()).mpr ⟨0, 0, Or.inl ⟨rfl, rfl, rfl⟩,
      fun k ⟨h, _⟩ ↦ h0not (mem_iUnion.mpr ⟨k, h⟩),
      contractSeqProj_of_notMem_iUnion h0not, contractSeqProj_of_notMem_iUnion h0not⟩
  exact (isLoopless_def _).mp hloop (Sum.inl 0) () ha

/-- Even when `G` is finite and acyclic and `X` is a pairwise-disjoint cover of `G.vertexSet`,
`G.contractSeq X` is loopless yet need not remain acyclic: contracting `X 0 = {0, 2}` and
`X 1 = {1}` on the directed path `0 → 1 → 2` on `Fin 3` forms a directed `2`-cycle. -/
private theorem contractSeq_loopless_not_isAcyclic_witness :
    let G : LabeledDigraph (Fin 3) Unit := singleArc 0 1 () ⊔ singleArc 1 2 ()
    let X : Fin 2 → Set (Fin 3) := Fin.cases {0, 2} (fun _ ↦ {1})
    (Pairwise fun j k ↦ Disjoint (X j) (X k)) ∧ (⋃ k, X k) = G.vertexSet ∧
      G.IsFinite ∧ G.IsAcyclic ∧ (G.contractSeq X).IsLoopless ∧ ¬ (G.contractSeq X).IsAcyclic := by
  intro G X
  have h01 : Disjoint (X 0) (X 1) := by
    rw [Set.disjoint_iff]
    rintro u ⟨rfl | h2, h1⟩
    · exact absurd (mem_singleton_iff.mp h1) (by decide)
    · exact absurd ((mem_singleton_iff.mp h2).symm.trans (mem_singleton_iff.mp h1)) (by decide)
  have hDisj : Pairwise fun j k ↦ Disjoint (X j) (X k) := fun j k hne ↦
    match j, k with
    | ⟨0, _⟩, ⟨0, _⟩ => absurd rfl hne | ⟨0, _⟩, ⟨1, _⟩ => h01
    | ⟨1, _⟩, ⟨0, _⟩ => h01.symm | ⟨1, _⟩, ⟨1, _⟩ => absurd rfl hne
  have hCov : (⋃ k, X k) = G.vertexSet := by
    ext u
    simp only [G, vertexSet_sup, vertexSet_singleArc, mem_iUnion, Fin.exists_fin_two, X,
      Fin.cases_zero, mem_union, mem_insert_iff, mem_singleton_iff]
    match u with
    | ⟨0, _⟩ => exact ⟨fun _ ↦ Or.inl (Or.inl rfl), fun _ ↦ Or.inl (Or.inl rfl)⟩
    | ⟨1, _⟩ => exact ⟨fun _ ↦ Or.inl (Or.inr rfl), fun _ ↦ Or.inr rfl⟩
    | ⟨2, _⟩ => exact ⟨fun _ ↦ Or.inr (Or.inr rfl), fun _ ↦ Or.inl (Or.inr rfl)⟩
  have hAcyc : G.IsAcyclic := by
    refine isAcyclic_of_strict_pot ⟨Fin.val, fun u v _ ha ↦ ?_⟩
    simp only [G, hasArc_sup, hasArc_singleArc] at ha
    rcases ha with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> decide
  have hNotAcyc : ¬ (G.contractSeq X).IsAcyclic := fun hacyc ↦
    have ha01 := (hasArc_contractSeq_inr_iff (G := G) hDisj 0 1 ()).mpr
      ⟨by decide, 0, Or.inl rfl, 1, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    have ha10 := (hasArc_contractSeq_inr_iff (G := G) hDisj 1 0 ()).mpr
      ⟨by decide, 1, rfl, 2, Or.inr rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩
    (isAcyclic_def _).mp hacyc (Sum.inr 0) (.tail (.single ha01.adj) ha10.adj)
  exact ⟨hDisj, hCov, isFinite_of_finite G, hAcyc,
    isLoopless_contractSeq_of_iUnion_eq hDisj hCov, hNotAcyc⟩
end Sharpness

end PaperLib.Digraph.LabeledDigraph
