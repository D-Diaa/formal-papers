module

public import PaperLib.Combinatorics.OrderedGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Data.Set.Card

import Mathlib.Data.Finset.Sort

/-!
# Ordered Girth Ramsey Theory and Forests of Copies

This module develops the framework for ordered induced graph embeddings, forests of copies, and
edge-Ramsey systems on `SimpleGraph`, establishes base cases and hypothesis-sharpness witnesses
(including the 10-vertex non-heredity counterexample of five triangles inside a forest of eight
triangles) in standard Lean axioms, formalizes the Reiher–Rödl **Ordered Girth Ramsey Property**
`SimpleGraph.OrderedGirthRamsey` as a canonical `Prop` predicate, and proves its edge-covered and
arbitrary-finite-linear-order consequences under standard Lean axioms.

## Main declarations

- **Ordered induced embeddings and copies**: `SimpleGraph.OrderedEmbedding`,
  `OrderedEmbedding.{toOrderedCopy,mk',ofStrictMono,id,comp,induce,mapOrderIso,mapOrderIsoSymm}`,
  `OrderedEmbedding.{toSubgraph,toSubgraph_isInduced,isoToSubgraphCoe,eq_of_range_eq}`,
  `OrderedEmbedding.toSubgraph_injective`, `SimpleGraph.IsOrderedInducedCopy`,
  `SimpleGraph.orderedInducedCopies`,
  `SimpleGraph.isOrderedInducedCopy_iff_exists_orderedEmbedding`,
  `SimpleGraph.orderedInducedCopies_comap_orderIso`.
- **Forests of copies**: `SimpleGraph.IsForestOfCopiesOrdering`, `SimpleGraph.IsForestOfCopies`,
  `IsForestOfCopies.finite`, `SimpleGraph.isForestOfCopies_empty`,
  `SimpleGraph.isForestOfCopies_singleton`,
  `SimpleGraph.isForestOfCopies_pair_of_subsingleton_inter`,
  `SimpleGraph.isForestOfCopies_pair_of_shared_edge`,
  `IsForestOfCopies.comap_ofLE`, `IsForestOfCopies.map_ofLE`.
- **Edge-Ramsey systems of subgraphs**: `SimpleGraph.IsSystemEdgeRamsey`,
  `IsSystemEdgeRamsey.mono`, `IsSystemEdgeRamsey.nonempty`, `IsSystemEdgeRamsey.egirth_le`,
  `SimpleGraph.egirth_le_of_isSystemEdgeRamsey`.
- **Base cases and sharpness witnesses (standard Lean axioms)**:
  `SimpleGraph.exists_ordered_girth_ramsey_one_color`,
  `SimpleGraph.exists_ordered_girth_ramsey_bot`,
  `SimpleGraph.not_isSystemEdgeRamsey_zero_of_eq_bot`,
  `SimpleGraph.not_exists_ordered_girth_ramsey_edgeCovered_zero`,
  `SimpleGraph.exists_subset_not_isForestOfCopies_of_isForestOfCopies`.
- **Ordered Girth Ramsey Property and corollaries**:
  `SimpleGraph.OrderedGirthRamsey`, `SimpleGraph.orderedGirthRamsey_def`,
  `SimpleGraph.orderedGirthRamsey_iff`, `SimpleGraph.OrderedGirthRamsey.edgeCovered`,
  `SimpleGraph.OrderedGirthRamsey.of_finite`.
-/

@[expose] public section

namespace SimpleGraph

universe u

/-! ### 1. Ordered induced embeddings and ordered induced copies -/

section OrderedEmbedding

variable {W V X : Type*} [Preorder W] [Preorder V] [Preorder X]
  {F : SimpleGraph W} {G : SimpleGraph V} {H : SimpleGraph X}

/-- An order-preserving induced graph embedding of an ordered simple graph `F` into an ordered
simple graph `G`: a graph embedding `F ↪g G` whose underlying vertex map is strictly monotone. -/
structure OrderedEmbedding (F : SimpleGraph W) (G : SimpleGraph V) extends F ↪g G where
  /-- The underlying vertex map is strictly monotone. -/
  strictMono' : StrictMono toRelEmbedding

namespace OrderedEmbedding

/-- Coerce an `OrderedEmbedding F G` to its underlying vertex map `W → V`. -/
instance : FunLike (OrderedEmbedding F G) W V where
  coe f := DFunLike.coe f.toRelEmbedding
  coe_injective | ⟨_, _⟩, ⟨_, _⟩, h => by congr; exact DFunLike.coe_injective h

/-- Two ordered induced embeddings are equal iff they agree on every vertex. -/
@[ext] theorem ext {f g : OrderedEmbedding F G} (h : ∀ a, f a = g a) : f = g := DFunLike.ext _ _ h

theorem coe_toRelEmbedding (f : OrderedEmbedding F G) : ⇑f.toRelEmbedding = f := rfl

@[simp] theorem toRelEmbedding_apply (f : OrderedEmbedding F G) (a : W) :
    f.toRelEmbedding a = f a := rfl

theorem toHom_apply (f : OrderedEmbedding F G) (a : W) : f.toRelEmbedding.toRelHom a = f a := rfl

@[simp] theorem coe_mk (f : F ↪g G) (hf : StrictMono f) : ⇑(OrderedEmbedding.mk f hf) = f := rfl

/-- The underlying vertex map of an ordered induced embedding is strictly monotone. -/
theorem strictMono (f : OrderedEmbedding F G) : StrictMono f := f.strictMono'

/-- The underlying vertex map of an ordered induced embedding is injective. -/
theorem injective (f : OrderedEmbedding F G) : Function.Injective f := f.toRelEmbedding.injective

/-- An ordered induced embedding both preserves and reflects adjacency. -/
@[simp, grind =] theorem map_adj_iff (f : OrderedEmbedding F G) {u v : W} :
    G.Adj (f u) (f v) ↔ F.Adj u v := f.toRelEmbedding.map_rel_iff

/-- An ordered induced embedding preserves adjacency. -/
theorem map_adj (f : OrderedEmbedding F G) {u v : W} (h : F.Adj u v) : G.Adj (f u) (f v) :=
  f.map_adj_iff.mpr h

/-- An ordered induced embedding preserves strict order between vertices. -/
theorem map_lt (f : OrderedEmbedding F G) {u v : W} (h : u < v) : f u < f v := f.strictMono h

/-- Forget the induced-subgraph reflection property to view an `OrderedEmbedding` as an
`OrderedCopy`. -/
def toOrderedCopy (f : OrderedEmbedding F G) : OrderedCopy F G where
  toCopy := Embedding.toCopy f.toRelEmbedding
  strictMono' := f.strictMono

@[simp] theorem toOrderedCopy_apply (f : OrderedEmbedding F G) (a : W) :
    f.toOrderedCopy a = f a := rfl

/-- Construct an ordered induced embedding from a strictly monotone, injective map that preserves
and reflects adjacency. -/
def mk' (f : W → V) (hmono : StrictMono f) (hadj : ∀ {u v}, G.Adj (f u) (f v) ↔ F.Adj u v)
    (hinj : Function.Injective f) : OrderedEmbedding F G where
  toFun := f
  inj' := hinj
  map_rel_iff' := hadj
  strictMono' := hmono

@[simp] theorem mk'_apply (f : W → V) (hmono : StrictMono f)
    (hadj : ∀ {u v}, G.Adj (f u) (f v) ↔ F.Adj u v) (hinj : Function.Injective f) (a : W) :
    mk' f hmono hadj hinj a = f a := rfl

/-- The identity ordered induced embedding from an ordered simple graph to itself. -/
@[refl] def id (G : SimpleGraph V) : OrderedEmbedding G G where
  toRelEmbedding := Embedding.refl
  strictMono' := strictMono_id

@[simp] theorem id_apply (G : SimpleGraph V) (a : V) : id G a = a := rfl

/-- Composition of ordered induced embeddings. -/
def comp (g : OrderedEmbedding G H) (f : OrderedEmbedding F G) : OrderedEmbedding F H where
  toRelEmbedding := Embedding.comp g.toRelEmbedding f.toRelEmbedding
  strictMono' := g.strictMono.comp f.strictMono

@[simp] theorem comp_apply (g : OrderedEmbedding G H) (f : OrderedEmbedding F G) (a : W) :
    g.comp f a = g (f a) := rfl

/-- The canonical ordered induced embedding from an induced subgraph into the ambient graph. -/
def induce (G : SimpleGraph V) (s : Set V) : OrderedEmbedding (G.induce s) G where
  toRelEmbedding := Embedding.induce s
  strictMono' := fun _ _ h ↦ h

@[simp] theorem induce_apply (G : SimpleGraph V) (s : Set V) (a : s) : induce G s a = a.1 := rfl

/-- The canonical ordered induced embedding from `G` to `G.map e.toEquiv` induced by an order
isomorphism `e`. -/
def mapOrderIso {V' : Type*} [Preorder V'] (G : SimpleGraph V) (e : V ≃o V') :
    OrderedEmbedding G (G.map e.toEquiv) where
  toRelEmbedding := (Iso.map e.toEquiv G).toEmbedding
  strictMono' := e.strictMono

@[simp] theorem mapOrderIso_apply {V' : Type*} [Preorder V'] (G : SimpleGraph V) (e : V ≃o V')
    (a : V) : mapOrderIso G e a = e a := rfl

/-- The inverse ordered induced embedding from `G.map e.toEquiv` back to `G` induced by an order
isomorphism `e`. -/
def mapOrderIsoSymm {V' : Type*} [Preorder V'] (G : SimpleGraph V) (e : V ≃o V') :
    OrderedEmbedding (G.map e.toEquiv) G where
  toRelEmbedding := (Iso.map e.toEquiv G).symm.toEmbedding
  strictMono' := e.symm.strictMono

@[simp] theorem mapOrderIsoSymm_apply {V' : Type*} [Preorder V'] (G : SimpleGraph V) (e : V ≃o V')
    (a : V') : mapOrderIsoSymm G e a = e.symm a := rfl

/-- The image of an ordered induced embedding `f : OrderedEmbedding F G` as an induced subgraph of
`G` on `Set.range f`. -/
def toSubgraph (f : OrderedEmbedding F G) : G.Subgraph := (⊤ : G.Subgraph).induce (Set.range f)

/-- Definitional expansion of `OrderedEmbedding.toSubgraph`. -/
theorem toSubgraph_def (f : OrderedEmbedding F G) :
    f.toSubgraph = (⊤ : G.Subgraph).induce (Set.range f) := rfl

@[simp, grind =] theorem toSubgraph_verts (f : OrderedEmbedding F G) :
    f.toSubgraph.verts = Set.range f := rfl

@[grind =] theorem mem_toSubgraph_verts (f : OrderedEmbedding F G) {v : V} :
    v ∈ f.toSubgraph.verts ↔ v ∈ Set.range f := Iff.rfl

@[simp, grind =] theorem toSubgraph_adj (f : OrderedEmbedding F G) {u v : V} :
    f.toSubgraph.Adj u v ↔ u ∈ Set.range f ∧ v ∈ Set.range f ∧ G.Adj u v := Iff.rfl

/-- Adjacency in `f.toSubgraph` between image vertices coincides with adjacency in `F`. -/
@[grind =] theorem toSubgraph_adj_apply (f : OrderedEmbedding F G) {a b : W} :
    f.toSubgraph.Adj (f a) (f b) ↔ F.Adj a b := by simp [toSubgraph_adj, f.map_adj_iff]

/-- The image subgraph `f.toSubgraph` of an ordered induced embedding is an induced subgraph. -/
theorem toSubgraph_isInduced (f : OrderedEmbedding F G) : f.toSubgraph.IsInduced :=
  fun _ hu _ hv hadj ↦ ⟨hu, hv, hadj⟩

/-- The canonical graph isomorphism between `F` and `f.toSubgraph.coe`. -/
noncomputable def isoToSubgraphCoe (f : OrderedEmbedding F G) : F ≃g f.toSubgraph.coe where
  toEquiv := Equiv.ofInjective f f.injective
  map_rel_iff' := fun {_ _} ↦ f.toSubgraph_adj_apply

theorem isoToSubgraphCoe_apply (f : OrderedEmbedding F G) (a : W) :
    (f.isoToSubgraphCoe a : V) = f a := rfl

end OrderedEmbedding

end OrderedEmbedding

section OrderedEmbeddingLinear

variable {W V : Type*} [LinearOrder W] [Preorder V] {F : SimpleGraph W} {G : SimpleGraph V}

/-- Construct an ordered induced embedding from a strictly monotone map out of a linearly ordered
vertex type that preserves and reflects adjacency (injectivity follows from strict monotonicity). -/
def OrderedEmbedding.ofStrictMono (f : W → V) (hmono : StrictMono f)
    (hadj : ∀ {u v}, G.Adj (f u) (f v) ↔ F.Adj u v) : OrderedEmbedding F G :=
  OrderedEmbedding.mk' f hmono hadj hmono.injective

@[simp]
theorem OrderedEmbedding.ofStrictMono_apply (f : W → V) (hmono : StrictMono f)
    (hadj : ∀ {u v}, G.Adj (f u) (f v) ↔ F.Adj u v) (a : W) :
    OrderedEmbedding.ofStrictMono f hmono hadj a = f a := rfl

/-- On a finite linearly ordered domain, an ordered induced embedding is uniquely determined by
its vertex image. -/
theorem OrderedEmbedding.eq_of_range_eq [Finite W] {f g : OrderedEmbedding F G}
    (h : Set.range f = Set.range g) : f = g := by
  have hfun : (f : W → V) = g := f.strictMono.eq_of_range_eq g.strictMono h
  exact OrderedEmbedding.ext fun w ↦ congrFun hfun w

/-- On a finite linearly ordered domain, the map `f ↦ f.toSubgraph` is injective on ordered induced
embeddings. -/
theorem OrderedEmbedding.toSubgraph_injective [Finite W] :
    Function.Injective (OrderedEmbedding.toSubgraph (F := F) (G := G)) := fun _ _ h ↦
  OrderedEmbedding.eq_of_range_eq (congrArg Subgraph.verts h)

end OrderedEmbeddingLinear

section OrderedInducedCopies

variable {W V : Type*} [Preorder W] [Preorder V] {F : SimpleGraph W} {H : SimpleGraph V}

/-- A subgraph `K` of an ordered simple graph `H` is an *ordered induced copy* of an ordered simple
graph `F` if `K` is an induced subgraph of `H` and admits a graph isomorphism `F ≃g K.coe` whose
underlying vertex map into `V` is strictly monotone. -/
def IsOrderedInducedCopy (F : SimpleGraph W) (H : SimpleGraph V) (K : H.Subgraph) : Prop :=
  K.IsInduced ∧ ∃ e : F ≃g K.coe, StrictMono (fun w ↦ (e w : V))

/-- Definitional expansion of `SimpleGraph.IsOrderedInducedCopy`. -/
theorem isOrderedInducedCopy_def (F : SimpleGraph W) (H : SimpleGraph V) (K : H.Subgraph) :
    IsOrderedInducedCopy F H K =
      (K.IsInduced ∧ ∃ e : F ≃g K.coe, StrictMono (fun w ↦ (e w : V))) := rfl

/-- The set of all ordered induced copies of `F` in `H`. -/
def orderedInducedCopies (H : SimpleGraph V) (F : SimpleGraph W) : Set H.Subgraph :=
  { K | IsOrderedInducedCopy F H K }

/-- Definitional expansion of `SimpleGraph.orderedInducedCopies`. -/
theorem orderedInducedCopies_def (H : SimpleGraph V) (F : SimpleGraph W) :
    H.orderedInducedCopies F = { K | IsOrderedInducedCopy F H K } := rfl

@[simp, grind =]
theorem mem_orderedInducedCopies {K : H.Subgraph} :
    K ∈ H.orderedInducedCopies F ↔ IsOrderedInducedCopy F H K := Iff.rfl

/-- The image subgraph `f.toSubgraph` of any ordered induced embedding is an ordered induced
copy. -/
theorem OrderedEmbedding.isOrderedInducedCopy_toSubgraph (f : OrderedEmbedding F H) :
    IsOrderedInducedCopy F H f.toSubgraph :=
  ⟨f.toSubgraph_isInduced, f.isoToSubgraphCoe, f.strictMono⟩

/-- A subgraph `K` of `H` is an ordered induced copy of `F` if and only if `K = f.toSubgraph` for
some ordered induced embedding `f : OrderedEmbedding F H`. -/
theorem isOrderedInducedCopy_iff_exists_orderedEmbedding {K : H.Subgraph} :
    IsOrderedInducedCopy F H K ↔ ∃ f : OrderedEmbedding F H, K = f.toSubgraph := by
  refine ⟨fun ⟨hInd, e, hmono⟩ ↦ ?_, fun ⟨f, hf⟩ ↦ hf ▸ f.isOrderedInducedCopy_toSubgraph⟩
  let f : OrderedEmbedding F H :=
    OrderedEmbedding.mk' (fun w ↦ (e w : V)) hmono
      (fun {a b} ↦ (hInd.adj (a := e a) (b := e b)).symm.trans e.map_rel_iff)
      (Subtype.val_injective.comp e.injective)
  have hverts : K.verts = Set.range f := by
    ext v
    refine ⟨fun hv ↦ ⟨e.symm ⟨v, hv⟩, by
      change ((e (e.symm ⟨v, hv⟩) : K.verts) : V) = v; simp⟩, fun ⟨w, hw⟩ ↦ hw ▸ (e w).2⟩
  refine ⟨f, ?_⟩
  rw [OrderedEmbedding.toSubgraph_def, ← hverts, hInd.induce_top_verts]

/-- Every ordered simple graph `H` is an ordered induced copy of itself via `⊤ : H.Subgraph`. -/
theorem isOrderedInducedCopy_top_self (H : SimpleGraph V) : IsOrderedInducedCopy H H ⊤ :=
  ⟨Subgraph.IsInduced.top, Subgraph.topIso.symm, strictMono_id⟩

/-- An ordered induced copy of `F` in `H` witnesses ordered containment `F ⊑ₒ H`. -/
theorem IsOrderedInducedCopy.isOrderedContained {K : H.Subgraph}
    (h : IsOrderedInducedCopy F H K) : F ⊑ₒ H :=
  let ⟨f, _⟩ := isOrderedInducedCopy_iff_exists_orderedEmbedding.mp h; ⟨f.toOrderedCopy⟩

/-- An ordered induced copy of `F` in `H` witnesses unordered containment `F ⊑ H`. -/
theorem IsOrderedInducedCopy.isContained {K : H.Subgraph} (h : IsOrderedInducedCopy F H K) :
    F ⊑ H := h.isOrderedContained.isContained

/-- The extended girth of `H` is at most the extended girth of any graph `F` admitting an ordered
induced copy in `H`. -/
theorem IsOrderedInducedCopy.egirth_le {K : H.Subgraph} (h : IsOrderedInducedCopy F H K) :
    H.egirth ≤ F.egirth := h.isContained.egirth_le

/-- Transporting the pattern graph `F` backward along an order isomorphism preserves ordered
induced copies. -/
theorem isOrderedInducedCopy_comap_orderIso_iff {W' : Type*} [Preorder W'] (e : W' ≃o W)
    {K : H.Subgraph} : IsOrderedInducedCopy (F.comap e) H K ↔ IsOrderedInducedCopy F H K :=
  let iso : F.comap e ≃g F := { toEquiv := e.toEquiv, map_rel_iff' := Iff.rfl }
  ⟨fun ⟨hInd, φ, hmono⟩ ↦ ⟨hInd, iso.symm.trans φ, fun _ _ hab ↦ hmono (e.symm.strictMono hab)⟩,
   fun ⟨hInd, φ, hmono⟩ ↦ ⟨hInd, iso.trans φ, fun _ _ hab ↦ hmono (e.strictMono hab)⟩⟩

/-- The set of ordered induced copies of `F.comap e` in `H` equals `H.orderedInducedCopies F` for
any order isomorphism `e : W' ≃o W`. -/
theorem orderedInducedCopies_comap_orderIso {W' : Type*} [Preorder W'] (e : W' ≃o W) :
    H.orderedInducedCopies (F.comap e) = H.orderedInducedCopies F :=
  Set.ext fun _ ↦ isOrderedInducedCopy_comap_orderIso_iff e

end OrderedInducedCopies

/-! ### 2. Forests of copies -/

section ForestOfCopies

variable {V : Type*} {H : SimpleGraph V}

/-- An ordering `F : Fin m → H.Subgraph` is a *forest-of-copies ordering* if for every positive
index `j : Fin m`, the intersection of `(F j).verts` with the union of all earlier vertex sets
`⋃ i < j, (F i).verts` is either a subsingleton (empty or a single vertex) or a two-element set
`{u, v}` forming an edge of both `F j` and some earlier subgraph `F i` (`i < j`). -/
def IsForestOfCopiesOrdering {m : ℕ} (F : Fin m → H.Subgraph) : Prop :=
  ∀ j : Fin m, 0 < j.val →
    let S : Set V := (F j).verts ∩ ⋃ i : {i : Fin m // i < j}, (F i.1).verts
    S.Subsingleton ∨
      ∃ u v : V, S = {u, v} ∧ (F j).Adj u v ∧ ∃ i : Fin m, i < j ∧ (F i).Adj u v

/-- Definitional expansion of `SimpleGraph.IsForestOfCopiesOrdering`. -/
theorem isForestOfCopiesOrdering_def {m : ℕ} (F : Fin m → H.Subgraph) :
    IsForestOfCopiesOrdering F =
      (∀ j : Fin m, 0 < j.val →
        let S : Set V := (F j).verts ∩ ⋃ i : {i : Fin m // i < j}, (F i.1).verts
        S.Subsingleton ∨
          ∃ u v : V, S = {u, v} ∧ (F j).Adj u v ∧ ∃ i : Fin m, i < j ∧ (F i).Adj u v) := rfl

/-- A set `𝒩` of subgraphs of `H` is a *forest of copies* if it admits a finite enumeration
`e : Fin m ≃ 𝒩` satisfying `SimpleGraph.IsForestOfCopiesOrdering`. -/
def IsForestOfCopies (𝒩 : Set H.Subgraph) : Prop :=
  ∃ (m : ℕ) (e : Fin m ≃ 𝒩), IsForestOfCopiesOrdering (fun i ↦ (e i).1)

/-- Definitional expansion of `SimpleGraph.IsForestOfCopies`. -/
theorem isForestOfCopies_def (𝒩 : Set H.Subgraph) :
    IsForestOfCopies 𝒩 =
      (∃ (m : ℕ) (e : Fin m ≃ 𝒩), IsForestOfCopiesOrdering (fun i ↦ (e i).1)) := rfl

/-- Every forest of copies is finite. -/
theorem IsForestOfCopies.finite {𝒩 : Set H.Subgraph} (h : IsForestOfCopies 𝒩) : 𝒩.Finite := by
  rcases h with ⟨m, e, _⟩
  exact Set.finite_coe_iff.mp (Finite.of_equiv (Fin m) e)

/-- The empty family of subgraphs is a forest of copies. -/
@[simp]
theorem isForestOfCopies_empty : IsForestOfCopies (∅ : Set H.Subgraph) :=
  ⟨0, Equiv.equivOfIsEmpty (Fin 0) (∅ : Set H.Subgraph), fun j ↦ Fin.elim0 j⟩

/-- Every singleton family of subgraphs is a forest of copies. -/
@[simp]
theorem isForestOfCopies_singleton (K : H.Subgraph) : IsForestOfCopies ({K} : Set H.Subgraph) := by
  let e : Fin 1 ≃ ({K} : Set H.Subgraph) :=
    { toFun := fun _ ↦ ⟨K, Set.mem_singleton K⟩
      invFun := fun _ ↦ 0
      left_inv := fun i ↦ Subsingleton.elim _ _
      right_inv := fun x ↦ Subtype.ext x.2.symm }
  exact ⟨1, e, fun j hj ↦ False.elim (by omega)⟩

private lemma pair_forest_equiv {K₁ K₂ : H.Subgraph} (hne : K₁ ≠ K₂) :
    ∃ e : Fin 2 ≃ ({K₁, K₂} : Set H.Subgraph), (e 0).1 = K₁ ∧ (e 1).1 = K₂ := by
  let f : Fin 2 → ({K₁, K₂} : Set H.Subgraph) :=
    fun | 0 => ⟨K₁, Set.mem_insert K₁ {K₂}⟩
        | 1 => ⟨K₂, Set.mem_insert_of_mem K₁ (Set.mem_singleton K₂)⟩
  refine ⟨Equiv.ofBijective f ⟨fun i j hij ↦ ?_, fun ⟨K, hK⟩ ↦ ?_⟩, rfl, rfl⟩
  · fin_cases i <;> fin_cases j
    exacts [rfl, False.elim (hne (congrArg Subtype.val hij)),
      False.elim (hne (congrArg Subtype.val hij).symm), rfl]
  · rcases hK with rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]

private lemma pair_inter_eq {K₁ K₂ : H.Subgraph} {e : Fin 2 ≃ ({K₁, K₂} : Set H.Subgraph)}
    (h0 : (e 0).1 = K₁) (h1 : (e 1).1 = K₂) :
    (e 1).1.verts ∩ ⋃ i : {i : Fin 2 // i < 1}, (e i.1).1.verts = K₁.verts ∩ K₂.verts := by
  ext v
  simp only [Set.mem_inter_iff, Set.mem_iUnion, Subtype.exists, h1]
  refine ⟨fun ⟨hv2, i, hi, hvi⟩ ↦ ?_, fun ⟨hv1, hv2⟩ ↦ ⟨hv2, 0, by decide, h0.symm ▸ hv1⟩⟩
  have hi0 : i = 0 := Fin.ext (by omega)
  subst hi0; exact ⟨h0 ▸ hvi, hv2⟩

/-- Two subgraphs whose vertex sets intersect in at most one vertex form a forest of copies. -/
theorem isForestOfCopies_pair_of_subsingleton_inter {K₁ K₂ : H.Subgraph}
    (h : (K₁.verts ∩ K₂.verts).Subsingleton) : IsForestOfCopies ({K₁, K₂} : Set H.Subgraph) := by
  by_cases heq : K₁ = K₂
  · subst heq; simp
  · obtain ⟨e, h0, h1⟩ := pair_forest_equiv heq
    refine ⟨2, e, fun j hj ↦ ?_⟩
    have hj1 : j = 1 := Fin.ext (by omega); subst hj1
    left; rwa [pair_inter_eq h0 h1]

/-- Two subgraphs whose vertex intersection is a common edge `{u, v}` form a forest of copies. -/
theorem isForestOfCopies_pair_of_shared_edge {K₁ K₂ : H.Subgraph} {u v : V}
    (hinter : K₁.verts ∩ K₂.verts = {u, v}) (h₁ : K₁.Adj u v) (h₂ : K₂.Adj u v) :
    IsForestOfCopies ({K₁, K₂} : Set H.Subgraph) := by
  by_cases heq : K₁ = K₂
  · subst heq; simp
  · obtain ⟨e, h0, h1⟩ := pair_forest_equiv heq
    refine ⟨2, e, fun j hj ↦ ?_⟩
    have hj1 : j = 1 := Fin.ext (by omega); subst hj1
    right
    refine ⟨u, v, (pair_inter_eq h0 h1).trans hinter, ?_, 0, by decide, ?_⟩
    · dsimp only; rw [h1]; exact h₂
    · dsimp only; rw [h0]; exact h₁

private lemma comap_ofLE_adj_iff {H' H : SimpleGraph V} (hle : H' ≤ H) {K : H.Subgraph}
    (hsub : K.edgeSet ⊆ H'.edgeSet) {u v : V} :
    (K.comap (Hom.ofLE hle)).Adj u v ↔ K.Adj u v := by
  simp only [Subgraph.comap_adj, Hom.ofLE_apply, and_iff_right_iff_imp]
  exact fun huv ↦ H'.mem_edgeSet.mp (hsub (Subgraph.mem_edgeSet.mpr huv))

private lemma map_ofLE_comap_ofLE {H' H : SimpleGraph V} (hle : H' ≤ H) {K : H.Subgraph}
    (hsub : K.edgeSet ⊆ H'.edgeSet) : (K.comap (Hom.ofLE hle)).map (Hom.ofLE hle) = K := by
  refine Subgraph.ext (by simp) (funext₂ fun u v ↦ propext ?_)
  simp only [Subgraph.map_adj, Relation.Map, Hom.ofLE_apply, exists_eq_right_right,
    exists_eq_right, comap_ofLE_adj_iff hle hsub]

private lemma comap_ofLE_map_ofLE {H' H : SimpleGraph V} (hle : H' ≤ H) (K' : H'.Subgraph) :
    (K'.map (Hom.ofLE hle)).comap (Hom.ofLE hle) = K' := by
  refine Subgraph.ext (by simp) (funext₂ fun u v ↦ propext ?_)
  simp only [Subgraph.comap_adj, Subgraph.map_adj, Relation.Map, Hom.ofLE_apply,
    exists_eq_right_right, exists_eq_right, and_iff_right_iff_imp]
  exact fun h ↦ K'.adj_sub h

private lemma map_ofLE_injective {H' H : SimpleGraph V} (hle : H' ≤ H) :
    Function.Injective (Subgraph.map (Hom.ofLE hle)) := fun K₁ K₂ h ↦ by
  rw [← comap_ofLE_map_ofLE hle K₁, ← comap_ofLE_map_ofLE hle K₂, h]

/-- Pushing a forest of copies forward along a spanning inclusion `H' ≤ H` yields a forest of
copies in `H`. -/
theorem IsForestOfCopies.map_ofLE {H' H : SimpleGraph V} (hle : H' ≤ H) {𝒩' : Set H'.Subgraph}
    (h𝒩' : IsForestOfCopies 𝒩') : IsForestOfCopies (Subgraph.map (Hom.ofLE hle) '' 𝒩') := by
  rcases h𝒩' with ⟨m, e, hord⟩
  let φ : 𝒩' ≃ (Subgraph.map (Hom.ofLE hle) '' 𝒩') :=
    Equiv.Set.image _ 𝒩' (map_ofLE_injective hle)
  refine ⟨m, e.trans φ, fun j hj ↦ ?_⟩
  have hverts : ∀ i : Fin m, ((e.trans φ) i).1.verts = (e i).1.verts := fun i ↦ by
    change Hom.ofLE hle '' (e i).1.verts = (e i).1.verts; simp
  have hadj : ∀ (i : Fin m) (u v : V), ((e.trans φ) i).1.Adj u v ↔ (e i).1.Adj u v :=
    fun i u v ↦ by
      change Relation.Map (e i).1.Adj (Hom.ofLE hle) (Hom.ofLE hle) u v ↔ (e i).1.Adj u v
      simp [Relation.Map]
  simpa only [hverts, hadj] using hord j hj

/-- Pulling a forest of copies backward along a spanning inclusion `H' ≤ H` yields a forest of
copies in `H'` whenever every subgraph in the family has all its edges in `H'`. -/
theorem IsForestOfCopies.comap_ofLE {H' H : SimpleGraph V} (hle : H' ≤ H) {𝒩 : Set H.Subgraph}
    (h𝒩 : IsForestOfCopies 𝒩) (hsub : ∀ K ∈ 𝒩, K.edgeSet ⊆ H'.edgeSet) :
    IsForestOfCopies (Subgraph.comap (Hom.ofLE hle) '' 𝒩) := by
  rcases h𝒩 with ⟨m, e, hord⟩
  have hinjOn : Set.InjOn (Subgraph.comap (Hom.ofLE hle)) 𝒩 := fun K₁ h₁ K₂ h₂ hEq ↦ by
    rw [← map_ofLE_comap_ofLE hle (hsub K₁ h₁), ← map_ofLE_comap_ofLE hle (hsub K₂ h₂), hEq]
  let φ : 𝒩 ≃ (Subgraph.comap (Hom.ofLE hle) '' 𝒩) := Equiv.Set.imageOfInjOn _ 𝒩 hinjOn
  refine ⟨m, e.trans φ, fun j hj ↦ ?_⟩
  have hverts : ∀ i : Fin m, ((e.trans φ) i).1.verts = (e i).1.verts := fun _ ↦ rfl
  have hadj : ∀ (i : Fin m) (u v : V), ((e.trans φ) i).1.Adj u v ↔ (e i).1.Adj u v :=
    fun i _ _ ↦ comap_ofLE_adj_iff hle (hsub (e i).1 (e i).2)
  simpa only [hverts, hadj] using hord j hj

end ForestOfCopies

/-! ### 3. Edge-Ramsey systems of subgraphs -/

section SystemEdgeRamsey

variable {V : Type*} {H : SimpleGraph V}

/-- A system `ℋ` of subgraphs of `H` is *`r`-edge-Ramsey* if every `r`-coloring of the edges of
`H` makes some subgraph `K ∈ ℋ` monochromatic. -/
def IsSystemEdgeRamsey (H : SimpleGraph V) (ℋ : Set H.Subgraph) (r : ℕ) : Prop :=
  ∀ c : H.edgeSet → Fin r, ∃ K ∈ ℋ, ∃ q : Fin r, ∀ e : H.edgeSet, e.1 ∈ K.edgeSet → c e = q

/-- Definitional expansion of `SimpleGraph.IsSystemEdgeRamsey`. -/
theorem isSystemEdgeRamsey_def (H : SimpleGraph V) (ℋ : Set H.Subgraph) (r : ℕ) :
    H.IsSystemEdgeRamsey ℋ r =
      (∀ c : H.edgeSet → Fin r, ∃ K ∈ ℋ, ∃ q : Fin r,
        ∀ e : H.edgeSet, e.1 ∈ K.edgeSet → c e = q) := rfl

/-- Characterization of `SimpleGraph.IsSystemEdgeRamsey` via monochromatic subgraphs in `ℋ`. -/
@[simp, grind =] theorem isSystemEdgeRamsey_iff {ℋ : Set H.Subgraph} {r : ℕ} :
    H.IsSystemEdgeRamsey ℋ r ↔
      ∀ c : H.edgeSet → Fin r, ∃ K ∈ ℋ, ∃ q : Fin r,
        ∀ e : H.edgeSet, e.1 ∈ K.edgeSet → c e = q := Iff.rfl

/-- Enlarging a system of subgraphs preserves the `r`-edge-Ramsey property. -/
theorem IsSystemEdgeRamsey.mono {ℋ ℋ' : Set H.Subgraph} {r : ℕ}
    (hR : H.IsSystemEdgeRamsey ℋ r) (hsub : ℋ ⊆ ℋ') : H.IsSystemEdgeRamsey ℋ' r := fun c ↦
  let ⟨K, hK, q, hq⟩ := hR c; ⟨K, hsub hK, q, hq⟩

/-- Every `r`-edge-Ramsey system with `r ≥ 1` is nonempty. -/
theorem IsSystemEdgeRamsey.nonempty {ℋ : Set H.Subgraph} {r : ℕ} (hr : 1 ≤ r)
    (hR : H.IsSystemEdgeRamsey ℋ r) : ℋ.Nonempty :=
  let ⟨K, hK, _, _⟩ := hR (fun _ ↦ ⟨0, hr⟩); ⟨K, hK⟩

/-- Extended-girth obstruction for edge-Ramsey systems: if `r ≥ 1`, `H.IsSystemEdgeRamsey ℋ r`,
and every subgraph in `ℋ` contains a copy of `F`, then `H.egirth ≤ F.egirth`. -/
theorem IsSystemEdgeRamsey.egirth_le {W : Type*} {ℋ : Set H.Subgraph} {F : SimpleGraph W}
    {r : ℕ} (hr : 1 ≤ r) (hR : H.IsSystemEdgeRamsey ℋ r) (hcopy : ∀ K ∈ ℋ, F ⊑ K.coe) :
    H.egirth ≤ F.egirth :=
  let ⟨K, hK⟩ := hR.nonempty hr; ((hcopy K hK).trans ⟨K.coeCopy⟩).egirth_le

/-- Sharpness of the girth bound for ordered induced copy systems: whenever `r ≥ 1` and
`ℋ ⊆ H.orderedInducedCopies F` is `r`-edge-Ramsey, `H.egirth ≤ F.egirth`. -/
theorem egirth_le_of_isSystemEdgeRamsey {W : Type*} [Preorder V] [Preorder W]
    {ℋ : Set H.Subgraph} {F : SimpleGraph W} {r : ℕ} (hr : 1 ≤ r)
    (hR : H.IsSystemEdgeRamsey ℋ r) (hsub : ℋ ⊆ H.orderedInducedCopies F) :
    H.egirth ≤ F.egirth :=
  let ⟨_, hK⟩ := hR.nonempty hr; (hsub hK).egirth_le

end SystemEdgeRamsey

/-! ### 4. Base cases and sharpness witnesses (Lean with standard axioms) -/

section BaseCasesAndSharpness

/-- Base case (Lean with standard axioms): the ordered girth Ramsey conclusion holds for `r = 1`
color and every finite ordered graph `F` on `Fin k`, witnessed by `H = F` and `ℋ = {⊤}`. -/
theorem exists_ordered_girth_ramsey_one_color {k : ℕ} (F : SimpleGraph (Fin k)) (n : ℕ) :
    ∃ (N : ℕ) (H : SimpleGraph (Fin N)) (ℋ : Set H.Subgraph),
      ℋ ⊆ H.orderedInducedCopies F ∧
      H.IsSystemEdgeRamsey ℋ 1 ∧
      ∀ 𝒩 : Set H.Subgraph, 𝒩 ⊆ ℋ → 2 ≤ 𝒩.ncard → 𝒩.ncard ≤ n →
        ∃ 𝒳 : Set H.Subgraph, 𝒳 ⊆ ℋ ∧ 𝒳.ncard ≤ 𝒩.ncard - 2 ∧
          IsForestOfCopies (𝒩 ∪ 𝒳) := by
  refine ⟨k, F, {⊤}, ?_, ?_, ?_⟩
  · intro K hK
    rw [Set.mem_singleton_iff.mp hK]
    exact isOrderedInducedCopy_top_self F
  · intro c
    exact ⟨⊤, Set.mem_singleton ⊤, 0, fun e _ ↦ Subsingleton.elim (c e) 0⟩
  · intro 𝒩 h𝒩 h2 _
    have hle : 𝒩.ncard ≤ ({⊤} : Set F.Subgraph).ncard := Set.ncard_le_ncard h𝒩
    rw [Set.ncard_singleton] at hle
    omega

/-- Base case (Lean with standard axioms): the ordered girth Ramsey conclusion holds for the
edgeless ordered graph `F = ⊥` on `Fin k` and every `r ≥ 1`, witnessed by `H = ⊥` and `ℋ = {⊤}`. -/
theorem exists_ordered_girth_ramsey_bot (k : ℕ) {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    ∃ (N : ℕ) (H : SimpleGraph (Fin N)) (ℋ : Set H.Subgraph),
      ℋ ⊆ H.orderedInducedCopies (⊥ : SimpleGraph (Fin k)) ∧
      H.IsSystemEdgeRamsey ℋ r ∧
      ∀ 𝒩 : Set H.Subgraph, 𝒩 ⊆ ℋ → 2 ≤ 𝒩.ncard → 𝒩.ncard ≤ n →
        ∃ 𝒳 : Set H.Subgraph, 𝒳 ⊆ ℋ ∧ 𝒳.ncard ≤ 𝒩.ncard - 2 ∧
          IsForestOfCopies (𝒩 ∪ 𝒳) := by
  refine ⟨k, ⊥, {⊤}, ?_, ?_, ?_⟩
  · intro K hK
    rw [Set.mem_singleton_iff.mp hK]
    exact isOrderedInducedCopy_top_self (⊥ : SimpleGraph (Fin k))
  · intro c
    refine ⟨⊤, Set.mem_singleton ⊤, ⟨0, hr⟩, fun e _ ↦ ?_⟩
    exact False.elim (by simpa using e.2)
  · intro 𝒩 h𝒩 h2 _
    have hle : 𝒩.ncard ≤ ({⊤} : Set (⊥ : SimpleGraph (Fin k)).Subgraph).ncard :=
      Set.ncard_le_ncard h𝒩
    rw [Set.ncard_singleton] at hle
    omega

/-- Sharpness of `1 ≤ r`: no system of subgraphs of an edgeless graph `H = ⊥` is `0`-edge-Ramsey.
-/
theorem not_isSystemEdgeRamsey_zero_of_eq_bot {V : Type*} {H : SimpleGraph V}
    (hH : H = ⊥) (ℋ : Set H.Subgraph) : ¬ H.IsSystemEdgeRamsey ℋ 0 := by
  subst hH
  intro hR
  have h0 : (⊥ : SimpleGraph V).edgeSet → Fin 0 := fun e ↦
    False.elim (by simpa using e.2)
  rcases hR h0 with ⟨_, _, q, _⟩
  exact Fin.elim0 q

/-- Sharpness of `1 ≤ r` in the edge-covered ordered girth Ramsey theorem: for `F = ⊥` and `r = 0`,
no host graph `H` admits an edge-covering `0`-edge-Ramsey system of ordered induced copies of `⊥`.
-/
theorem not_exists_ordered_girth_ramsey_edgeCovered_zero (k : ℕ) :
    ¬ ∃ (N : ℕ) (H : SimpleGraph (Fin N)) (ℋ : Set H.Subgraph),
        ℋ ⊆ H.orderedInducedCopies (⊥ : SimpleGraph (Fin k)) ∧
        H.edgeSet = ⋃ K ∈ ℋ, K.edgeSet ∧
        H.IsSystemEdgeRamsey ℋ 0 := by
  rintro ⟨N, H, ℋ, hsub, hcov, hR⟩
  have hH_bot : H = ⊥ := by
    rw [← edgeSet_eq_empty, hcov]
    ext e
    simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
    intro K hK he
    rcases isOrderedInducedCopy_iff_exists_orderedEmbedding.mp (hsub hK) with ⟨f, rfl⟩
    induction e using Sym2.ind with
    | _ u v =>
      rcases Subgraph.mem_edgeSet.mp he with ⟨⟨a, rfl⟩, ⟨b, rfl⟩, huv⟩
      exact f.map_adj_iff.mp huv
  exact not_isSystemEdgeRamsey_zero_of_eq_bot hH_bot ℋ hR

private def pentagonEarEdges : Finset (Sym2 (Fin 10)) :=
  {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 0), s(0, 2), s(0, 3), s(4, 5),
   s(0, 5), s(0, 6), s(1, 6), s(1, 7), s(2, 7), s(2, 8), s(3, 8), s(3, 9), s(4, 9)}

private def pentagonEarGraph : SimpleGraph (Fin 10) :=
  SimpleGraph.fromEdgeSet (pentagonEarEdges : Set (Sym2 (Fin 10)))

private lemma pentagonEarGraph_adj_iff (u v : Fin 10) :
    pentagonEarGraph.Adj u v ↔ s(u, v) ∈ pentagonEarEdges ∧ u ≠ v := by
  simp [pentagonEarGraph, SimpleGraph.fromEdgeSet_adj]

private def pentagonEarTriple : Fin 8 → Fin 10 × Fin 10 × Fin 10
  | 0 => (0, 1, 2)
  | 1 => (0, 2, 3)
  | 2 => (0, 3, 4)
  | 3 => (0, 1, 6)
  | 4 => (1, 2, 7)
  | 5 => (2, 3, 8)
  | 6 => (3, 4, 9)
  | 7 => (0, 4, 5)

private def pentagonEarVerts (i : Fin 8) : Finset (Fin 10) :=
  let t := pentagonEarTriple i
  {t.1, t.2.1, t.2.2}

private def pentagonEarFamily (i : Fin 8) : pentagonEarGraph.Subgraph :=
  (⊤ : pentagonEarGraph.Subgraph).induce (pentagonEarVerts i : Set (Fin 10))

private lemma mem_pentagonEarFamily_verts (i : Fin 8) (x : Fin 10) :
    x ∈ (pentagonEarFamily i).verts ↔ x ∈ pentagonEarVerts i := Iff.rfl

private lemma pentagonEarFamily_adj_of_mem {i : Fin 8} {u v : Fin 10}
    (hu : u ∈ pentagonEarVerts i) (hv : v ∈ pentagonEarVerts i)
    (huv : pentagonEarGraph.Adj u v) : (pentagonEarFamily i).Adj u v :=
  ⟨hu, hv, huv⟩

private lemma pentagonEarFamily_isOrderedInducedCopy (k : Fin 8) :
    IsOrderedInducedCopy (⊤ : SimpleGraph (Fin 3)) pentagonEarGraph (pentagonEarFamily k) := by
  have hok : ∀ i : Fin 8,
      let t := pentagonEarTriple i
      t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ s(t.1, t.2.1) ∈ pentagonEarEdges ∧
      s(t.2.1, t.2.2) ∈ pentagonEarEdges ∧ s(t.1, t.2.2) ∈ pentagonEarEdges := by decide
  obtain ⟨hab, hbc, h1, h2, h3⟩ := hok k
  set a := (pentagonEarTriple k).1; set b := (pentagonEarTriple k).2.1
  set c := (pentagonEarTriple k).2.2
  have e1 : pentagonEarGraph.Adj a b := (pentagonEarGraph_adj_iff a b).mpr ⟨h1, ne_of_lt hab⟩
  have e2 : pentagonEarGraph.Adj b c := (pentagonEarGraph_adj_iff b c).mpr ⟨h2, ne_of_lt hbc⟩
  have e3 : pentagonEarGraph.Adj a c :=
    (pentagonEarGraph_adj_iff a c).mpr ⟨h3, ne_of_lt (hab.trans hbc)⟩
  let g : Fin 3 → Fin 10 := fun | 0 => a | 1 => b | 2 => c
  have hmono : StrictMono g := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    exacts [False.elim (lt_irrefl _ hij), hab, hab.trans hbc, False.elim (absurd hij (by decide)),
      False.elim (lt_irrefl _ hij), hbc, False.elim (absurd hij (by decide)),
      False.elim (absurd hij (by decide)), False.elim (lt_irrefl _ hij)]
  have hadj : ∀ {i j : Fin 3}, pentagonEarGraph.Adj (g i) (g j) ↔
      (⊤ : SimpleGraph (Fin 3)).Adj i j := fun {i j} ↦ by
    fin_cases i <;> fin_cases j <;> simp [g, e1, e2, e3, e1.symm, e2.symm, e3.symm]
  let f : OrderedEmbedding (⊤ : SimpleGraph (Fin 3)) pentagonEarGraph :=
    OrderedEmbedding.ofStrictMono g hmono hadj
  refine isOrderedInducedCopy_iff_exists_orderedEmbedding.mpr ⟨f, ?_⟩
  have hrange : Set.range f = (pentagonEarVerts k : Set (Fin 10)) := by
    ext x
    simp only [Set.mem_range, Finset.mem_coe, pentagonEarVerts, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [f, g, a, b, c] at hi <;> tauto, ?_⟩
    rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  rw [OrderedEmbedding.toSubgraph_def, hrange]; rfl

private lemma pentagonEarFamily_inj : Function.Injective pentagonEarFamily := fun i j hij ↦ by
  have heq : pentagonEarVerts i = pentagonEarVerts j := Finset.ext fun x ↦ by
    rw [← mem_pentagonEarFamily_verts, ← mem_pentagonEarFamily_verts, hij]
  exact (by decide : ∀ p q : Fin 8, pentagonEarVerts p = pentagonEarVerts q → p = q) i j heq

private lemma pentagonEarFamily_ordering : IsForestOfCopiesOrdering pentagonEarFamily := by
  let parent : Fin 8 → Fin 8 × Fin 10 × Fin 10
    | 0 => (0, 0, 1)
    | 1 => (0, 0, 2)
    | 2 => (1, 0, 3)
    | 3 => (0, 0, 1)
    | 4 => (0, 1, 2)
    | 5 => (1, 2, 3)
    | 6 => (2, 3, 4)
    | 7 => (2, 0, 4)
  have hdec : ∀ j : Fin 8, 0 < j.val →
      let p := parent j
      p.1 < j ∧ p.2.1 ∈ pentagonEarVerts j ∧ p.2.2 ∈ pentagonEarVerts j ∧
      p.2.1 ∈ pentagonEarVerts p.1 ∧ p.2.2 ∈ pentagonEarVerts p.1 ∧
      s(p.2.1, p.2.2) ∈ pentagonEarEdges ∧ p.2.1 ≠ p.2.2 ∧
      ∀ x : Fin 10, x ∈ pentagonEarVerts j →
        ∀ i : Fin 8, i < j → x ∈ pentagonEarVerts i → x = p.2.1 ∨ x = p.2.2 := by decide
  intro j hj
  obtain ⟨hi₀, huj, hvj, hui, hvi, hedge, hne, hsub⟩ := hdec j hj
  set i₀ := (parent j).1
  set u := (parent j).2.1
  set v := (parent j).2.2
  have huv : pentagonEarGraph.Adj u v := (pentagonEarGraph_adj_iff u v).mpr ⟨hedge, hne⟩
  refine Or.inr ⟨u, v, ?_, pentagonEarFamily_adj_of_mem huj hvj huv, i₀, hi₀,
    pentagonEarFamily_adj_of_mem hui hvi huv⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iUnion, Subtype.exists, mem_pentagonEarFamily_verts,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hxj, i, hij, hxi⟩ ↦ hsub x hxj i hij hxi, ?_⟩
  rintro (rfl | rfl)
  · exact ⟨huj, i₀, hi₀, hui⟩
  · exact ⟨hvj, i₀, hi₀, hvi⟩

private lemma pentagonEar_last_obstruction {m : ℕ} {𝒩 : Set pentagonEarGraph.Subgraph}
    (e : Fin m ≃ 𝒩) (hord : IsForestOfCopiesOrdering (fun i ↦ (e i).1))
    {j : Fin m} (hj : 0 < j.val) (hj_max : ∀ i : Fin m, i ≠ j → i < j)
    {k : Fin 8} (hk_mem : (e j).1 = pentagonEarFamily k)
    {a b : Fin 10} (hab : a ≠ b) (ha_k : a ∈ pentagonEarVerts k) (hb_k : b ∈ pentagonEarVerts k)
    {k₁ k₂ : Fin 8} (hk₁_mem : pentagonEarFamily k₁ ∈ 𝒩) (hk₁_ne : k₁ ≠ k)
    (ha₁ : a ∈ pentagonEarVerts k₁) (hk₂_mem : pentagonEarFamily k₂ ∈ 𝒩) (hk₂_ne : k₂ ≠ k)
    (hb₂ : b ∈ pentagonEarVerts k₂)
    (hother : ∀ K ∈ 𝒩, ∃ k' : Fin 8, K = pentagonEarFamily k' ∧
      (k' ≠ k → ∀ x ∈ pentagonEarVerts k, x ∈ pentagonEarVerts k' → x = a ∨ x = b) ∧
      (k' ≠ k → ¬ (a ∈ pentagonEarVerts k' ∧ b ∈ pentagonEarVerts k'))) : False := by
  have hidx : ∀ (k₀ : Fin 8) (hk₀ : pentagonEarFamily k₀ ∈ 𝒩), k₀ ≠ k →
      ∃ i : Fin m, i < j ∧ (e i).1 = pentagonEarFamily k₀ := fun k₀ hk₀ hk₀_ne ↦ by
    let i : Fin m := e.symm ⟨pentagonEarFamily k₀, hk₀⟩
    have hei : (e i).1 = pentagonEarFamily k₀ :=
      congrArg Subtype.val (e.apply_symm_apply ⟨pentagonEarFamily k₀, hk₀⟩)
    exact ⟨i, hj_max i fun h ↦ hk₀_ne (pentagonEarFamily_inj (by rw [← hei, h, hk_mem])), hei⟩
  have hS : (e j).1.verts ∩ ⋃ i : {i : Fin m // i < j}, (e i.1).1.verts = {a, b} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Subtype.exists, hk_mem,
      mem_pentagonEarFamily_verts, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hxk, i, hi, hxi⟩ ↦ ?_, ?_⟩
    · rcases hother (e i).1 (e i).2 with ⟨k', hk', hsub, _⟩
      have hne : k' ≠ k := fun h ↦ ne_of_lt hi (e.injective (Subtype.ext (by rw [hk', hk_mem, h])))
      rw [hk', mem_pentagonEarFamily_verts] at hxi
      exact hsub hne x hxk hxi
    · rintro (rfl | rfl)
      · rcases hidx k₁ hk₁_mem hk₁_ne with ⟨i, hij, hei⟩
        exact ⟨ha_k, i, hij, by rw [hei, mem_pentagonEarFamily_verts]; exact ha₁⟩
      · rcases hidx k₂ hk₂_mem hk₂_ne with ⟨i, hij, hei⟩
        exact ⟨hb_k, i, hij, by rw [hei, mem_pentagonEarFamily_verts]; exact hb₂⟩
  rcases hord j hj with hsub | ⟨u, v, huv, _, i, hi, hadj⟩
  · rw [hS] at hsub
    exact hab (hsub (by simp) (by simp))
  · rw [hS] at huv
    have ha_mem : a ∈ ({u, v} : Set (Fin 10)) := huv ▸ Set.mem_insert a {b}
    have hb_mem : b ∈ ({u, v} : Set (Fin 10)) := huv ▸ Set.mem_insert_of_mem a (Set.mem_singleton b)
    rcases hother (e i).1 (e i).2 with ⟨k', hk', _, hab_excl⟩
    have hne : k' ≠ k := fun h ↦ ne_of_lt hi (e.injective (Subtype.ext (by rw [hk', hk_mem, h])))
    have hu_v : u ∈ pentagonEarVerts k' := by
      rw [← mem_pentagonEarFamily_verts, ← hk']; exact (e i).1.edge_vert hadj
    have hv_v : v ∈ pentagonEarVerts k' := by
      rw [← mem_pentagonEarFamily_verts, ← hk']; exact (e i).1.edge_vert hadj.symm
    have ha_v : a ∈ pentagonEarVerts k' := by rcases ha_mem with rfl | rfl; exacts [hu_v, hv_v]
    have hb_v : b ∈ pentagonEarVerts k' := by rcases hb_mem with rfl | rfl; exacts [hu_v, hv_v]
    exact hab_excl hne ⟨ha_v, hb_v⟩

/-- **Non-heredity of forests of copies**: there exist a 10-vertex simple graph `H`, a forest of
eight ordered induced triangles (`K₃`) in `H`, and a 5-triangle subset `𝒩 ⊆ ℱ` that is not a
forest of copies. This demonstrates why the auxiliary subset `𝒳` in
`SimpleGraph.OrderedGirthRamsey` cannot in general be taken empty. -/
theorem exists_subset_not_isForestOfCopies_of_isForestOfCopies :
    ∃ (H : SimpleGraph (Fin 10)) (ℱ 𝒩 : Set H.Subgraph),
      ℱ ⊆ H.orderedInducedCopies (⊤ : SimpleGraph (Fin 3)) ∧
      ℱ.ncard = 8 ∧ 𝒩.ncard = 5 ∧
      IsForestOfCopies ℱ ∧ 𝒩 ⊆ ℱ ∧ ¬ IsForestOfCopies 𝒩 := by
  let ℱ : Set pentagonEarGraph.Subgraph := Set.range pentagonEarFamily
  let 𝒩 : Set pentagonEarGraph.Subgraph :=
    {K | ∃ k : Fin 8, 3 ≤ k.val ∧ K = pentagonEarFamily k}
  refine ⟨pentagonEarGraph, ℱ, 𝒩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact pentagonEarFamily_isOrderedInducedCopy k
  · rw [Set.ncard_range_of_injective pentagonEarFamily_inj, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  · let S : Finset (Fin 8) := Finset.univ.filter fun k : Fin 8 ↦ 3 ≤ k.val
    have h𝒩_eq : 𝒩 = pentagonEarFamily '' (S : Set (Fin 8)) := by
      ext K
      simp only [𝒩, S, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨k, hk, hK⟩ ↦ ⟨k, hk, hK.symm⟩, fun ⟨k, hk, hK⟩ ↦ ⟨k, hk, hK.symm⟩⟩
    rw [h𝒩_eq, Set.ncard_image_of_injective _ pentagonEarFamily_inj, Set.ncard_coe_finset]
    decide
  · exact ⟨8, Equiv.ofInjective pentagonEarFamily pentagonEarFamily_inj,
      pentagonEarFamily_ordering⟩
  · rintro _ ⟨k, _, rfl⟩
    exact ⟨k, rfl⟩
  · rintro ⟨m, e, hord⟩
    have hm2 : 2 ≤ m := by
      have h3 : pentagonEarFamily 3 ∈ 𝒩 := ⟨3, by decide, rfl⟩
      have h4 : pentagonEarFamily 4 ∈ 𝒩 := ⟨4, by decide, rfl⟩
      have hne34 : pentagonEarFamily 3 ≠ pentagonEarFamily 4 :=
        fun h ↦ by have := pentagonEarFamily_inj h; omega
      have hne_idx : e.symm ⟨pentagonEarFamily 3, h3⟩ ≠ e.symm ⟨pentagonEarFamily 4, h4⟩ :=
        fun h ↦ hne34 (congrArg Subtype.val (e.symm.injective h))
      by_contra hlt
      have : Subsingleton (Fin m) := ⟨fun a b ↦ Fin.ext (by omega)⟩
      exact hne_idx (Subsingleton.elim _ _)
    let j : Fin m := ⟨m - 1, by omega⟩
    have hj : 0 < j.val := by dsimp [j]; omega
    have hj_max : ∀ i : Fin m, i ≠ j → i < j := fun i hi ↦ by
      rw [Fin.lt_def]; dsimp [j]
      have hne_val : i.val ≠ m - 1 := fun h ↦ hi (Fin.ext h)
      omega
    rcases (e j).2 with ⟨k, hk3, hkj⟩
    let earData : Fin 8 → Fin 10 × Fin 10 × Fin 8 × Fin 8
      | 3 => (0, 1, 7, 4)
      | 4 => (1, 2, 3, 5)
      | 5 => (2, 3, 4, 6)
      | 6 => (3, 4, 5, 7)
      | 7 => (0, 4, 3, 6)
      | _ => (0, 1, 3, 4)
    have hcheck : ∀ k : Fin 8, 3 ≤ k.val →
        let d := earData k
        d.1 ≠ d.2.1 ∧ d.1 ∈ pentagonEarVerts k ∧ d.2.1 ∈ pentagonEarVerts k ∧
        3 ≤ d.2.2.1.val ∧ d.2.2.1 ≠ k ∧ d.1 ∈ pentagonEarVerts d.2.2.1 ∧
        3 ≤ d.2.2.2.val ∧ d.2.2.2 ≠ k ∧ d.2.1 ∈ pentagonEarVerts d.2.2.2 ∧
        ∀ k' : Fin 8, 3 ≤ k'.val → k' ≠ k →
          (∀ x : Fin 10, x ∈ pentagonEarVerts k → x ∈ pentagonEarVerts k' →
            x = d.1 ∨ x = d.2.1) ∧
          ¬ (d.1 ∈ pentagonEarVerts k' ∧ d.2.1 ∈ pentagonEarVerts k') := by decide
    obtain ⟨hab, hak, hbk, hk₁3, hk₁ne, ha₁, hk₂3, hk₂ne, hb₂, hall⟩ := hcheck k hk3
    exact pentagonEar_last_obstruction e hord hj hj_max hkj hab hak hbk
      ⟨_, hk₁3, rfl⟩ hk₁ne ha₁ ⟨_, hk₂3, rfl⟩ hk₂ne hb₂
      (fun K hK ↦ by
        rcases hK with ⟨k', hk'3, rfl⟩
        exact ⟨k', rfl, fun hne ↦ (hall k' hk'3 hne).1, fun hne ↦ (hall k' hk'3 hne).2⟩)

end BaseCasesAndSharpness

/-! ### 5. Ordered Girth Ramsey Property and Corollaries -/

section OrderedGirthRamseyProperty

/-- **Ordered Girth Ramsey Property** (Reiher–Rödl 2023, *The girth Ramsey theorem*,
Theorem 13.12 and Section 3.5): for every `k : ℕ`, every ordered simple graph `F`
on `Fin k`, every number of colors `r ≥ 1`, and every integer `n : ℕ`, there exist `N : ℕ`, an
ordered simple graph `H` on `Fin N`, and a system `ℋ` of induced ordered copies of `F` in `H` such
that `ℋ` is `r`-edge-Ramsey (`H.IsSystemEdgeRamsey ℋ r`) and every subsystem `𝒩 ⊆ ℋ` with
`2 ≤ 𝒩.ncard ≤ n` extends by a subset `𝒳 ⊆ ℋ` of cardinality `𝒳.ncard ≤ 𝒩.ncard - 2` to a
forest of copies `𝒩 ∪ 𝒳`. -/
def OrderedGirthRamsey : Prop :=
  ∀ {k : ℕ} (F : SimpleGraph (Fin k)) {r : ℕ}, 1 ≤ r → ∀ (n : ℕ),
    ∃ (N : ℕ) (H : SimpleGraph (Fin N)) (ℋ : Set H.Subgraph),
      ℋ ⊆ H.orderedInducedCopies F ∧
      H.IsSystemEdgeRamsey ℋ r ∧
      ∀ 𝒩 : Set H.Subgraph, 𝒩 ⊆ ℋ → 2 ≤ 𝒩.ncard → 𝒩.ncard ≤ n →
        ∃ 𝒳 : Set H.Subgraph, 𝒳 ⊆ ℋ ∧ 𝒳.ncard ≤ 𝒩.ncard - 2 ∧
          IsForestOfCopies (𝒩 ∪ 𝒳)

/-- Definitional expansion of `SimpleGraph.OrderedGirthRamsey`. -/
theorem orderedGirthRamsey_def :
    OrderedGirthRamsey =
      (∀ {k : ℕ} (F : SimpleGraph (Fin k)) {r : ℕ}, 1 ≤ r → ∀ (n : ℕ),
        ∃ (N : ℕ) (H : SimpleGraph (Fin N)) (ℋ : Set H.Subgraph),
          ℋ ⊆ H.orderedInducedCopies F ∧
          H.IsSystemEdgeRamsey ℋ r ∧
          ∀ 𝒩 : Set H.Subgraph, 𝒩 ⊆ ℋ → 2 ≤ 𝒩.ncard → 𝒩.ncard ≤ n →
            ∃ 𝒳 : Set H.Subgraph, 𝒳 ⊆ ℋ ∧ 𝒳.ncard ≤ 𝒩.ncard - 2 ∧
              IsForestOfCopies (𝒩 ∪ 𝒳)) := rfl

/-- Characterization of `SimpleGraph.OrderedGirthRamsey`. -/
theorem orderedGirthRamsey_iff :
    OrderedGirthRamsey ↔
      ∀ {k : ℕ} (F : SimpleGraph (Fin k)) {r : ℕ}, 1 ≤ r → ∀ (n : ℕ),
        ∃ (N : ℕ) (H : SimpleGraph (Fin N)) (ℋ : Set H.Subgraph),
          ℋ ⊆ H.orderedInducedCopies F ∧
          H.IsSystemEdgeRamsey ℋ r ∧
          ∀ 𝒩 : Set H.Subgraph, 𝒩 ⊆ ℋ → 2 ≤ 𝒩.ncard → 𝒩.ncard ≤ n →
            ∃ 𝒳 : Set H.Subgraph, 𝒳 ⊆ ℋ ∧ 𝒳.ncard ≤ 𝒩.ncard - 2 ∧
              IsForestOfCopies (𝒩 ∪ 𝒳) := Iff.rfl

/-- **Edge-covered Ordered Girth Ramsey Property**: under `SimpleGraph.OrderedGirthRamsey`, the host
graph `H` can additionally be chosen so that every edge of `H` belongs to at least one copy in `ℋ`,
i.e. `H.edgeSet = ⋃ K ∈ ℋ, K.edgeSet`. -/
theorem OrderedGirthRamsey.edgeCovered (hGRT : OrderedGirthRamsey)
    {k : ℕ} (F : SimpleGraph (Fin k)) {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    ∃ (N : ℕ) (H : SimpleGraph (Fin N)) (ℋ : Set H.Subgraph),
      ℋ ⊆ H.orderedInducedCopies F ∧
      H.edgeSet = ⋃ K ∈ ℋ, K.edgeSet ∧
      H.IsSystemEdgeRamsey ℋ r ∧
      ∀ 𝒩 : Set H.Subgraph, 𝒩 ⊆ ℋ → 2 ≤ 𝒩.ncard → 𝒩.ncard ≤ n →
        ∃ 𝒳 : Set H.Subgraph, 𝒳 ⊆ ℋ ∧ 𝒳.ncard ≤ 𝒩.ncard - 2 ∧
          IsForestOfCopies (𝒩 ∪ 𝒳) := by
  classical
  obtain ⟨N, H, ℋ, hsub, hR, hfor⟩ := hGRT F hr n
  let E : Set (Sym2 (Fin N)) := ⋃ K ∈ ℋ, K.edgeSet
  let H' : SimpleGraph (Fin N) := SimpleGraph.fromEdgeSet E
  have hE_sub : E ⊆ H.edgeSet := Set.iUnion₂_subset fun K _ ↦ K.edgeSet_subset
  have hE_nodiag : ∀ e ∈ E, ¬ e.IsDiag := fun e he ↦ H.not_isDiag_of_mem_edgeSet (hE_sub he)
  have hH'_edgeSet : H'.edgeSet = E := by
    ext e
    simp only [H', edgeSet_fromEdgeSet, Set.mem_sdiff, and_iff_left_iff_imp]
    exact hE_nodiag e
  have hle : H' ≤ H := by rw [← edgeSet_subset_edgeSet, hH'_edgeSet]; exact hE_sub
  have hK_edge : ∀ K ∈ ℋ, K.edgeSet ⊆ H'.edgeSet := fun K hK ↦
    hH'_edgeSet.symm ▸ Set.subset_biUnion_of_mem hK
  have hcomap_edgeSet : ∀ K ∈ ℋ, (K.comap (Hom.ofLE hle)).edgeSet = K.edgeSet := fun K hK ↦ by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Subgraph.mem_edgeSet, comap_ofLE_adj_iff hle (hK_edge K hK)]
  let ℋ' : Set H'.Subgraph := Subgraph.comap (Hom.ofLE hle) '' ℋ
  refine ⟨N, H', ℋ', ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨K, hK, rfl⟩
    rcases isOrderedInducedCopy_iff_exists_orderedEmbedding.mp (hsub hK) with ⟨f, rfl⟩
    have hf_adj : ∀ {u v : Fin k}, H'.Adj (f u) (f v) ↔ F.Adj u v := fun {u v} ↦
      ⟨fun huv ↦ f.map_adj_iff.mp (hle huv), fun huv ↦
        H'.mem_edgeSet.mp (hK_edge f.toSubgraph hK (Subgraph.mem_edgeSet.mpr
          (f.toSubgraph_adj_apply.mpr huv)))⟩
    let f' : OrderedEmbedding F H' := OrderedEmbedding.ofStrictMono f f.strictMono hf_adj
    have hEq : f.toSubgraph.comap (Hom.ofLE hle) = f'.toSubgraph := by
      refine Subgraph.ext rfl (funext₂ fun u v ↦ propext ?_)
      simp only [comap_ofLE_adj_iff hle (hK_edge f.toSubgraph hK),
        OrderedEmbedding.toSubgraph_adj, f']
      exact ⟨fun ⟨hu, hv, huv⟩ ↦ ⟨hu, hv, H'.mem_edgeSet.mp (hK_edge f.toSubgraph hK
        (Subgraph.mem_edgeSet.mpr ⟨hu, hv, huv⟩))⟩, fun ⟨hu, hv, huv⟩ ↦ ⟨hu, hv, hle huv⟩⟩
    exact isOrderedInducedCopy_iff_exists_orderedEmbedding.mpr ⟨f', hEq⟩
  · rw [hH'_edgeSet]
    ext e
    simp only [E, ℋ', Set.mem_iUnion, Set.mem_image, exists_prop]
    refine ⟨fun ⟨K, hK, he⟩ ↦ ⟨K.comap (Hom.ofLE hle), ⟨K, hK, rfl⟩,
        (hcomap_edgeSet K hK).symm ▸ he⟩,
      fun ⟨K', ⟨K, hK, hEq⟩, he⟩ ↦ ⟨K, hK, hcomap_edgeSet K hK ▸ hEq ▸ he⟩⟩
  · intro c'
    let q₀ : Fin r := ⟨0, hr⟩
    let c : H.edgeSet → Fin r := fun e ↦ if h : e.1 ∈ H'.edgeSet then c' ⟨e.1, h⟩ else q₀
    rcases hR c with ⟨K, hK, q, hq⟩
    refine ⟨K.comap (Hom.ofLE hle), ⟨K, hK, rfl⟩, q, fun e he ↦ ?_⟩
    have hce := hq ⟨e.1, hE_sub (hH'_edgeSet ▸ e.2)⟩ (hcomap_edgeSet K hK ▸ he)
    dsimp [c] at hce; rwa [dite_eq_left e.2] at hce
  · intro 𝒩' h𝒩' h2 hn
    let 𝒩 : Set H.Subgraph := Subgraph.map (Hom.ofLE hle) '' 𝒩'
    have h𝒩_sub : 𝒩 ⊆ ℋ := by
      rintro _ ⟨K', hK', rfl⟩
      rcases h𝒩' hK' with ⟨K, hK, rfl⟩
      rwa [map_ofLE_comap_ofLE hle (hK_edge K hK)]
    have h𝒩_card : 𝒩.ncard = 𝒩'.ncard :=
      Set.ncard_image_of_injective 𝒩' (map_ofLE_injective hle)
    obtain ⟨𝒳, h𝒳_sub, h𝒳_card, hfor'⟩ := hfor 𝒩 h𝒩_sub (h𝒩_card.symm ▸ h2) (h𝒩_card.symm ▸ hn)
    let 𝒳' : Set H'.Subgraph := Subgraph.comap (Hom.ofLE hle) '' 𝒳
    refine ⟨𝒳', Set.image_mono h𝒳_sub, ?_, ?_⟩
    · calc 𝒳'.ncard ≤ 𝒳.ncard := Set.ncard_image_le
        _ ≤ 𝒩.ncard - 2 := h𝒳_card
        _ = 𝒩'.ncard - 2 := by rw [h𝒩_card]
    · have hcomap_𝒩 : Subgraph.comap (Hom.ofLE hle) '' 𝒩 = 𝒩' := by
        ext K'
        simp only [𝒩, Set.mem_image]
        refine ⟨?_, fun hK' ↦ ⟨K'.map (Hom.ofLE hle), ⟨K', hK', rfl⟩, comap_ofLE_map_ofLE hle K'⟩⟩
        rintro ⟨_, ⟨K'', hK'', rfl⟩, rfl⟩
        rwa [comap_ofLE_map_ofLE hle K'']
      rw [show 𝒩' ∪ 𝒳' = Subgraph.comap (Hom.ofLE hle) '' (𝒩 ∪ 𝒳) by
        rw [Set.image_union, hcomap_𝒩]]
      exact hfor'.comap_ofLE hle fun K hK ↦
        hK.elim (fun h ↦ hK_edge K (h𝒩_sub h)) (fun h ↦ hK_edge K (h𝒳_sub h))

/-- **Universe-polymorphic Ordered Girth Ramsey Property**: under `SimpleGraph.OrderedGirthRamsey`,
for any finite linearly ordered vertex type `W` in universe `u`, any simple graph
`F : SimpleGraph W`, any `r ≥ 1`, and any `n : ℕ`, there exist `N : ℕ`, a simple graph
`H : SimpleGraph (Fin N)`, and an edge-covering system `ℋ ⊆ H.orderedInducedCopies F` that is
`r`-edge-Ramsey and satisfies the forest-of-copies extension property up to size `n`. -/
theorem OrderedGirthRamsey.of_finite (hGRT : OrderedGirthRamsey)
    {W : Type u} [Finite W] [LinearOrder W] (F : SimpleGraph W) {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    ∃ (N : ℕ) (H : SimpleGraph (Fin N)) (ℋ : Set H.Subgraph),
      ℋ ⊆ H.orderedInducedCopies F ∧
      H.edgeSet = ⋃ K ∈ ℋ, K.edgeSet ∧
      H.IsSystemEdgeRamsey ℋ r ∧
      ∀ 𝒩 : Set H.Subgraph, 𝒩 ⊆ ℋ → 2 ≤ 𝒩.ncard → 𝒩.ncard ≤ n →
        ∃ 𝒳 : Set H.Subgraph, 𝒳 ⊆ ℋ ∧ 𝒳.ncard ≤ 𝒩.ncard - 2 ∧
          IsForestOfCopies (𝒩 ∪ 𝒳) := by
  have : Fintype W := Fintype.ofFinite W
  let e : Fin (Fintype.card W) ≃o W := Fintype.orderIsoFinOfCardEq W rfl
  obtain ⟨N, H, ℋ, hsub, hcov, hR, hfor⟩ := hGRT.edgeCovered (F.comap e) hr n
  rw [orderedInducedCopies_comap_orderIso e] at hsub
  exact ⟨N, H, ℋ, hsub, hcov, hR, hfor⟩

end OrderedGirthRamseyProperty

end SimpleGraph

