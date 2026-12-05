module

public import PaperLib.Combinatorics.MixedGraph.Defs
public import Mathlib.Combinatorics.SimpleGraph.Copy

/-!
# Mixed-Graph Morphisms, Subgraph Containment, Isomorphisms, and Orientation Forgetting

This module develops the morphism hierarchy, weak subgraph containment preorder, mixed-graph
isomorphisms, finite-carrier instances, and orientation-forgetting characterizations for *mixed
graphs* (`MixedGraph V`) on arbitrary and finite vertex types, building on
`PaperLib.Combinatorics.MixedGraph.Defs` and `Mathlib.Combinatorics.SimpleGraph.Copy`:

1. **Morphisms, subgraph containment, freeness, isomorphisms, and finite carriers**:
   weak homomorphisms (`MixedGraph.IsWeakHom`, `MixedGraph.WeakHom`), injective subgraph embeddings
   (`MixedGraph.Copy`), subgraph containment `F ⊑ₘ G` (`MixedGraph.IsContained`) and `F`-freeness
   (`MixedGraph.Free`), mixed-graph isomorphisms `F ≃ₘ G` (`MixedGraph.Iso`), and finite-carrier
   instances `Finite (MixedGraph V)` and `Fintype (MixedGraph V)` via `MixedGraph.toProdEmbedding`.
2. **Functoriality and deletion / orientation-forgetting equivalence**:
   projection to `SimpleGraph.Copy` on underlying simple graphs
   (`MixedGraph.IsContained.underlying`), chromatic monotonicity
   (`MixedGraph.IsContained.chromaticNumber_le`), undirected containment bridges
   (`MixedGraph.ofSimpleGraph_underlying_isContained`,
   `MixedGraph.ofSimpleGraph_isContained_iff_underlying`,
   `MixedGraph.ofSimpleGraph_isContained_iff`), exact decomposition via induced restriction, edge
   deletion, and orientation forgetting (`MixedGraph.isWeakHom_id_iff_exists_decomposition`,
   `MixedGraph.isContained_iff_exists_iso_induce_delete_forget`), reversal invariance, and
   nontriviality witnesses (`MixedGraph.exists_nontrivial_isContained_and_free`).

## Main declarations

- `Combinatorics.MixedGraph.IsWeakHom`, `Combinatorics.MixedGraph.WeakHom`,
  `Combinatorics.MixedGraph.Copy`, `Combinatorics.MixedGraph.IsContained`,
  `Combinatorics.MixedGraph.Free`, `Combinatorics.MixedGraph.Iso`,
  `Combinatorics.MixedGraph.toProdEmbedding`
- `Combinatorics.MixedGraph.IsContained.underlying`,
  `Combinatorics.MixedGraph.IsContained.chromaticNumber_le`,
  `Combinatorics.MixedGraph.ofSimpleGraph_underlying_isContained`,
  `Combinatorics.MixedGraph.ofSimpleGraph_isContained_iff_underlying`,
  `Combinatorics.MixedGraph.isWeakHom_id_iff_exists_decomposition`,
  `Combinatorics.MixedGraph.isContained_iff_exists_iso_induce_delete_forget`,
  `Combinatorics.MixedGraph.isContained_reverse_iff`,
  `Combinatorics.MixedGraph.free_reverse_iff`,
  `Combinatorics.MixedGraph.exists_nontrivial_isContained_and_free`
-/

@[expose] public section

open Finset Function
open scoped SimpleGraph

namespace Combinatorics.MixedGraph

section WeakHom
variable {U V W : Type*}

/-- A map `f : U → V` is a weak homomorphism from `F` to `G` if it maps every undirected edge of `F`
to an adjacent pair in `G` and every directed arc of `F` to a directed arc of `G` with matching
orientation. -/
def IsWeakHom (F : MixedGraph U) (G : MixedGraph V) (f : U → V) : Prop :=
  (∀ ⦃u u'⦄, F.undir.Adj u u' → G.Adj (f u) (f u')) ∧
    (∀ ⦃u u'⦄, F.dir.Adj u u' → G.dir.Adj (f u) (f u'))

lemma isWeakHom_def (F : MixedGraph U) (G : MixedGraph V) (f : U → V) :
    F.IsWeakHom G f =
      ((∀ ⦃u u'⦄, F.undir.Adj u u' → G.Adj (f u) (f u')) ∧
        (∀ ⦃u u'⦄, F.dir.Adj u u' → G.dir.Adj (f u) (f u'))) := rfl

@[grind =] theorem isWeakHom_iff {F : MixedGraph U} {G : MixedGraph V} {f : U → V} :
    F.IsWeakHom G f ↔
      (∀ ⦃u u'⦄, F.undir.Adj u u' → G.Adj (f u) (f u')) ∧
        (∀ ⦃u u'⦄, F.dir.Adj u u' → G.dir.Adj (f u) (f u')) := .rfl

section IsWeakHomAPI
variable {F : MixedGraph U} {G : MixedGraph V} {H : MixedGraph W} {f : U → V}

/-- A weak homomorphism sends undirected edges of `F` to adjacent pairs in `G`. -/
theorem IsWeakHom.map_undir (hf : F.IsWeakHom G f) {u u' : U} (h : F.undir.Adj u u') :
    G.Adj (f u) (f u') := hf.1 h

/-- A weak homomorphism preserves directed arcs with their orientation. -/
theorem IsWeakHom.map_dir (hf : F.IsWeakHom G f) {u u' : U} (h : F.dir.Adj u u') :
    G.dir.Adj (f u) (f u') := hf.2 h

/-- Every weak homomorphism preserves mixed-graph adjacency `MixedGraph.Adj`. -/
theorem IsWeakHom.map_adj (hf : F.IsWeakHom G f) {u u' : U} (h : F.Adj u u') :
    G.Adj (f u) (f u') := by
  rcases (F.adj_iff u u').mp h with hu | hd | hd'
  exacts [hf.map_undir hu, .of_dir (hf.map_dir hd), .of_dir_symm (hf.map_dir hd')]

/-- A weak homomorphism maps head vertices of `F` to head vertices of `G`. -/
theorem IsWeakHom.map_isHead (hf : F.IsWeakHom G f) {v : U} (hv : F.IsHead v) : G.IsHead (f v) :=
  let ⟨_, huv⟩ := F.isHead_iff.mp hv; .of_dir_adj (hf.map_dir huv)

/-- A weak homomorphism maps tail vertices of `F` to tail vertices of `G`. -/
theorem IsWeakHom.map_isTail (hf : F.IsWeakHom G f) {u : U} (hu : F.IsTail u) : G.IsTail (f u) :=
  let ⟨_, huw⟩ := F.isTail_iff.mp hu; .of_dir_adj (hf.map_dir huw)

/-- Weak homomorphisms are closed under composition of vertex maps. -/
theorem IsWeakHom.comp {g : V → W} (hg : G.IsWeakHom H g) (hf : F.IsWeakHom G f) :
    F.IsWeakHom H (g ∘ f) :=
  ⟨fun _ _ h ↦ hg.map_adj (hf.map_undir h), fun _ _ h ↦ hg.map_dir (hf.map_dir h)⟩

/-- Reversing all arcs in both `F` and `G` preserves `IsWeakHom` for the same vertex map `f`. -/
theorem IsWeakHom.reverse (hf : F.IsWeakHom G f) : F.reverse.IsWeakHom G.reverse f :=
  ⟨fun _ _ h ↦ (G.adj_reverse _ _).mpr (hf.map_undir h), fun _ _ h ↦ hf.map_dir h⟩

@[simp] theorem isWeakHom_reverse_iff : F.reverse.IsWeakHom G.reverse f ↔ F.IsWeakHom G f :=
  ⟨fun h ↦ h.reverse, IsWeakHom.reverse⟩

/-- Every weak homomorphism `F.IsWeakHom G f` induces `F.underlying →g G.underlying`. -/
def IsWeakHom.toSimpleGraphHom (hf : F.IsWeakHom G f) : F.underlying →g G.underlying where
  toFun := f
  map_rel' h :=
    (G.adj_iff_underlying_adj _ _).mp (hf.map_adj ((F.adj_iff_underlying_adj _ _).mpr h))

@[simp] theorem IsWeakHom.toSimpleGraphHom_apply (hf : F.IsWeakHom G f) (u : U) :
    hf.toSimpleGraphHom u = f u := rfl

/-- A weak homomorphism from `F` to `G` implies `F.chromaticNumber ≤ G.chromaticNumber`. -/
theorem IsWeakHom.chromaticNumber_le (hf : F.IsWeakHom G f) :
    F.chromaticNumber ≤ G.chromaticNumber := by
  rw [chromaticNumber_def, chromaticNumber_def]
  exact SimpleGraph.chromaticNumber_mono_of_hom hf.toSimpleGraphHom

end IsWeakHomAPI

/-- The identity map on `U` is a weak homomorphism from `F` to `F`. -/
theorem IsWeakHom.id (F : MixedGraph U) : F.IsWeakHom F _root_.id :=
  ⟨fun _ _ h ↦ .of_undir h, fun _ _ h ↦ h⟩

/-- Bundled weak homomorphism from a mixed graph `F` to a mixed graph `G`. -/
structure WeakHom (F : MixedGraph U) (G : MixedGraph V) where
  /-- The underlying vertex map of a bundled weak homomorphism. -/
  toFun : U → V
  /-- Undirected edges of `F` map to adjacent pairs in `G`. -/
  map_undir' : ∀ ⦃u u' : U⦄, F.undir.Adj u u' → G.Adj (toFun u) (toFun u')
  /-- Directed arcs of `F` map to directed arcs of `G` with matching orientation. -/
  map_dir' : ∀ ⦃u u' : U⦄, F.dir.Adj u u' → G.dir.Adj (toFun u) (toFun u')

/-- Bundle an unbundled `IsWeakHom` proof as a `WeakHom`. -/
def IsWeakHom.toWeakHom {F : MixedGraph U} {G : MixedGraph V} {f : U → V}
    (hf : F.IsWeakHom G f) : F.WeakHom G := ⟨f, hf.1, hf.2⟩

namespace WeakHom
section API
variable {F : MixedGraph U} {G : MixedGraph V} {H : MixedGraph W}

/-- Coercion of a bundled weak homomorphism to a function on vertices via `FunLike`. -/
@[macro_inline] instance instFunLike : FunLike (F.WeakHom G) U V where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext] theorem ext {f g : F.WeakHom G} (h : ∀ u, f u = g u) : f = g := DFunLike.ext _ _ h

@[simp] theorem coe_mk (f : U → V) (hu) (hd) : ⇑(WeakHom.mk f hu hd : F.WeakHom G) = f := rfl

/-- Every bundled `WeakHom` satisfies `MixedGraph.IsWeakHom`. -/
theorem isWeakHom (f : F.WeakHom G) : F.IsWeakHom G f := ⟨f.map_undir', f.map_dir'⟩

/-- A bundled weak homomorphism maps undirected edges of `F` to adjacent pairs in `G`. -/
theorem map_undir (f : F.WeakHom G) {u u' : U} (h : F.undir.Adj u u') : G.Adj (f u) (f u') :=
  f.map_undir' h

/-- A bundled weak homomorphism preserves directed arcs. -/
theorem map_dir (f : F.WeakHom G) {u u' : U} (h : F.dir.Adj u u') : G.dir.Adj (f u) (f u') :=
  f.map_dir' h

/-- A bundled weak homomorphism preserves mixed-graph adjacency. -/
theorem map_adj (f : F.WeakHom G) {u u' : U} (h : F.Adj u u') : G.Adj (f u) (f u') :=
  f.isWeakHom.map_adj h

/-- Composition of bundled weak homomorphisms. -/
def comp (g : G.WeakHom H) (f : F.WeakHom G) : F.WeakHom H :=
  (g.isWeakHom.comp f.isWeakHom).toWeakHom

@[simp] theorem comp_apply (g : G.WeakHom H) (f : F.WeakHom G) (u : U) : g.comp f u = g (f u) := rfl

/-- Simultaneous arc reversal on a bundled weak homomorphism. -/
def reverse (f : F.WeakHom G) : F.reverse.WeakHom G.reverse := f.isWeakHom.reverse.toWeakHom

@[simp] theorem reverse_apply (f : F.WeakHom G) (u : U) : f.reverse u = f u := rfl

/-- The induced simple-graph homomorphism `F.underlying →g G.underlying` of a `WeakHom`. -/
def toSimpleGraphHom (f : F.WeakHom G) : F.underlying →g G.underlying :=
  f.isWeakHom.toSimpleGraphHom

@[simp] theorem toSimpleGraphHom_apply (f : F.WeakHom G) (u : U) : f.toSimpleGraphHom u = f u := rfl

end API

/-- The identity weak homomorphism on a mixed graph `F`. -/
def id (F : MixedGraph U) : F.WeakHom F := (IsWeakHom.id F).toWeakHom

@[simp] theorem id_apply (F : MixedGraph U) (u : U) : id F u = u := rfl

end WeakHom

@[simp] theorem IsWeakHom.coe_toWeakHom {F : MixedGraph U} {G : MixedGraph V} {f : U → V}
    (hf : F.IsWeakHom G f) : ⇑hf.toWeakHom = f := rfl

end WeakHom

section CopyAndContainment
variable {U V W X : Type*}

/-- A subgraph embedding (copy) of a pattern mixed graph `F` into a host mixed graph `G`, bundled
as an injective weak homomorphism `F.WeakHom G`. -/
structure Copy (F : MixedGraph U) (G : MixedGraph V) where
  /-- The underlying weak homomorphism of a copy. -/
  toWeakHom : F.WeakHom G
  /-- Injectivity of the underlying vertex map. -/
  injective' : Injective toWeakHom

namespace Copy
section API
variable {F : MixedGraph U} {G : MixedGraph V} {H : MixedGraph W}

/-- Coercion of a mixed-graph copy to a function on vertices via `FunLike`. -/
@[macro_inline] instance instFunLike : FunLike (F.Copy G) U V where
  coe f := f.toWeakHom
  coe_injective f g h := by obtain ⟨f', _⟩ := f; obtain ⟨g', _⟩ := g; congr; exact DFunLike.ext' h

/-- Every mixed-graph copy is injective on vertices. -/
theorem injective (f : F.Copy G) : Injective f := f.injective'

@[ext] theorem ext {f g : F.Copy G} (h : ∀ u, f u = g u) : f = g := DFunLike.ext _ _ h

@[simp] theorem coe_toWeakHom (f : F.Copy G) : ⇑f.toWeakHom = f := rfl

@[simp] theorem coe_mk (f : F.WeakHom G) (hf : Injective f) : ⇑(Copy.mk f hf) = f := rfl

/-- Every mixed-graph copy satisfies `MixedGraph.IsWeakHom`. -/
theorem isWeakHom (f : F.Copy G) : F.IsWeakHom G f := f.toWeakHom.isWeakHom

/-- A mixed-graph copy maps undirected edges of `F` to adjacent pairs in `G`. -/
theorem map_undir (f : F.Copy G) {u u' : U} (h : F.undir.Adj u u') : G.Adj (f u) (f u') :=
  f.toWeakHom.map_undir h

/-- A mixed-graph copy preserves directed arcs. -/
theorem map_dir (f : F.Copy G) {u u' : U} (h : F.dir.Adj u u') : G.dir.Adj (f u) (f u') :=
  f.toWeakHom.map_dir h

/-- A mixed-graph copy preserves mixed-graph adjacency. -/
theorem map_adj (f : F.Copy G) {u u' : U} (h : F.Adj u u') : G.Adj (f u) (f u') :=
  f.toWeakHom.map_adj h

/-- The underlying vertex embedding `U ↪ V` of a mixed-graph copy. -/
def toEmbedding (f : F.Copy G) : U ↪ V := ⟨f, f.injective⟩

@[simp] theorem toEmbedding_apply (f : F.Copy G) (u : U) : f.toEmbedding u = f u := rfl

/-- Composition of mixed-graph copies. -/
def comp (g : G.Copy H) (f : F.Copy G) : F.Copy H :=
  ⟨g.toWeakHom.comp f.toWeakHom, g.injective.comp f.injective⟩

@[simp] theorem comp_apply (g : G.Copy H) (f : F.Copy G) (u : U) : g.comp f u = g (f u) := rfl

/-- Simultaneous arc reversal maps a copy `F.Copy G` to `F.reverse.Copy G.reverse`. -/
def reverse (f : F.Copy G) : F.reverse.Copy G.reverse := ⟨f.toWeakHom.reverse, f.injective⟩

@[simp] theorem reverse_apply (f : F.Copy G) (u : U) : f.reverse u = f u := rfl

/-- Forgetting orientations sends `F.Copy G` to `SimpleGraph.Copy F.underlying G.underlying`. -/
def toSimpleGraphCopy (f : F.Copy G) : SimpleGraph.Copy F.underlying G.underlying :=
  ⟨f.toWeakHom.toSimpleGraphHom, f.injective⟩

@[simp] theorem toSimpleGraphCopy_apply (f : F.Copy G) (u : U) : f.toSimpleGraphCopy u = f u := rfl

/-- A mixed-graph copy implies `Fintype.card U ≤ Fintype.card V` on finite vertex types. -/
theorem card_le [Fintype U] [Fintype V] (f : F.Copy G) : Fintype.card U ≤ Fintype.card V :=
  Fintype.card_le_of_injective f f.injective

/-- A mixed-graph copy cannot decrease total edge count on finite vertex types. -/
theorem edgeCount_le [Fintype U] [Fintype V] (f : F.Copy G) : F.edgeCount ≤ G.edgeCount := by
  classical
  rw [← F.card_edgeFinset_underlying_eq_edgeCount, ← G.card_edgeFinset_underlying_eq_edgeCount,
    SimpleGraph.edgeFinset_card, SimpleGraph.edgeFinset_card]
  exact Fintype.card_le_of_embedding f.toSimpleGraphCopy.mapEdgeSet

/-- A mixed-graph copy cannot decrease directed arc count on finite vertex types. -/
theorem dirEdgeCount_le [Fintype U] [Fintype V] (f : F.Copy G) :
    F.dirEdgeCount ≤ G.dirEdgeCount := by
  rw [dirEdgeCount_def, dirEdgeCount_def, Digraph.arcCount_eq_ncard, Digraph.arcCount_eq_ncard,
    ← Set.ncard_image_of_injective _ (f.injective.prodMap f.injective)]
  exact Set.ncard_le_ncard (by rintro _ ⟨⟨u, v⟩, huv, rfl⟩; exact f.map_dir huv) (Set.toFinite _)

end API

/-- The identity copy of a mixed graph into itself. -/
@[refl] def id (F : MixedGraph U) : F.Copy F := ⟨.id F, injective_id⟩

@[simp] theorem id_apply (F : MixedGraph U) (u : U) : id F u = u := rfl

/-- Canonical copy of an induced mixed subgraph `G.induce S` inside `G`. -/
def induce (G : MixedGraph V) (S : Set V) : (G.induce S).Copy G where
  toWeakHom := ⟨Subtype.val, fun _ _ h ↦ .of_undir h, fun _ _ h ↦ (G.induce_dir_adj S _ _).mp h⟩
  injective' := Subtype.val_injective

@[simp] theorem induce_apply (G : MixedGraph V) (S : Set V) (x : S) : induce G S x = x.1 := rfl

end Copy

/-- Weak subgraph containment `F ⊑ₘ G`: `G` contains a copy of `F` (`Nonempty (F.Copy G)`). -/
def IsContained (F : MixedGraph U) (G : MixedGraph V) : Prop := Nonempty (F.Copy G)
/-- Scoped notation `F ⊑ₘ G` for mixed-graph subgraph containment `MixedGraph.IsContained F G`. -/
scoped infixl:50 " ⊑ₘ " => MixedGraph.IsContained
lemma isContained_def (F : MixedGraph U) (G : MixedGraph V) : (F ⊑ₘ G) = Nonempty (F.Copy G) := rfl

@[grind =] theorem isContained_iff {F : MixedGraph U} {G : MixedGraph V} :
    F ⊑ₘ G ↔ Nonempty (F.Copy G) := .rfl

/-- `F ⊑ₘ G` holds if and only if there exists an injective weak homomorphism from `F` to `G`. -/
theorem isContained_iff_exists_injective {F : MixedGraph U} {G : MixedGraph V} :
    F ⊑ₘ G ↔ ∃ f : U → V, Injective f ∧ F.IsWeakHom G f :=
  ⟨fun ⟨f⟩ ↦ ⟨f, f.injective, f.isWeakHom⟩, fun ⟨_, hinj, hf⟩ ↦ ⟨⟨hf.toWeakHom, hinj⟩⟩⟩

/-- Every copy `f : F.Copy G` witnesses `F ⊑ₘ G`. -/
protected theorem Copy.isContained {F : MixedGraph U} {G : MixedGraph V} (f : F.Copy G) : F ⊑ₘ G :=
  ⟨f⟩

/-- Every mixed graph contains itself. -/
@[refl] protected theorem IsContained.refl (F : MixedGraph U) : F ⊑ₘ F := ⟨.id F⟩

protected theorem IsContained.rfl {F : MixedGraph U} : F ⊑ₘ F := .refl F

/-- Mixed-graph subgraph containment is transitive. -/
protected theorem IsContained.trans {F : MixedGraph U} {G : MixedGraph V} {H : MixedGraph W} :
    F ⊑ₘ G → G ⊑ₘ H → F ⊑ₘ H := fun ⟨f⟩ ⟨g⟩ ↦ ⟨g.comp f⟩

/-- `MixedGraph.IsContained` is a preorder on `MixedGraph U`. -/
instance instIsPreorderIsContained : IsPreorder (MixedGraph U) IsContained where
  refl := .refl; trans _ _ _ := .trans

/-- Heterogeneous transitivity of `MixedGraph.IsContained` across distinct vertex types. -/
instance instTransIsContained :
    Trans (α := MixedGraph U) (β := MixedGraph V) (γ := MixedGraph W)
      IsContained IsContained IsContained where
  trans := .trans

/-- A mixed graph on an empty vertex type is contained in every mixed graph. -/
@[simp] theorem IsContained.of_isEmpty [IsEmpty U] {F : MixedGraph U} {G : MixedGraph V} :
    F ⊑ₘ G :=
  ⟨⟨⟨isEmptyElim, fun {u} ↦ isEmptyElim u, fun {u} ↦ isEmptyElim u⟩, isEmptyElim⟩⟩

/-- Every induced mixed subgraph `G.induce S` is contained in `G`. -/
theorem induce_isContained (G : MixedGraph V) (S : Set V) : G.induce S ⊑ₘ G := ⟨.induce G S⟩

/-- Subgraph containment implies `Fintype.card U ≤ Fintype.card V` on finite vertex types. -/
theorem IsContained.card_le [Fintype U] [Fintype V] {F : MixedGraph U} {G : MixedGraph V}
    (h : F ⊑ₘ G) : Fintype.card U ≤ Fintype.card V := h.elim fun f ↦ f.card_le

/-- Subgraph containment implies `F.edgeCount ≤ G.edgeCount` on finite vertex types. -/
theorem IsContained.edgeCount_le [Fintype U] [Fintype V] {F : MixedGraph U} {G : MixedGraph V}
    (h : F ⊑ₘ G) : F.edgeCount ≤ G.edgeCount := h.elim fun f ↦ f.edgeCount_le

/-- Subgraph containment implies `F.dirEdgeCount ≤ G.dirEdgeCount` on finite vertex types. -/
theorem IsContained.dirEdgeCount_le [Fintype U] [Fintype V] {F : MixedGraph U} {G : MixedGraph V}
    (h : F ⊑ₘ G) : F.dirEdgeCount ≤ G.dirEdgeCount := h.elim fun f ↦ f.dirEdgeCount_le

/-- `F.Free G` means that `G` is `F`-free, i.e., `G` does not contain a copy of `F` (`¬ F ⊑ₘ G`). -/
def Free (F : MixedGraph U) (G : MixedGraph V) : Prop := ¬ (F ⊑ₘ G)

lemma free_def (F : MixedGraph U) (G : MixedGraph V) : F.Free G = ¬ (F ⊑ₘ G) := rfl

@[grind =] theorem free_iff {F : MixedGraph U} {G : MixedGraph V} : F.Free G ↔ ¬ (F ⊑ₘ G) := .rfl

@[simp] theorem not_free {F : MixedGraph U} {G : MixedGraph V} : ¬ F.Free G ↔ F ⊑ₘ G := not_not

/-- `F`-freeness is antitone in the host mixed graph with respect to subgraph containment. -/
theorem Free.anti {F : MixedGraph U} {G₁ : MixedGraph V} {G₂ : MixedGraph W}
    (h : F.Free G₂) (hsub : G₁ ⊑ₘ G₂) : F.Free G₁ := fun hFG₁ ↦ h (hFG₁.trans hsub)

/-- `F`-freeness is upward closed in the forbidden pattern `F` with respect to containment. -/
theorem Free.mono_left {F₁ : MixedGraph U} {F₂ : MixedGraph V} {G : MixedGraph W}
    (hsub : F₁ ⊑ₘ F₂) (h : F₁.Free G) : F₂.Free G := fun hF₂G ↦ h (hsub.trans hF₂G)

end CopyAndContainment

section IsoAndFintype
variable {U V W X : Type*}

/-- An isomorphism between mixed graphs `F` and `G` is a bijection `U ≃ V` preserving and
reflecting both undirected edges and directed arcs. -/
structure Iso (F : MixedGraph U) (G : MixedGraph V) extends U ≃ V where
  /-- Undirected adjacency is preserved and reflected. -/
  map_undir_iff' : ∀ {u u' : U}, G.undir.Adj (toFun u) (toFun u') ↔ F.undir.Adj u u'
  /-- Directed adjacency is preserved and reflected. -/
  map_dir_iff' : ∀ {u u' : U}, G.dir.Adj (toFun u) (toFun u') ↔ F.dir.Adj u u'

/-- Scoped notation `F ≃ₘ G` for mixed-graph isomorphism `MixedGraph.Iso F G`. -/
scoped infixl:50 " ≃ₘ " => MixedGraph.Iso

namespace Iso

/-- The identity isomorphism of a mixed graph onto itself. -/
@[refl] def refl (F : MixedGraph U) : F ≃ₘ F where
  toEquiv := Equiv.refl U; map_undir_iff' := .rfl; map_dir_iff' := .rfl

section API
variable {F : MixedGraph U} {G : MixedGraph V} {H : MixedGraph W}

/-- Projection `Iso.toEquiv` is injective. -/
theorem toEquiv_injective : Injective (toEquiv : (F ≃ₘ G) → (U ≃ V))
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

/-- Coercion of a mixed-graph isomorphism to a function via `FunLike`. -/
@[macro_inline] instance instFunLike : FunLike (F ≃ₘ G) U V where
  coe e := e.toEquiv
  coe_injective := Equiv.coe_fn_injective.comp toEquiv_injective

/-- `EquivLike` instance on `F ≃ₘ G`. -/
@[macro_inline] instance instEquivLike : EquivLike (F ≃ₘ G) U V where
  coe e := e.toEquiv; inv e := e.toEquiv.symm
  left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' _ _ hf _ := DFunLike.ext' hf

@[ext] theorem ext {e₁ e₂ : F ≃ₘ G} (h : ∀ u, e₁ u = e₂ u) : e₁ = e₂ := DFunLike.ext _ _ h

@[simp] theorem coe_toEquiv (e : F ≃ₘ G) : ⇑e.toEquiv = e := rfl

@[simp] theorem toEquiv_apply (e : F ≃ₘ G) (u : U) : e.toEquiv u = e u := rfl

@[simp] theorem coe_mk (e : U ≃ V) (hu) (hd) : ⇑(Iso.mk e hu hd : F ≃ₘ G) = e := rfl

@[simp] theorem refl_apply (u : U) : refl F u = u := rfl

@[simp] theorem map_undir_iff (e : F ≃ₘ G) {u u' : U} :
    G.undir.Adj (e u) (e u') ↔ F.undir.Adj u u' := e.map_undir_iff'

@[simp] theorem map_dir_iff (e : F ≃ₘ G) {u u' : U} :
    G.dir.Adj (e u) (e u') ↔ F.dir.Adj u u' := e.map_dir_iff'

@[simp] theorem map_adj_iff (e : F ≃ₘ G) {u u' : U} : G.Adj (e u) (e u') ↔ F.Adj u u' := by
  simp [adj_iff]

/-- Inverse of a mixed-graph isomorphism. -/
@[symm] def symm (e : F ≃ₘ G) : G ≃ₘ F where
  toEquiv := e.toEquiv.symm
  map_undir_iff' {v v'} := by
    have h := (e.map_undir_iff (u := e.toEquiv.symm v) (u' := e.toEquiv.symm v')).symm
    rwa [← toEquiv_apply, ← toEquiv_apply, e.toEquiv.apply_symm_apply,
      e.toEquiv.apply_symm_apply] at h
  map_dir_iff' {v v'} := by
    have h := (e.map_dir_iff (u := e.toEquiv.symm v) (u' := e.toEquiv.symm v')).symm
    rwa [← toEquiv_apply, ← toEquiv_apply, e.toEquiv.apply_symm_apply,
      e.toEquiv.apply_symm_apply] at h

@[simp] theorem symm_toEquiv (e : F ≃ₘ G) : e.symm.toEquiv = e.toEquiv.symm := rfl

@[simp] theorem symm_symm (e : F ≃ₘ G) : e.symm.symm = e := rfl

@[simp] theorem symm_apply_apply (e : F ≃ₘ G) (u : U) : e.symm (e u) = u :=
  e.toEquiv.symm_apply_apply u

@[simp] theorem apply_symm_apply (e : F ≃ₘ G) (v : V) : e (e.symm v) = v :=
  e.toEquiv.apply_symm_apply v

/-- Composition of mixed-graph isomorphisms. -/
@[trans] def trans (e₁ : F ≃ₘ G) (e₂ : G ≃ₘ H) : F ≃ₘ H where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_undir_iff' := e₂.map_undir_iff.trans e₁.map_undir_iff
  map_dir_iff' := e₂.map_dir_iff.trans e₁.map_dir_iff

@[simp] theorem trans_apply (e₁ : F ≃ₘ G) (e₂ : G ≃ₘ H) (u : U) : e₁.trans e₂ u = e₂ (e₁ u) := rfl

/-- Simultaneous arc reversal turns an isomorphism `F ≃ₘ G` into `F.reverse ≃ₘ G.reverse`. -/
def reverse (e : F ≃ₘ G) : F.reverse ≃ₘ G.reverse where
  toEquiv := e.toEquiv; map_undir_iff' := e.map_undir_iff; map_dir_iff' := e.map_dir_iff

@[simp] theorem reverse_apply (e : F ≃ₘ G) (u : U) : e.reverse u = e u := rfl

/-- Every mixed-graph isomorphism induces an isomorphism of underlying simple graphs. -/
def toSimpleGraphIso (e : F ≃ₘ G) : F.underlying ≃g G.underlying where
  toEquiv := e.toEquiv
  map_rel_iff' {u u'} := by
    rw [← G.adj_iff_underlying_adj, ← F.adj_iff_underlying_adj]; exact e.map_adj_iff

@[simp] theorem toSimpleGraphIso_apply (e : F ≃ₘ G) (u : U) : e.toSimpleGraphIso u = e u := rfl

/-- Every mixed-graph isomorphism induces an isomorphism of directed parts `F.dir.Iso G.dir`. -/
def toDigraphIso (e : F ≃ₘ G) : F.dir.Iso G.dir := ⟨e.toEquiv, e.map_dir_iff⟩

@[simp] theorem toDigraphIso_apply (e : F ≃ₘ G) (u : U) : e.toDigraphIso u = e u := rfl

/-- View a mixed-graph isomorphism as a bundled weak homomorphism. -/
def toWeakHom (e : F ≃ₘ G) : F.WeakHom G :=
  ⟨e, fun _ _ h ↦ .of_undir (e.map_undir_iff.mpr h), fun _ _ h ↦ e.map_dir_iff.mpr h⟩

@[simp] theorem coe_toWeakHom (e : F ≃ₘ G) : ⇑e.toWeakHom = e := rfl

/-- View a mixed-graph isomorphism as a subgraph embedding `F.Copy G`. -/
def toCopy (e : F ≃ₘ G) : F.Copy G := ⟨e.toWeakHom, EquivLike.injective e⟩

@[simp] theorem coe_toCopy (e : F ≃ₘ G) : ⇑e.toCopy = e := rfl

@[simp] theorem symm_toCopy_comp_toCopy (e : F ≃ₘ G) : e.symm.toCopy.comp e.toCopy = .id F := by
  ext u; simp

@[simp] theorem toCopy_comp_symm_toCopy (e : F ≃ₘ G) : e.toCopy.comp e.symm.toCopy = .id G := by
  ext v; simp

/-- Every mixed-graph isomorphism `F ≃ₘ G` witnesses `F ⊑ₘ G`. -/
theorem isContained (e : F ≃ₘ G) : F ⊑ₘ G := ⟨e.toCopy⟩

/-- Every mixed-graph isomorphism `F ≃ₘ G` witnesses `G ⊑ₘ F`. -/
theorem isContained_symm (e : F ≃ₘ G) : G ⊑ₘ F := e.symm.isContained

/-- Mixed-graph isomorphisms preserve and reflect `MixedGraph.IsHead`. -/
@[simp] theorem isHead_iff (e : F ≃ₘ G) (u : U) : G.IsHead (e u) ↔ F.IsHead u :=
  ⟨fun hv ↦ by simpa using e.symm.toWeakHom.isWeakHom.map_isHead hv,
    e.toWeakHom.isWeakHom.map_isHead⟩

/-- Mixed-graph isomorphisms preserve and reflect `MixedGraph.IsTail`. -/
@[simp] theorem isTail_iff (e : F ≃ₘ G) (u : U) : G.IsTail (e u) ↔ F.IsTail u :=
  ⟨fun hv ↦ by simpa using e.symm.toWeakHom.isWeakHom.map_isTail hv,
    e.toWeakHom.isWeakHom.map_isTail⟩

/-- Mixed-graph isomorphisms preserve the chromatic number. -/
theorem chromaticNumber_eq (e : F ≃ₘ G) : F.chromaticNumber = G.chromaticNumber :=
  le_antisymm e.toWeakHom.isWeakHom.chromaticNumber_le e.symm.toWeakHom.isWeakHom.chromaticNumber_le

/-- Mixed-graph isomorphisms preserve vertex undirected degrees on finite vertex types. -/
theorem undirDegree_eq [Fintype U] [Fintype V] (e : F ≃ₘ G) (u : U) :
    G.undirDegree (e u) = F.undirDegree u := by
  rw [undirDegree_def, undirDegree_def, ← Set.ncard_image_of_injective _ (EquivLike.injective e)]
  congr 1; ext v
  refine ⟨fun hv ↦ ⟨e.symm v, ?_, e.apply_symm_apply v⟩,
    fun ⟨w, hw, hfw⟩ ↦ hfw ▸ e.map_undir_iff.mpr hw⟩
  change G.undir.Adj (e u) v at hv
  rwa [← e.apply_symm_apply v, e.map_undir_iff] at hv

/-- Mixed-graph isomorphisms preserve vertex outdegrees on finite vertex types. -/
theorem outDegree_eq [Fintype U] [Fintype V] (e : F ≃ₘ G) (u : U) :
    G.outDegree (e u) = F.outDegree u := e.toDigraphIso.outDegree_eq u

/-- Mixed-graph isomorphisms preserve vertex indegrees on finite vertex types. -/
theorem inDegree_eq [Fintype U] [Fintype V] (e : F ≃ₘ G) (u : U) :
    G.inDegree (e u) = F.inDegree u := e.toDigraphIso.inDegree_eq u

/-- Mixed-graph isomorphisms preserve vertex directed degrees on finite vertex types. -/
theorem dirDegree_eq [Fintype U] [Fintype V] (e : F ≃ₘ G) (u : U) :
    G.dirDegree (e u) = F.dirDegree u := by
  rw [dirDegree_def, dirDegree_def, e.outDegree_eq, e.inDegree_eq]

/-- Mixed-graph isomorphisms preserve undirected edge counts on finite vertex types. -/
theorem undirEdgeCount_eq [Fintype U] [Fintype V] (e : F ≃ₘ G) :
    F.undirEdgeCount = G.undirEdgeCount := by
  have hsum : ∑ u, F.undirDegree u = ∑ v, G.undirDegree v := by
    rw [← e.toEquiv.sum_comp (fun v ↦ G.undirDegree v)]
    exact Finset.sum_congr rfl fun u _ ↦ (e.undirDegree_eq u).symm
  have hF := F.sum_undirDegree; have hG := G.sum_undirDegree; omega

/-- Mixed-graph isomorphisms preserve directed arc counts on finite vertex types. -/
theorem dirEdgeCount_eq [Fintype U] [Fintype V] (e : F ≃ₘ G) :
    F.dirEdgeCount = G.dirEdgeCount := e.toDigraphIso.arcCount_eq.symm

/-- Mixed-graph isomorphisms preserve total edge counts on finite vertex types. -/
theorem edgeCount_eq [Fintype U] [Fintype V] (e : F ≃ₘ G) : F.edgeCount = G.edgeCount := by
  rw [edgeCount_def, edgeCount_def, e.undirEdgeCount_eq, e.dirEdgeCount_eq]

end API
end Iso

/-- Subgraph containment is invariant under isomorphism in both pattern and host arguments. -/
theorem isContained_congr {F₁ : MixedGraph U} {F₂ : MixedGraph V} {G₁ : MixedGraph W}
    {G₂ : MixedGraph X} (eF : F₁ ≃ₘ F₂) (eG : G₁ ≃ₘ G₂) : F₁ ⊑ₘ G₁ ↔ F₂ ⊑ₘ G₂ :=
  ⟨fun h ↦ eF.isContained_symm.trans (h.trans eG.isContained),
    fun h ↦ eF.isContained.trans (h.trans eG.isContained_symm)⟩

/-- Subgraph containment is invariant under isomorphism of the pattern mixed graph. -/
theorem isContained_congr_left {F₁ : MixedGraph U} {F₂ : MixedGraph V} {G : MixedGraph W}
    (eF : F₁ ≃ₘ F₂) : F₁ ⊑ₘ G ↔ F₂ ⊑ₘ G := isContained_congr eF (.refl G)

/-- Subgraph containment is invariant under isomorphism of the host mixed graph. -/
theorem isContained_congr_right {F : MixedGraph U} {G₁ : MixedGraph V} {G₂ : MixedGraph W}
    (eG : G₁ ≃ₘ G₂) : F ⊑ₘ G₁ ↔ F ⊑ₘ G₂ := isContained_congr (.refl F) eG

/-- `F`-freeness is invariant under isomorphism in both pattern and host arguments. -/
theorem free_congr {F₁ : MixedGraph U} {F₂ : MixedGraph V} {G₁ : MixedGraph W}
    {G₂ : MixedGraph X} (eF : F₁ ≃ₘ F₂) (eG : G₁ ≃ₘ G₂) : F₁.Free G₁ ↔ F₂.Free G₂ :=
  (isContained_congr eF eG).not

/-- `F`-freeness is invariant under isomorphism of the forbidden pattern mixed graph. -/
theorem free_congr_left {F₁ : MixedGraph U} {F₂ : MixedGraph V} {G : MixedGraph W}
    (eF : F₁ ≃ₘ F₂) : F₁.Free G ↔ F₂.Free G := free_congr eF (.refl G)

/-- `F`-freeness is invariant under isomorphism of the host mixed graph. -/
theorem free_congr_right {F : MixedGraph U} {G₁ : MixedGraph V} {G₂ : MixedGraph W}
    (eG : G₁ ≃ₘ G₂) : F.Free G₁ ↔ F.Free G₂ := free_congr (.refl F) eG

/-- Canonical embedding of `MixedGraph V` into `SimpleGraph V × Digraph V`. -/
def toProdEmbedding (V : Type*) : MixedGraph V ↪ SimpleGraph V × Digraph V where
  toFun G := (G.undir, G.dir)
  inj' _ _ h := MixedGraph.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2

@[simp] theorem toProdEmbedding_apply (G : MixedGraph V) :
    toProdEmbedding V G = (G.undir, G.dir) := rfl

/-- There are finitely many mixed graphs on any finite vertex type `V`. -/
instance instFinite [Finite V] : Finite (MixedGraph V) := by
  classical
  cases nonempty_fintype V
  exact Finite.of_injective (toProdEmbedding V) (toProdEmbedding V).injective

/-- Classical `Fintype` structure on `MixedGraph V` for any `[Fintype V]`. -/
noncomputable instance instFintype [Fintype V] : Fintype (MixedGraph V) := by
  classical exact Fintype.ofInjective (toProdEmbedding V) (toProdEmbedding V).injective

end IsoAndFintype

section ContainmentProperties
variable {U V W : Type*}

/-- Subgraph containment `F ⊑ₘ G` induces simple-graph containment `F.underlying ⊑ G.underlying`. -/
theorem IsContained.underlying {F : MixedGraph U} {G : MixedGraph V} (h : F ⊑ₘ G) :
    F.underlying ⊑ G.underlying := h.elim fun f ↦ ⟨f.toSimpleGraphCopy⟩

/-- Subgraph containment is monotone with respect to chromatic number. -/
theorem IsContained.chromaticNumber_le {F : MixedGraph U} {G : MixedGraph V} (h : F ⊑ₘ G) :
    F.chromaticNumber ≤ G.chromaticNumber := h.elim fun f ↦ f.isWeakHom.chromaticNumber_le

/-- The identity vertex map embeds `ofSimpleGraph F.underlying` into `F` by forgetting all arc
orientations of `F`. -/
def Copy.ofSimpleGraphUnderlying (F : MixedGraph U) : (ofSimpleGraph F.underlying).Copy F where
  toWeakHom := ⟨_root_.id, fun u u' h ↦ (F.adj_iff_underlying_adj u u').mpr h, fun _ _ h ↦ h.elim⟩
  injective' := injective_id

@[simp] theorem Copy.ofSimpleGraphUnderlying_apply (F : MixedGraph U) (u : U) :
    Copy.ofSimpleGraphUnderlying F u = u := rfl

/-- For every mixed graph `F`, `ofSimpleGraph F.underlying` is contained in `F`. -/
theorem ofSimpleGraph_underlying_isContained (F : MixedGraph U) :
    ofSimpleGraph F.underlying ⊑ₘ F := ⟨.ofSimpleGraphUnderlying F⟩

/-- `ofSimpleGraph H` is contained in `G` if and only if `H` is contained in `G.underlying`. -/
@[simp] theorem ofSimpleGraph_isContained_iff_underlying {H : SimpleGraph U} {G : MixedGraph V} :
    ofSimpleGraph H ⊑ₘ G ↔ H ⊑ G.underlying := by
  refine ⟨fun h ↦ by simpa using h.underlying, fun ⟨f⟩ ↦ ?_⟩
  exact ⟨⟨⟨f, fun _ _ hu ↦ (G.adj_iff_underlying_adj _ _).mpr (f.toHom.map_adj hu),
    fun _ _ hd ↦ hd.elim⟩, f.injective⟩⟩

/-- Containment between purely undirected mixed graphs coincides with simple-graph containment. -/
theorem ofSimpleGraph_isContained_iff {H₁ : SimpleGraph U} {H₂ : SimpleGraph V} :
    ofSimpleGraph H₁ ⊑ₘ ofSimpleGraph H₂ ↔ H₁ ⊑ H₂ := by simp

@[simp] theorem ofSimpleGraph_free_iff_underlying {H : SimpleGraph U} {G : MixedGraph V} :
    (ofSimpleGraph H).Free G ↔ H.Free G.underlying := ofSimpleGraph_isContained_iff_underlying.not

/-- Freeness between purely undirected mixed graphs coincides with simple-graph freeness. -/
theorem ofSimpleGraph_free_ofSimpleGraph_iff {H₁ : SimpleGraph U} {H₂ : SimpleGraph V} :
    (ofSimpleGraph H₁).Free (ofSimpleGraph H₂) ↔ H₁.Free H₂ := by simp

/-- **Deletion and orientation-forgetting decomposition of identity weak homomorphisms**: on a
common vertex type `W`, `id` is a weak homomorphism from `H'` to `H` if and only if `H'` is
obtained from `H` by retaining undirected edges `U₀ ≤ H.undir`, forgetting orientations of directed
arcs `A ≤ H.dir`, retaining disjoint directed arcs `D₀ ≤ H.dir`, and deleting all remaining edges
and arcs. -/
theorem isWeakHom_id_iff_exists_decomposition {H' H : MixedGraph W} :
    H'.IsWeakHom H _root_.id ↔
      ∃ (U₀ : SimpleGraph W) (A D₀ : Digraph W),
        U₀ ≤ H.undir ∧ A ≤ H.dir ∧ D₀ ≤ H.dir ∧
        (∀ u v, A.Adj u v → ¬ D₀.Adj u v) ∧
        H'.undir = U₀ ⊔ A.toSimpleGraphInclusive ∧ H'.dir = D₀ := by
  constructor
  · intro hf
    refine ⟨H'.undir ⊓ H.undir, ⟨fun u v ↦ H'.undir.Adj u v ∧ H.dir.Adj u v⟩, H'.dir,
      inf_le_right, fun _ _ h ↦ h.2, fun _ _ h ↦ hf.map_dir h,
      fun _ _ hA hD ↦ H'.not_dir_adj_of_undir_adj hA.1 hD, ?_, rfl⟩
    ext u v
    simp only [SimpleGraph.sup_adj, SimpleGraph.inf_adj, Digraph.toSimpleGraphInclusive,
      SimpleGraph.fromRel_adj]
    refine ⟨fun huv ↦ ?_, fun h ↦ ?_⟩
    · rcases (H.adj_iff u v).mp (hf.map_undir huv) with hu | hd | hd'
      · exact .inl ⟨huv, hu⟩
      · exact .inr ⟨H'.ne_of_undir_adj huv, .inl ⟨huv, hd⟩⟩
      · exact .inr ⟨H'.ne_of_undir_adj huv, .inr ⟨huv.symm, hd'⟩⟩
    · rcases h with ⟨huv, _⟩ | ⟨_, ⟨huv, _⟩ | ⟨hvu, _⟩⟩
      exacts [huv, huv, hvu.symm]
  · rintro ⟨U₀, A, D₀, hU₀, hA, hD₀, _, hH'u, hH'd⟩
    refine ⟨fun u v huv ↦ ?_, fun u v hdir ↦ hD₀ (hH'd ▸ hdir)⟩
    rw [hH'u, SimpleGraph.sup_adj, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at huv
    rcases huv with hu | ⟨_, ha | ha'⟩
    exacts [.of_undir (hU₀ hu), .of_dir (hA ha), .of_dir_symm (hA ha')]

private def mapEquiv (F : MixedGraph U) (e : U ≃ V) : MixedGraph V where
  undir := F.undir.comap e.symm
  dir := ⟨fun x y ↦ F.dir.Adj (e.symm x) (e.symm y)⟩
  isOriented_dir _ _ hxy hyx := F.dir_asymm hxy hyx
  disjoint_undir_dir _ _ hxy hd := F.not_dir_adj_of_undir_adj hxy hd

private def isoMapEquiv (F : MixedGraph U) (e : U ≃ V) : F ≃ₘ F.mapEquiv e where
  toEquiv := e
  map_undir_iff' := by simp [mapEquiv]
  map_dir_iff' := by simp [mapEquiv]

/-- **Equivalence of subgraph containment with induced restriction, edge deletion, and orientation
forgetting**: `F ⊑ₘ G` holds if and only if `F` is isomorphic to a mixed graph `H'` on a vertex
subset `S : Set V` obtained from `G.induce S` by deleting edges and forgetting the orientations of
a subset of directed arcs. -/
theorem isContained_iff_exists_iso_induce_delete_forget {F : MixedGraph U} {G : MixedGraph V} :
    F ⊑ₘ G ↔
      ∃ (S : Set V) (H' : MixedGraph S),
        Nonempty (F ≃ₘ H') ∧
        ∃ (U₀ : SimpleGraph S) (A D₀ : Digraph S),
          U₀ ≤ (G.induce S).undir ∧ A ≤ (G.induce S).dir ∧ D₀ ≤ (G.induce S).dir ∧
          (∀ u v, A.Adj u v → ¬ D₀.Adj u v) ∧
          H'.undir = U₀ ⊔ A.toSimpleGraphInclusive ∧ H'.dir = D₀ := by
  constructor
  · rintro ⟨f⟩
    let S : Set V := Set.range f
    let e : U ≃ S := Equiv.ofInjective f f.injective
    have he_val : ∀ x : S, f (e.symm x) = x.1 := fun x ↦
      congrArg Subtype.val (e.apply_symm_apply x)
    let H' : MixedGraph S := F.mapEquiv e
    have hid : H'.IsWeakHom (G.induce S) _root_.id := by
      refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
      · dsimp only [id_eq]; rw [G.induce_adj S x y, ← he_val x, ← he_val y]; exact f.map_undir hxy
      · dsimp only [id_eq]; rw [G.induce_dir_adj S x y, ← he_val x, ← he_val y]; exact f.map_dir hxy
    exact ⟨S, H', ⟨F.isoMapEquiv e⟩, isWeakHom_id_iff_exists_decomposition.mp hid⟩
  · rintro ⟨S, H', ⟨e⟩, hdecomp⟩
    have hid : H'.IsWeakHom (G.induce S) _root_.id :=
      isWeakHom_id_iff_exists_decomposition.mpr hdecomp
    exact e.isContained.trans (Copy.isContained ⟨hid.toWeakHom, injective_id⟩ |>.trans
      (induce_isContained G S))

/-- Subgraph containment is invariant under simultaneous arc reversal. -/
@[simp] theorem isContained_reverse_iff {F : MixedGraph U} {G : MixedGraph V} :
    F.reverse ⊑ₘ G.reverse ↔ F ⊑ₘ G := ⟨fun ⟨f⟩ ↦ ⟨f.reverse⟩, fun ⟨f⟩ ↦ ⟨f.reverse⟩⟩

/-- `F`-freeness is invariant under simultaneous arc reversal. -/
@[simp] theorem free_reverse_iff {F : MixedGraph U} {G : MixedGraph V} :
    F.reverse.Free G.reverse ↔ F.Free G := isContained_reverse_iff.not

/-- Nontriviality and asymmetry witness on any `[Nontrivial V]`: a single undirected edge is
contained in a single directed arc via orientation forgetting, while the directed arc is free in
the undirected edge. -/
theorem exists_nontrivial_isContained_and_free [Nontrivial V] :
    ∃ G₁ G₂ : MixedGraph V, G₁ ⊑ₘ G₂ ∧ G₂.Free G₁ := by
  obtain ⟨u, v, _, _, G₂, _, _, _, _, _, _, ⟨_, hd₂⟩⟩ := exists_three_pairwise_ne (V := V)
  refine ⟨ofSimpleGraph G₂.underlying, G₂, ofSimpleGraph_underlying_isContained G₂, ?_⟩
  rintro ⟨f⟩
  exact f.map_dir hd₂

end ContainmentProperties

end Combinatorics.MixedGraph
