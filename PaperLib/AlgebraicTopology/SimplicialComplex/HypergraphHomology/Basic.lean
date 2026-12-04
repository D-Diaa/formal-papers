module

public import PaperLib.Combinatorics.Hypergraph.CartesianProduct
public import PaperLib.Combinatorics.Hypergraph.Component
public import Mathlib.InformationTheory.Hamming

/-!
# Hypergraph Morphisms, Closure/Interior Operators, $s$-Connectivity, and Cubical Homotopy

Foundational infrastructure for cubical homology and discrete homotopy theory of set-based
undirected hypergraphs (`Hypergraph V`):

## Main definitions

- **Morphisms (`PaperLib.Hypergraph.Hom`)**: `PaperLib.Hypergraph.mapVertexSet`,
  `PaperLib.Hypergraph.Hom`, `FunLike` coercion, identity, composition,
  `PaperLib.Hypergraph.Hom.ofIso`, and `PaperLib.Hypergraph.Hom.imageHypergraph`.
- **Weak subhypergraphs, traces, and duals**: `PaperLib.Hypergraph.IsWeakSubhypergraph`,
  `PaperLib.Hypergraph.traceInclusion`, `PaperLib.Hypergraph.Hom.factorThroughTrace`,
  `PaperLib.Hypergraph.traceUnion`, `PaperLib.Hypergraph.traceInter`,
  `PaperLib.Hypergraph.traceDiff`, and `PaperLib.Hypergraph.edgeDual`.
- **Neighborhood, closure, interior, and $k$-level iterates**:
  `PaperLib.Hypergraph.NoIsolatedVertices`, `PaperLib.Hypergraph.closedNeighborhood`,
  `PaperLib.Hypergraph.closureSet`, `PaperLib.Hypergraph.interiorSet`,
  `PaperLib.Hypergraph.iterClosureSet`, `PaperLib.Hypergraph.iterInteriorSet`, and trace wrappers.
- **$s$-Connectivity**: `PaperLib.Hypergraph.IsSPath`, `PaperLib.Hypergraph.IsSCycle`, and
  `PaperLib.Hypergraph.IsSConnected`.
- **Cubical test hypergraphs and homotopy**: `PaperLib.Hypergraph.CubeKind`,
  `PaperLib.Hypergraph.gammaCube`, `PaperLib.Hypergraph.boxCube`, `PaperLib.Hypergraph.timesCube`,
  `PaperLib.Hypergraph.cube`, `PaperLib.Hypergraph.faceInclusion`, `PaperLib.Hypergraph.cubeLevel`,
  `PaperLib.Hypergraph.cubeBall`, `PaperLib.Hypergraph.intervalHypergraph`,
  `PaperLib.Hypergraph.IsHomotopicSteps`, `PaperLib.Hypergraph.IsHomotopic`,
  `PaperLib.Hypergraph.HomotopyEquiv`, and `PaperLib.Hypergraph.IsHomotopyEquiv`.

## Main results

- `PaperLib.Hypergraph.Hom.map_adj`, `PaperLib.Hypergraph.Hom.factorThroughTrace_unique`,
  `PaperLib.Hypergraph.union_iterInteriorSet_eq_iff`,
  `PaperLib.Hypergraph.Hom.map_closedNeighborhood_subset_iterInteriorSet`,
  `PaperLib.Hypergraph.IsSConnected.vertReachable`,
  `PaperLib.Hypergraph.mem_boxCube_edgeSet_iff_hammingDist`,
  `PaperLib.Hypergraph.gammaCube_adj_iff_hammingDist`,
  `PaperLib.Hypergraph.faceInclusion_comp_faceInclusion`, `PaperLib.Hypergraph.IsHomotopic.trans`,
  `PaperLib.Hypergraph.HomotopyEquiv.trans`.

## References

- H. Barcelo, V. Capraro, J. A. White, *Discrete homology theory for metric spaces*,
  Bull. Lond. Math. Soc. **46** (2014), no. 5, 889–905, `doi:10.1112/blms/bdu043`.
- S. Bressan, J. Li, S. Ren, J. Wu, *The embedded homology of hypergraphs and applications*,
  Asian J. Math. **23** (2019), no. 3, 479–500, `doi:10.4310/ajm.2019.v23.n3.a6`.
- A. Dochtermann, *Hom complexes and homotopy theory in the category of graphs*,
  European J. Combin. **30** (2009), no. 2, 490–509, `doi:10.1016/j.ejc.2008.04.009`.
- B. A. Munson, I. Volić, *Cubical Homotopy Theory*, Cambridge University Press (2015),
  `doi:10.1017/cbo9781139343329`.
-/

public section

namespace PaperLib.Hypergraph

open _root_.Hypergraph
open scoped Finset

section Morphisms

variable {U V W : Type*}

/-- Pushforward of `s : Set V` along a vertex map `f : V(G) → V(H)`. -/
@[expose] def mapVertexSet {G : _root_.Hypergraph V} {H : _root_.Hypergraph W} (f : V(G) →
  V(H)) (s : Set V) : Set W :=
  Subtype.val '' (f '' (Subtype.val ⁻¹' s))
lemma mapVertexSet_def {G : _root_.Hypergraph V} {H : _root_.Hypergraph W} (f : V(G) →
    V(H)) (s : Set V) :
    mapVertexSet f s = Subtype.val '' (f '' (Subtype.val ⁻¹' s)) := rfl
@[grind =] theorem mem_mapVertexSet_iff {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
    {f : V(G) → V(H)} {s : Set V} {w : W} :
    w ∈ mapVertexSet f s ↔ ∃ v : V(G), (v : V) ∈ s ∧ (f v : W) = w := by
  rw [mapVertexSet_def]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨f v, ⟨v, hv, rfl⟩, rfl⟩
/-- Every image `mapVertexSet f s` is contained in `V(H)`. -/
theorem mapVertexSet_subset_vertexSet {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
    (f : V(G) → V(H)) (s : Set V) : mapVertexSet f s ⊆ V(H) := by
  rintro w hw; obtain ⟨v, -, rfl⟩ := mem_mapVertexSet_iff.mp hw; exact (f v).2
/-- Functoriality of `mapVertexSet` under composition of vertex maps. -/
theorem mapVertexSet_comp {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
    {K : _root_.Hypergraph U}
    (f : V(G) → V(H)) (g : V(H) → V(K)) (s : Set V) :
    mapVertexSet (g ∘ f) s = mapVertexSet g (mapVertexSet f s) := by
  ext u; simp only [mem_mapVertexSet_iff, Function.comp_apply]
  exact ⟨fun ⟨v, hv, hu⟩ ↦ ⟨f v, ⟨v, hv, rfl⟩, hu⟩,
    fun ⟨_, ⟨v, hv, hvw⟩, hu⟩ ↦ ⟨v, hv, Subtype.ext hvw ▸ hu⟩⟩
/-- The identity vertex map fixes every subset `s ⊆ V(G)` under `mapVertexSet`. -/
theorem mapVertexSet_id {G : _root_.Hypergraph V} {s : Set V} (hs : s ⊆ V(G)) :
    mapVertexSet (id : V(G) → V(G)) s = s := by
  ext v; simp only [mem_mapVertexSet_iff, id_eq]
  exact ⟨fun ⟨_, hu, huv⟩ ↦ huv ▸ hu, fun hv ↦ ⟨⟨v, hs hv⟩, hv, rfl⟩⟩
/-- Monotonicity of `mapVertexSet f` with respect to set inclusion. -/
theorem mapVertexSet_mono {G : _root_.Hypergraph V} {H : _root_.Hypergraph W} (f : V(G) → V(H))
    {s t : Set V} (hst : s ⊆ t) : mapVertexSet f s ⊆ mapVertexSet f t := by
  intro w hw; obtain ⟨v, hv, rfl⟩ := mem_mapVertexSet_iff.mp hw
  exact mem_mapVertexSet_iff.mpr ⟨v, hst hv, rfl⟩
@[simp] theorem mapVertexSet_empty {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
    (f : V(G) → V(H)) : mapVertexSet f ∅ = ∅ := by ext w; simp [mem_mapVertexSet_iff]
@[simp] theorem mapVertexSet_singleton {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
    (f : V(G) → V(H)) (v : V(G)) : mapVertexSet f {(v : V)} = {(f v : W)} := by
  ext w; simp only [mem_mapVertexSet_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨u, hu, hwu⟩ ↦ hwu ▸ congrArg (fun x : V(G) ↦ (f x : W)) (Subtype.ext hu),
    fun hw ↦ ⟨v, rfl, hw.symm⟩⟩

/-- A *hypergraph morphism* `f : G.Hom H` is a vertex map `V(G) → V(H)` sending every hyperedge of
`G` into some hyperedge of `H`. -/
@[ext] structure Hom (G : _root_.Hypergraph V) (H : _root_.Hypergraph W) where
  /-- The underlying map on vertices. -/
  toFun : V(G) → V(H)
  /-- Every hyperedge of `G` maps into a hyperedge of `H`. -/
  map_edge' : ∀ e ∈ E(G), ∃ e' ∈ E(H), mapVertexSet toFun e ⊆ e'

/-- Hypergraph morphisms coerce to functions `V(G) → V(H)`. -/
instance instFunLikeHom (G : _root_.Hypergraph V) (H : _root_.Hypergraph W) :
    FunLike (Hom G H) V(G) V(H) where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; simp only [Hom.mk.injEq]; exact h

namespace Hom

@[simp] theorem toFun_eq_coe {G : _root_.Hypergraph V} {H : _root_.Hypergraph W} (f : Hom G H) :
    f.toFun = f := rfl
@[simp] theorem coe_mk {G : _root_.Hypergraph V} {H : _root_.Hypergraph W} (f : V(G) → V(H))
    (hf : ∀ e ∈ E(G), ∃ e' ∈ E(H), mapVertexSet f e ⊆ e') (v : V(G)) :
    (⟨f, hf⟩ : Hom G H) v = f v := rfl
/-- Every hyperedge `e ∈ E(G)` maps into some hyperedge `e' ∈ E(H)`. -/
theorem map_edge {G : _root_.Hypergraph V} {H : _root_.Hypergraph W} (f : Hom G H)
    {e : Set V} (he : e ∈ E(G)) : ∃ e' ∈ E(H), mapVertexSet f e ⊆ e' := f.map_edge' e he
/-- The identity morphism `Hom.id G : G.Hom G`. -/
@[expose] def id (G : _root_.Hypergraph V) : Hom G G where
  toFun := _root_.id
  map_edge' e he := ⟨e, he, (mapVertexSet_id (G.subset_vertexSet_of_mem_edgeSet he)).subset⟩
@[simp] theorem id_apply (G : _root_.Hypergraph V) (v : V(G)) : Hom.id G v = v := rfl
/-- Composition `g.comp f : G.Hom K` of hypergraph morphisms `f : G.Hom H` and `g : H.Hom K`. -/
@[expose] def comp {G : _root_.Hypergraph V} {H : _root_.Hypergraph W} {K : _root_.Hypergraph U}
    (g : Hom H K) (f : Hom G H) : Hom G K where
  toFun := g ∘ f
  map_edge' e he := by
    obtain ⟨e', he', hfe⟩ := f.map_edge he; obtain ⟨e'', he'', hge'⟩ := g.map_edge he'
    rw [mapVertexSet_comp]; exact ⟨e'', he'', (mapVertexSet_mono g hfe).trans hge'⟩
@[simp] theorem comp_apply {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
  {K : _root_.Hypergraph U}
    (g : Hom H K) (f : Hom G H) (v : V(G)) : (g.comp f) v = g (f v) := rfl
/-- Associativity of hypergraph morphism composition. -/
theorem comp_assoc {X : Type*} {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
    {K : _root_.Hypergraph U} {L : _root_.Hypergraph X} (h : Hom K L) (g : Hom H K) (f : Hom G H) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext v; rfl
@[simp] theorem id_comp {G : _root_.Hypergraph V} {H : _root_.Hypergraph W} (f : Hom G H) :
    (Hom.id H).comp f = f := by ext v; rfl
@[simp] theorem comp_id {G : _root_.Hypergraph V} {H : _root_.Hypergraph W} (f : Hom G H) :
    f.comp (Hom.id G) = f := by ext v; rfl
/-- Coerce a hypergraph isomorphism `φ : G.Iso H` to a hypergraph morphism `G.Hom H`. -/
@[expose] def ofIso {G : _root_.Hypergraph V} {H : _root_.Hypergraph W} (φ : G.Iso H)
  : Hom G H where
  toFun := φ.toEquiv
  map_edge' e he := ⟨φ.mapSet e, φ.mapSet_mem_edgeSet he, fun _ hw ↦ by
    obtain ⟨v, hv, rfl⟩ := mem_mapVertexSet_iff.mp hw; exact φ.apply_mem_mapSet_iff.mpr hv⟩
@[simp] theorem ofIso_apply {G : _root_.Hypergraph V} {H : _root_.Hypergraph W} (φ : G.Iso H)
  (v : V(G)) :
    ofIso φ v = φ.toEquiv v := rfl
/-- Hypergraph morphisms preserve vertex adjacency. -/
theorem map_adj {G : _root_.Hypergraph V} {H : _root_.Hypergraph W} (f : Hom G H) {x y : V}
    (hadj : G.Adj x y) (hx : x ∈ V(G)) (hy : y ∈ V(G)) :
    H.Adj (f ⟨x, hx⟩ : W) (f ⟨y, hy⟩ : W) := by
  obtain ⟨e, he, hxe, hye⟩ := hadj; obtain ⟨e', he', hsub⟩ := f.map_edge he
  exact ⟨e', he', hsub (mem_mapVertexSet_iff.mpr ⟨⟨x, hx⟩, hxe, rfl⟩),
    hsub (mem_mapVertexSet_iff.mpr ⟨⟨y, hy⟩, hye, rfl⟩)⟩
/-- The image vertex set of `f : G.Hom H` inside `W`. -/
@[expose] def rangeVertices {G : _root_.Hypergraph V} {H : _root_.Hypergraph W} (f : Hom G H)
  : Set W :=
  Subtype.val '' Set.range f
lemma rangeVertices_def {G : _root_.Hypergraph V} {H : _root_.Hypergraph W} (f : Hom G H) :
    f.rangeVertices = Subtype.val '' Set.range f := rfl
@[grind =] theorem mem_rangeVertices_iff {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
    {f : Hom G H} {w : W} : w ∈ f.rangeVertices ↔ ∃ v : V(G), (f v : W) = w := by
  rw [rangeVertices_def]
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨v, rfl⟩
  · rintro ⟨v, rfl⟩; exact ⟨f v, ⟨v, rfl⟩, rfl⟩
/-- The vertex range of `f : G.Hom H` is contained in `V(H)`. -/
theorem rangeVertices_subset_vertexSet {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
    (f : Hom G H) :
    f.rangeVertices ⊆ V(H) := by
  rintro w hw; obtain ⟨v, rfl⟩ := mem_rangeVertices_iff.mp hw; exact (f v).2
/-- The image hypergraph of `f : G.Hom H` with vertices `f.rangeVertices` and edges
`{mapVertexSet f e | e ∈ E(G)}`. -/
@[expose] def imageHypergraph {G : _root_.Hypergraph V} {H : _root_.Hypergraph W} (f : Hom G H)
  : _root_.Hypergraph W where
  vertexSet := f.rangeVertices
  edgeSet := {s : Set W | ∃ e ∈ E(G), mapVertexSet f e = s}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨e, -, rfl⟩ w hw
    obtain ⟨v, -, rfl⟩ := mem_mapVertexSet_iff.mp hw; exact mem_rangeVertices_iff.mpr ⟨v, rfl⟩
lemma imageHypergraph_def {G : _root_.Hypergraph V} {H : _root_.Hypergraph W} (f : Hom G H) :
    f.imageHypergraph = ⟨f.rangeVertices, {s : Set W | ∃ e ∈ E(G), mapVertexSet f e = s},
      fun _ hs ↦ f.imageHypergraph.subset_vertexSet_of_mem_edgeSet hs⟩ := rfl
@[simp] theorem imageHypergraph_vertexSet {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
  (f : Hom G H) :
    V(f.imageHypergraph) = f.rangeVertices := rfl
theorem imageHypergraph_edgeSet {G : _root_.Hypergraph V} {H : _root_.Hypergraph W} (f : Hom G H) :
    E(f.imageHypergraph) = {s : Set W | ∃ e ∈ E(G), mapVertexSet f e = s} := rfl
@[grind =] theorem mem_imageHypergraph_edgeSet_iff {G : _root_.Hypergraph V}
  {H : _root_.Hypergraph W}
    {f : Hom G H} {s : Set W} :
    s ∈ E(f.imageHypergraph) ↔ ∃ e ∈ E(G), mapVertexSet f e = s := Iff.rfl

end Hom

end Morphisms

section WeakSubhypergraphsAndTraces

variable {U V W : Type*}

/-- `G'` is a *weak subhypergraph* of `G` if `V(G') ⊆ V(G)` and every hyperedge of `G'` is
contained in some hyperedge of `G`. -/
@[expose] def IsWeakSubhypergraph (G' G : _root_.Hypergraph V) : Prop :=
  V(G') ⊆ V(G) ∧ ∀ e' ∈ E(G'), ∃ e ∈ E(G), e' ⊆ e
lemma isWeakSubhypergraph_def (G' G : _root_.Hypergraph V) :
    IsWeakSubhypergraph G' G ↔ V(G') ⊆ V(G) ∧ ∀ e' ∈ E(G'), ∃ e ∈ E(G), e' ⊆ e := Iff.rfl
@[grind =] theorem isWeakSubhypergraph_iff {G' G : _root_.Hypergraph V} :
    IsWeakSubhypergraph G' G ↔ V(G') ⊆ V(G) ∧ ∀ e' ∈ E(G'), ∃ e ∈ E(G), e' ⊆ e := Iff.rfl
/-- Every subhypergraph is a weak subhypergraph. -/
theorem IsSubhypergraph.isWeakSubhypergraph {G' G : _root_.Hypergraph V} (h : G'.IsSubhypergraph G)
    :
    IsWeakSubhypergraph G' G := ⟨h.1, fun e' he' ↦ ⟨e', h.2 he', Set.Subset.rfl⟩⟩
/-- Reflexivity of `PaperLib.Hypergraph.IsWeakSubhypergraph`. -/
theorem IsWeakSubhypergraph.refl (G : _root_.Hypergraph V) : IsWeakSubhypergraph G G :=
  IsSubhypergraph.isWeakSubhypergraph (IsSubhypergraph.refl G)
/-- Transitivity of `PaperLib.Hypergraph.IsWeakSubhypergraph`. -/
theorem IsWeakSubhypergraph.trans {G₁ G₂ G₃ : _root_.Hypergraph V}
    (h₁₂ : IsWeakSubhypergraph G₁ G₂) (h₂₃ : IsWeakSubhypergraph G₂ G₃) :
    IsWeakSubhypergraph G₁ G₃ :=
  ⟨h₁₂.1.trans h₂₃.1, fun e₁ he₁ ↦
    let ⟨e₂, he₂, h₁⟩ := h₁₂.2 e₁ he₁; let ⟨e₃, he₃, h₂⟩ := h₂₃.2 e₂ he₂; ⟨e₃, he₃, h₁.trans h₂⟩⟩

namespace Hom

/-- Canonical inclusion morphism induced by `G'.IsWeakSubhypergraph G`. -/
@[expose] def ofIsWeakSubhypergraph {G' G : _root_.Hypergraph V} (h : IsWeakSubhypergraph G' G)
  : Hom G' G where
  toFun v := ⟨v.1, h.1 v.2⟩
  map_edge' e' he' := by
    obtain ⟨e, he, hsub⟩ := h.2 e' he'
    exact ⟨e, he, fun _ hw ↦ by obtain ⟨_, hv, rfl⟩ := mem_mapVertexSet_iff.mp hw; exact hsub hv⟩
@[simp] theorem ofIsWeakSubhypergraph_apply {G' G : _root_.Hypergraph V}
  (h : IsWeakSubhypergraph G' G)
    (v : V(G')) : ofIsWeakSubhypergraph h v = ⟨v.1, h.1 v.2⟩ := rfl
/-- The inclusion morphism `Hom.ofIsWeakSubhypergraph` is injective on vertices. -/
theorem ofIsWeakSubhypergraph_injective {G' G : _root_.Hypergraph V} (h : IsWeakSubhypergraph G' G)
    :
    Function.Injective (ofIsWeakSubhypergraph h) := fun _ _ huv ↦
  Subtype.ext (by simpa using congrArg Subtype.val huv)

end Hom

/-- Every trace hypergraph `G.trace S` is a weak subhypergraph of `G`. -/
theorem trace_isWeakSubhypergraph (G : _root_.Hypergraph V) (S : Set V) :
    IsWeakSubhypergraph (G.trace S) G := by
  refine ⟨by rw [trace_vertexSet]; exact Set.inter_subset_left, fun e' he' ↦ ?_⟩
  obtain ⟨e, he, -, rfl⟩ := mem_trace_edgeSet_iff.mp he'; exact ⟨e, he, Set.inter_subset_left⟩
/-- Canonical inclusion morphism `(G.trace S).Hom G`. -/
@[expose] def traceInclusion (G : _root_.Hypergraph V) (S : Set V) : Hom (G.trace S) G :=
  Hom.ofIsWeakSubhypergraph (trace_isWeakSubhypergraph G S)
/-- Evaluating the trace inclusion `G.traceInclusion S` returns the underlying vertex. -/
theorem traceInclusion_apply (G : _root_.Hypergraph V) (S : Set V) (v : V(G.trace S)) :
    traceInclusion G S v = ⟨v.1, v.2.1⟩ := rfl
/-- The trace inclusion `G.traceInclusion S` is injective on vertices. -/
theorem traceInclusion_injective (G : _root_.Hypergraph V) (S : Set V) :
    Function.Injective (traceInclusion G S) :=
  Hom.ofIsWeakSubhypergraph_injective (trace_isWeakSubhypergraph G S)

namespace Hom

/-- Universal factorization through `G.trace S` for `f : K.Hom G` with `f.rangeVertices ⊆ S`
when `K.HasNonemptyEdges`. -/
@[expose] def factorThroughTrace {K : _root_.Hypergraph U} {G : _root_.Hypergraph V} (f : Hom K G)
    (hK : K.HasNonemptyEdges) (S : Set V) (hf : f.rangeVertices ⊆ S) : Hom K (G.trace S) where
  toFun v := ⟨(f v : V), (f v).2, hf (mem_rangeVertices_iff.mpr ⟨v, rfl⟩)⟩
  map_edge' e he := by
    obtain ⟨e', he', hsub⟩ := f.map_edge he; obtain ⟨u, hue⟩ := hK e he
    let u' : V(K) := ⟨u, K.mem_vertexSet_of_mem_edgeSet he hue⟩
    have hu_img : (f u' : V) ∈ e' ∩ S :=
      ⟨hsub (mem_mapVertexSet_iff.mpr ⟨u', hue, rfl⟩),
        hf (mem_rangeVertices_iff.mpr ⟨u', rfl⟩)⟩
    refine ⟨e' ∩ S, mem_trace_edgeSet_iff.mpr ⟨e', he', ⟨_, hu_img⟩, rfl⟩, fun _ hw ↦ ?_⟩
    obtain ⟨v, hv, rfl⟩ := mem_mapVertexSet_iff.mp hw
    exact ⟨hsub (mem_mapVertexSet_iff.mpr ⟨v, hv, rfl⟩),
      hf (mem_rangeVertices_iff.mpr ⟨v, rfl⟩)⟩
/-- Evaluating `f.factorThroughTrace` yields the same underlying vertex as `f`. -/
theorem factorThroughTrace_apply {K : _root_.Hypergraph U} {G : _root_.Hypergraph V} (f : Hom K G)
    (hK : K.HasNonemptyEdges) (S : Set V) (hf : f.rangeVertices ⊆ S) (v : V(K)) :
    (f.factorThroughTrace hK S hf v : V) = f v := rfl
@[simp] theorem traceInclusion_comp_factorThroughTrace {K : _root_.Hypergraph U}
  {G : _root_.Hypergraph V}
    (f : Hom K G) (hK : K.HasNonemptyEdges) (S : Set V) (hf : f.rangeVertices ⊆ S) :
    (traceInclusion G S).comp (f.factorThroughTrace hK S hf) = f := by ext v; rfl
/-- Uniqueness of the universal factorization through `G.trace S`. -/
theorem factorThroughTrace_unique {K : _root_.Hypergraph U} {G : _root_.Hypergraph V} (f : Hom K G)
    (hK : K.HasNonemptyEdges) (S : Set V) (hf : f.rangeVertices ⊆ S)
    {g : Hom K (G.trace S)} (hg : (traceInclusion G S).comp g = f) :
    g = f.factorThroughTrace hK S hf := by
  ext v
  exact congrArg Subtype.val (traceInclusion_injective G S ((DFunLike.congr_fun hg v).trans
    (DFunLike.congr_fun (traceInclusion_comp_factorThroughTrace f hK S hf).symm v)))

end Hom

/-- Trace union of `G₁` and `G₂` inside `G`, defined as `G.trace (V(G₁) ∪ V(G₂))`. -/
@[expose] def traceUnion (G G₁ G₂ : _root_.Hypergraph V) : _root_.Hypergraph V :=
  G.trace (V(G₁) ∪ V(G₂))
lemma traceUnion_def (G G₁ G₂ : _root_.Hypergraph V) :
    traceUnion G G₁ G₂ = G.trace (V(G₁) ∪ V(G₂)) := rfl
@[simp] theorem traceUnion_vertexSet (G G₁ G₂ : _root_.Hypergraph V) :
    V(traceUnion G G₁ G₂) = V(G) ∩ (V(G₁) ∪ V(G₂)) := rfl
/-- Trace intersection of `G₁` and `G₂` inside `G`, defined as `G.trace (V(G₁) ∩ V(G₂))`. -/
@[expose] def traceInter (G G₁ G₂ : _root_.Hypergraph V) : _root_.Hypergraph V :=
  G.trace (V(G₁) ∩ V(G₂))
lemma traceInter_def (G G₁ G₂ : _root_.Hypergraph V) :
    traceInter G G₁ G₂ = G.trace (V(G₁) ∩ V(G₂)) := rfl
@[simp] theorem traceInter_vertexSet (G G₁ G₂ : _root_.Hypergraph V) :
    V(traceInter G G₁ G₂) = V(G) ∩ (V(G₁) ∩ V(G₂)) := rfl
/-- Trace difference `G.traceDiff G₁`, defined as `G.trace (V(G) \ V(G₁))`. -/
@[expose] def traceDiff (G G₁ : _root_.Hypergraph V) : _root_.Hypergraph V := G.trace (V(G) \ V(G₁))
lemma traceDiff_def (G G₁ : _root_.Hypergraph V) : traceDiff G G₁ = G.trace (V(G) \ V(G₁)) := rfl
@[simp] theorem traceDiff_vertexSet (G G₁ : _root_.Hypergraph V) :
    V(traceDiff G G₁) = V(G) \ V(G₁) := by
  rw [traceDiff_def, trace_vertexSet, Set.inter_eq_right.mpr Set.sdiff_subset]

/-- The *edge-dual hypergraph* `G.edgeDual` on `Set V` with vertices `E(G)` and hyperedges
`G.incEdges v` for non-isolated vertices `v ∈ V(G)`. -/
@[expose] def edgeDual (G : _root_.Hypergraph V) : _root_.Hypergraph (Set V) where
  vertexSet := E(G)
  edgeSet := {s : Set (Set V) | ∃ v ∈ V(G), ¬ G.IsIsolated v ∧ s = G.incEdges v}
  subset_vertexSet_of_mem_edgeSet' := by rintro _ ⟨v, -, -, rfl⟩; exact G.incEdges_subset_edgeSet v
lemma edgeDual_def (G : _root_.Hypergraph V) :
    edgeDual G = ⟨E(G), {s : Set (Set V) | ∃ v ∈ V(G), ¬ G.IsIsolated v ∧ s = G.incEdges v},
      fun _ hs ↦ (edgeDual G).subset_vertexSet_of_mem_edgeSet hs⟩ := rfl
@[simp] theorem edgeDual_vertexSet (G : _root_.Hypergraph V) : V(edgeDual G) = E(G) := rfl
@[grind =] theorem mem_edgeDual_edgeSet_iff {G : _root_.Hypergraph V} {s : Set (Set V)} :
    s ∈ E(edgeDual G) ↔ ∃ v ∈ V(G), ¬ G.IsIsolated v ∧ s = G.incEdges v := Iff.rfl

end WeakSubhypergraphsAndTraces

section ClosureAndInterior

variable {V W : Type*}

/-- A hypergraph `G` *has no isolated vertices* if no vertex `v ∈ V(G)` is isolated in `G`. -/
@[expose] def NoIsolatedVertices (G : _root_.Hypergraph V) : Prop := ∀ v ∈ V(G), ¬ G.IsIsolated v
lemma noIsolatedVertices_def (G : _root_.Hypergraph V) :
    NoIsolatedVertices G ↔ ∀ v ∈ V(G), ¬ G.IsIsolated v := Iff.rfl
/-- `G.NoIsolatedVertices` holds iff every `v ∈ V(G)` belongs to at least one hyperedge in
`E(G)`. -/
theorem noIsolatedVertices_iff_exists_mem_edgeSet {G : _root_.Hypergraph V} :
    NoIsolatedVertices G ↔ ∀ v ∈ V(G), ∃ e ∈ E(G), v ∈ e := by
  simp [noIsolatedVertices_def, IsIsolated]
/-- `G.NoIsolatedVertices` holds iff `⋃₀ E(G) = V(G)`. -/
theorem noIsolatedVertices_iff_sUnion_eq {G : _root_.Hypergraph V} :
    NoIsolatedVertices G ↔ ⋃₀ E(G) = V(G) :=
  sUnion_edgeSet_eq_vertexSet_iff_all_vertex_not_isolated.symm

/-- The *closed neighborhood* `{y ∈ V(G) | G.Adj x y}` of `x : V` in `G`. -/
@[expose] def closedNeighborhood (G : _root_.Hypergraph V) (x : V) : Set V := {y ∈ V(G) | G.Adj x y}
lemma closedNeighborhood_def (G : _root_.Hypergraph V) (x : V) :
    closedNeighborhood G x = {y ∈ V(G) | G.Adj x y} := rfl
@[grind =] theorem mem_closedNeighborhood_iff {G : _root_.Hypergraph V} {x y : V} :
    y ∈ closedNeighborhood G x ↔ y ∈ V(G) ∧ G.Adj x y := Iff.rfl
/-- Every closed neighborhood is contained in `V(G)`. -/
theorem closedNeighborhood_subset_vertexSet (G : _root_.Hypergraph V) (x : V) :
    closedNeighborhood G x ⊆ V(G) := fun _ h ↦ h.1

/-- The *hypergraph closure* of `S : Set V` in `G`: vertices in `V(G)` lying in some hyperedge
meeting `S`. -/
@[expose] def closureSet (G : _root_.Hypergraph V) (S : Set V) : Set V :=
  {v ∈ V(G) | ∃ e ∈ E(G), v ∈ e ∧ (e ∩ S).Nonempty}
lemma closureSet_def (G : _root_.Hypergraph V) (S : Set V) :
    closureSet G S = {v ∈ V(G) | ∃ e ∈ E(G), v ∈ e ∧ (e ∩ S).Nonempty} := rfl
@[grind =] theorem mem_closureSet_iff {G : _root_.Hypergraph V} {S : Set V} {v : V} :
    v ∈ closureSet G S ↔ v ∈ V(G) ∧ ∃ e ∈ E(G), v ∈ e ∧ (e ∩ S).Nonempty := Iff.rfl
/-- Every closure set `G.closureSet S` is contained in `V(G)`. -/
theorem closureSet_subset_vertexSet (G : _root_.Hypergraph V) (S : Set V) : closureSet G S ⊆ V(G) :=
  fun _ h ↦ h.1
@[simp] theorem closureSet_singleton_eq_closedNeighborhood (G : _root_.Hypergraph V) (x : V) :
    closureSet G {x} = closedNeighborhood G x := by
  ext y; simp only [mem_closureSet_iff, mem_closedNeighborhood_iff, Adj]
  exact and_congr_right fun _ ↦ exists_congr fun e ↦ and_congr_right fun _ ↦
    ⟨fun ⟨hy, _, hze, hzx⟩ ↦ ⟨hzx ▸ hze, hy⟩, fun ⟨hx, hy⟩ ↦ ⟨hy, x, hx, rfl⟩⟩
/-- Monotonicity of `G.closureSet` under set inclusion. -/
theorem closureSet_mono (G : _root_.Hypergraph V) {S T : Set V} (hST : S ⊆ T) :
    closureSet G S ⊆ closureSet G T := by
  rintro v ⟨hv, e, he, hve, w, hwe, hwS⟩; exact ⟨hv, e, he, hve, w, hwe, hST hwS⟩
@[simp] theorem closureSet_empty (G : _root_.Hypergraph V) : closureSet G ∅ = ∅ := by
  ext v; simp [mem_closureSet_iff]

private theorem closureSet_inter_vertexSet (G : _root_.Hypergraph V) (S : Set V) :
    closureSet G (V(G) ∩ S) = closureSet G S := by
  ext v; simp only [mem_closureSet_iff]
  refine and_congr_right fun _ ↦ exists_congr fun e ↦ and_congr_right fun he ↦
    and_congr_right fun _ ↦ ?_
  rw [show e ∩ (V(G) ∩ S) = e ∩ S from by ext w; exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, G.mem_vertexSet_of_mem_edgeSet he h1, h2⟩⟩]

/-- The *hypergraph interior* `V(G) \ G.closureSet (V(G) \ S)` of `S : Set V` in `G`. -/
@[expose] def interiorSet (G : _root_.Hypergraph V) (S : Set V) : Set V :=
  V(G) \ closureSet G (V(G) \ S)
lemma interiorSet_def (G : _root_.Hypergraph V) (S : Set V) :
    interiorSet G S = V(G) \ closureSet G (V(G) \ S) := rfl
@[grind =] theorem mem_interiorSet_iff {G : _root_.Hypergraph V} {S : Set V} {v : V} :
    v ∈ interiorSet G S ↔ v ∈ V(G) ∧ ∀ e ∈ E(G), v ∈ e → e ⊆ S := by
  rw [interiorSet_def]; simp only [Set.mem_sdiff, mem_closureSet_iff]
  refine and_congr_right fun hv ↦ ⟨fun h e he hve w hwe ↦ ?_, fun h ⟨_, e, he, hve, w, hwe,
      _, hwS⟩ ↦ hwS (h e he hve hwe)⟩
  by_contra hwS; exact h ⟨hv, e, he, hve, w, hwe, G.mem_vertexSet_of_mem_edgeSet he hwe, hwS⟩
/-- Every interior set `G.interiorSet S` is contained in `V(G)`. -/
theorem interiorSet_subset_vertexSet (G : _root_.Hypergraph V) (S : Set V) : interiorSet G S ⊆ V(G)
    :=
  Set.sdiff_subset
/-- Monotonicity of `G.interiorSet` under set inclusion. -/
theorem interiorSet_mono (G : _root_.Hypergraph V) {S T : Set V} (hST : S ⊆ T) :
    interiorSet G S ⊆ interiorSet G T := fun _ hv ↦
  let ⟨hvV, h⟩ := mem_interiorSet_iff.mp hv
  mem_interiorSet_iff.mpr ⟨hvV, fun e he hve ↦ (h e he hve).trans hST⟩
/-- Interior-closure duality on complements of subsets `S ⊆ V(G)`. -/
theorem interiorSet_sdiff {G : _root_.Hypergraph V} {S : Set V} (hS : S ⊆ V(G)) :
    interiorSet G (V(G) \ S) = V(G) \ closureSet G S := by
  rw [interiorSet_def, sdiff_sdiff_eq_self hS]
/-- Complement of the interior equals the closure of the complement. -/
theorem sdiff_interiorSet (G : _root_.Hypergraph V) (S : Set V) :
    V(G) \ interiorSet G S = closureSet G (V(G) \ S) := by
  rw [interiorSet_def, sdiff_sdiff_eq_self (closureSet_subset_vertexSet G _)]

private lemma union_eq_iff_sdiff_subset {U A B : Set V} (hA : A ⊆ U) (hB : B ⊆ U) :
    A ∪ B = U ↔ U \ B ⊆ A := by
  refine ⟨fun hun v hv ↦ (hun ▸ hv.1).resolve_right hv.2, fun hsub ↦ Set.Subset.antisymm
    (Set.union_subset hA hB) fun v hvU ↦
      (Classical.em (v ∈ B)).elim Or.inr fun hvB ↦ Or.inl (hsub ⟨hvU, hvB⟩)⟩
/-- Interior-cover characterization via closure inclusion. -/
theorem union_interiorSet_eq_iff (G : _root_.Hypergraph V) (S T : Set V) :
    interiorSet G S ∪ interiorSet G T = V(G) ↔ closureSet G (V(G) \ T) ⊆ interiorSet G S := by
  rw [← sdiff_interiorSet G T]
  exact union_eq_iff_sdiff_subset (interiorSet_subset_vertexSet G S)
    (interiorSet_subset_vertexSet G T)

/-- A non-isolated vertex `v ∈ S ∩ V(G)` belongs to `G.closureSet S`. -/
theorem mem_closureSet_of_not_isIsolated {G : _root_.Hypergraph V} {S : Set V} {v : V}
    (hvS : v ∈ S) (hvV : v ∈ V(G)) (hiso : ¬ G.IsIsolated v) : v ∈ closureSet G S := by
  obtain ⟨e, he, hve⟩ := by simpa [IsIsolated] using hiso
  exact mem_closureSet_iff.mpr ⟨hvV, e, he, hve, v, hve, hvS⟩
/-- If every vertex in `S ⊆ V(G)` is non-isolated, then `S ⊆ closureSet G S`. -/
theorem closureSet_subset_of_forall_not_isIsolated {G : _root_.Hypergraph V} {S : Set V}
    (hS : S ⊆ V(G)) (hiso : ∀ v ∈ S, ¬ G.IsIsolated v) : S ⊆ closureSet G S :=
  fun v hvS ↦ mem_closureSet_of_not_isIsolated hvS (hS hvS) (hiso v hvS)
/-- Unconditionally, `closureSet G S ⊆ closureSet G (closureSet G S)`. -/
theorem closureSet_subset_closureSet_closureSet (G : _root_.Hypergraph V) (S : Set V) :
    closureSet G S ⊆ closureSet G (closureSet G S) := by
  rintro v ⟨hvV, e, he, hve, w, hwe, hwS⟩
  exact ⟨hvV, e, he, hve, v, hve, hvV, e, he, hve, w, hwe, hwS⟩
/-- Under `G.NoIsolatedVertices`, every subset `S ⊆ V(G)` satisfies `S ⊆ G.closureSet S`. -/
theorem NoIsolatedVertices.subset_closureSet {G : _root_.Hypergraph V} (hG : NoIsolatedVertices G)
    {S : Set V} (hS : S ⊆ V(G)) : S ⊆ closureSet G S :=
  closureSet_subset_of_forall_not_isIsolated hS fun v hv ↦ hG v (hS hv)
/-- A non-isolated vertex in `interiorSet G S` belongs to `S`. -/
theorem interiorSet_subset_of_not_isIsolated {G : _root_.Hypergraph V} {S : Set V} {v : V}
    (hv : v ∈ interiorSet G S) (hiso : ¬ G.IsIsolated v) : v ∈ S := by
  obtain ⟨_, h⟩ := mem_interiorSet_iff.mp hv
  obtain ⟨e, he, hve⟩ := by simpa [IsIsolated] using hiso
  exact h e he hve hve
/-- If every vertex in `V(G) \ S` is non-isolated, then `interiorSet G S ⊆ S`. -/
theorem interiorSet_subset_of_sdiff_not_isIsolated {G : _root_.Hypergraph V} {S : Set V}
    (hiso : ∀ v ∈ V(G) \ S, ¬ G.IsIsolated v) : interiorSet G S ⊆ S := fun v hv ↦ by
  by_contra hvS
  exact hvS (interiorSet_subset_of_not_isIsolated hv
    (hiso v ⟨(mem_interiorSet_iff.mp hv).1, hvS⟩))
/-- Under `G.NoIsolatedVertices`, `G.interiorSet S ⊆ S` for every `S : Set V`. -/
theorem NoIsolatedVertices.interiorSet_subset {G : _root_.Hypergraph V} (hG : NoIsolatedVertices G)
    (S : Set V) : interiorSet G S ⊆ S :=
  interiorSet_subset_of_sdiff_not_isIsolated fun v hv ↦ hG v hv.1

/-- Iterated $k$-level hypergraph closure `G.iterClosureSet k S`. -/
@[expose] def iterClosureSet (G : _root_.Hypergraph V) : ℕ → Set V → Set V
  | 0, S => V(G) ∩ S
  | k + 1, S => iterClosureSet G k (closureSet G S)
@[simp] theorem iterClosureSet_zero (G : _root_.Hypergraph V) (S : Set V) :
    iterClosureSet G 0 S = V(G) ∩ S := rfl
@[simp high] theorem iterClosureSet_one (G : _root_.Hypergraph V) (S : Set V) :
    iterClosureSet G 1 S = closureSet G S :=
  Set.inter_eq_right.mpr (closureSet_subset_vertexSet G S)
/-- Left-step recurrence for `PaperLib.Hypergraph.iterClosureSet`. -/
theorem iterClosureSet_succ_left (G : _root_.Hypergraph V) (k : ℕ) (S : Set V) :
    iterClosureSet G (k + 1) S = iterClosureSet G k (closureSet G S) := rfl
@[simp] theorem iterClosureSet_succ_right (G : _root_.Hypergraph V) (k : ℕ) (S : Set V) :
    iterClosureSet G (k + 1) S = closureSet G (iterClosureSet G k S) := by
  induction k generalizing S with
  | zero => rw [iterClosureSet_succ_left, iterClosureSet_zero, iterClosureSet_zero,
      Set.inter_eq_right.mpr (closureSet_subset_vertexSet G S), closureSet_inter_vertexSet]
  | succ k ih => rw [iterClosureSet_succ_left, ih, iterClosureSet_succ_left]
/-- Every iterated closure `G.iterClosureSet k S` is contained in `V(G)`. -/
theorem iterClosureSet_subset_vertexSet (G : _root_.Hypergraph V) (k : ℕ) (S : Set V) :
    iterClosureSet G k S ⊆ V(G) := by
  cases k with
  | zero => exact Set.inter_subset_left
  | succ k => rw [iterClosureSet_succ_right]; exact closureSet_subset_vertexSet G _
/-- Monotonicity of `G.iterClosureSet k` in the set argument. -/
theorem iterClosureSet_mono (G : _root_.Hypergraph V) (k : ℕ) {S T : Set V} (hST : S ⊆ T) :
    iterClosureSet G k S ⊆ iterClosureSet G k T := by
  induction k with
  | zero => exact Set.inter_subset_inter_right V(G) hST
  | succ k ih =>
    rw [iterClosureSet_succ_right, iterClosureSet_succ_right]; exact closureSet_mono G ih

/-- Iterated $k$-level hypergraph interior `G.iterInteriorSet k S`. -/
@[expose] def iterInteriorSet (G : _root_.Hypergraph V) : ℕ → Set V → Set V
  | 0, S => V(G) ∩ S
  | k + 1, S => iterInteriorSet G k (interiorSet G S)
@[simp] theorem iterInteriorSet_zero (G : _root_.Hypergraph V) (S : Set V) :
    iterInteriorSet G 0 S = V(G) ∩ S := rfl
@[simp high] theorem iterInteriorSet_one (G : _root_.Hypergraph V) (S : Set V) :
    iterInteriorSet G 1 S = interiorSet G S :=
  Set.inter_eq_right.mpr (interiorSet_subset_vertexSet G S)
/-- Left-step recurrence for `PaperLib.Hypergraph.iterInteriorSet`. -/
theorem iterInteriorSet_succ_left (G : _root_.Hypergraph V) (k : ℕ) (S : Set V) :
    iterInteriorSet G (k + 1) S = iterInteriorSet G k (interiorSet G S) := rfl
@[simp] theorem iterInteriorSet_succ_right (G : _root_.Hypergraph V) (k : ℕ) (S : Set V) :
    iterInteriorSet G (k + 1) S = interiorSet G (iterInteriorSet G k S) := by
  induction k generalizing S with
  | zero =>
    rw [iterInteriorSet_succ_left, iterInteriorSet_zero, iterInteriorSet_zero,
      Set.inter_eq_right.mpr (interiorSet_subset_vertexSet G S), interiorSet_def, interiorSet_def]
    congr 2; ext v; simp
  | succ k ih => rw [iterInteriorSet_succ_left, ih, iterInteriorSet_succ_left]
/-- Every iterated interior `G.iterInteriorSet k S` is contained in `V(G)`. -/
theorem iterInteriorSet_subset_vertexSet (G : _root_.Hypergraph V) (k : ℕ) (S : Set V) :
    iterInteriorSet G k S ⊆ V(G) := by
  cases k with
  | zero => exact Set.inter_subset_left
  | succ k => rw [iterInteriorSet_succ_right]; exact interiorSet_subset_vertexSet G _
/-- Monotonicity of `G.iterInteriorSet k` in the set argument. -/
theorem iterInteriorSet_mono (G : _root_.Hypergraph V) (k : ℕ) {S T : Set V} (hST : S ⊆ T) :
    iterInteriorSet G k S ⊆ iterInteriorSet G k T := by
  induction k with
  | zero => exact Set.inter_subset_inter_right V(G) hST
  | succ k ih =>
    rw [iterInteriorSet_succ_right, iterInteriorSet_succ_right]; exact interiorSet_mono G ih
/-- Iterated interior-closure duality on complements of subsets `S ⊆ V(G)`. -/
theorem iterInteriorSet_sdiff (G : _root_.Hypergraph V) (k : ℕ) {S : Set V} (hS : S ⊆ V(G)) :
    iterInteriorSet G k (V(G) \ S) = V(G) \ iterClosureSet G k S := by
  induction k with
  | zero => rw [iterInteriorSet_zero, iterClosureSet_zero,
      Set.inter_eq_right.mpr Set.sdiff_subset, Set.inter_eq_right.mpr hS]
  | succ k ih => rw [iterInteriorSet_succ_right, ih,
      interiorSet_sdiff (iterClosureSet_subset_vertexSet G k S), iterClosureSet_succ_right]
/-- Complement of the iterated interior equals the iterated closure of the complement. -/
theorem sdiff_iterInteriorSet (G : _root_.Hypergraph V) (k : ℕ) (S : Set V) :
    V(G) \ iterInteriorSet G k S = iterClosureSet G k (V(G) \ S) := by
  induction k with
  | zero => rw [iterInteriorSet_zero, iterClosureSet_zero]; ext v; simp
  | succ k ih => rw [iterInteriorSet_succ_right, sdiff_interiorSet, ih, iterClosureSet_succ_right]
/-- Iterated interior-cover characterization via iterated closure inclusion. -/
theorem union_iterInteriorSet_eq_iff (G : _root_.Hypergraph V) (k : ℕ) (S T : Set V) :
    iterInteriorSet G k S ∪ iterInteriorSet G k T = V(G) ↔
      iterClosureSet G k (V(G) \ T) ⊆ iterInteriorSet G k S := by
  rw [← sdiff_iterInteriorSet G k T]
  exact union_eq_iff_sdiff_subset (iterInteriorSet_subset_vertexSet G k S)
    (iterInteriorSet_subset_vertexSet G k T)
/-- Unconditionally, `G.iterClosureSet k S` is monotone in `k ≥ 1`. -/
theorem iterClosureSet_mono_index_of_pos (G : _root_.Hypergraph V) {k m : ℕ} (hk : 1 ≤ k)
    (hkm : k ≤ m) (S : Set V) : iterClosureSet G k S ⊆ iterClosureSet G m S := by
  induction hkm with
  | refl => exact Set.Subset.rfl
  | @step m hm ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (hk.trans hm))
    refine ih.trans ?_
    rw [iterClosureSet_succ_right G (j + 1), iterClosureSet_succ_right G j]
    exact closureSet_subset_closureSet_closureSet G _
/-- If every vertex in `S ⊆ V(G)` is non-isolated, `G.iterClosureSet k S` is monotone in `k`. -/
theorem iterClosureSet_mono_index_of_forall_not_isIsolated {G : _root_.Hypergraph V}
    {S : Set V} (hS : S ⊆ V(G)) (hiso : ∀ v ∈ S, ¬ G.IsIsolated v)
    {k m : ℕ} (hkm : k ≤ m) : iterClosureSet G k S ⊆ iterClosureSet G m S := by
  rcases k with _ | k
  · rcases m with _ | m
    · exact Set.Subset.rfl
    · have h01 : iterClosureSet G 0 S ⊆ iterClosureSet G 1 S := by
        rw [iterClosureSet_zero, Set.inter_eq_right.mpr hS, iterClosureSet_one]
        exact closureSet_subset_of_forall_not_isIsolated hS hiso
      exact h01.trans
        (iterClosureSet_mono_index_of_pos G le_rfl (Nat.succ_le_succ (Nat.zero_le m)) S)
  · exact iterClosureSet_mono_index_of_pos G (Nat.succ_pos k) hkm S
/-- Unconditionally, `G.iterInteriorSet k S` is antitone in `k ≥ 1`. -/
theorem iterInteriorSet_antitone_index_of_pos (G : _root_.Hypergraph V) {k m : ℕ} (hk : 1 ≤ k)
    (hkm : k ≤ m) (S : Set V) : iterInteriorSet G m S ⊆ iterInteriorSet G k S := by
  intro v hv
  have hvV := iterInteriorSet_subset_vertexSet G m S hv
  have hnot : v ∉ iterClosureSet G m (V(G) \ S) := by
    rw [← sdiff_iterInteriorSet]
    exact fun h ↦ h.2 hv
  by_contra hnk
  exact hnot (iterClosureSet_mono_index_of_pos G hk hkm (V(G) \ S)
    (by rw [← sdiff_iterInteriorSet]; exact ⟨hvV, hnk⟩))
/-- Under `G.NoIsolatedVertices`, `G.iterClosureSet k S` is monotone in `k`. -/
theorem NoIsolatedVertices.iterClosureSet_mono_index {G : _root_.Hypergraph V}
    (hG : NoIsolatedVertices G)
    {k m : ℕ} (hkm : k ≤ m) (S : Set V) : iterClosureSet G k S ⊆ iterClosureSet G m S := by
  induction hkm with
  | refl => exact Set.Subset.rfl
  | @step m _ ih => refine ih.trans ?_; rw [iterClosureSet_succ_right]
                    exact hG.subset_closureSet (iterClosureSet_subset_vertexSet G m S)
/-- Under `G.NoIsolatedVertices`, `G.iterInteriorSet k S` is antitone in `k`. -/
theorem NoIsolatedVertices.iterInteriorSet_antitone_index {G : _root_.Hypergraph V}
    (hG : NoIsolatedVertices G) {k m : ℕ} (hkm : k ≤ m) (S : Set V) :
    iterInteriorSet G m S ⊆ iterInteriorSet G k S := by
  induction hkm with
  | refl => exact Set.Subset.rfl
  | @step m _ ih => refine Set.Subset.trans ?_ ih; rw [iterInteriorSet_succ_right]
                    exact hG.interiorSet_subset _

/-- The trace subhypergraph on `G.closedNeighborhood x`. -/
@[expose] def neighborhoodSub (G : _root_.Hypergraph V) (x : V) : _root_.Hypergraph V :=
  G.trace (closedNeighborhood G x)
lemma neighborhoodSub_def (G : _root_.Hypergraph V) (x : V) :
    neighborhoodSub G x = G.trace (closedNeighborhood G x) := rfl
@[simp] theorem neighborhoodSub_vertexSet (G : _root_.Hypergraph V) (x : V) :
    V(neighborhoodSub G x) = closedNeighborhood G x :=
  Set.inter_eq_right.mpr (closedNeighborhood_subset_vertexSet G x)
/-- The trace subhypergraph on `G.closureSet S`. -/
@[expose] def closureSub (G : _root_.Hypergraph V) (S : Set V) : _root_.Hypergraph V :=
  G.trace (closureSet G S)
lemma closureSub_def (G : _root_.Hypergraph V) (S : Set V) :
    closureSub G S = G.trace (closureSet G S) := rfl
@[simp] theorem closureSub_vertexSet (G : _root_.Hypergraph V) (S : Set V) :
    V(closureSub G S) = closureSet G S := Set.inter_eq_right.mpr (closureSet_subset_vertexSet G S)
/-- The trace subhypergraph on `G.interiorSet S`. -/
@[expose] def interiorSub (G : _root_.Hypergraph V) (S : Set V) : _root_.Hypergraph V :=
  G.trace (interiorSet G S)
lemma interiorSub_def (G : _root_.Hypergraph V) (S : Set V) :
    interiorSub G S = G.trace (interiorSet G S) := rfl
@[simp] theorem interiorSub_vertexSet (G : _root_.Hypergraph V) (S : Set V) :
    V(interiorSub G S) = interiorSet G S :=
  Set.inter_eq_right.mpr (interiorSet_subset_vertexSet G S)
/-- The trace subhypergraph on `G.iterClosureSet k S`. -/
@[expose] def iterClosureSub (G : _root_.Hypergraph V) (k : ℕ) (S : Set V) : _root_.Hypergraph V :=
  G.trace (iterClosureSet G k S)
lemma iterClosureSub_def (G : _root_.Hypergraph V) (k : ℕ) (S : Set V) :
    iterClosureSub G k S = G.trace (iterClosureSet G k S) := rfl
@[simp] theorem iterClosureSub_vertexSet (G : _root_.Hypergraph V) (k : ℕ) (S : Set V) :
    V(iterClosureSub G k S) = iterClosureSet G k S :=
  Set.inter_eq_right.mpr (iterClosureSet_subset_vertexSet G k S)
/-- The trace subhypergraph on `G.iterInteriorSet k S`. -/
@[expose] def iterInteriorSub (G : _root_.Hypergraph V) (k : ℕ) (S : Set V) : _root_.Hypergraph V :=
  G.trace (iterInteriorSet G k S)
lemma iterInteriorSub_def (G : _root_.Hypergraph V) (k : ℕ) (S : Set V) :
    iterInteriorSub G k S = G.trace (iterInteriorSet G k S) := rfl
@[simp] theorem iterInteriorSub_vertexSet (G : _root_.Hypergraph V) (k : ℕ) (S : Set V) :
    V(iterInteriorSub G k S) = iterInteriorSet G k S :=
  Set.inter_eq_right.mpr (iterInteriorSet_subset_vertexSet G k S)

/-- Hypergraph morphisms map closures into closures of images. -/
theorem Hom.mapVertexSet_closureSet_subset {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
    (f : Hom G H) (S : Set V) :
    mapVertexSet f (closureSet G S) ⊆ closureSet H (mapVertexSet f S) := by
  intro w hw; obtain ⟨v, hvcl, rfl⟩ := mem_mapVertexSet_iff.mp hw
  obtain ⟨-, e, he, hve, u, hue, huS⟩ := mem_closureSet_iff.mp hvcl
  obtain ⟨e', he', hsub⟩ := f.map_edge he
  let u' : V(G) := ⟨u, G.mem_vertexSet_of_mem_edgeSet he hue⟩
  exact mem_closureSet_iff.mpr ⟨(f v).2, e', he',
    hsub (mem_mapVertexSet_iff.mpr ⟨v, hve, rfl⟩),
    (f u' : W), hsub (mem_mapVertexSet_iff.mpr ⟨u', hue, rfl⟩),
    mem_mapVertexSet_iff.mpr ⟨u', huS, rfl⟩⟩
/-- Hypergraph morphisms map closed neighborhoods into closed neighborhoods of image vertices. -/
theorem Hom.mapVertexSet_closedNeighborhood_subset {G : _root_.Hypergraph V}
    {H : _root_.Hypergraph W}
    (f : Hom G H) {x : V} (hx : x ∈ V(G)) :
    mapVertexSet f (closedNeighborhood G x) ⊆ closedNeighborhood H (f ⟨x, hx⟩ : W) := by
  rw [← closureSet_singleton_eq_closedNeighborhood]
  refine (f.mapVertexSet_closureSet_subset {x}).trans ?_
  have hs : ({(⟨x, hx⟩ : V(G)).1} : Set V) = {x} := rfl
  rw [← hs, mapVertexSet_singleton, closureSet_singleton_eq_closedNeighborhood]
/-- If `(f x : W) ∈ H.iterInteriorSet (k + 1) A`, then `mapVertexSet f (G.closedNeighborhood x)`
lies in `iterInteriorSet H k A`. -/
theorem Hom.map_closedNeighborhood_subset_iterInteriorSet {G : _root_.Hypergraph V}
    {H : _root_.Hypergraph W}
    (f : Hom G H) {x : V(G)} {k : ℕ} {A : Set W}
    (hfx : (f x : W) ∈ iterInteriorSet H (k + 1) A) :
    mapVertexSet f (closedNeighborhood G x) ⊆ iterInteriorSet H k A := by
  intro w hw; obtain ⟨y, hyN, rfl⟩ := mem_mapVertexSet_iff.mp hw
  obtain ⟨e', he', hfx_e', hfy_e'⟩ := f.map_adj (mem_closedNeighborhood_iff.mp hyN).2 x.2 y.2
  rw [iterInteriorSet_succ_right] at hfx; exact (mem_interiorSet_iff.mp hfx).2 e' he' hfx_e' hfy_e'
/-- If `G.Adj x y` and `(f ⟨x, hx⟩ : W) ∈ H.iterInteriorSet (k + 1) A`, then
`(f ⟨y, hy⟩ : W) ∈ iterInteriorSet H k A`. -/
theorem Hom.mem_iterInteriorSet_of_adj {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
    (f : Hom G H) {x y : V} (hadj : G.Adj x y) (hx : x ∈ V(G)) (hy : y ∈ V(G))
    {k : ℕ} {A : Set W} (hfx : (f ⟨x, hx⟩ : W) ∈ iterInteriorSet H (k + 1) A) :
    (f ⟨y, hy⟩ : W) ∈ iterInteriorSet H k A :=
  f.map_closedNeighborhood_subset_iterInteriorSet hfx
    (mem_mapVertexSet_iff.mpr ⟨⟨y, hy⟩, mem_closedNeighborhood_iff.mpr ⟨hy, hadj⟩, rfl⟩)

end ClosureAndInterior

section SConnectivity

variable {V : Type*}

/-- An *$s$-path* in `G`: a nonempty list of hyperedges in `E(G)` whose consecutive intersections
have `encard ≥ s` without containment. -/
@[expose] def IsSPath (G : _root_.Hypergraph V) (s : ℕ) (L : List (Set V)) : Prop :=
  L ≠ [] ∧ (∀ e ∈ L, e ∈ E(G)) ∧
    L.IsChain (fun e₁ e₂ ↦ (s : ℕ∞) ≤ (e₁ ∩ e₂).encard ∧ ¬ e₁ ⊆ e₂)
lemma isSPath_def (G : _root_.Hypergraph V) (s : ℕ) (L : List (Set V)) :
    IsSPath G s L ↔ L ≠ [] ∧ (∀ e ∈ L, e ∈ E(G)) ∧
      L.IsChain (fun e₁ e₂ ↦ (s : ℕ∞) ≤ (e₁ ∩ e₂).encard ∧ ¬ e₁ ⊆ e₂) := Iff.rfl
@[grind =] theorem isSPath_iff {G : _root_.Hypergraph V} {s : ℕ} {L : List (Set V)} :
    IsSPath G s L ↔ L ≠ [] ∧ (∀ e ∈ L, e ∈ E(G)) ∧
      L.IsChain (fun e₁ e₂ ↦ (s : ℕ∞) ≤ (e₁ ∩ e₂).encard ∧ ¬ e₁ ⊆ e₂) := Iff.rfl
/-- An *$s$-cycle* in `G`: `e :: es` with `es ≠ []` and `G.IsSPath s (e :: (es ++ [e]))`. -/
@[expose] def IsSCycle (G : _root_.Hypergraph V) (s : ℕ) (L : List (Set V)) : Prop :=
  match L with | [] => False | e :: es => es ≠ [] ∧ IsSPath G s (e :: (es ++ [e]))
lemma isSCycle_def (G : _root_.Hypergraph V) (s : ℕ) (L : List (Set V)) :
    IsSCycle G s L ↔ match L with
      | [] => False | e :: es => es ≠ [] ∧ IsSPath G s (e :: (es ++ [e])) := Iff.rfl
/-- `G` is *$s$-connected* if every pair of hyperedges in `E(G)` is joined by an $s$-path. -/
@[expose] def IsSConnected (G : _root_.Hypergraph V) (s : ℕ) : Prop :=
  ∀ e₁ ∈ E(G), ∀ e₂ ∈ E(G), ∃ L, IsSPath G s L ∧ L.head? = some e₁ ∧ L.getLast? = some e₂
lemma isSConnected_def (G : _root_.Hypergraph V) (s : ℕ) :
    IsSConnected G s ↔ ∀ e₁ ∈ E(G), ∀ e₂ ∈ E(G),
      ∃ L, IsSPath G s L ∧ L.head? = some e₁ ∧ L.getLast? = some e₂ := Iff.rfl
/-- Monotonicity of `IsSPath` as `s` decreases. -/
theorem IsSPath.mono {G : _root_.Hypergraph V} {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) {L : List (Set V)}
    (hL : IsSPath G s₂ L) : IsSPath G s₁ L :=
  ⟨hL.1, hL.2.1, hL.2.2.imp fun _ _ h ↦ ⟨(Nat.cast_le.mpr hs).trans h.1, h.2⟩⟩
/-- Monotonicity of `IsSConnected` as `s` decreases. -/
theorem IsSConnected.mono {G : _root_.Hypergraph V} {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂)
    (hG : IsSConnected G s₂) : IsSConnected G s₁ := fun e₁ he₁ e₂ he₂ ↦
  let ⟨L, hL, hh, hl⟩ := hG e₁ he₁ e₂ he₂; ⟨L, hL.mono hs, hh, hl⟩

private lemma vertReachable_of_isSPath_one {G : _root_.Hypergraph V} :
    ∀ {L : List (Set V)} {e₁ e₂ : Set V} {u v : V},
      IsSPath G 1 L → L.head? = some e₁ → L.getLast? = some e₂ →
      u ∈ e₁ → v ∈ e₂ → G.VertReachable u v
  | [], _, _, _, _, hL, _, _, _, _ => (hL.1 rfl).elim
  | [e], _, _, _, _, hL, hh, hl, hu, hv => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    simp only [List.getLast?_singleton, Option.some.injEq] at hl; subst hh; subst hl
    exact VertReachable.of_mem_edgeSet (hL.2.1 e List.mem_cons_self) hu hv
  | e :: e' :: es, _, e₂, _, _, hL, hh, hl, hu, hv => by
    simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
    have hch := List.isChain_cons_cons.mp hL.2.2
    obtain ⟨w, hwe, hwe'⟩ := Set.encard_pos.mp (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) hch.1.1)
    have hL' : IsSPath G 1 (e' :: es) :=
      ⟨List.cons_ne_nil _ _, fun f hf ↦ hL.2.1 f (List.mem_cons_of_mem e hf), hch.2⟩
    have hl' : (e' :: es).getLast? = some e₂ := by simpa [List.getLast?_cons_cons] using hl
    exact (VertReachable.of_mem_edgeSet (hL.2.1 e List.mem_cons_self) hu hwe).trans
      (vertReachable_of_isSPath_one hL' rfl hl' hwe' hv)

/-- In a $1$-connected hypergraph, vertices in hyperedges are mutually reachable. -/
theorem IsSConnected.vertReachable {G : _root_.Hypergraph V} (hG : IsSConnected G 1)
    {u v : V} {e₁ e₂ : Set V} (hu : u ∈ e₁) (he₁ : e₁ ∈ E(G))
    (hv : v ∈ e₂) (he₂ : e₂ ∈ E(G)) : G.VertReachable u v := by
  obtain ⟨L, hL, hh, hl⟩ := hG e₁ he₁ e₂ he₂; exact vertReachable_of_isSPath_one hL hh hl hu hv

end SConnectivity

section CubicalTestHypergraphs

/-- Tag selecting one of the three cubical test hypergraph families: `Γ`, `□`, or `×`. -/
inductive CubeKind | gamma | box | times deriving DecidableEq, Repr

/-- `Fintype` instance for `CubeKind`. -/
instance : Fintype CubeKind where elems := {.gamma, .box, .times}; complete k := by cases k <;> simp

/-- The $n$-dimensional $\Gamma$-hypercube on `Fin n → Fin 2`. -/
@[expose] def gammaCube (n : ℕ) : _root_.Hypergraph (Fin n → Fin 2) where
  vertexSet := Set.univ
  edgeSet := {e | ∃ a : Fin n → Fin 2, e = {v | hammingDist v a ≤ 1}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _
lemma gammaCube_def (n : ℕ) : gammaCube n =
    ⟨Set.univ, {e | ∃ a : Fin n → Fin 2, e = {v | hammingDist v a ≤ 1}},
      fun _ _ ↦ Set.subset_univ _⟩ := rfl
@[simp] theorem gammaCube_vertexSet (n : ℕ) : V(gammaCube n) = Set.univ := rfl
@[grind =] theorem mem_gammaCube_edgeSet_iff {n : ℕ} {e : Set (Fin n → Fin 2)} :
    e ∈ E(gammaCube n) ↔ ∃ a : Fin n → Fin 2, e = {v | hammingDist v a ≤ 1} := Iff.rfl

/-- The $n$-dimensional $\Box$-hypercube on `Fin n → Fin 2`. -/
@[expose] def boxCube (n : ℕ) : _root_.Hypergraph (Fin n → Fin 2) where
  vertexSet := Set.univ
  edgeSet := if n = 0 then {Set.univ} else E(cubeHypergraph 2 n)
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _
lemma boxCube_def (n : ℕ) : boxCube n =
    ⟨Set.univ, if n = 0 then {Set.univ} else E(cubeHypergraph 2 n),
      fun _ _ ↦ Set.subset_univ _⟩ := rfl
@[simp] theorem boxCube_vertexSet (n : ℕ) : V(boxCube n) = Set.univ := rfl
theorem mem_boxCube_edgeSet_iff {n : ℕ} {e : Set (Fin n → Fin 2)} :
    e ∈ E(boxCube n) ↔ (n = 0 ∧ e = Set.univ) ∨ (n ≠ 0 ∧ e ∈ E(cubeHypergraph 2 n)) := by
  by_cases hn : n = 0 <;> simp [boxCube_def, hn]

/-- The $n$-dimensional $\times$-hypercube on `Fin n → Fin 2`. -/
@[expose] def timesCube (n : ℕ) : _root_.Hypergraph (Fin n → Fin 2) where
  vertexSet := Set.univ
  edgeSet := if n = 0 then {Set.univ} else {e | ∃ u v : Fin n → Fin 2, u ≠ v ∧ e = {u, v}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _
lemma timesCube_def (n : ℕ) : timesCube n =
    ⟨Set.univ, if n = 0 then {Set.univ} else {e | ∃ u v : Fin n → Fin 2, u ≠ v ∧ e = {u, v}},
      fun _ _ ↦ Set.subset_univ _⟩ := rfl
@[simp] theorem timesCube_vertexSet (n : ℕ) : V(timesCube n) = Set.univ := rfl
theorem mem_timesCube_edgeSet_iff {n : ℕ} {e : Set (Fin n → Fin 2)} :
    e ∈ E(timesCube n) ↔
      (n = 0 ∧ e = Set.univ) ∨ (n ≠ 0 ∧ ∃ u v : Fin n → Fin 2, u ≠ v ∧ e = {u, v}) := by
  by_cases hn : n = 0 <;> simp [timesCube_def, hn]

/-- Dispatch `cube k n` to `gammaCube n`, `boxCube n`, or `timesCube n`. -/
@[expose] def cube (k : CubeKind) (n : ℕ) : _root_.Hypergraph (Fin n → Fin 2) :=
  match k with | .gamma => gammaCube n | .box => boxCube n | .times => timesCube n
lemma cube_def (k : CubeKind) (n : ℕ) : cube k n = match k with
    | .gamma => gammaCube n | .box => boxCube n | .times => timesCube n := rfl
@[simp] theorem cube_gamma (n : ℕ) : cube .gamma n = gammaCube n := rfl
@[simp] theorem cube_box (n : ℕ) : cube .box n = boxCube n := rfl
@[simp] theorem cube_times (n : ℕ) : cube .times n = timesCube n := rfl
@[simp] theorem cube_vertexSet (k : CubeKind) (n : ℕ) : V(cube k n) = Set.univ := by
  cases k <;> rfl

private lemma one_sub_ne_self_fin_two (a : Fin 2) : 1 - a ≠ a := by fin_cases a <;> decide
private lemma fin_two_eq_or_eq {a b : Fin 2} (hab : a ≠ b) (c : Fin 2) : c = a ∨ c = b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

/-- Every cubical test hypergraph `cube k n` has nonempty hyperedges. -/
theorem hasNonemptyEdges_cube (k : CubeKind) (n : ℕ) : (cube k n).HasNonemptyEdges := by
  cases k with
  | gamma => rintro _ ⟨a, rfl⟩; exact ⟨a, by simp⟩
  | box =>
    intro e he; rcases mem_boxCube_edgeSet_iff.mp he with ⟨rfl, rfl⟩ | ⟨_, he'⟩
    · exact ⟨Fin.elim0, Set.mem_univ _⟩
    · exact (isUniform_cubeHypergraph (by decide) n).hasNonemptyEdges (by decide) e he'
  | times =>
    intro e he; rcases mem_timesCube_edgeSet_iff.mp he with ⟨rfl, rfl⟩ | ⟨_, u, _, _, rfl⟩
    · exact ⟨Fin.elim0, Set.mem_univ _⟩
    · exact ⟨u, by simp⟩

/-- Every cubical test hypergraph `cube k n` has no isolated vertices. -/
theorem noIsolatedVertices_cube (k : CubeKind) (n : ℕ) : NoIsolatedVertices (cube k n) := by
  rw [noIsolatedVertices_iff_exists_mem_edgeSet]; intro v _
  cases k with
  | gamma => exact ⟨{w | hammingDist w v ≤ 1}, ⟨v, rfl⟩, by simp⟩
  | box =>
    by_cases hn : n = 0
    · subst hn; exact ⟨Set.univ, mem_boxCube_edgeSet_iff.mpr (Or.inl ⟨rfl, rfl⟩), Set.mem_univ _⟩
    · exact ⟨cubeLineEdge 2 n ⟨0, Nat.pos_of_ne_zero hn⟩ v, mem_boxCube_edgeSet_iff.mpr
        (Or.inr ⟨hn, mem_cubeHypergraph_edgeSet_iff.mpr
          ⟨by decide, ⟨0, Nat.pos_of_ne_zero hn⟩, v, rfl⟩⟩), mem_cubeLineEdge_self 2 n _ v⟩
  | times =>
    by_cases hn : n = 0
    · subst hn; exact ⟨Set.univ, mem_timesCube_edgeSet_iff.mpr (Or.inl ⟨rfl, rfl⟩), Set.mem_univ _⟩
    · let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      let w := Function.update v i0 (1 - v i0)
      have hvw : v ≠ w := fun h ↦ one_sub_ne_self_fin_two (v i0)
        (by simpa [w] using (congrFun h i0).symm)
      exact ⟨{v, w}, mem_timesCube_edgeSet_iff.mpr (Or.inr ⟨hn, v, w, hvw, rfl⟩), by simp⟩

/-- At dimension `0`, every `cube k 0` has edge set `{Set.univ}`. -/
theorem cube_zero_edgeSet (k : CubeKind) : E(cube k 0) = {Set.univ} := by
  cases k with
  | gamma =>
    ext e; simp only [cube_gamma, mem_gammaCube_edgeSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, rfl⟩; exact Set.eq_univ_of_forall fun v ↦ by
        rw [Set.mem_ofPred_eq, Subsingleton.elim v a, hammingDist_self]; decide
    · intro h; exact ⟨Fin.elim0, h.trans (Set.eq_univ_of_forall fun v ↦ by
        rw [Set.mem_ofPred_eq, Subsingleton.elim v Fin.elim0, hammingDist_self]; decide).symm⟩
  | box => ext e; simp [mem_boxCube_edgeSet_iff]
  | times => ext e; simp [mem_timesCube_edgeSet_iff]

/-- At dimension `1`, every `cube k 1` has edge set `{Set.univ}`. -/
theorem cube_one_edgeSet (k : CubeKind) : E(cube k 1) = {Set.univ} := by
  cases k with
  | gamma =>
    ext e; simp only [cube_gamma, mem_gammaCube_edgeSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, rfl⟩; exact Set.eq_univ_of_forall fun v ↦ by
        simpa using hammingDist_le_card_fintype (x := v) (y := a)
    · intro h; exact ⟨fun _ ↦ 0, h.trans (Set.eq_univ_of_forall fun v ↦ by
        simpa using hammingDist_le_card_fintype (x := v) (y := fun _ ↦ 0)).symm⟩
  | box =>
    ext e; simp only [cube_box, mem_boxCube_edgeSet_iff, Nat.one_ne_zero, false_and, ne_eq,
      not_false_eq_true, mem_cubeHypergraph_edgeSet_iff, Nat.one_le_ofNat, true_and, false_or,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, _, rfl⟩
      exact Set.eq_univ_of_forall fun _ j hj ↦ (hj (Subsingleton.elim j i)).elim
    · intro h; exact ⟨0, fun _ ↦ 0, h.trans (Set.eq_univ_of_forall fun _ j hj ↦
        (hj (Subsingleton.elim j 0)).elim).symm⟩
  | times =>
    ext e; simp only [cube_times, mem_timesCube_edgeSet_iff, Nat.one_ne_zero, false_and, ne_eq,
      not_false_eq_true, true_and, false_or, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, v, huv, rfl⟩; refine Set.eq_univ_of_forall fun x ↦ ?_
      have h0 : u 0 ≠ v 0 := fun heq ↦ huv (funext fun j ↦ Fin.eq_zero j ▸ heq)
      exact (fin_two_eq_or_eq h0 (x 0)).elim
        (fun hx ↦ Or.inl (funext fun j ↦ Fin.eq_zero j ▸ hx))
        (fun hx ↦ Or.inr (funext fun j ↦ Fin.eq_zero j ▸ hx))
    · intro h; refine ⟨fun _ ↦ 0, fun _ ↦ 1, fun h0 ↦ by simpa using congrFun h0 0,
        h.trans (Set.eq_univ_of_forall fun x ↦ ?_).symm⟩
      exact (fin_two_eq_or_eq (by decide : (0 : Fin 2) ≠ 1) (x 0)).elim
        (fun hx ↦ Or.inl (funext fun j ↦ Fin.eq_zero j ▸ hx))
        (fun hx ↦ Or.inr (funext fun j ↦ Fin.eq_zero j ▸ hx))

/-- For `1 ≤ n`, edges of `boxCube n` are pairs `{u, v}` with `hammingDist u v = 1`. -/
theorem mem_boxCube_edgeSet_iff_hammingDist {n : ℕ} (hn : 1 ≤ n) {e : Set (Fin n → Fin 2)} :
    e ∈ E(boxCube n) ↔ ∃ u v : Fin n → Fin 2, hammingDist u v = 1 ∧ e = {u, v} := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  rw [mem_boxCube_edgeSet_iff]; simp only [hn0, false_and, ne_eq, not_false_eq_true,
    mem_cubeHypergraph_edgeSet_iff, Nat.one_le_ofNat, true_and, false_or]
  constructor
  · rintro ⟨i, x, rfl⟩; let u := Function.update x i 0; let v := Function.update x i 1
    refine ⟨u, v, SimpleGraph.uniformHammingGraph_adj_iff_hammingDist_eq_one.mp
      ⟨i, by simp [u, v], fun j hj ↦ by simp [u, v, hj]⟩, ?_⟩
    ext y; simp only [mem_cubeLineEdge_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hy ↦ (fin_two_eq_or_eq (by decide : (0 : Fin 2) ≠ 1) (y i)).elim
        (fun h0 ↦ Or.inl (funext fun j ↦ by by_cases hji : j = i <;> simp_all [u]))
        (fun h1 ↦ Or.inr (funext fun j ↦ by by_cases hji : j = i <;> simp_all [v])),
      fun h j hj ↦ h.elim (fun h1 ↦ by simp [h1, u, hj]) (fun h2 ↦ by simp [h2, v, hj])⟩
  · rintro ⟨u, v, hdist, rfl⟩
    obtain ⟨i, huv, hother⟩ := SimpleGraph.uniformHammingGraph_adj_iff_hammingDist_eq_one.mpr hdist
    refine ⟨i, u, ?_⟩
    ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, mem_cubeLineEdge_iff]
    refine ⟨fun h j hj ↦ h.elim (fun hyu ↦ hyu ▸ rfl) (fun hyv ↦ hyv ▸ (hother j hj).symm),
      fun hy ↦ (fin_two_eq_or_eq huv (y i)).elim
        (fun h1 ↦ Or.inl (funext fun j ↦ by by_cases hji : j = i <;> simp_all))
        (fun h2 ↦ Or.inr (funext fun j ↦ by by_cases hji : j = i <;> simp_all))⟩

/-- For `1 ≤ n`, adjacency in `boxCube n` holds iff `hammingDist u v ≤ 1`. -/
theorem boxCube_adj_iff_hammingDist {n : ℕ} (hn : 1 ≤ n) {u v : Fin n → Fin 2} :
    (boxCube n).Adj u v ↔ hammingDist u v ≤ 1 := by
  constructor
  · rintro ⟨e, he, hu, hv⟩
    obtain ⟨a, b, hdist, rfl⟩ := (mem_boxCube_edgeSet_iff_hammingDist hn).mp he
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · simp
    · exact hdist.le
    · rw [hammingDist_comm]; exact hdist.le
    · simp
  · intro hle; rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · obtain rfl := hammingDist_eq_zero.mp (Nat.lt_one_iff.mp hlt)
      let w := Function.update u ⟨0, hn⟩ (1 - u ⟨0, hn⟩)
      have hadj : (SimpleGraph.uniformHammingGraph n 2).Adj u w :=
        ⟨⟨0, hn⟩, by simpa [w] using (one_sub_ne_self_fin_two (u ⟨0, hn⟩)).symm,
          fun j hj ↦ by simp [w, hj]⟩
      exact ⟨{u, w}, (mem_boxCube_edgeSet_iff_hammingDist hn).mpr
        ⟨u, w, SimpleGraph.uniformHammingGraph_adj_iff_hammingDist_eq_one.mp hadj, rfl⟩,
        by simp, by simp⟩
    · exact ⟨{u, v}, (mem_boxCube_edgeSet_iff_hammingDist hn).mpr ⟨u, v, heq, rfl⟩,
        by simp, by simp⟩

/-- Every pair of vertices in `timesCube n` is adjacent. -/
theorem timesCube_adj (n : ℕ) (u v : Fin n → Fin 2) : (timesCube n).Adj u v := by
  by_cases hn : n = 0
  · subst hn; exact ⟨Set.univ, mem_timesCube_edgeSet_iff.mpr (Or.inl ⟨rfl, rfl⟩),
      Set.mem_univ _, Set.mem_univ _⟩
  · by_cases huv : u = v
    · subst huv; let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      let w := Function.update u i0 (1 - u i0)
      have huw : u ≠ w := fun h ↦ one_sub_ne_self_fin_two (u i0)
        (by simpa [w] using (congrFun h i0).symm)
      exact ⟨{u, w}, mem_timesCube_edgeSet_iff.mpr (Or.inr ⟨hn, u, w, huw, rfl⟩),
        by simp, by simp⟩
    · exact ⟨{u, v}, mem_timesCube_edgeSet_iff.mpr (Or.inr ⟨hn, u, v, huv, rfl⟩),
        by simp, by simp⟩

private lemma exists_hammingDist_le_one_of_hammingDist_le_two {n : ℕ} {α : Type*}
    [DecidableEq α] {u v : Fin n → α} (h : hammingDist u v ≤ 2) :
    ∃ a : Fin n → α, hammingDist u a ≤ 1 ∧ hammingDist v a ≤ 1 := by
  by_cases h1 : hammingDist u v ≤ 1
  · exact ⟨v, h1, by simp⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp (hammingDist_pos.mp (by omega : 0 < hammingDist u v))
    let a := Function.update u i (v i)
    have hua : hammingDist u a = 1 := by
      have hf : Finset.univ.filter (fun j ↦ u j ≠ a j) = {i} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, a]
        by_cases hji : j = i <;> simp [hji, hi]
      rw [hammingDist, hf, Finset.card_singleton]
    have hva : hammingDist v a = hammingDist u v - 1 := by
      have hf : Finset.univ.filter (fun j ↦ v j ≠ a j) =
          (Finset.univ.filter (fun j ↦ u j ≠ v j)).erase i := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, a]
        by_cases hji : j = i <;> simp [hji, ne_comm]
      have hcard := Finset.card_erase_add_one
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩ : i ∈ Finset.univ.filter (fun j ↦ u j ≠ v j))
      change hammingDist v a = #{j | u j ≠ v j} - 1; rw [hammingDist, hf]; omega
    exact ⟨a, hua.le, by omega⟩

/-- Adjacency in `gammaCube n` holds iff `hammingDist u v ≤ 2`. -/
theorem gammaCube_adj_iff_hammingDist {n : ℕ} {u v : Fin n → Fin 2} :
    (gammaCube n).Adj u v ↔ hammingDist u v ≤ 2 := by
  refine ⟨fun ⟨_, ⟨a, rfl⟩, hu, hv⟩ ↦ ?_, fun h ↦ ?_⟩
  · have htri := hammingDist_triangle u a v; rw [hammingDist_comm a v] at htri
    exact htri.trans (Nat.add_le_add hu hv)
  · obtain ⟨a, hua, hva⟩ := exists_hammingDist_le_one_of_hammingDist_le_two h
    exact ⟨{x | hammingDist x a ≤ 1}, ⟨a, rfl⟩, hua, hva⟩

private lemma hammingDist_insertNth_insertNth {n : ℕ} {α : Type*} [DecidableEq α]
    (i : Fin (n + 1)) (b : α) (u v : Fin n → α) :
    hammingDist (Fin.insertNth (α := fun _ ↦ α) i b u)
      (Fin.insertNth (α := fun _ ↦ α) i b v) = hammingDist u v := by
  have himg : Finset.univ.filter (fun p ↦ Fin.insertNth (α := fun _ ↦ α) i b u p ≠
        Fin.insertNth (α := fun _ ↦ α) i b v p) =
      (Finset.univ.filter (fun j : Fin n ↦ u j ≠ v j)).image i.succAbove := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hp; have hpi : p ≠ i := by rintro rfl; simp at hp
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hpi; exact ⟨j, by simpa using hp, rfl⟩
    · rintro ⟨j, hj, rfl⟩; simpa using hj
  rw [hammingDist, himg, Finset.card_image_of_injective _ Fin.succAbove_right_injective,
    hammingDist]

/-- Face inclusion `(cube k n).Hom (cube k (n + 1))` inserting bit `b` at coordinate `i`. -/
@[expose] def faceInclusion (k : CubeKind) (n : ℕ) (i : Fin (n + 1)) (b : Fin 2) :
    Hom (cube k n) (cube k (n + 1)) where
  toFun v := ⟨Fin.insertNth (α := fun _ ↦ Fin 2) i b v.1, by simp⟩
  map_edge' e he := by
    cases k with
    | gamma =>
      obtain ⟨a, rfl⟩ := he
      refine ⟨{w | hammingDist w (Fin.insertNth (α := fun _ ↦ Fin 2) i b a) ≤ 1},
        ⟨_, rfl⟩, fun _ hw ↦ ?_⟩
      obtain ⟨v, hv, rfl⟩ := mem_mapVertexSet_iff.mp hw
      change hammingDist (Fin.insertNth (α := fun _ ↦ Fin 2) i b v.1) _ ≤ 1
      rw [hammingDist_insertNth_insertNth]; exact hv
    | box =>
      rcases mem_boxCube_edgeSet_iff.mp he with ⟨rfl, rfl⟩ | ⟨_, he'⟩
      · let x0 := Fin.insertNth (α := fun _ ↦ Fin 2) i b Fin.elim0
        refine ⟨cubeLineEdge 2 1 i x0, mem_boxCube_edgeSet_iff.mpr (Or.inr
          ⟨Nat.one_ne_zero, mem_cubeHypergraph_edgeSet_iff.mpr ⟨by decide, i, x0, rfl⟩⟩),
          fun _ hw ↦ ?_⟩
        obtain ⟨v, -, rfl⟩ := mem_mapVertexSet_iff.mp hw
        rw [show v.1 = Fin.elim0 from Subsingleton.elim _ _]; exact mem_cubeLineEdge_self 2 1 i x0
      · obtain ⟨-, j, x, rfl⟩ := mem_cubeHypergraph_edgeSet_iff.mp he'
        refine ⟨cubeLineEdge 2 (n + 1) (i.succAbove j)
          (Fin.insertNth (α := fun _ ↦ Fin 2) i b x), mem_boxCube_edgeSet_iff.mpr
          (Or.inr ⟨Nat.succ_ne_zero n, mem_cubeHypergraph_edgeSet_iff.mpr
            ⟨by decide, _, _, rfl⟩⟩), fun _ hw ↦ ?_⟩
        obtain ⟨v, hv, rfl⟩ := mem_mapVertexSet_iff.mp hw
        intro p hp; by_cases hpi : p = i
        · subst hpi; simp
        · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hpi
          simpa using hv m fun h ↦ hp (congrArg i.succAbove h)
    | times =>
      rcases mem_timesCube_edgeSet_iff.mp he with ⟨rfl, rfl⟩ | ⟨_, u, v, huv, rfl⟩
      · let x0 := Fin.insertNth (α := fun _ ↦ Fin 2) i b Fin.elim0
        let x1 := Fin.insertNth (α := fun _ ↦ Fin 2) i (1 - b) Fin.elim0
        have hne : x0 ≠ x1 := fun h ↦ one_sub_ne_self_fin_two b
          (by simpa [x0, x1] using (congrFun h i).symm)
        refine ⟨{x0, x1}, mem_timesCube_edgeSet_iff.mpr
          (Or.inr ⟨Nat.one_ne_zero, x0, x1, hne, rfl⟩), fun _ hw ↦ ?_⟩
        obtain ⟨v, -, rfl⟩ := mem_mapVertexSet_iff.mp hw
        rw [show v.1 = Fin.elim0 from Subsingleton.elim _ _]; simp [x0]
      · refine ⟨{Fin.insertNth (α := fun _ ↦ Fin 2) i b u,
            Fin.insertNth (α := fun _ ↦ Fin 2) i b v},
          mem_timesCube_edgeSet_iff.mpr (Or.inr ⟨Nat.succ_ne_zero n, _, _,
            (Fin.insertNth_right_injective (p := i) b).ne huv, rfl⟩), fun _ hw ↦ ?_⟩
        obtain ⟨x, hx, rfl⟩ := mem_mapVertexSet_iff.mp hw; rcases hx with rfl | rfl <;> simp

@[simp] theorem faceInclusion_apply (k : CubeKind) (n : ℕ) (i : Fin (n + 1)) (b : Fin 2)
    (v : V(cube k n)) :
    (faceInclusion k n i b v : Fin (n + 1) → Fin 2) =
      Fin.insertNth (α := fun _ ↦ Fin 2) i b v.1 := rfl
/-- Every face inclusion `faceInclusion k n i b` is injective on vertices. -/
theorem faceInclusion_injective (k : CubeKind) (n : ℕ) (i : Fin (n + 1)) (b : Fin 2) :
    Function.Injective (faceInclusion k n i b) := fun _ _ huv ↦ by
  have h := congrArg (fun x : V(cube k (n + 1)) ↦ x.1) huv
  simp only [faceInclusion_apply] at h
  exact Subtype.ext (Fin.insertNth_right_injective (α := fun _ ↦ Fin 2) (p := i) b h)

private lemma succAbove_castSucc_succAbove {n : ℕ} {i j : Fin (n + 1)} (hij : i ≤ j)
    (m : Fin n) : i.castSucc.succAbove (j.succAbove m) = j.succ.succAbove (i.succAbove m) := by
  ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, apply_ite Fin.val]
  rw [Fin.le_def] at hij; split_ifs <;> omega

private lemma insertNth_succ_insertNth {n : ℕ} {α : Type*} {i j : Fin (n + 1)} (hij : i ≤ j)
    (b₁ b₂ : α) (v : Fin n → α) :
    Fin.insertNth (α := fun _ ↦ α) j.succ b₂ (Fin.insertNth (α := fun _ ↦ α) i b₁ v) =
      Fin.insertNth (α := fun _ ↦ α) i.castSucc b₁ (Fin.insertNth (α := fun _ ↦ α) j b₂ v) := by
  ext p
  cases p using Fin.succAboveCases i.castSucc with
  | x => rw [Fin.insertNth_apply_same, ← Fin.succAbove_succ_of_le j i hij,
      Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
  | p q =>
    rw [Fin.insertNth_apply_succAbove]
    cases q using Fin.succAboveCases j with
    | x => rw [Fin.insertNth_apply_same, Fin.succAbove_castSucc_of_le i j hij,
        Fin.insertNth_apply_same]
    | p m => rw [Fin.insertNth_apply_succAbove, succAbove_castSucc_succAbove hij m,
        Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

/-- Cubical face commutation: for `i ≤ j : Fin (n + 1)`, inserting `b₁` at `i` then `b₂` at
`j.succ` agrees with inserting `b₂` at `j` then `b₁` at `i.castSucc`. -/
theorem faceInclusion_comp_faceInclusion {k : CubeKind} {n : ℕ} {i j : Fin (n + 1)} (hij : i ≤ j)
    (b₁ b₂ : Fin 2) :
    (faceInclusion k (n + 1) j.succ b₂).comp (faceInclusion k n i b₁) =
      (faceInclusion k (n + 1) i.castSucc b₁).comp (faceInclusion k n j b₂) := by
  ext v; simp [insertNth_succ_insertNth hij b₁ b₂ v.1]

/-- The level set `cubeLevel n j` of binary vertices of Hamming weight `j`. -/
@[expose] def cubeLevel (n j : ℕ) : Set (Fin n → Fin 2) := {v | hammingDist v (fun _ ↦ 0) = j}
lemma cubeLevel_def (n j : ℕ) : cubeLevel n j = {v | hammingDist v (fun _ ↦ 0) = j} := rfl
@[simp, grind =] theorem mem_cubeLevel_iff {n j : ℕ} {v : Fin n → Fin 2} :
    v ∈ cubeLevel n j ↔ hammingDist v (fun _ ↦ 0) = j := Iff.rfl

/-- The Hamming ball `cubeBall n x m` of radius `m` centered at `x : Fin n → Fin 2`. -/
@[expose] def cubeBall (n : ℕ) (x : Fin n → Fin 2) (m : ℕ) : Set (Fin n → Fin 2) :=
  {t | hammingDist t x ≤ m}
lemma cubeBall_def (n : ℕ) (x : Fin n → Fin 2) (m : ℕ) :
    cubeBall n x m = {t | hammingDist t x ≤ m} := rfl
@[simp, grind =] theorem mem_cubeBall_iff {n : ℕ} {x : Fin n → Fin 2} {m : ℕ}
    {t : Fin n → Fin 2} : t ∈ cubeBall n x m ↔ hammingDist t x ≤ m := Iff.rfl

/-- The interval hypergraph `J_m` on `Fin (m + 1)` with edges `{j.castSucc, j.succ}`. -/
@[expose] def intervalHypergraph (m : ℕ) : _root_.Hypergraph (Fin (m + 1)) where
  vertexSet := Set.univ
  edgeSet := {e | ∃ j : Fin m, e = {j.castSucc, j.succ}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _
lemma intervalHypergraph_def (m : ℕ) : intervalHypergraph m =
    ⟨Set.univ, {e | ∃ j : Fin m, e = {j.castSucc, j.succ}}, fun _ _ ↦ Set.subset_univ _⟩ := rfl
@[simp] theorem intervalHypergraph_vertexSet (m : ℕ) : V(intervalHypergraph m) = Set.univ := rfl
@[grind =] theorem mem_intervalHypergraph_edgeSet_iff {m : ℕ} {e : Set (Fin (m + 1))} :
    e ∈ E(intervalHypergraph m) ↔ ∃ j : Fin m, e = {j.castSucc, j.succ} := Iff.rfl

end CubicalTestHypergraphs

section Homotopy

variable {U V W Z : Type*}

/-- Functorial action of hypergraph morphisms on Cartesian box products. -/
@[expose] def Hom.boxProdMap {G₁ : _root_.Hypergraph U} {G₂ : _root_.Hypergraph V}
    {H₁ : _root_.Hypergraph W} {H₂ : _root_.Hypergraph Z} (f : Hom G₁ G₂) (g : Hom H₁ H₂) :
    Hom (G₁.boxProd H₁) (G₂.boxProd H₂) where
  toFun p := ⟨((f ⟨p.1.1, p.2.1⟩ : V), (g ⟨p.1.2, p.2.2⟩ : Z)),
    (f ⟨p.1.1, p.2.1⟩).2, (g ⟨p.1.2, p.2.2⟩).2⟩
  map_edge' s hs := by
    rcases mem_boxProd_edgeSet_iff.mp hs with ⟨e, he, w, hw, rfl⟩ | ⟨v, hv, e', he', rfl⟩
    · obtain ⟨e', he', hsub⟩ := f.map_edge he
      refine ⟨e' ×ˢ {(g ⟨w, hw⟩ : Z)},
        mem_boxProd_edgeSet_iff.mpr (Or.inl ⟨e', he', _, (g ⟨w, hw⟩).2, rfl⟩), fun _ hq ↦ ?_⟩
      obtain ⟨p, ⟨hp1, rfl : p.1.2 = w⟩, rfl⟩ := mem_mapVertexSet_iff.mp hq
      exact ⟨hsub (mem_mapVertexSet_iff.mpr ⟨⟨p.1.1, p.2.1⟩, hp1, rfl⟩), rfl⟩
    · obtain ⟨e'', he'', hsub⟩ := g.map_edge he'
      refine ⟨{(f ⟨v, hv⟩ : V)} ×ˢ e'',
        mem_boxProd_edgeSet_iff.mpr (Or.inr ⟨_, (f ⟨v, hv⟩).2, e'', he'', rfl⟩), fun _ hq ↦ ?_⟩
      obtain ⟨p, ⟨rfl : p.1.1 = v, hp2⟩, rfl⟩ := mem_mapVertexSet_iff.mp hq
      exact ⟨rfl, hsub (mem_mapVertexSet_iff.mpr ⟨⟨p.1.2, p.2.2⟩, hp2, rfl⟩)⟩
/-- Evaluating `f.boxProdMap g` applies `f` and `g` coordinatewise. -/
theorem Hom.boxProdMap_apply {G₁ : _root_.Hypergraph U} {G₂ : _root_.Hypergraph V}
    {H₁ : _root_.Hypergraph W} {H₂ : _root_.Hypergraph Z} (f : Hom G₁ G₂) (g : Hom H₁ H₂)
    (p : V(G₁.boxProd H₁)) :
    (f.boxProdMap g p : V × Z) = ((f ⟨p.1.1, p.2.1⟩ : V), (g ⟨p.1.2, p.2.2⟩ : Z)) := rfl

private def intervalRevHom (m : ℕ) : Hom (intervalHypergraph m) (intervalHypergraph m) where
  toFun j := ⟨j.1.rev, Set.mem_univ _⟩
  map_edge' e he := by
    obtain ⟨j, rfl⟩ := mem_intervalHypergraph_edgeSet_iff.mp he
    refine ⟨{j.rev.castSucc, j.rev.succ},
      mem_intervalHypergraph_edgeSet_iff.mpr ⟨j.rev, rfl⟩, fun _ hx ↦ ?_⟩
    obtain ⟨p, hp, rfl⟩ := mem_mapVertexSet_iff.mp hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with hp | hp
    · right; simp [hp, Fin.rev_castSucc]
    · left; simp [hp, Fin.rev_succ]

/-- `f` and `g` are *$m$-step homotopic* if there is a morphism
`F : Hom (G.boxProd (intervalHypergraph m)) H` equal to `f` at `0` and `g` at `Fin.last m`. -/
@[expose] def IsHomotopicSteps {G : _root_.Hypergraph V} {H : _root_.Hypergraph W} (m : ℕ)
  (f g : Hom G H) : Prop :=
  ∃ F : Hom (G.boxProd (intervalHypergraph m)) H,
    (∀ v : V(G), F ⟨(v.1, 0), v.2, Set.mem_univ _⟩ = f v) ∧
    (∀ v : V(G), F ⟨(v.1, Fin.last m), v.2, Set.mem_univ _⟩ = g v)
lemma isHomotopicSteps_def {G : _root_.Hypergraph V} {H : _root_.Hypergraph W} (m : ℕ)
    (f g : Hom G H) :
    IsHomotopicSteps m f g ↔
      ∃ F : Hom (G.boxProd (intervalHypergraph m)) H,
        (∀ v : V(G), F ⟨(v.1, 0), v.2, Set.mem_univ _⟩ = f v) ∧
        (∀ v : V(G), F ⟨(v.1, Fin.last m), v.2, Set.mem_univ _⟩ = g v) := Iff.rfl

/-- Two morphisms `f, g : G.Hom H` are *homotopic* if `IsHomotopicSteps m f g` for some `m`. -/
@[expose] def IsHomotopic {G : _root_.Hypergraph V} {H : _root_.Hypergraph W} (f g : Hom G H)
  : Prop :=
  ∃ m, IsHomotopicSteps m f g
lemma isHomotopic_def {G : _root_.Hypergraph V} {H : _root_.Hypergraph W} (f g : Hom G H) :
    IsHomotopic f g ↔ ∃ m, IsHomotopicSteps m f g := Iff.rfl

/-- A *homotopy equivalence* between hypergraphs `G` and `H`. -/
structure HomotopyEquiv (G : _root_.Hypergraph V) (H : _root_.Hypergraph W) where
  /-- Forward hypergraph morphism. -/
  toFun : Hom G H
  /-- Inverse hypergraph morphism. -/
  invFun : Hom H G
  /-- Left homotopy inverse witness `invFun.comp toFun ~ Hom.id G`. -/
  left_inv : IsHomotopic (invFun.comp toFun) (Hom.id G)
  /-- Right homotopy inverse witness `toFun.comp invFun ~ Hom.id H`. -/
  right_inv : IsHomotopic (toFun.comp invFun) (Hom.id H)

/-- `G` and `H` are *homotopy equivalent* if `Nonempty (G.HomotopyEquiv H)`. -/
@[expose] def IsHomotopyEquiv (G : _root_.Hypergraph V) (H : _root_.Hypergraph W) : Prop :=
  Nonempty (HomotopyEquiv G H)
lemma isHomotopyEquiv_def (G : _root_.Hypergraph V) (H : _root_.Hypergraph W) :
    IsHomotopyEquiv G H ↔ Nonempty (HomotopyEquiv G H) := Iff.rfl

/-- Every morphism `f : G.Hom H` is `0`-step homotopic to itself. -/
theorem IsHomotopicSteps.refl {G : _root_.Hypergraph V} {H : _root_.Hypergraph W} (f : Hom G H) :
    IsHomotopicSteps 0 f f := by
  refine ⟨{ toFun := fun p ↦ f ⟨p.1.1, p.2.1⟩, map_edge' := fun s hs ↦ ?_ },
    fun _ ↦ rfl, fun _ ↦ rfl⟩
  rcases mem_boxProd_edgeSet_iff.mp hs with ⟨e, he, _, _, rfl⟩ | ⟨_, _, e', he', rfl⟩
  · obtain ⟨e', he', hsub⟩ := f.map_edge he
    exact ⟨e', he', fun _ hw ↦ by
      obtain ⟨p, hp, rfl⟩ := mem_mapVertexSet_iff.mp hw
      exact hsub (mem_mapVertexSet_iff.mpr ⟨⟨p.1.1, p.2.1⟩, hp.1, rfl⟩)⟩
  · obtain ⟨j, -⟩ := mem_intervalHypergraph_edgeSet_iff.mp he'; exact Fin.elim0 j

/-- Symmetry of $m$-step homotopy. -/
@[symm] theorem IsHomotopicSteps.symm {G : _root_.Hypergraph V} {H : _root_.Hypergraph W} {m : ℕ}
    {f g : Hom G H} (h : IsHomotopicSteps m f g) : IsHomotopicSteps m g f := by
  obtain ⟨F, h0, hm⟩ := h
  refine ⟨F.comp ((Hom.id G).boxProdMap (intervalRevHom m)), fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [Hom.comp_apply, ← hm v]; exact congrArg F (Subtype.ext (Prod.ext rfl (Fin.rev_zero m)))
  · rw [Hom.comp_apply, ← h0 v]; exact congrArg F (Subtype.ext (Prod.ext rfl (Fin.rev_last m)))

/-- Concatenation (`m₁ + m₂` steps) of $m$-step homotopies. -/
theorem IsHomotopicSteps.trans {G : _root_.Hypergraph V} {H : _root_.Hypergraph W} {m₁ m₂ : ℕ}
    {f g h : Hom G H} (h₁ : IsHomotopicSteps m₁ f g) (h₂ : IsHomotopicSteps m₂ g h) :
    IsHomotopicSteps (m₁ + m₂) f h := by
  obtain ⟨F₁, h₁0, h₁m⟩ := h₁; obtain ⟨F₂, h₂0, h₂m⟩ := h₂
  let mk₁ (v : V(G)) (t : Fin (m₁ + 1)) : V(G.boxProd (intervalHypergraph m₁)) :=
    ⟨(v.1, t), v.2, Set.mem_univ _⟩
  let mk₂ (v : V(G)) (t : Fin (m₂ + 1)) : V(G.boxProd (intervalHypergraph m₂)) :=
    ⟨(v.1, t), v.2, Set.mem_univ _⟩
  let mk (v : V(G)) (t : Fin (m₁ + m₂ + 1)) : V(G.boxProd (intervalHypergraph (m₁ + m₂))) :=
    ⟨(v.1, t), v.2, Set.mem_univ _⟩
  let toFun : V(G.boxProd (intervalHypergraph (m₁ + m₂))) → V(H) := fun p ↦
    if ht : p.1.2.1 ≤ m₁ then F₁ (mk₁ ⟨p.1.1, p.2.1⟩ ⟨p.1.2.1, Nat.lt_succ_of_le ht⟩)
    else F₂ (mk₂ ⟨p.1.1, p.2.1⟩ ⟨p.1.2.1 - m₁, by omega⟩)
  have hF_le : ∀ (v : V(G)) (t : Fin (m₁ + m₂ + 1)) (ht : t.1 ≤ m₁),
      toFun (mk v t) = F₁ (mk₁ v ⟨t.1, Nat.lt_succ_of_le ht⟩) := fun v t ht ↦ by
    dsimp only [toFun, mk, mk₁]; split_ifs; rfl
  have hF_ge : ∀ (v : V(G)) (t : Fin (m₁ + m₂ + 1)) (ht : m₁ ≤ t.1),
      toFun (mk v t) = F₂ (mk₂ v ⟨t.1 - m₁, by omega⟩) := fun v t ht ↦ by
    dsimp only [toFun, mk, mk₁, mk₂]; split_ifs with hle
    · have h1 : (⟨t.1, Nat.lt_succ_of_le hle⟩ : Fin (m₁ + 1)) = Fin.last m₁ :=
        Fin.ext (Nat.le_antisymm hle ht)
      have h2 : (⟨t.1 - m₁, by omega⟩ : Fin (m₂ + 1)) = 0 := Fin.ext (by simp; omega)
      rw [h1, h2, h₁m v, h₂0 v]
    · rfl
  have hmap : ∀ s ∈ E(G.boxProd (intervalHypergraph (m₁ + m₂))),
      ∃ e' ∈ E(H), mapVertexSet toFun s ⊆ e' := by
    intro s hs
    rcases mem_boxProd_edgeSet_iff.mp hs with ⟨e, he, t, _, rfl⟩ | ⟨v, hv, e', he', rfl⟩
    · by_cases ht : t.1 ≤ m₁
      · let t' : Fin (m₁ + 1) := ⟨t.1, Nat.lt_succ_of_le ht⟩
        obtain ⟨e'', he'', hsub⟩ := F₁.map_edge (mem_boxProd_edgeSet_iff.mpr
          (Or.inl ⟨e, he, t', Set.mem_univ _, rfl⟩))
        refine ⟨e'', he'', fun _ hw ↦ ?_⟩
        obtain ⟨p, ⟨hpe, hpt⟩, rfl⟩ := mem_mapVertexSet_iff.mp hw
        rw [show p = mk ⟨p.1.1, p.2.1⟩ t from
            Subtype.ext (Prod.ext rfl (Set.mem_singleton_iff.mp hpt)), hF_le ⟨p.1.1, p.2.1⟩ t ht]
        exact hsub (mem_mapVertexSet_iff.mpr ⟨mk₁ ⟨p.1.1, p.2.1⟩ t', ⟨hpe, rfl⟩, rfl⟩)
      · have hge : m₁ ≤ t.1 := Nat.le_of_not_ge ht
        let t' : Fin (m₂ + 1) := ⟨t.1 - m₁, by omega⟩
        obtain ⟨e'', he'', hsub⟩ := F₂.map_edge (mem_boxProd_edgeSet_iff.mpr
          (Or.inl ⟨e, he, t', Set.mem_univ _, rfl⟩))
        refine ⟨e'', he'', fun _ hw ↦ ?_⟩
        obtain ⟨p, ⟨hpe, hpt⟩, rfl⟩ := mem_mapVertexSet_iff.mp hw
        rw [show p = mk ⟨p.1.1, p.2.1⟩ t from
            Subtype.ext (Prod.ext rfl (Set.mem_singleton_iff.mp hpt)), hF_ge ⟨p.1.1, p.2.1⟩ t hge]
        exact hsub (mem_mapVertexSet_iff.mpr ⟨mk₂ ⟨p.1.1, p.2.1⟩ t', ⟨hpe, rfl⟩, rfl⟩)
    · obtain ⟨j, rfl⟩ := mem_intervalHypergraph_edgeSet_iff.mp he'
      by_cases hj : j.1 < m₁
      · let j' : Fin m₁ := ⟨j.1, hj⟩
        obtain ⟨e'', he'', hsub⟩ := F₁.map_edge (mem_boxProd_edgeSet_iff.mpr (Or.inr
          ⟨v, hv, {j'.castSucc, j'.succ}, mem_intervalHypergraph_edgeSet_iff.mpr ⟨j', rfl⟩, rfl⟩))
        refine ⟨e'', he'', fun _ hw ↦ ?_⟩
        obtain ⟨p, ⟨hpv, hpj⟩, rfl⟩ := mem_mapVertexSet_iff.mp hw
        have hp1 : p.1.1 = v := Set.mem_singleton_iff.mp hpv
        rcases Set.mem_insert_iff.mp hpj with hjc | hjs
        · rw [show p = mk ⟨v, hv⟩ j.castSucc from Subtype.ext (Prod.ext hp1 hjc),
            hF_le ⟨v, hv⟩ j.castSucc (by simp; omega)]
          exact hsub (mem_mapVertexSet_iff.mpr ⟨mk₁ ⟨v, hv⟩ j'.castSucc, ⟨rfl, Or.inl rfl⟩, rfl⟩)
        · rw [show p = mk ⟨v, hv⟩ j.succ from
              Subtype.ext (Prod.ext hp1 (Set.mem_singleton_iff.mp hjs)),
            hF_le ⟨v, hv⟩ j.succ (by simp; omega)]
          exact hsub (mem_mapVertexSet_iff.mpr ⟨mk₁ ⟨v, hv⟩ j'.succ, ⟨rfl, Or.inr rfl⟩, rfl⟩)
      · have hm1 : m₁ ≤ j.1 := Nat.le_of_not_lt hj
        let j'' : Fin m₂ := ⟨j.1 - m₁, by omega⟩
        obtain ⟨e'', he'', hsub⟩ := F₂.map_edge (mem_boxProd_edgeSet_iff.mpr (Or.inr
          ⟨v, hv, {j''.castSucc, j''.succ},
            mem_intervalHypergraph_edgeSet_iff.mpr ⟨j'', rfl⟩, rfl⟩))
        refine ⟨e'', he'', fun _ hw ↦ ?_⟩
        obtain ⟨p, ⟨hpv, hpj⟩, rfl⟩ := mem_mapVertexSet_iff.mp hw
        have hp1 : p.1.1 = v := Set.mem_singleton_iff.mp hpv
        rcases Set.mem_insert_iff.mp hpj with hjc | hjs
        · rw [show p = mk ⟨v, hv⟩ j.castSucc from Subtype.ext (Prod.ext hp1 hjc),
            hF_ge ⟨v, hv⟩ j.castSucc (by simp; omega)]
          exact hsub (mem_mapVertexSet_iff.mpr ⟨mk₂ ⟨v, hv⟩ j''.castSucc, ⟨rfl, Or.inl rfl⟩, rfl⟩)
        · rw [show p = mk ⟨v, hv⟩ j.succ from
              Subtype.ext (Prod.ext hp1 (Set.mem_singleton_iff.mp hjs)),
            hF_ge ⟨v, hv⟩ j.succ (by simp; omega),
            show (⟨j.succ.1 - m₁, by omega⟩ : Fin (m₂ + 1)) = j''.succ from
              Fin.ext (by simp [j'']; omega)]
          exact hsub (mem_mapVertexSet_iff.mpr ⟨mk₂ ⟨v, hv⟩ j''.succ, ⟨rfl, Or.inr rfl⟩, rfl⟩)
  refine ⟨⟨toFun, hmap⟩, fun v ↦ ?_, fun v ↦ ?_⟩
  · change toFun (mk v 0) = f v; rw [hF_le v 0 (Nat.zero_le m₁)]; exact h₁0 v
  · change toFun (mk v (Fin.last (m₁ + m₂))) = h v
    rw [hF_ge v (Fin.last (m₁ + m₂)) (by simp),
      show (⟨(Fin.last (m₁ + m₂)).1 - m₁, by omega⟩ : Fin (m₂ + 1)) = Fin.last m₂ from
        Fin.ext (by simp)]
    exact h₂m v

/-- Left-composition compatibility of $m$-step homotopy. -/
theorem IsHomotopicSteps.comp_left {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
    {K : _root_.Hypergraph U}
    {m : ℕ} {f g : Hom G H} (h : IsHomotopicSteps m f g) (k : Hom H K) :
    IsHomotopicSteps m (k.comp f) (k.comp g) := by
  obtain ⟨F, h0, hm⟩ := h
  exact ⟨k.comp F, fun v ↦ by rw [Hom.comp_apply, h0 v]; rfl,
    fun v ↦ by rw [Hom.comp_apply, hm v]; rfl⟩

/-- Right-composition compatibility of $m$-step homotopy. -/
theorem IsHomotopicSteps.comp_right {E : _root_.Hypergraph U} {G : _root_.Hypergraph V}
    {H : _root_.Hypergraph W}
    {m : ℕ} {f g : Hom G H} (h : IsHomotopicSteps m f g) (k : Hom E G) :
    IsHomotopicSteps m (f.comp k) (g.comp k) := by
  obtain ⟨F, h0, hm⟩ := h
  refine ⟨F.comp (k.boxProdMap (Hom.id (intervalHypergraph m))), fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [Hom.comp_apply]; exact (congrArg F (Subtype.ext rfl)).trans (h0 (k v))
  · rw [Hom.comp_apply]; exact (congrArg F (Subtype.ext rfl)).trans (hm (k v))

@[refl] theorem IsHomotopic.refl {G : _root_.Hypergraph V} {H : _root_.Hypergraph W} (f : Hom G H) :
    IsHomotopic f f := ⟨0, IsHomotopicSteps.refl f⟩
@[symm] theorem IsHomotopic.symm {G : _root_.Hypergraph V} {H : _root_.Hypergraph W} {f g : Hom G H}
    (h : IsHomotopic f g) : IsHomotopic g f := let ⟨m, hm⟩ := h; ⟨m, hm.symm⟩
@[trans] theorem IsHomotopic.trans {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
  {f g h : Hom G H}
    (h₁ : IsHomotopic f g) (h₂ : IsHomotopic g h) : IsHomotopic f h :=
  let ⟨_, hm₁⟩ := h₁; let ⟨_, hm₂⟩ := h₂; ⟨_, hm₁.trans hm₂⟩
/-- Left-composition compatibility of homotopy. -/
theorem IsHomotopic.comp_left {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
    {K : _root_.Hypergraph U}
    {f g : Hom G H} (h : IsHomotopic f g) (k : Hom H K) :
    IsHomotopic (k.comp f) (k.comp g) := let ⟨m, hm⟩ := h; ⟨m, hm.comp_left k⟩
/-- Right-composition compatibility of homotopy. -/
theorem IsHomotopic.comp_right {E : _root_.Hypergraph U} {G : _root_.Hypergraph V}
    {H : _root_.Hypergraph W}
    {f g : Hom G H} (h : IsHomotopic f g) (k : Hom E G) :
    IsHomotopic (f.comp k) (g.comp k) := let ⟨m, hm⟩ := h; ⟨m, hm.comp_right k⟩

/-- Reflexivity of hypergraph homotopy equivalence. -/
@[expose] def HomotopyEquiv.refl (G : _root_.Hypergraph V) : HomotopyEquiv G G where
  toFun := Hom.id G; invFun := Hom.id G
  left_inv := by rw [Hom.comp_id]
  right_inv := by rw [Hom.comp_id]

/-- Symmetry of hypergraph homotopy equivalence. -/
@[expose] def HomotopyEquiv.symm {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
  (φ : HomotopyEquiv G H) :
    HomotopyEquiv H G where
  toFun := φ.invFun; invFun := φ.toFun; left_inv := φ.right_inv; right_inv := φ.left_inv

/-- Transitivity of hypergraph homotopy equivalence. -/
@[expose] def HomotopyEquiv.trans {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
  {K : _root_.Hypergraph U}
    (φ : HomotopyEquiv G H) (ψ : HomotopyEquiv H K) : HomotopyEquiv G K where
  toFun := ψ.toFun.comp φ.toFun; invFun := φ.invFun.comp ψ.invFun
  left_inv := by
    have h1 : (φ.invFun.comp ψ.invFun).comp (ψ.toFun.comp φ.toFun) =
        φ.invFun.comp ((ψ.invFun.comp ψ.toFun).comp φ.toFun) := by
      rw [Hom.comp_assoc, ← Hom.comp_assoc ψ.invFun]
    rw [h1]; refine IsHomotopic.trans ?_ φ.left_inv
    simpa only [Hom.id_comp] using (ψ.left_inv.comp_right φ.toFun).comp_left φ.invFun
  right_inv := by
    have h1 : (ψ.toFun.comp φ.toFun).comp (φ.invFun.comp ψ.invFun) =
        ψ.toFun.comp ((φ.toFun.comp φ.invFun).comp ψ.invFun) := by
      rw [Hom.comp_assoc, ← Hom.comp_assoc φ.toFun]
    rw [h1]; refine IsHomotopic.trans ?_ ψ.right_inv
    simpa only [Hom.id_comp] using (φ.right_inv.comp_right ψ.invFun).comp_left ψ.toFun

end Homotopy

end PaperLib.Hypergraph
