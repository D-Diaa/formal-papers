module

public import PaperLib.Combinatorics.SimpleGraph.InfiniteGraph.RegularTree

/-!
# Subgraph Packings, Decompositions, Spanning Factorizations, and Componentwise Assembly

Infinite-graph infrastructure under standard Lean axioms for indexed subgraph packings,
edge-disjoint subgraph decompositions, spanning subgraph factorizations, ambient spanning
factorizations, cardinal `μ`-factorizations, and componentwise gluing across connected components of
simple graphs.

## Main declarations

* `PaperLib.SimpleGraph.IsSubgraphPacking`, `PaperLib.SimpleGraph.PacksInto`,
  `PaperLib.SimpleGraph.isSubgraphPacking_def`, `PaperLib.SimpleGraph.packsInto_def`,
  `PaperLib.SimpleGraph.PacksInto.congr_host`, `PaperLib.SimpleGraph.PacksInto.congr_family`,
  `PaperLib.SimpleGraph.PacksInto.reindex`, `PaperLib.SimpleGraph.PacksInto.comp_injective`,
  `PaperLib.SimpleGraph.PacksInto.of_injective_hom`, `PaperLib.SimpleGraph.PacksInto.mono`.
* `PaperLib.SimpleGraph.IsSubgraphDecomposition`, `PaperLib.SimpleGraph.HasSubgraphDecomposition`,
  `PaperLib.SimpleGraph.isSubgraphDecomposition_def`,
  `PaperLib.SimpleGraph.hasSubgraphDecomposition_def`,
  `PaperLib.SimpleGraph.IsSubgraphDecomposition.isSubgraphPacking`,
  `PaperLib.SimpleGraph.HasSubgraphDecomposition.packsInto`,
  `PaperLib.SimpleGraph.isSubgraphDecomposition_iff_existsUnique_mem_edgeSet`,
  `PaperLib.SimpleGraph.HasSubgraphDecomposition.congr_host`,
  `PaperLib.SimpleGraph.HasSubgraphDecomposition.congr_family`,
  `PaperLib.SimpleGraph.HasSubgraphDecomposition.reindex`,
  `PaperLib.SimpleGraph.HasSubgraphDecomposition.of_edge_surj_embedding`.
* `PaperLib.SimpleGraph.IsSubgraphFactorization`, `PaperLib.SimpleGraph.HasSubgraphFactorization`,
  `PaperLib.SimpleGraph.IsSpanningFactorization`,
  `PaperLib.SimpleGraph.isSubgraphFactorization_def`,
  `PaperLib.SimpleGraph.hasSubgraphFactorization_def`,
  `PaperLib.SimpleGraph.isSpanningFactorization_def`,
  `PaperLib.SimpleGraph.IsSubgraphFactorization.isSubgraphDecomposition`,
  `PaperLib.SimpleGraph.HasSubgraphFactorization.hasSubgraphDecomposition`,
  `PaperLib.SimpleGraph.HasSubgraphFactorization.packsInto`,
  `PaperLib.SimpleGraph.isSpanningFactorization_iff_sSup`,
  `PaperLib.SimpleGraph.isSpanningFactorization_iff_existsUnique_adj`,
  `PaperLib.SimpleGraph.hasSubgraphFactorization_iff_exists_isSpanningFactorization`,
  `PaperLib.SimpleGraph.IsSpanningFactorization.pairwise_disjoint_neighborSet`,
  `PaperLib.SimpleGraph.IsSpanningFactorization.iUnion_neighborSet`,
  `PaperLib.SimpleGraph.IsSpanningFactorization.card_neighborSet_eq_sum`,
  `PaperLib.SimpleGraph.HasSubgraphFactorization.congr_host`,
  `PaperLib.SimpleGraph.HasSubgraphFactorization.congr_family`,
  `PaperLib.SimpleGraph.HasSubgraphFactorization.reindex`,
  `PaperLib.SimpleGraph.IsSpanningFactorization.comp`,
  `PaperLib.SimpleGraph.IsSpanningFactorization.refine_hasSubgraphFactorization`,
  `PaperLib.SimpleGraph.IsSpanningFactorization.refine_hasSubgraphDecomposition`.
* `PaperLib.SimpleGraph.glueConnectedComponents`,
  `PaperLib.SimpleGraph.glueConnectedComponents_adj`,
  `PaperLib.SimpleGraph.glueConnectedComponents_le`,
  `PaperLib.SimpleGraph.induce_glueConnectedComponents`,
  `PaperLib.SimpleGraph.card_neighborSet_glueConnectedComponents`,
  `PaperLib.SimpleGraph.isAcyclic_glueConnectedComponents`,
  `PaperLib.SimpleGraph.IsSpanningFactorization.glueConnectedComponents`,
  `PaperLib.SimpleGraph.IsCardRegularFactorization`,
  `PaperLib.SimpleGraph.HasCardRegularFactorization`,
  `PaperLib.SimpleGraph.hasCardRegularFactorization_iff_exists_isSpanningFactorization`,
  `PaperLib.SimpleGraph.isCardRegularFactorization_one_iff`,
  `PaperLib.SimpleGraph.HasCardRegularFactorization.congr_host`,
  `PaperLib.SimpleGraph.HasCardRegularFactorization.reindex`,
  `PaperLib.SimpleGraph.isCardRegular_glueConnectedComponents`,
  `PaperLib.SimpleGraph.HasCardRegularFactorization.of_connectedComponent`.
* Concrete witnesses: `PaperLib.SimpleGraph.hasSubgraphDecomposition_completeGraph_fin3`,
  `PaperLib.SimpleGraph.hasSubgraphFactorization_completeGraph_fin3`,
  `PaperLib.SimpleGraph.not_exists_isSpanningFactorization_isTree_completeGraph_fin3`,
  `PaperLib.SimpleGraph.hasseIntMatching`,
  `PaperLib.SimpleGraph.isSpanningFactorization_hasseIntMatching`,
  `PaperLib.SimpleGraph.hasSubgraphFactorization_hasse_int`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open scoped Cardinal

universe u u₁ u₂ v v₁ v₂ v' w w₁ w₂

/-! ### 1. Subgraph Packings -/

section SubgraphPackings

/-- An indexed family `G'` of subgraphs of `G` is an `H`-packing if its edge sets are pairwise
disjoint and each `(G' i).coe` is isomorphic to `H i`. -/
def IsSubgraphPacking {V : Type u} {ι : Type v} {W : ι → Type w}
    (H : ∀ i, SimpleGraph (W i)) (G : SimpleGraph V) (G' : ι → G.Subgraph) : Prop :=
  Pairwise (fun i j ↦ Disjoint (G' i).edgeSet (G' j).edgeSet) ∧ ∀ i, Nonempty ((G' i).coe ≃g H i)

/-- An indexed family `H` of simple graphs packs into `G` if `G` admits an `H`-packing. -/
def PacksInto {V : Type u} {ι : Type v} {W : ι → Type w}
    (H : ∀ i, SimpleGraph (W i)) (G : SimpleGraph V) : Prop :=
  ∃ G' : ι → G.Subgraph, IsSubgraphPacking H G G'

lemma isSubgraphPacking_def {V : Type u} {ι : Type v} {W : ι → Type w}
    (H : ∀ i, SimpleGraph (W i)) (G : SimpleGraph V) (G' : ι → G.Subgraph) :
    IsSubgraphPacking H G G' ↔
      Pairwise (fun i j ↦ Disjoint (G' i).edgeSet (G' j).edgeSet) ∧
        ∀ i, Nonempty ((G' i).coe ≃g H i) := Iff.rfl

lemma packsInto_def {V : Type u} {ι : Type v} {W : ι → Type w}
    (H : ∀ i, SimpleGraph (W i)) (G : SimpleGraph V) :
    PacksInto H G ↔ ∃ G' : ι → G.Subgraph, IsSubgraphPacking H G G' := Iff.rfl

private noncomputable def mapSubgraphIsoOfInjective {V₁ : Type u₁} {V₂ : Type u₂}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (f : G₁ →g G₂) (hf : Function.Injective f)
    (K : G₁.Subgraph) : (K.map f).coe ≃g K.coe :=
  ({ Equiv.Set.image f K.verts hf with
    map_rel_iff' := by
      rintro ⟨u, hu⟩ ⟨v, hv⟩
      change (K.map f).Adj (f u) (f v) ↔ K.Adj u v
      refine ⟨?_, fun h ↦ ⟨u, v, h, rfl, rfl⟩⟩
      rintro ⟨u', v', huv', hu', hv'⟩
      exact hf hu' ▸ hf hv' ▸ huv' } : K.coe ≃g (K.map f).coe).symm

private def congrIndexIso {ι : Type v} {W : ι → Type w} (H : ∀ i, SimpleGraph (W i))
    {i₁ i₂ : ι} (h : i₁ = i₂) : H i₁ ≃g H i₂ := h ▸ Iso.refl

private lemma IsSubgraphPacking.of_injective_hom {V₁ : Type u₁} {V₂ : Type u₂}
    {ι : Type v} {W : ι → Type w} {H : ∀ i, SimpleGraph (W i)}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (f : G₁ →g G₂) (hf : Function.Injective f)
    {G' : ι → G₁.Subgraph} (h : IsSubgraphPacking H G₁ G') :
    IsSubgraphPacking H G₂ (fun i ↦ (G' i).map f) := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · dsimp only; rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
    exact Set.disjoint_image_of_injective (Sym2.map.injective hf) (h.1 hij)
  · exact let ⟨e⟩ := h.2 i; ⟨(mapSubgraphIsoOfInjective f hf (G' i)).trans e⟩

private lemma IsSubgraphPacking.congr_family {V : Type u} {ι : Type v}
    {W₁ : ι → Type w₁} {W₂ : ι → Type w₂}
    {H₁ : ∀ i, SimpleGraph (W₁ i)} {H₂ : ∀ i, SimpleGraph (W₂ i)}
    {G : SimpleGraph V} {G' : ι → G.Subgraph}
    (e : ∀ i, H₁ i ≃g H₂ i) (h : IsSubgraphPacking H₁ G G') :
    IsSubgraphPacking H₂ G G' :=
  ⟨h.1, fun i ↦ let ⟨ei⟩ := h.2 i; ⟨ei.trans (e i)⟩⟩

private lemma IsSubgraphPacking.comp_injective {V : Type u} {ι : Type v₁} {ι' : Type v₂}
    {W : ι → Type w} {H : ∀ i, SimpleGraph (W i)} {G : SimpleGraph V}
    {G' : ι → G.Subgraph} {f : ι' → ι} (hf : Function.Injective f)
    (h : IsSubgraphPacking H G G') :
    IsSubgraphPacking (fun j ↦ H (f j)) G (fun j ↦ G' (f j)) :=
  ⟨h.1.comp_of_injective hf, fun j ↦ h.2 (f j)⟩

/-- Pushing an `H`-packing forward along an injective graph homomorphism `f : G₁ →g G₂` yields an
`H`-packing in `G₂`. -/
theorem PacksInto.of_injective_hom {V₁ : Type u₁} {V₂ : Type u₂} {ι : Type v} {W : ι → Type w}
    {H : ∀ i, SimpleGraph (W i)} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (f : G₁ →g G₂) (hf : Function.Injective f) (h : PacksInto H G₁) : PacksInto H G₂ :=
  let ⟨G', hG'⟩ := h; ⟨fun i ↦ (G' i).map f, hG'.of_injective_hom f hf⟩

/-- Monotonicity of subgraph packings with respect to the subgraph order on the host graph. -/
theorem PacksInto.mono {V : Type u} {ι : Type v} {W : ι → Type w}
    {H : ∀ i, SimpleGraph (W i)} {G₁ G₂ : SimpleGraph V}
    (hle : G₁ ≤ G₂) (h : PacksInto H G₁) : PacksInto H G₂ :=
  h.of_injective_hom (Hom.ofLE hle) Function.injective_id

/-- Existence of an `H`-packing is invariant under graph isomorphisms of the host graph. -/
theorem PacksInto.congr_host {V₁ : Type u₁} {V₂ : Type u₂} {ι : Type v} {W : ι → Type w}
    {H : ∀ i, SimpleGraph (W i)} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) : PacksInto H G₁ ↔ PacksInto H G₂ :=
  ⟨fun h ↦ h.of_injective_hom e.toHom e.injective,
    fun h ↦ h.of_injective_hom e.symm.toHom e.symm.injective⟩

/-- Existence of a subgraph packing is invariant under componentwise isomorphisms of the packed
family. -/
theorem PacksInto.congr_family {V : Type u} {ι : Type v} {W₁ : ι → Type w₁} {W₂ : ι → Type w₂}
    {H₁ : ∀ i, SimpleGraph (W₁ i)} {H₂ : ∀ i, SimpleGraph (W₂ i)} {G : SimpleGraph V}
    (e : ∀ i, H₁ i ≃g H₂ i) : PacksInto H₁ G ↔ PacksInto H₂ G :=
  ⟨fun ⟨G', h⟩ ↦ ⟨G', h.congr_family e⟩,
    fun ⟨G', h⟩ ↦ ⟨G', h.congr_family fun i ↦ (e i).symm⟩⟩

/-- Restricting an `H`-packing along an injective index map `f : ι' → ι` yields a packing of the
subfamily `j ↦ H (f j)`. -/
theorem PacksInto.comp_injective {V : Type u} {ι : Type v₁} {ι' : Type v₂} {W : ι → Type w}
    {H : ∀ i, SimpleGraph (W i)} {G : SimpleGraph V} {f : ι' → ι}
    (hf : Function.Injective f) (h : PacksInto H G) : PacksInto (fun j ↦ H (f j)) G :=
  let ⟨G', hG'⟩ := h; ⟨fun j ↦ G' (f j), hG'.comp_injective hf⟩

/-- Existence of a subgraph packing is invariant under bijective reindexing. -/
theorem PacksInto.reindex {V : Type u} {ι : Type v₁} {ι' : Type v₂} {W : ι → Type w}
    {H : ∀ i, SimpleGraph (W i)} {G : SimpleGraph V} (e : ι' ≃ ι) :
    PacksInto (fun j ↦ H (e j)) G ↔ PacksInto H G :=
  ⟨fun h ↦ (PacksInto.congr_family (fun i ↦ congrIndexIso H (e.apply_symm_apply i))).mp
      (PacksInto.comp_injective (H := fun j ↦ H (e j)) e.symm.injective h),
    fun h ↦ h.comp_injective e.injective⟩

end SubgraphPackings

/-! ### 2. Subgraph Decompositions -/

section SubgraphDecompositions

/-- An indexed family `G'` of subgraphs of `G` is an `H`-decomposition of `G` if it is an
`H`-packing in `G` whose edge sets cover `G.edgeSet`. -/
def IsSubgraphDecomposition {V : Type u} {ι : Type v} {W : ι → Type w}
    (H : ∀ i, SimpleGraph (W i)) (G : SimpleGraph V) (G' : ι → G.Subgraph) : Prop :=
  IsSubgraphPacking H G G' ∧ (⋃ i, (G' i).edgeSet) = G.edgeSet

/-- A simple graph `G` admits an `H`-decomposition if there exists an `H`-decomposition of `G`. -/
def HasSubgraphDecomposition {V : Type u} {ι : Type v} {W : ι → Type w}
    (H : ∀ i, SimpleGraph (W i)) (G : SimpleGraph V) : Prop :=
  ∃ G' : ι → G.Subgraph, IsSubgraphDecomposition H G G'

lemma isSubgraphDecomposition_def {V : Type u} {ι : Type v} {W : ι → Type w}
    (H : ∀ i, SimpleGraph (W i)) (G : SimpleGraph V) (G' : ι → G.Subgraph) :
    IsSubgraphDecomposition H G G' ↔
      IsSubgraphPacking H G G' ∧ (⋃ i, (G' i).edgeSet) = G.edgeSet := Iff.rfl

lemma hasSubgraphDecomposition_def {V : Type u} {ι : Type v} {W : ι → Type w}
    (H : ∀ i, SimpleGraph (W i)) (G : SimpleGraph V) :
    HasSubgraphDecomposition H G ↔
      ∃ G' : ι → G.Subgraph, IsSubgraphDecomposition H G G' := Iff.rfl

/-- Every `H`-decomposition of `G` is an `H`-packing in `G`. -/
theorem IsSubgraphDecomposition.isSubgraphPacking {V : Type u} {ι : Type v} {W : ι → Type w}
    {H : ∀ i, SimpleGraph (W i)} {G : SimpleGraph V} {G' : ι → G.Subgraph}
    (h : IsSubgraphDecomposition H G G') : IsSubgraphPacking H G G' := h.1

/-- If `G` admits an `H`-decomposition, then `H` packs into `G`. -/
theorem HasSubgraphDecomposition.packsInto {V : Type u} {ι : Type v} {W : ι → Type w}
    {H : ∀ i, SimpleGraph (W i)} {G : SimpleGraph V}
    (h : HasSubgraphDecomposition H G) : PacksInto H G :=
  let ⟨G', hG'⟩ := h; ⟨G', hG'.isSubgraphPacking⟩

/-- Characterization of `IsSubgraphDecomposition` via unique edge membership: each edge of `G`
belongs to `(G' i).edgeSet` for a unique index `i`, and each `(G' i).coe` is isomorphic to `H i`. -/
theorem isSubgraphDecomposition_iff_existsUnique_mem_edgeSet
    {V : Type u} {ι : Type v} {W : ι → Type w}
    {H : ∀ i, SimpleGraph (W i)} {G : SimpleGraph V} {G' : ι → G.Subgraph} :
    IsSubgraphDecomposition H G G' ↔
      (∀ e ∈ G.edgeSet, ∃! i, e ∈ (G' i).edgeSet) ∧ ∀ i, Nonempty ((G' i).coe ≃g H i) := by
  refine ⟨fun ⟨⟨hdisj, hiso⟩, hcov⟩ ↦ ⟨fun e he ↦ ?_, hiso⟩, fun ⟨huniq, hiso⟩ ↦ ⟨⟨?_, hiso⟩, ?_⟩⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov ▸ he)
    exact ⟨i, hi, fun j hj ↦ by_contra fun hji ↦ Set.disjoint_left.mp (hdisj hji) hj hi⟩
  · intro i j hij
    exact Set.disjoint_left.mpr fun e hei hej ↦
      hij ((huniq e ((G' i).edgeSet_subset hei)).unique hei hej)
  · exact Set.Subset.antisymm (Set.iUnion_subset fun i ↦ (G' i).edgeSet_subset)
      fun e he ↦ Set.mem_iUnion.mpr (huniq e he).exists

private lemma image_sym2Map_edgeSet_iso {V₁ : Type u₁} {V₂ : Type u₂}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    Sym2.map e '' G₁.edgeSet = G₂.edgeSet := by
  ext x; refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨y, hy, rfl⟩
    induction y using Sym2.ind with | _ a b => exact e.map_rel_iff.mpr hy
  · induction x using Sym2.ind with | _ u v =>
    exact ⟨s(e.symm u, e.symm v), e.symm.map_rel_iff.mpr hx, by simp⟩

private lemma IsSubgraphDecomposition.map_iso {V₁ : Type u₁} {V₂ : Type u₂}
    {ι : Type v} {W : ι → Type w} {H : ∀ i, SimpleGraph (W i)}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂)
    {G' : ι → G₁.Subgraph} (h : IsSubgraphDecomposition H G₁ G') :
    IsSubgraphDecomposition H G₂ (fun i ↦ (G' i).map e.toHom) := by
  refine ⟨h.1.of_injective_hom e.toHom e.injective, ?_⟩
  simp_rw [Subgraph.edgeSet_map, ← Set.image_iUnion, h.2]; exact image_sym2Map_edgeSet_iso e

/-- Existence of an `H`-decomposition is invariant under graph isomorphisms of the host graph. -/
theorem HasSubgraphDecomposition.congr_host {V₁ : Type u₁} {V₂ : Type u₂}
    {ι : Type v} {W : ι → Type w} {H : ∀ i, SimpleGraph (W i)}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    HasSubgraphDecomposition H G₁ ↔ HasSubgraphDecomposition H G₂ :=
  ⟨fun ⟨_, h⟩ ↦ ⟨_, h.map_iso e⟩, fun ⟨_, h⟩ ↦ ⟨_, h.map_iso e.symm⟩⟩

/-- Existence of a subgraph decomposition is invariant under componentwise isomorphisms of the
decomposing family. -/
theorem HasSubgraphDecomposition.congr_family {V : Type u} {ι : Type v}
    {W₁ : ι → Type w₁} {W₂ : ι → Type w₂}
    {H₁ : ∀ i, SimpleGraph (W₁ i)} {H₂ : ∀ i, SimpleGraph (W₂ i)} {G : SimpleGraph V}
    (e : ∀ i, H₁ i ≃g H₂ i) : HasSubgraphDecomposition H₁ G ↔ HasSubgraphDecomposition H₂ G :=
  ⟨fun ⟨G', hp, hc⟩ ↦ ⟨G', hp.congr_family e, hc⟩,
    fun ⟨G', hp, hc⟩ ↦ ⟨G', hp.congr_family (fun i ↦ (e i).symm), hc⟩⟩

private lemma iUnion_comp_equiv {α : Type*} {ι : Type v₁} {ι' : Type v₂}
    (e : ι' ≃ ι) (s : ι → Set α) : (⋃ j, s (e j)) = ⋃ i, s i :=
  e.surjective.iUnion_comp s

/-- Existence of a subgraph decomposition is invariant under bijective reindexing. -/
theorem HasSubgraphDecomposition.reindex {V : Type u} {ι : Type v₁} {ι' : Type v₂} {W : ι → Type w}
    {H : ∀ i, SimpleGraph (W i)} {G : SimpleGraph V} (e : ι' ≃ ι) :
    HasSubgraphDecomposition (fun j ↦ H (e j)) G ↔ HasSubgraphDecomposition H G := by
  refine ⟨fun ⟨G', hp, hc⟩ ↦ ⟨fun i ↦ G' (e.symm i), ?_, ?_⟩,
    fun ⟨G', hp, hc⟩ ↦ ⟨fun j ↦ G' (e j), hp.comp_injective e.injective, ?_⟩⟩
  · exact (hp.comp_injective e.symm.injective).congr_family
      (fun i ↦ congrIndexIso H (e.apply_symm_apply i))
  · rwa [iUnion_comp_equiv e.symm (fun j ↦ (G' j).edgeSet)]
  · rwa [iUnion_comp_equiv e (fun i ↦ (G' i).edgeSet)]

/-- Pruning isolated vertices across a decomposition: if `G` admits a `T`-decomposition and each
`H i` embeds into `T i` via an injective edge-reflecting map whose range contains all endpoints of
edges of `T i`, then `G` admits an `H`-decomposition. -/
theorem HasSubgraphDecomposition.of_edge_surj_embedding
    {V : Type u} {ι : Type v} {W₁ : ι → Type w₁} {W₂ : ι → Type w₂}
    {H : ∀ i, SimpleGraph (W₁ i)} {T : ∀ i, SimpleGraph (W₂ i)} {G : SimpleGraph V}
    (hf : ∀ i, ∃ f : W₁ i → W₂ i, Function.Injective f ∧
      (∀ x y, (H i).Adj x y ↔ (T i).Adj (f x) (f y)) ∧
      ∀ u v, (T i).Adj u v → u ∈ Set.range f ∧ v ∈ Set.range f)
    (hT : HasSubgraphDecomposition T G) : HasSubgraphDecomposition H G := by
  obtain ⟨G', hpack, hcov⟩ := hT
  have hsub : ∀ i, ∃ K : G.Subgraph, K.edgeSet = (G' i).edgeSet ∧ Nonempty (K.coe ≃g H i) := by
    intro i
    obtain ⟨f, hfinj, hfadj, hfsurj⟩ := hf i
    obtain ⟨e⟩ := hpack.2 i
    let K : G.Subgraph :=
      { verts := Subtype.val '' (e.symm '' Set.range f)
        Adj := (G' i).Adj
        adj_sub := (G' i).adj_sub
        edge_vert := fun {v w} hvw ↦ by
          let v' : (G' i).verts := ⟨v, (G' i).edge_vert hvw⟩
          let w' : (G' i).verts := ⟨w, (G' i).edge_vert hvw.symm⟩
          obtain ⟨x, hx⟩ := (hfsurj (e v') (e w') (e.map_rel_iff.mpr hvw)).1
          exact ⟨e.symm (f x), ⟨f x, ⟨x, rfl⟩, rfl⟩, by simp [hx, v']⟩
        symm := (G' i).symm }
    let g : W₁ i → K.verts := fun x ↦
      ⟨(e.symm (f x)).1, ⟨e.symm (f x), ⟨f x, ⟨x, rfl⟩, rfl⟩, rfl⟩⟩
    have hginj : Function.Injective g := fun x y hxy ↦
      hfinj (e.symm.injective (Subtype.ext (congrArg Subtype.val hxy : (g x).1 = (g y).1)))
    have hgsurj : Function.Surjective g := by
      rintro ⟨v, z, ⟨_, ⟨x, rfl⟩, rfl⟩, rfl⟩; exact ⟨x, rfl⟩
    let iso : H i ≃g K.coe :=
      { Equiv.ofBijective g ⟨hginj, hgsurj⟩ with
        map_rel_iff' := fun {x y} ↦ by
          change (G' i).coe.Adj (e.symm (f x)) (e.symm (f y)) ↔ (H i).Adj x y
          rw [e.symm.map_rel_iff, hfadj] }
    exact ⟨K, rfl, ⟨iso.symm⟩⟩
  choose G'' hedge hiso using hsub
  refine ⟨G'', ⟨fun i j hij ↦ ?_, hiso⟩, ?_⟩
  · dsimp only; rw [hedge i, hedge j]; exact hpack.1 hij
  · simp_rw [hedge]; exact hcov

end SubgraphDecompositions

/-! ### 3. Subgraph Factorizations and Spanning Factorizations -/

section SubgraphFactorizations

/-- An indexed family `G'` of subgraphs of `G` is an `H`-factorization of `G` if it is an
`H`-decomposition of `G` in which every `G' i` is spanning. -/
def IsSubgraphFactorization {V : Type u} {ι : Type v} {W : ι → Type w}
    (H : ∀ i, SimpleGraph (W i)) (G : SimpleGraph V) (G' : ι → G.Subgraph) : Prop :=
  IsSubgraphDecomposition H G G' ∧ ∀ i, (G' i).IsSpanning

/-- A simple graph `G` admits an `H`-factorization if there exists an `H`-factorization of `G`. -/
def HasSubgraphFactorization {V : Type u} {ι : Type v} {W : ι → Type w}
    (H : ∀ i, SimpleGraph (W i)) (G : SimpleGraph V) : Prop :=
  ∃ G' : ι → G.Subgraph, IsSubgraphFactorization H G G'

/-- A spanning factorization of `G` on the ambient vertex type `V` is an indexed family `F` of
subgraphs `F i ≤ G` on `V` whose edge sets are pairwise disjoint and cover `G.edgeSet`. -/
def IsSpanningFactorization {V : Type u} {ι : Type v}
    (G : SimpleGraph V) (F : ι → SimpleGraph V) : Prop :=
  (∀ i, F i ≤ G) ∧ Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet) ∧
    (⋃ i, (F i).edgeSet) = G.edgeSet

lemma isSubgraphFactorization_def {V : Type u} {ι : Type v} {W : ι → Type w}
    (H : ∀ i, SimpleGraph (W i)) (G : SimpleGraph V) (G' : ι → G.Subgraph) :
    IsSubgraphFactorization H G G' ↔
      IsSubgraphDecomposition H G G' ∧ ∀ i, (G' i).IsSpanning := Iff.rfl

lemma hasSubgraphFactorization_def {V : Type u} {ι : Type v} {W : ι → Type w}
    (H : ∀ i, SimpleGraph (W i)) (G : SimpleGraph V) :
    HasSubgraphFactorization H G ↔
      ∃ G' : ι → G.Subgraph, IsSubgraphFactorization H G G' := Iff.rfl

lemma isSpanningFactorization_def {V : Type u} {ι : Type v}
    (G : SimpleGraph V) (F : ι → SimpleGraph V) :
    IsSpanningFactorization G F ↔
      (∀ i, F i ≤ G) ∧ Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet) ∧
        (⋃ i, (F i).edgeSet) = G.edgeSet := Iff.rfl

/-- Every `H`-factorization of `G` is an `H`-decomposition of `G`. -/
theorem IsSubgraphFactorization.isSubgraphDecomposition {V : Type u} {ι : Type v} {W : ι → Type w}
    {H : ∀ i, SimpleGraph (W i)} {G : SimpleGraph V} {G' : ι → G.Subgraph}
    (h : IsSubgraphFactorization H G G') : IsSubgraphDecomposition H G G' := h.1

/-- If `G` admits an `H`-factorization, then `G` admits an `H`-decomposition. -/
theorem HasSubgraphFactorization.hasSubgraphDecomposition {V : Type u} {ι : Type v} {W : ι → Type w}
    {H : ∀ i, SimpleGraph (W i)} {G : SimpleGraph V}
    (h : HasSubgraphFactorization H G) : HasSubgraphDecomposition H G :=
  let ⟨G', hG'⟩ := h; ⟨G', hG'.isSubgraphDecomposition⟩

/-- If `G` admits an `H`-factorization, then `H` packs into `G`. -/
theorem HasSubgraphFactorization.packsInto {V : Type u} {ι : Type v} {W : ι → Type w}
    {H : ∀ i, SimpleGraph (W i)} {G : SimpleGraph V}
    (h : HasSubgraphFactorization H G) : PacksInto H G := h.hasSubgraphDecomposition.packsInto

/-- Lattice characterization of `IsSpanningFactorization`: `F` is a spanning factorization of `G`
if and only if `F` is pairwise disjoint in `SimpleGraph V` and `⨆ i, F i = G`. -/
theorem isSpanningFactorization_iff_sSup {V : Type u} {ι : Type v}
    {G : SimpleGraph V} {F : ι → SimpleGraph V} :
    IsSpanningFactorization G F ↔
      Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧ ⨆ i, F i = G := by
  rw [isSpanningFactorization_def, ← edgeSet_inj, edgeSet_iSup]
  simp_rw [disjoint_edgeSet]
  refine ⟨fun ⟨_, hdisj, hcov⟩ ↦ ⟨hdisj, hcov⟩, fun ⟨hdisj, hcov⟩ ↦ ⟨fun i ↦ ?_, hdisj, hcov⟩⟩
  rw [← edgeSet_subset_edgeSet, ← hcov]
  exact Set.subset_iUnion (fun j ↦ (F j).edgeSet) i

/-- Pointwise adjacency characterization of `IsSpanningFactorization`: each `F i ≤ G`, and every
edge of `G` belongs to a unique factor `F i`. -/
theorem isSpanningFactorization_iff_existsUnique_adj {V : Type u} {ι : Type v}
    {G : SimpleGraph V} {F : ι → SimpleGraph V} :
    IsSpanningFactorization G F ↔
      (∀ i, F i ≤ G) ∧ ∀ ⦃u v : V⦄, G.Adj u v → ∃! i, (F i).Adj u v := by
  refine ⟨fun ⟨hle, hdisj, hcov⟩ ↦ ⟨hle, fun u v huv ↦ ?_⟩,
    fun ⟨hle, huniq⟩ ↦ ⟨hle, fun i j hij ↦ ?_, ?_⟩⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ huv : s(u, v) ∈ ⋃ i, (F i).edgeSet)
    exact ⟨i, hi, fun j hj ↦ by_contra fun hji ↦ Set.disjoint_left.mp (hdisj hji) hj hi⟩
  · dsimp only; rw [Set.disjoint_left, Sym2.forall]
    exact fun u v hui huj ↦ hij ((huniq (hle i hui)).unique hui huj)
  · refine Set.Subset.antisymm (Set.iUnion_subset fun i ↦ edgeSet_mono (hle i)) ?_
    rw [Set.subset_def, Sym2.forall]
    exact fun u v huv ↦ Set.mem_iUnion.mpr (huniq huv).exists

/-- Equivalence between `HasSubgraphFactorization` via `Subgraph G` and `IsSpanningFactorization`
on `SimpleGraph V`. -/
theorem hasSubgraphFactorization_iff_exists_isSpanningFactorization
    {V : Type u} {ι : Type v} {W : ι → Type w}
    {H : ∀ i, SimpleGraph (W i)} {G : SimpleGraph V} :
    HasSubgraphFactorization H G ↔
      ∃ F : ι → SimpleGraph V, IsSpanningFactorization G F ∧ ∀ i, Nonempty (F i ≃g H i) := by
  constructor
  · rintro ⟨G', ⟨⟨hdisj, hiso⟩, hcov⟩, hspan⟩
    refine ⟨fun i ↦ (G' i).spanningCoe, ⟨fun i ↦ (G' i).spanningCoe_le, ?_, ?_⟩, fun i ↦ ?_⟩
    · simpa only [Subgraph.edgeSet_spanningCoe] using hdisj
    · simpa only [Subgraph.edgeSet_spanningCoe] using hcov
    · exact let ⟨e⟩ := hiso i; ⟨((G' i).spanningCoeEquivCoeOfSpanning (hspan i)).trans e⟩
  · rintro ⟨F, ⟨hle, hdisj, hcov⟩, hiso⟩
    let G' : ι → G.Subgraph := fun i ↦ G.toSubgraph (F i) (hle i)
    have hedge : ∀ i, (G' i).edgeSet = (F i).edgeSet := fun i ↦
      (Subgraph.edgeSet_spanningCoe (G' i)).symm
    refine ⟨G', ⟨⟨?_, fun i ↦ ?_⟩, ?_⟩, fun i ↦ toSubgraph.isSpanning (F i) (hle i)⟩
    · simpa only [hedge] using hdisj
    · obtain ⟨e⟩ := hiso i
      have hspan := toSubgraph.isSpanning (F i) (hle i)
      exact ⟨((G' i).spanningCoeEquivCoeOfSpanning hspan).symm.trans e⟩
    · simpa only [hedge] using hcov

/-- Under a spanning factorization `F` of `G`, the neighborhoods `(F i).neighborSet v` at any
vertex `v` are pairwise disjoint. -/
theorem IsSpanningFactorization.pairwise_disjoint_neighborSet {V : Type u} {ι : Type v}
    {G : SimpleGraph V} {F : ι → SimpleGraph V}
    (hF : IsSpanningFactorization G F) (v : V) :
    Pairwise (fun i j ↦ Disjoint ((F i).neighborSet v) ((F j).neighborSet v)) :=
  fun i j hij ↦ Set.disjoint_left.mpr fun w hwi hwj ↦ Set.disjoint_left.mp (hF.2.1 hij)
    (show s(v, w) ∈ (F i).edgeSet from hwi) (show s(v, w) ∈ (F j).edgeSet from hwj)

/-- Under a spanning factorization `F` of `G`, the neighborhoods `(F i).neighborSet v` cover
`G.neighborSet v` at every vertex `v`. -/
theorem IsSpanningFactorization.iUnion_neighborSet {V : Type u} {ι : Type v}
    {G : SimpleGraph V} {F : ι → SimpleGraph V}
    (hF : IsSpanningFactorization G F) (v : V) :
    (⋃ i, (F i).neighborSet v) = G.neighborSet v := by
  obtain ⟨hle, huniq⟩ := isSpanningFactorization_iff_existsUnique_adj.mp hF
  ext w; simp only [Set.mem_iUnion, mem_neighborSet]
  exact ⟨fun ⟨i, hi⟩ ↦ hle i hi, fun hvw ↦ (huniq hvw).exists⟩

/-- Cardinal degree additivity under a spanning factorization: the cardinal degree of any vertex `v`
in `G` equals the cardinal sum of its degrees across the factors `F i`. -/
theorem IsSpanningFactorization.card_neighborSet_eq_sum {V ι : Type u}
    {G : SimpleGraph V} {F : ι → SimpleGraph V}
    (hF : IsSpanningFactorization G F) (v : V) :
    #(G.neighborSet v) = Cardinal.sum fun i ↦ #((F i).neighborSet v) := by
  rw [← hF.iUnion_neighborSet v]
  exact Cardinal.mk_iUnion_eq_sum_mk (hF.pairwise_disjoint_neighborSet v)

private lemma IsSubgraphFactorization.map_iso {V₁ : Type u₁} {V₂ : Type u₂}
    {ι : Type v} {W : ι → Type w} {H : ∀ i, SimpleGraph (W i)}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂)
    {G' : ι → G₁.Subgraph} (h : IsSubgraphFactorization H G₁ G') :
    IsSubgraphFactorization H G₂ (fun i ↦ (G' i).map e.toHom) :=
  ⟨h.1.map_iso e, fun i v ↦ ⟨e.symm v, h.2 i (e.symm v), e.apply_symm_apply v⟩⟩

/-- Existence of an `H`-factorization is invariant under graph isomorphisms of the host graph. -/
theorem HasSubgraphFactorization.congr_host {V₁ : Type u₁} {V₂ : Type u₂}
    {ι : Type v} {W : ι → Type w} {H : ∀ i, SimpleGraph (W i)}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    HasSubgraphFactorization H G₁ ↔ HasSubgraphFactorization H G₂ :=
  ⟨fun ⟨_, h⟩ ↦ ⟨_, h.map_iso e⟩, fun ⟨_, h⟩ ↦ ⟨_, h.map_iso e.symm⟩⟩

/-- Existence of a subgraph factorization is invariant under componentwise isomorphisms of the
factorizing family. -/
theorem HasSubgraphFactorization.congr_family {V : Type u} {ι : Type v}
    {W₁ : ι → Type w₁} {W₂ : ι → Type w₂}
    {H₁ : ∀ i, SimpleGraph (W₁ i)} {H₂ : ∀ i, SimpleGraph (W₂ i)} {G : SimpleGraph V}
    (e : ∀ i, H₁ i ≃g H₂ i) : HasSubgraphFactorization H₁ G ↔ HasSubgraphFactorization H₂ G :=
  ⟨fun ⟨G', ⟨hp, hc⟩, hs⟩ ↦ ⟨G', ⟨hp.congr_family e, hc⟩, hs⟩,
    fun ⟨G', ⟨hp, hc⟩, hs⟩ ↦ ⟨G', ⟨hp.congr_family (fun i ↦ (e i).symm), hc⟩, hs⟩⟩

/-- Existence of a subgraph factorization is invariant under bijective reindexing. -/
theorem HasSubgraphFactorization.reindex {V : Type u} {ι : Type v₁} {ι' : Type v₂} {W : ι → Type w}
    {H : ∀ i, SimpleGraph (W i)} {G : SimpleGraph V} (e : ι' ≃ ι) :
    HasSubgraphFactorization (fun j ↦ H (e j)) G ↔ HasSubgraphFactorization H G := by
  refine ⟨fun ⟨G', ⟨hp, hc⟩, hs⟩ ↦ ⟨fun i ↦ G' (e.symm i), ⟨?_, ?_⟩, fun i ↦ hs (e.symm i)⟩,
    fun ⟨G', ⟨hp, hc⟩, hs⟩ ↦
      ⟨fun j ↦ G' (e j), ⟨hp.comp_injective e.injective, ?_⟩, fun j ↦ hs (e j)⟩⟩
  · exact (hp.comp_injective e.symm.injective).congr_family
      (fun i ↦ congrIndexIso H (e.apply_symm_apply i))
  · rwa [iUnion_comp_equiv e.symm (fun j ↦ (G' j).edgeSet)]
  · rwa [iUnion_comp_equiv e (fun i ↦ (G' i).edgeSet)]

/-- Transitivity of spanning factorizations: refining each factor `F i` of `G` by a spanning
factorization `E i` yields a spanning factorization of `G` indexed by `Σ i, κ i`. -/
theorem IsSpanningFactorization.comp {V : Type u} {ι : Type v} {κ : ι → Type v'}
    {G : SimpleGraph V} {F : ι → SimpleGraph V} {E : ∀ i, κ i → SimpleGraph V}
    (hF : IsSpanningFactorization G F) (hE : ∀ i, IsSpanningFactorization (F i) (E i)) :
    IsSpanningFactorization G (fun p : Σ i, κ i ↦ E p.1 p.2) := by
  rw [isSpanningFactorization_iff_existsUnique_adj]
  obtain ⟨hFle, hFuniq⟩ := isSpanningFactorization_iff_existsUnique_adj.mp hF
  refine ⟨fun p ↦ ((hE p.1).1 p.2).trans (hFle p.1), fun u v huv ↦ ?_⟩
  obtain ⟨i, hi, hiuniq⟩ := hFuniq huv
  obtain ⟨_, hEuniq⟩ := isSpanningFactorization_iff_existsUnique_adj.mp (hE i)
  obtain ⟨j, hj, hjuniq⟩ := hEuniq hi
  refine ⟨⟨i, j⟩, hj, fun ⟨i', j'⟩ hij' ↦ ?_⟩
  obtain rfl : i' = i := hiuniq i' ((hE i').1 j' hij')
  obtain rfl : j' = j := hjuniq j' hij'
  rfl

/-- Refinement transitivity for `HasSubgraphFactorization` along a spanning factorization of `G`. -/
theorem IsSpanningFactorization.refine_hasSubgraphFactorization
    {V : Type u} {ι : Type v} {κ : ι → Type v'} {W : ∀ i, κ i → Type w}
    {K : ∀ i j, SimpleGraph (W i j)} {G : SimpleGraph V} {F : ι → SimpleGraph V}
    (hF : IsSpanningFactorization G F)
    (hK : ∀ i, HasSubgraphFactorization (K i) (F i)) :
    HasSubgraphFactorization (fun p : Σ i, κ i ↦ K p.1 p.2) G := by
  rw [hasSubgraphFactorization_iff_exists_isSpanningFactorization]
  have hK' : ∀ i, ∃ E : κ i → SimpleGraph V,
      IsSpanningFactorization (F i) E ∧ ∀ j, Nonempty (E j ≃g K i j) :=
    fun i ↦ hasSubgraphFactorization_iff_exists_isSpanningFactorization.mp (hK i)
  choose E hE hiso using hK'
  exact ⟨fun p ↦ E p.1 p.2, hF.comp hE, fun p ↦ hiso p.1 p.2⟩

/-- Refinement transitivity for `HasSubgraphDecomposition` along a spanning factorization of `G`. -/
theorem IsSpanningFactorization.refine_hasSubgraphDecomposition
    {V : Type u} {ι : Type v} {κ : ι → Type v'} {W : ∀ i, κ i → Type w}
    {K : ∀ i j, SimpleGraph (W i j)} {G : SimpleGraph V} {F : ι → SimpleGraph V}
    (hF : IsSpanningFactorization G F)
    (hK : ∀ i, HasSubgraphDecomposition (K i) (F i)) :
    HasSubgraphDecomposition (fun p : Σ i, κ i ↦ K p.1 p.2) G := by
  choose G'' hG'' using hK
  obtain ⟨hFle, hFuniq⟩ := isSpanningFactorization_iff_existsUnique_adj.mp hF
  let G' : (Σ i, κ i) → G.Subgraph := fun p ↦ (G'' p.1 p.2).map (Hom.ofLE (hFle p.1))
  have hedge : ∀ p : Σ i, κ i, (G' p).edgeSet = (G'' p.1 p.2).edgeSet := fun p ↦ by
    rw [Subgraph.edgeSet_map, Hom.coe_ofLE, Sym2.map_id, Set.image_id]
  refine ⟨G', isSubgraphDecomposition_iff_existsUnique_mem_edgeSet.mpr ⟨fun e he ↦ ?_, fun p ↦ ?_⟩⟩
  · induction e using Sym2.ind with | _ u v =>
    obtain ⟨i, hi, hiuniq⟩ := hFuniq he
    obtain ⟨hKuniq, _⟩ := isSubgraphDecomposition_iff_existsUnique_mem_edgeSet.mp (hG'' i)
    obtain ⟨j, hj, hjuniq⟩ := hKuniq s(u, v) hi
    refine ⟨⟨i, j⟩, by dsimp only; rwa [hedge], ?_⟩
    rintro ⟨i', j'⟩ hij'
    rw [hedge] at hij'
    obtain rfl : i' = i := hiuniq i' ((G'' i' j').edgeSet_subset hij')
    obtain rfl : j' = j := hjuniq j' hij'
    rfl
  · obtain ⟨e⟩ := (hG'' p.1).1.2 p.2
    exact ⟨(mapSubgraphIsoOfInjective (Hom.ofLE (hFle p.1)) Function.injective_id
      (G'' p.1 p.2)).trans e⟩

end SubgraphFactorizations

/-! ### 4. Componentwise Assembly -/

section ComponentwiseAssembly

/-- Glues a family of graphs `Fc c` defined on the supports `c.supp` of the connected components of
`G` into a single `SimpleGraph V`, with no edges crossing between distinct components of `G`. -/
def glueConnectedComponents {V : Type u} {G : SimpleGraph V}
    (Fc : ∀ c : G.ConnectedComponent, SimpleGraph c.supp) : SimpleGraph V where
  Adj u v := ∃ (c : G.ConnectedComponent) (hu : u ∈ c.supp) (hv : v ∈ c.supp),
    (Fc c).Adj ⟨u, hu⟩ ⟨v, hv⟩
  symm := ⟨fun _ _ ⟨c, hu, hv, hadj⟩ ↦ ⟨c, hv, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨c, _, _, hadj⟩ ↦ (Fc c).irrefl hadj⟩

@[simp, grind =]
lemma glueConnectedComponents_adj {V : Type u} {G : SimpleGraph V}
    (Fc : ∀ c : G.ConnectedComponent, SimpleGraph c.supp) (u v : V) :
    (glueConnectedComponents Fc).Adj u v ↔
      ∃ (c : G.ConnectedComponent) (hu : u ∈ c.supp) (hv : v ∈ c.supp),
        (Fc c).Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
  Iff.rfl

private lemma glueConnectedComponents_adj_iff_mk {V : Type u} {G : SimpleGraph V}
    (Fc : ∀ c : G.ConnectedComponent, SimpleGraph c.supp) (u v : V) :
    (glueConnectedComponents Fc).Adj u v ↔
      ∃ hv : v ∈ (G.connectedComponentMk u).supp,
        (Fc (G.connectedComponentMk u)).Adj ⟨u, rfl⟩ ⟨v, hv⟩ := by
  rw [glueConnectedComponents_adj]
  refine ⟨fun ⟨c, hu, hv, hadj⟩ ↦ ?_, fun ⟨hv, hadj⟩ ↦ ⟨G.connectedComponentMk u, rfl, hv, hadj⟩⟩
  rw [ConnectedComponent.mem_supp_iff] at hu; subst hu; exact ⟨hv, hadj⟩

/-- If `Fc c ≤ G.induce c.supp` on every connected component `c` of `G`, then the glued graph
`glueConnectedComponents Fc` is a spanning subgraph of `G`. -/
theorem glueConnectedComponents_le {V : Type u} {G : SimpleGraph V}
    {Fc : ∀ c : G.ConnectedComponent, SimpleGraph c.supp}
    (hFc : ∀ c, Fc c ≤ G.induce c.supp) :
    glueConnectedComponents Fc ≤ G :=
  fun _ _ ⟨c, _, _, hadj⟩ ↦ hFc c hadj

/-- Restricting `glueConnectedComponents Fc` to the support of any connected component `c` of `G`
recovers `Fc c`. -/
theorem induce_glueConnectedComponents {V : Type u} {G : SimpleGraph V}
    (Fc : ∀ c : G.ConnectedComponent, SimpleGraph c.supp) (c : G.ConnectedComponent) :
    (glueConnectedComponents Fc).induce c.supp = Fc c := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp only [induce_adj, glueConnectedComponents_adj]
  refine ⟨fun ⟨c', hu', _, hadj⟩ ↦ ?_, fun hadj ↦ ⟨c, hu, hv, hadj⟩⟩
  obtain rfl : c' = c := hu'.symm.trans hu; exact hadj

/-- For any vertex `v : V`, the neighborhood of `v` in `glueConnectedComponents Fc` has the same
cardinality as the neighborhood of `⟨v, rfl⟩` in `Fc (G.connectedComponentMk v)`. -/
theorem card_neighborSet_glueConnectedComponents {V : Type u} {G : SimpleGraph V}
    (Fc : ∀ c : G.ConnectedComponent, SimpleGraph c.supp) (v : V) :
    #((glueConnectedComponents Fc).neighborSet v) =
      #((Fc (G.connectedComponentMk v)).neighborSet ⟨v, rfl⟩) :=
  Cardinal.mk_congr
    { toFun := fun w ↦
        let h := (glueConnectedComponents_adj_iff_mk Fc v w.1).mp w.2
        ⟨⟨w.1, h.choose⟩, h.choose_spec⟩
      invFun := fun w ↦ ⟨w.1.1, ⟨G.connectedComponentMk v, rfl, w.1.2, w.2⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }

private def glueComponentHom {V : Type u} {G : SimpleGraph V}
    (Fc : ∀ c : G.ConnectedComponent, SimpleGraph c.supp) (c : G.ConnectedComponent) :
    Fc c →g glueConnectedComponents Fc where
  toFun x := x.1
  map_rel' {x y} hadj := ⟨c, x.2, y.2, hadj⟩

private lemma lift_walk_glueConnectedComponents {V : Type u} {G : SimpleGraph V}
    (Fc : ∀ c : G.ConnectedComponent, SimpleGraph c.supp) (c : G.ConnectedComponent)
    {u v : V} (p : (glueConnectedComponents Fc).Walk u v) (hu : u ∈ c.supp) :
    ∃ (hv : v ∈ c.supp) (p' : (Fc c).Walk ⟨u, hu⟩ ⟨v, hv⟩),
      p'.map (glueComponentHom Fc c) = p := by
  induction p with
  | nil => exact ⟨hu, .nil, rfl⟩
  | @cons u w v hadj q ih =>
    have ⟨c', hu', hw', hadj'⟩ := hadj
    obtain rfl : c' = c := hu'.symm.trans hu
    obtain ⟨hv, q', hq'⟩ := ih hw'
    exact ⟨hv, .cons hadj' q', congrArg (Walk.cons hadj) hq'⟩

/-- If `Fc c` is acyclic on every connected component `c` of `G`, then
`glueConnectedComponents Fc` is acyclic. -/
theorem isAcyclic_glueConnectedComponents {V : Type u} {G : SimpleGraph V}
    {Fc : ∀ c : G.ConnectedComponent, SimpleGraph c.supp}
    (hFc : ∀ c, (Fc c).IsAcyclic) :
    (glueConnectedComponents Fc).IsAcyclic := by
  intro v p hp
  let c := G.connectedComponentMk v
  obtain ⟨hv, p', hp'⟩ := lift_walk_glueConnectedComponents Fc c p rfl
  obtain rfl : hv = rfl := Subsingleton.elim _ _
  exact hFc c p' (hp' ▸ hp).of_map

/-- Assembling spanning factorizations `Fc c` on the induced connected components `G.induce c.supp`
yields a spanning factorization of `G`. -/
theorem IsSpanningFactorization.glueConnectedComponents {V : Type u} {ι : Type v}
    {G : SimpleGraph V} {Fc : ∀ c : G.ConnectedComponent, ι → SimpleGraph c.supp}
    (hFc : ∀ c, IsSpanningFactorization (G.induce c.supp) (Fc c)) :
    IsSpanningFactorization G (fun i ↦ glueConnectedComponents (fun c ↦ Fc c i)) := by
  rw [isSpanningFactorization_iff_existsUnique_adj]
  refine ⟨fun i ↦ glueConnectedComponents_le (fun c ↦ (hFc c).1 i), fun u v huv ↦ ?_⟩
  let c := G.connectedComponentMk u
  have hv : v ∈ c.supp := ConnectedComponent.connectedComponentMk_eq_of_adj huv.symm
  obtain ⟨_, huniq⟩ := isSpanningFactorization_iff_existsUnique_adj.mp (hFc c)
  obtain ⟨i, hi, hiuniq⟩ := huniq (u := ⟨u, rfl⟩) (v := ⟨v, hv⟩) huv
  refine ⟨i, ⟨c, rfl, hv, hi⟩, fun j hj ↦ ?_⟩
  obtain ⟨_, hj'⟩ := (glueConnectedComponents_adj_iff_mk (fun d ↦ Fc d j) u v).mp hj
  exact hiuniq j hj'

end ComponentwiseAssembly

/-! ### 5. Cardinal-Regular Factorizations -/

section CardinalRegularFactorizations

/-- An `ι`-indexed family `G'` of subgraphs of `G` is a **`μ`-factorization** of `G`
(`IsCardRegularFactorization G μ G'`) if each `G' i` is a spanning `μ`-regular subgraph of `G` and
the edge sets `(G' i).edgeSet` partition `G.edgeSet`. -/
def IsCardRegularFactorization {V : Type u} {ι : Type v} (G : SimpleGraph V) (μ : Cardinal.{u})
    (G' : ι → G.Subgraph) : Prop :=
  (∀ i, (G' i).IsSpanning) ∧ (∀ i, IsCardRegular (G' i).coe μ) ∧
    Pairwise (fun i j ↦ Disjoint (G' i).edgeSet (G' j).edgeSet) ∧
      (⋃ i, (G' i).edgeSet) = G.edgeSet

/-- A simple graph `G` admits an `ι`-indexed **`μ`-factorization** (`HasCardRegularFactorization`)
if there exists `G' : ι → G.Subgraph` satisfying `IsCardRegularFactorization G μ G'`. -/
def HasCardRegularFactorization {V : Type u} (ι : Type v) (G : SimpleGraph V)
    (μ : Cardinal.{u}) : Prop :=
  ∃ G' : ι → G.Subgraph, IsCardRegularFactorization G μ G'

lemma isCardRegularFactorization_def {V : Type u} {ι : Type v} (G : SimpleGraph V)
    (μ : Cardinal.{u}) (G' : ι → G.Subgraph) :
    IsCardRegularFactorization G μ G' ↔
      (∀ i, (G' i).IsSpanning) ∧ (∀ i, IsCardRegular (G' i).coe μ) ∧
        Pairwise (fun i j ↦ Disjoint (G' i).edgeSet (G' j).edgeSet) ∧
          (⋃ i, (G' i).edgeSet) = G.edgeSet :=
  Iff.rfl

lemma hasCardRegularFactorization_def {V : Type u} (ι : Type v) (G : SimpleGraph V)
    (μ : Cardinal.{u}) :
    HasCardRegularFactorization ι G μ ↔
      ∃ G' : ι → G.Subgraph, IsCardRegularFactorization G μ G' :=
  Iff.rfl

/-- Equivalence between `HasCardRegularFactorization` via `G.Subgraph` and an ambient
`IsSpanningFactorization` on `SimpleGraph V` into `μ`-regular graphs. -/
theorem hasCardRegularFactorization_iff_exists_isSpanningFactorization
    {V : Type u} {ι : Type v} {G : SimpleGraph V} {μ : Cardinal.{u}} :
    HasCardRegularFactorization ι G μ ↔
      ∃ F : ι → SimpleGraph V, IsSpanningFactorization G F ∧ ∀ i, IsCardRegular (F i) μ := by
  constructor
  · rintro ⟨G', hspan, hreg, hdisj, hcov⟩
    refine ⟨fun i ↦ (G' i).spanningCoe, ⟨fun i ↦ (G' i).spanningCoe_le, ?_, ?_⟩, fun i ↦ ?_⟩
    · simpa only [Subgraph.edgeSet_spanningCoe] using hdisj
    · simpa only [Subgraph.edgeSet_spanningCoe] using hcov
    · exact (Iso.isCardRegular_iff ((G' i).spanningCoeEquivCoeOfSpanning (hspan i))).mpr (hreg i)
  · rintro ⟨F, ⟨hle, hdisj, hcov⟩, hreg⟩
    let G' : ι → G.Subgraph := fun i ↦ G.toSubgraph (F i) (hle i)
    have hedge : ∀ i, (G' i).edgeSet = (F i).edgeSet := fun i ↦
      (Subgraph.edgeSet_spanningCoe (G' i)).symm
    have hspan : ∀ i, (G' i).IsSpanning := fun i ↦ toSubgraph.isSpanning (F i) (hle i)
    refine ⟨G', hspan, fun i ↦ ?_, by simpa only [hedge] using hdisj,
      by simpa only [hedge] using hcov⟩
    exact (Iso.isCardRegular_iff ((G' i).spanningCoeEquivCoeOfSpanning (hspan i))).mp (hreg i)

/-- A `1`-factorization of `G` is precisely an edge-partition of `G` into perfect matchings. -/
theorem isCardRegularFactorization_one_iff {V : Type u} {ι : Type v}
    {G : SimpleGraph V} {G' : ι → G.Subgraph} :
    IsCardRegularFactorization G 1 G' ↔
      (∀ i, (G' i).IsPerfectMatching) ∧
        Pairwise (fun i j ↦ Disjoint (G' i).edgeSet (G' j).edgeSet) ∧
          (⋃ i, (G' i).edgeSet) = G.edgeSet := by
  simp only [isCardRegularFactorization_def,
    Subgraph.isPerfectMatching_iff_isSpanning_and_isCardRegular_one, forall_and, and_assoc]

private lemma IsCardRegularFactorization.map_iso {V₁ V₂ : Type u} {ι : Type v}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {μ : Cardinal.{u}} (e : G₁ ≃g G₂)
    {G' : ι → G₁.Subgraph} (h : IsCardRegularFactorization G₁ μ G') :
    IsCardRegularFactorization G₂ μ (fun i ↦ (G' i).map e.toHom) := by
  obtain ⟨hspan, hreg, hdisj, hcov⟩ := h
  refine ⟨fun i v ↦ ⟨e.symm v, hspan i (e.symm v), e.apply_symm_apply v⟩,
    fun i ↦
      (Iso.isCardRegular_iff (mapSubgraphIsoOfInjective e.toHom e.injective (G' i))).mpr
        (hreg i),
    fun i j hij ↦ ?_, ?_⟩
  · dsimp only; rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
    exact Set.disjoint_image_of_injective (Sym2.map.injective e.injective) (hdisj hij)
  · simp_rw [Subgraph.edgeSet_map, ← Set.image_iUnion, hcov]
    exact image_sym2Map_edgeSet_iso e

/-- Existence of a `μ`-factorization is invariant under graph isomorphisms of the host graph. -/
theorem HasCardRegularFactorization.congr_host {V₁ V₂ : Type u} {ι : Type v}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {μ : Cardinal.{u}} (e : G₁ ≃g G₂) :
    HasCardRegularFactorization ι G₁ μ ↔ HasCardRegularFactorization ι G₂ μ :=
  ⟨fun ⟨_, h⟩ ↦ ⟨_, h.map_iso e⟩, fun ⟨_, h⟩ ↦ ⟨_, h.map_iso e.symm⟩⟩

private lemma IsCardRegularFactorization.comp_equiv {V : Type u} {ι : Type v₁} {ι' : Type v₂}
    {G : SimpleGraph V} {μ : Cardinal.{u}} {G' : ι → G.Subgraph} (e : ι' ≃ ι)
    (h : IsCardRegularFactorization G μ G') :
    IsCardRegularFactorization G μ (fun j ↦ G' (e j)) :=
  ⟨fun j ↦ h.1 (e j), fun j ↦ h.2.1 (e j), h.2.2.1.comp_of_injective e.injective,
    (iUnion_comp_equiv e (fun i ↦ (G' i).edgeSet)).trans h.2.2.2⟩

/-- Existence of a `μ`-factorization is invariant under bijective reindexing. -/
theorem HasCardRegularFactorization.reindex {V : Type u} {ι : Type v₁} {ι' : Type v₂}
    {G : SimpleGraph V} {μ : Cardinal.{u}} (e : ι' ≃ ι) :
    HasCardRegularFactorization ι' G μ ↔ HasCardRegularFactorization ι G μ :=
  ⟨fun ⟨_, h⟩ ↦ ⟨_, h.comp_equiv e.symm⟩, fun ⟨_, h⟩ ↦ ⟨_, h.comp_equiv e⟩⟩

/-- Gluing `μ`-regular graphs across the connected components of `G` produces a `μ`-regular graph
on `V`. -/
theorem isCardRegular_glueConnectedComponents {V : Type u} {G : SimpleGraph V} {μ : Cardinal.{u}}
    {Fc : ∀ c : G.ConnectedComponent, SimpleGraph c.supp}
    (hFc : ∀ c, IsCardRegular (Fc c) μ) :
    IsCardRegular (glueConnectedComponents Fc) μ :=
  fun v ↦ (card_neighborSet_glueConnectedComponents Fc v).trans
    (hFc (G.connectedComponentMk v) ⟨v, rfl⟩)

/-- Componentwise assembly of `μ`-factorizations: if every connected component of `G` admits an
`ι`-indexed `μ`-factorization, then `G` admits an `ι`-indexed `μ`-factorization. -/
theorem HasCardRegularFactorization.of_connectedComponent {V : Type u} {ι : Type v}
    {G : SimpleGraph V} {μ : Cardinal.{u}}
    (h : ∀ c : G.ConnectedComponent, HasCardRegularFactorization ι (G.induce c.supp) μ) :
    HasCardRegularFactorization ι G μ := by
  rw [hasCardRegularFactorization_iff_exists_isSpanningFactorization]
  have hc : ∀ c : G.ConnectedComponent,
      ∃ F : ι → SimpleGraph c.supp,
        IsSpanningFactorization (G.induce c.supp) F ∧ ∀ i, IsCardRegular (F i) μ :=
    fun c ↦ hasCardRegularFactorization_iff_exists_isSpanningFactorization.mp (h c)
  choose Fc hFc_fact hFc_reg using hc
  exact ⟨fun i ↦ glueConnectedComponents (fun c ↦ Fc c i),
    IsSpanningFactorization.glueConnectedComponents hFc_fact,
    fun i ↦ isCardRegular_glueConnectedComponents fun c ↦ hFc_reg c i⟩

end CardinalRegularFactorizations

/-! ### 6. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

private def fin3EdgePair : Fin 3 → Fin 3 × Fin 3 | 0 => (0, 1) | 1 => (1, 2) | 2 => (0, 2)

private lemma fin3EdgePair_adj (i : Fin 3) :
    (completeGraph (Fin 3)).Adj (fin3EdgePair i).1 (fin3EdgePair i).2 := by fin_cases i <;> decide

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> simp

private def fin3SingleEdge (i : Fin 3) : SimpleGraph (Fin 3) where
  Adj u v := s(u, v) = s((fin3EdgePair i).1, (fin3EdgePair i).2)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun u h ↦ by
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases u with rfl | rfl | rfl <;>
      simp [fin3EdgePair] at h⟩

private instance instDecidableRelFin3SingleEdgeAdj (i : Fin 3) :
    DecidableRel (fin3SingleEdge i).Adj := fun u v ↦
  inferInstanceAs (Decidable (s(u, v) = _))

private lemma existsUnique_fin3SingleEdge_adj {u v : Fin 3} (huv : u ≠ v) :
    ∃! i : Fin 3, (fin3SingleEdge i).Adj u v := by
  rw [ExistsUnique]
  rcases fin3_cases u with rfl | rfl | rfl <;> rcases fin3_cases v with rfl | rfl | rfl <;>
    first | exact (huv rfl).elim | decide

/-- Positive witness of `HasSubgraphDecomposition` on a `[Nontrivial]` vertex type: the triangle
`completeGraph (Fin 3)` decomposes into `3` non-spanning copies of `completeGraph (Fin 2)`. -/
theorem hasSubgraphDecomposition_completeGraph_fin3 :
    HasSubgraphDecomposition (fun _ : Fin 3 ↦ completeGraph (Fin 2)) (completeGraph (Fin 3)) := by
  let G' : Fin 3 → (completeGraph (Fin 3)).Subgraph :=
    fun i ↦ (completeGraph (Fin 3)).subgraphOfAdj (fin3EdgePair_adj i)
  refine ⟨G', isSubgraphDecomposition_iff_existsUnique_mem_edgeSet.mpr ⟨?_, fun i ↦ ?_⟩⟩
  · rw [Sym2.forall]; intro u v huv
    simpa only [Subgraph.mem_edgeSet, G', subgraphOfAdj_adj, eq_comm (b := s(u, v)), fin3SingleEdge]
      using existsUnique_fin3SingleEdge_adj huv
  · let a := (fin3EdgePair i).1; let b := (fin3EdgePair i).2
    have hab : a ≠ b := fin3EdgePair_adj i
    let f : Fin 2 → (G' i).verts := fun k ↦
      if k = 0 then ⟨a, by simp [G', a]⟩ else ⟨b, by simp [G', b]⟩
    have hfinj : Function.Injective f := fun x y hxy ↦ by
      fin_cases x <;> fin_cases y <;>
        first
        | rfl
        | exact (hab (congrArg Subtype.val hxy)).elim
        | exact (hab.symm (congrArg Subtype.val hxy)).elim
    have hfsurj : Function.Surjective f := by
      rintro ⟨v, hv⟩
      simp only [G', subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      exact hv.elim (fun h ↦ ⟨0, by simp [f, a, h]⟩) (fun h ↦ ⟨1, by simp [f, b, h]⟩)
    refine ⟨({ Equiv.ofBijective f ⟨hfinj, hfsurj⟩ with
      map_rel_iff' := fun {x y} ↦ by
        fin_cases x <;> fin_cases y
        · simp [f, G']
        · simp [f, G', a, b]
        · simp [f, G', a, b, Sym2.eq_swap]
        · simp [f, G'] } : completeGraph (Fin 2) ≃g (G' i).coe).symm⟩

/-- Positive witness of `HasSubgraphFactorization` on a `[Nontrivial]` vertex type:
`completeGraph (Fin 3)` admits a spanning factorization into `3` isomorphic single-edge factors. -/
theorem hasSubgraphFactorization_completeGraph_fin3 :
    HasSubgraphFactorization (fun _ : Fin 3 ↦ fromEdgeSet {s((0 : Fin 3), 1)})
      (completeGraph (Fin 3)) := by
  rw [hasSubgraphFactorization_iff_exists_isSpanningFactorization]
  refine ⟨fin3SingleEdge, isSpanningFactorization_iff_existsUnique_adj.mpr
    ⟨fun i _ _ h huv ↦ (fin3SingleEdge i).irrefl (huv ▸ h),
      fun _ _ huv ↦ existsUnique_fin3SingleEdge_adj huv⟩, fun i ↦ ?_⟩
  have h0 : fin3SingleEdge 0 = fromEdgeSet {s((0 : Fin 3), 1)} := by
    ext x y
    rcases fin3_cases x with rfl | rfl | rfl <;> rcases fin3_cases y with rfl | rfl | rfl <;>
      simp [fin3SingleEdge, fin3EdgePair, Sym2.eq_swap]
  rw [← h0]; rcases fin3_cases i with rfl | rfl | rfl
  · exact ⟨Iso.refl⟩
  · refine ⟨{ Equiv.swap (0 : Fin 3) 2 with map_rel_iff' := fun {x y} ↦ ?_ }⟩
    rcases fin3_cases x with rfl | rfl | rfl <;> rcases fin3_cases y with rfl | rfl | rfl <;> decide
  · refine ⟨{ Equiv.swap (1 : Fin 3) 2 with map_rel_iff' := fun {x y} ↦ ?_ }⟩
    rcases fin3_cases x with rfl | rfl | rfl <;> rcases fin3_cases y with rfl | rfl | rfl <;> decide

private lemma exists_adj_of_walk_ne {V : Type*} {T : SimpleGraph V} {u w : V}
    (huw : u ≠ w) (p : T.Walk u w) : ∃ v : V, T.Adj u v := by
  cases p with | nil => exact (huw rfl).elim | @cons _ v _ hadj _ => exact ⟨v, hadj⟩

/-- Negative witness: `completeGraph (Fin 3)` admits no spanning factorization into `2` spanning
trees on `Fin 3`. -/
theorem not_exists_isSpanningFactorization_isTree_completeGraph_fin3 :
    ¬ ∃ F : Fin 2 → SimpleGraph (Fin 3),
      IsSpanningFactorization (completeGraph (Fin 3)) F ∧ ∀ i, (F i).IsTree := by
  rintro ⟨F, hF, htree⟩
  have hnot_both_false (i : Fin 2) (u v w : Fin 3)
      (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
      (hn1 : ¬ (F i).Adj u v) (hn2 : ¬ (F i).Adj u w) : False := by
    have hu1 : u ≠ u + 1 := by rcases fin3_cases u with rfl | rfl | rfl <;> decide
    obtain ⟨z, hz⟩ := exists_adj_of_walk_ne hu1 ((htree i).connected u (u + 1)).some
    rcases fin3_cases u with rfl | rfl | rfl <;> rcases fin3_cases v with rfl | rfl | rfl <;>
      rcases fin3_cases w with rfl | rfl | rfl <;> rcases fin3_cases z with rfl | rfl | rfl
    all_goals
      first
      | exact huv rfl
      | exact huw rfl
      | exact hvw rfl
      | exact (F i).irrefl hz
      | exact hn1 hz
      | exact hn2 hz
  have htwo (i : Fin 2) : ((F i).Adj 0 1 ∧ (F i).Adj 1 2) ∨
      ((F i).Adj 0 1 ∧ (F i).Adj 0 2) ∨ ((F i).Adj 1 2 ∧ (F i).Adj 0 2) := by
    by_cases h01 : (F i).Adj 0 1 <;> by_cases h12 : (F i).Adj 1 2 <;> by_cases h02 : (F i).Adj 0 2
    · exact .inl ⟨h01, h12⟩
    · exact .inl ⟨h01, h12⟩
    · exact .inr (.inl ⟨h01, h02⟩)
    · exact (hnot_both_false i 2 0 1 (by decide) (by decide) (by decide)
        (mt Adj.symm h02) (mt Adj.symm h12)).elim
    · exact .inr (.inr ⟨h12, h02⟩)
    · exact (hnot_both_false i 0 1 2 (by decide) (by decide) (by decide) h01 h02).elim
    · exact (hnot_both_false i 1 0 2 (by decide) (by decide) (by decide) (mt Adj.symm h01) h12).elim
    · exact (hnot_both_false i 0 1 2 (by decide) (by decide) (by decide) h01 h02).elim
  have hdisj := Set.disjoint_left.mp (hF.2.1 (by decide : (0 : Fin 2) ≠ 1))
  have hm (i : Fin 2) {u v : Fin 3} (h : (F i).Adj u v) : s(u, v) ∈ (F i).edgeSet := h
  rcases htwo 0 with ⟨h01, h12⟩ | ⟨h01, h02⟩ | ⟨h12, h02⟩ <;>
    rcases htwo 1 with ⟨k01, k12⟩ | ⟨k01, k02⟩ | ⟨k12, k02⟩ <;>
    first
    | exact hdisj (hm 0 h01) (hm 1 k01)
    | exact hdisj (hm 0 h12) (hm 1 k12)
    | exact hdisj (hm 0 h02) (hm 1 k02)

/-- The two parity matchings on the bi-infinite path `hasse ℤ`, indexed by `i : Fin 2`. -/
def hasseIntMatching (i : Fin 2) : SimpleGraph ℤ where
  Adj a b := (hasse ℤ).Adj a b ∧ (min a b) % 2 = (i.1 : ℤ)
  symm := ⟨fun a b ⟨hadj, hmod⟩ ↦ ⟨hadj.symm, by rwa [min_comm]⟩⟩
  loopless := ⟨fun a ⟨hadj, _⟩ ↦ (hasse ℤ).irrefl hadj⟩

@[simp, grind =]
lemma hasseIntMatching_adj (i : Fin 2) (a b : ℤ) :
    (hasseIntMatching i).Adj a b ↔ (hasse ℤ).Adj a b ∧ (min a b) % 2 = (i.1 : ℤ) :=
  Iff.rfl

/-- Infinite-graph spanning factorization witness: the bi-infinite path `hasse ℤ` admits a spanning
factorization into the two parity matchings `hasseIntMatching`. -/
theorem isSpanningFactorization_hasseIntMatching :
    IsSpanningFactorization (hasse ℤ) hasseIntMatching := by
  rw [isSpanningFactorization_iff_existsUnique_adj]
  refine ⟨fun _ _ _ h ↦ h.1, fun u v huv ↦ ?_⟩
  rcases Int.emod_two_eq_zero_or_one (min u v) with h0 | h1
  · refine ⟨0, ⟨huv, h0⟩, fun j ⟨_, hj⟩ ↦ ?_⟩; fin_cases j <;> simp_all
  · refine ⟨1, ⟨huv, h1⟩, fun j ⟨_, hj⟩ ↦ ?_⟩; fin_cases j <;> simp_all

private lemma covBy_int_iff (a b : ℤ) : a ⋖ b ↔ a + 1 = b := by
  rw [CovBy]
  refine ⟨fun ⟨hlt, hno⟩ ↦ by_contra fun hne ↦ hno (c := a + 1) (by omega) (by omega),
    fun h ↦ ⟨by omega, fun c h1 h2 ↦ by omega⟩⟩

/-- Infinite-graph `HasSubgraphFactorization` witness: the bi-infinite path `hasse ℤ` decomposes
into two spanning copies of `hasseIntMatching 0`. -/
theorem hasSubgraphFactorization_hasse_int :
    HasSubgraphFactorization (fun _ : Fin 2 ↦ hasseIntMatching 0) (hasse ℤ) := by
  rw [hasSubgraphFactorization_iff_exists_isSpanningFactorization]
  refine ⟨hasseIntMatching, isSpanningFactorization_hasseIntMatching, fun i ↦ ?_⟩
  fin_cases i
  · exact ⟨Iso.refl⟩
  · refine ⟨({ toFun := fun x ↦ x + 1, invFun := fun x ↦ x - 1,
               left_inv := fun x ↦ by dsimp only; omega,
               right_inv := fun x ↦ by dsimp only; omega,
               map_rel_iff' := fun {a b} ↦ by
                 simp only [Equiv.coe_fn_mk, hasseIntMatching_adj, hasse_adj, covBy_int_iff]
                 have hmin : min (a + 1) (b + 1) = min a b + 1 := by omega
                 rw [hmin]; omega } : hasseIntMatching 0 ≃g hasseIntMatching 1).symm⟩

end Witnesses

end PaperLib.SimpleGraph
