/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SurfaceEmbedding.CycleDoubleCover

/-!
# Graph-Isomorphism Transport for Surface Embeddings and Cycle Double Covers

This module develops universe-polymorphic transport along simple-graph isomorphisms `e : G ≃g H`
for closed 2-cell surface embeddings, combinatorial genus invariants, cycle double covers, and
edge connectivity, together with the connectedness bridge between `G` and its Serre graph
`G.toSerreGraph`:

1. **Serre-graph connectedness bridge**:
   `connected_of_toSerreGraph_connected` and `SurfaceEmbedding.graph_connected` (complementing
   `toSerreGraph_connected_of_connected` from `Basic`).
2. **Dart, edge-deletion, and edge-connectivity transport**:
   `Iso.mapDart`, `Iso.deleteEdges`, `Iso.isEdgeConnected_iff_of_iso`, and
   `Iso.edgeConnectivity_eq_of_iso`.
3. **Pushforward of closed 2-cell surface embeddings (`Iso.mapSurfaceEmbedding`,
   `Iso.surfaceEmbeddingEquiv`)**:
   functoriality (`refl`, `trans`, `symm`), boundary evaluation lemmas (`Face`, `sides`, `side`,
   `faceVertex`, `faceVertices`, `faceEdges`), and invariance of `IsOrientable`, `eulerChar`,
   `genus`, `IsStrong`, `IsInducedCycleFace`, `IsNonseparatingFace`, `IsPolyhedral`, and
   `IsStrongPolyhedral`.
4. **Graph-level genus and cycle-double-cover invariance**:
   `Iso.hasOrientableEmbedding_iff`, `Iso.hasNonorientableEmbedding_iff`,
   `Iso.hasStrongEmbedding_iff`, `Iso.hasOrientableStrongEmbedding_iff`,
   `Iso.orientableGenus_eq`, `Iso.nonorientableGenus_eq`, `Iso.strongGenus_eq`,
   `Iso.orientableStrongGenus_eq`, `Iso.hasCycleDoubleCover_iff`, and
   `Iso.hasOrientableCycleDoubleCover_iff`.

## Main declarations

* `SimpleGraph.connected_of_toSerreGraph_connected`,
  `SimpleGraph.SurfaceEmbedding.graph_connected`.
* `SimpleGraph.Iso.mapDart`, `SimpleGraph.Iso.deleteEdges`,
  `SimpleGraph.Iso.isEdgeConnected_iff_of_iso`, `SimpleGraph.Iso.edgeConnectivity_eq_of_iso`.
* `SimpleGraph.Iso.mapSurfaceEmbedding`, `SimpleGraph.Iso.surfaceEmbeddingEquiv`,
  `SimpleGraph.Iso.mapSurfaceEmbedding_isOrientable_iff`,
  `SimpleGraph.Iso.mapSurfaceEmbedding_eulerChar`,
  `SimpleGraph.Iso.mapSurfaceEmbedding_genus`,
  `SimpleGraph.Iso.mapSurfaceEmbedding_isStrong_iff`,
  `SimpleGraph.Iso.mapSurfaceEmbedding_isPolyhedral_iff`,
  `SimpleGraph.Iso.mapSurfaceEmbedding_isStrongPolyhedral_iff`.
* `SimpleGraph.Iso.hasOrientableEmbedding_iff`, `SimpleGraph.Iso.hasNonorientableEmbedding_iff`,
  `SimpleGraph.Iso.hasStrongEmbedding_iff`, `SimpleGraph.Iso.hasOrientableStrongEmbedding_iff`,
  `SimpleGraph.Iso.orientableGenus_eq`, `SimpleGraph.Iso.nonorientableGenus_eq`,
  `SimpleGraph.Iso.strongGenus_eq`, `SimpleGraph.Iso.orientableStrongGenus_eq`.
* `SimpleGraph.Iso.hasCycleDoubleCover_iff`, `SimpleGraph.Iso.hasOrientableCycleDoubleCover_iff`.
-/

public section

universe u v u' w

namespace SimpleGraph

open TauCeti TauCeti.PolygonalComplex TauCeti.SurfaceModel

/-! ### Serre-Graph Connectedness Bridge -/

section SerreConnected

variable {V : Type u} {G : SimpleGraph V}

/-- Connectedness of `G.toSerreGraph` implies connectedness of the simple graph `G`. -/
theorem connected_of_toSerreGraph_connected (hconn : G.toSerreGraph.Connected) : G.Connected := by
  obtain ⟨⟨v₀⟩, hpre⟩ := G.toSerreGraph.connected_iff.mp hconn
  refine (connected_iff G).mpr ⟨fun u v ↦ ?_, ⟨v₀⟩⟩
  obtain ⟨p⟩ := G.toSerreGraph.preconnected_iff.mp hpre u v
  induction p with
  | nil => exact Reachable.refl u
  | @cons x y _ d ih =>
    obtain ⟨d₀, hsrc, htgt⟩ := d
    have h1 : (d₀ : G.Dart).fst = x := hsrc
    have h2 : (d₀ : G.Dart).snd = y := htgt
    exact ih.trans (Adj.reachable (by rw [← h1, ← h2]; exact (d₀ : G.Dart).adj))

/-- The underlying simple graph of any closed 2-cell surface embedding is connected. -/
theorem SurfaceEmbedding.graph_connected (Φ : G.SurfaceEmbedding.{u, w}) : G.Connected :=
  connected_of_toSerreGraph_connected Φ.connected

end SerreConnected

namespace Iso

/-! ### Dart Equivalence, Edge Deletion, and Edge Connectivity -/

section DartAndEdgeConnectivity

variable {V : Type u} {W : Type v} {U : Type u'}
  {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}

/-- The equivalence of darts induced by a simple-graph isomorphism. -/
@[expose] def mapDart (e : G ≃g H) : G.Dart ≃ H.Dart where
  toFun := e.toHom.mapDart
  invFun := e.symm.toHom.mapDart
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp

theorem mapDart_def (e : G ≃g H) (d : G.Dart) : e.mapDart d = e.toHom.mapDart d := rfl

@[simp, grind =]
theorem mapDart_symm (e : G ≃g H) : e.mapDart.symm = e.symm.mapDart := rfl

@[simp, grind =]
theorem mapDart_refl : (Iso.refl : G ≃g G).mapDart = Equiv.refl G.Dart := by
  ext ⟨⟨_, _⟩, _⟩ <;> rfl

@[simp, grind =]
theorem mapDart_trans (e₁ : G ≃g H) (e₂ : H ≃g K) :
    Iso.mapDart (e₁.trans e₂) = e₁.mapDart.trans e₂.mapDart := by
  ext ⟨⟨_, _⟩, _⟩ <;> rfl

@[simp, grind =]
theorem mapDart_fst (e : G ≃g H) (d : G.Dart) : (e.mapDart d).fst = e d.fst := rfl

@[simp, grind =]
theorem mapDart_snd (e : G ≃g H) (d : G.Dart) : (e.mapDart d).snd = e d.snd := rfl

@[simp, grind =]
theorem mapDart_symm_dart (e : G ≃g H) (d : G.Dart) : e.mapDart d.symm = (e.mapDart d).symm := rfl

@[simp, grind =]
theorem mapDart_edge (e : G ≃g H) (d : G.Dart) : (e.mapDart d).edge = Sym2.map e d.edge := rfl

/-- The isomorphism between edge-deleted graphs induced by a graph isomorphism `e : G ≃g H`. -/
@[expose] protected def deleteEdges (e : G ≃g H) (s : Set (Sym2 V)) :
    G.deleteEdges s ≃g H.deleteEdges (Sym2.map e '' s) where
  toEquiv := e.toEquiv
  map_rel_iff' := fun {a b} ↦ by
    simp only [RelIso.coe_fn_toEquiv, deleteEdges_adj, e.map_adj_iff]
    exact and_congr_right fun _ ↦
      not_congr ((Sym2.map.injective e.injective).mem_set_image (s := s) (a := s(a, b)))

@[simp, grind =]
protected theorem deleteEdges_apply (e : G ≃g H) (s : Set (Sym2 V)) (v : V) :
    e.deleteEdges s v = e v := rfl

@[simp, grind =]
protected theorem deleteEdges_symm_apply (e : G ≃g H) (s : Set (Sym2 V)) (w : W) :
    (e.deleteEdges s).symm w = e.symm w := rfl

private lemma isEdgeConnected_map {X : Type u} {Y : Type v} {G₁ : SimpleGraph X}
    {G₂ : SimpleGraph Y} {k : ℕ∞} (f : G₁ ≃g G₂) (h : G₁.IsEdgeConnected k) :
    G₂.IsEdgeConnected k := by
  rw [SimpleGraph.isEdgeConnected_iff] at h ⊢
  intro t ht
  have hpre : (Sym2.map f ⁻¹' t).encard < k :=
    (Set.encard_le_encard_of_injOn (Set.mapsTo_preimage (Sym2.map f) t)
      (Sym2.map.injective f.injective).injOn).trans_lt ht
  have hsurj : Function.Surjective (Sym2.map f) := fun y ↦
    ⟨Sym2.map f.symm y, by simp [Sym2.map_map]⟩
  have himg : Sym2.map f '' (Sym2.map f ⁻¹' t) = t := Set.image_preimage_eq t hsurj
  exact himg ▸ (f.deleteEdges (Sym2.map f ⁻¹' t)).preconnected_iff.mp (h hpre)

/-- A graph isomorphism preserves and reflects `k`-edge-connectivity for every `k : ℕ∞`. -/
theorem isEdgeConnected_iff_of_iso {k : ℕ∞} (e : G ≃g H) :
    G.IsEdgeConnected k ↔ H.IsEdgeConnected k :=
  ⟨isEdgeConnected_map e, isEdgeConnected_map e.symm⟩

/-- Graph isomorphisms preserve the `ℕ∞`-valued edge connectivity. -/
theorem edgeConnectivity_eq_of_iso (e : G ≃g H) : G.edgeConnectivity = H.edgeConnectivity :=
  le_antisymm
    (isEdgeConnected_iff_le_edgeConnectivity.mp
      (e.isEdgeConnected_iff_of_iso.mp (isEdgeConnected_iff_le_edgeConnectivity.mpr le_rfl)))
    (isEdgeConnected_iff_le_edgeConnectivity.mp
      (e.isEdgeConnected_iff_of_iso.mpr (isEdgeConnected_iff_le_edgeConnectivity.mpr le_rfl)))

end DartAndEdgeConnectivity

/-! ### Pushforward of Closed 2-Cell Surface Embeddings -/

section MapSurfaceEmbedding

variable {V : Type u} {W : Type v} {U : Type u'}
  {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}

private def mapPolygonalComplex (e : G ≃g H) (Φ : G.SurfaceEmbedding.{u, w}) :
    PolygonalComplex.{v, v, w} where
  graph := H.toSerreGraph
  Face := Φ.Face
  sides := Φ.sides
  sides_pos := Φ.sides_pos
  side f i := e.mapDart (Φ.side f i)
  tgt_side f i := congrArg e (Φ.tgt_side f i)

private lemma mapPolygonalComplex_linkDegree (e : G ≃g H) (Φ : G.SurfaceEmbedding.{u, w})
    (d : H.Dart) :
    (mapPolygonalComplex e Φ).linkDegree d = Φ.toSurfaceModel.linkDegree (e.symm.mapDart d) := by
  let C' := mapPolygonalComplex e Φ
  let S := Φ.toSurfaceModel.toPolygonalComplex
  have _ : Finite C'.Face := Φ.finite_face
  have _ : Finite C'.Corner := inferInstance
  have hsc (x : H.Dart) : C'.sideCount x = S.sideCount (e.symm.mapDart x) := by
    refine (C'.sideCount_def x).trans
      ((Nat.card_congr (Equiv.subtypeEquivRight fun ⟨f, i⟩ ↦ ?_)).trans
        (S.sideCount_def (e.symm.mapDart x)).symm)
    change C'.outgoing ⟨f, i⟩ = x ↔ S.outgoing ⟨f, i⟩ = e.mapDart.symm x
    rw [C'.outgoing_def, S.outgoing_def]
    exact e.mapDart.eq_symm_apply.symm
  exact (C'.linkDegree_eq_sideCount_rev_add_sideCount d).trans
    ((congrArg₂ (· + ·) (hsc d.symm) (hsc d)).trans
      (S.linkDegree_eq_sideCount_rev_add_sideCount (e.symm.mapDart d)).symm)

private lemma mapPolygonalComplex_hasSurfaceLink (e : G ≃g H) (Φ : G.SurfaceEmbedding.{u, w})
    (w₀ : W) : (mapPolygonalComplex e Φ).HasSurfaceLink w₀ := by
  let C' := mapPolygonalComplex e Φ
  let S := Φ.toSurfaceModel.toPolygonalComplex
  let v₀ : V := e.symm w₀
  have _ : Finite C'.Face := Φ.finite_face
  have _ : Finite C'.Corner := inferInstance
  have _ : Finite (C'.vertexLink w₀).E :=
    inferInstanceAs (Finite ({c : C'.Corner // C'.cornerVertex c = w₀} × Bool))
  obtain ⟨_, hconn, _⟩ := (S.hasSurfaceLink_iff v₀).mp (Φ.hasSurfaceLink v₀)
  refine (C'.hasSurfaceLink_iff w₀).mpr ⟨inferInstance, ?_, .inl fun d _ ↦
    (mapPolygonalComplex_linkDegree e Φ d).trans
      (isClosed_iff_forall_linkDegree_eq_two.mp Φ.toSurfaceModel_isClosed _)⟩
  have hcv : ∀ c : S.Corner, C'.cornerVertex c = e (S.cornerVertex c) := fun ⟨f, i⟩ ↦ by
    have h3 : (C'.outgoing ⟨f, i⟩).fst = e (S.outgoing ⟨f, i⟩).fst := by
      rw [C'.outgoing_def, S.outgoing_def]; rfl
    exact (C'.src_outgoing ⟨f, i⟩).symm.trans (h3.trans (congrArg e (S.src_outgoing ⟨f, i⟩)))
  let hom : (S.vertexLink v₀).Hom (C'.vertexLink w₀) :=
    { mapV := fun ⟨d, hd⟩ ↦ ⟨e.mapDart d, (congrArg e hd).trans (e.apply_symm_apply w₀)⟩
      mapE := fun ⟨⟨c, hc⟩, b⟩ ↦
        (⟨c, (hcv c).trans ((congrArg e hc).trans (e.apply_symm_apply w₀))⟩, b)
      map_src := fun ⟨⟨c, hc⟩, b⟩ ↦ Subtype.ext <| by
        cases b
        · exact (C'.vertexLink_src_false _).trans ((congrArg Dart.symm
            ((C'.incoming_def c).trans (congrArg e.mapDart (S.incoming_def c).symm))).trans
            (congrArg e.mapDart (S.vertexLink_src_false ⟨c, hc⟩).symm))
        · exact (C'.vertexLink_src_true _).trans
            (((C'.outgoing_def c).trans (congrArg e.mapDart (S.outgoing_def c).symm)).trans
              (congrArg e.mapDart (S.vertexLink_src_true ⟨c, hc⟩).symm))
      map_rev := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  exact hom.connected_of_surjective
    (fun ⟨d, hd⟩ ↦ ⟨⟨e.symm.mapDart d, congrArg e.symm hd⟩,
      Subtype.ext (e.mapDart.apply_symm_apply d)⟩) hconn

/-- Transport a closed 2-cell surface embedding of `G` along a graph isomorphism `e : G ≃g H`,
preserving the face type, side counts, and facial boundary combinatorics. -/
@[expose] def mapSurfaceEmbedding (e : G ≃g H) (Φ : G.SurfaceEmbedding.{u, w}) :
    H.SurfaceEmbedding.{v, w} where
  Face := Φ.Face
  finite_face := Φ.finite_face
  sides := Φ.sides
  sides_pos := Φ.sides_pos
  side f i := e.mapDart (Φ.side f i)
  tgt_side f i := congrArg e (Φ.tgt_side f i)
  connected := SerreGraph.Hom.connected_of_surjective
    { mapV := e, mapE := e.mapDart, map_src := fun _ ↦ rfl, map_rev := fun _ ↦ rfl }
    e.surjective Φ.connected
  hasSurfaceLink := by exact mapPolygonalComplex_hasSurfaceLink e Φ
  isClosed := by
    exact isClosed_iff_forall_linkDegree_eq_two.mpr fun d ↦
      (mapPolygonalComplex_linkDegree e Φ d).trans
        (isClosed_iff_forall_linkDegree_eq_two.mp Φ.toSurfaceModel_isClosed _)

@[simp, grind =]
theorem mapSurfaceEmbedding_face (e : G ≃g H) (Φ : G.SurfaceEmbedding.{u, w}) :
    (e.mapSurfaceEmbedding Φ).Face = Φ.Face := rfl

@[simp, grind =]
theorem mapSurfaceEmbedding_sides (e : G ≃g H) (Φ : G.SurfaceEmbedding.{u, w}) (f : Φ.Face) :
    (e.mapSurfaceEmbedding Φ).sides f = Φ.sides f := rfl

@[simp, grind =]
theorem mapSurfaceEmbedding_side (e : G ≃g H) (Φ : G.SurfaceEmbedding.{u, w}) (f : Φ.Face)
    (i : Fin (Φ.sides f)) :
    (e.mapSurfaceEmbedding Φ).side f i = e.mapDart (Φ.side f i) := rfl

@[simp, grind =]
theorem mapSurfaceEmbedding_refl (Φ : G.SurfaceEmbedding.{u, w}) :
    (Iso.refl : G ≃g G).mapSurfaceEmbedding Φ = Φ := by
  cases Φ; rfl

@[simp, grind =]
theorem mapSurfaceEmbedding_trans (e₁ : G ≃g H) (e₂ : H ≃g K) (Φ : G.SurfaceEmbedding.{u, w}) :
    Iso.mapSurfaceEmbedding (e₁.trans e₂) Φ =
      e₂.mapSurfaceEmbedding (e₁.mapSurfaceEmbedding Φ) := rfl

@[simp, grind =]
theorem mapSurfaceEmbedding_symm_mapSurfaceEmbedding (e : G ≃g H)
    (Φ : G.SurfaceEmbedding.{u, w}) :
    e.symm.mapSurfaceEmbedding (e.mapSurfaceEmbedding Φ) = Φ := by
  rw [← mapSurfaceEmbedding_trans, e.self_trans_symm, mapSurfaceEmbedding_refl]

@[simp, grind =]
theorem mapSurfaceEmbedding_mapSurfaceEmbedding_symm (e : G ≃g H)
    (Ψ : H.SurfaceEmbedding.{v, w}) :
    e.mapSurfaceEmbedding (e.symm.mapSurfaceEmbedding Ψ) = Ψ :=
  e.symm.mapSurfaceEmbedding_symm_mapSurfaceEmbedding Ψ

/-- Equivalence between closed 2-cell surface embeddings of isomorphic simple graphs. -/
@[expose] def surfaceEmbeddingEquiv (e : G ≃g H) :
    G.SurfaceEmbedding.{u, w} ≃ H.SurfaceEmbedding.{v, w} where
  toFun := e.mapSurfaceEmbedding
  invFun := e.symm.mapSurfaceEmbedding
  left_inv := e.mapSurfaceEmbedding_symm_mapSurfaceEmbedding
  right_inv := e.mapSurfaceEmbedding_mapSurfaceEmbedding_symm

@[simp, grind =]
theorem surfaceEmbeddingEquiv_apply (e : G ≃g H) (Φ : G.SurfaceEmbedding.{u, w}) :
    e.surfaceEmbeddingEquiv Φ = e.mapSurfaceEmbedding Φ := rfl

@[simp, grind =]
theorem surfaceEmbeddingEquiv_symm (e : G ≃g H) :
    (e.surfaceEmbeddingEquiv : G.SurfaceEmbedding.{u, w} ≃ H.SurfaceEmbedding.{v, w}).symm =
      e.symm.surfaceEmbeddingEquiv := rfl

@[simp, grind =]
theorem surfaceEmbeddingEquiv_refl :
    (Iso.refl : G ≃g G).surfaceEmbeddingEquiv = Equiv.refl G.SurfaceEmbedding.{u, w} := by
  ext Φ; exact mapSurfaceEmbedding_refl Φ

@[simp, grind =]
theorem surfaceEmbeddingEquiv_trans (e₁ : G ≃g H) (e₂ : H ≃g K) :
    (Iso.surfaceEmbeddingEquiv (e₁.trans e₂) :
        G.SurfaceEmbedding.{u, w} ≃ K.SurfaceEmbedding.{u', w}) =
      e₁.surfaceEmbeddingEquiv.trans e₂.surfaceEmbeddingEquiv := rfl

@[simp, grind =]
theorem mapSurfaceEmbedding_faceVertex (e : G ≃g H) (Φ : G.SurfaceEmbedding.{u, w}) (f : Φ.Face)
    (i : Fin (Φ.sides f)) :
    (e.mapSurfaceEmbedding Φ).faceVertex f i = e (Φ.faceVertex f i) := rfl

@[simp, grind =]
theorem mapSurfaceEmbedding_faceVertices (e : G ≃g H) (Φ : G.SurfaceEmbedding.{u, w})
    (f : Φ.Face) :
    (e.mapSurfaceEmbedding Φ).faceVertices f = e '' Φ.faceVertices f := by
  ext w
  refine ((e.mapSurfaceEmbedding Φ).mem_faceVertices_iff (f := f)).trans ?_
  simp only [Set.mem_image, Φ.mem_faceVertices_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨Φ.faceVertex f i, ⟨i, rfl⟩, hi⟩,
    fun ⟨_, ⟨i, rfl⟩, h⟩ ↦ ⟨i, h⟩⟩

@[simp, grind =]
theorem mapSurfaceEmbedding_faceEdges (e : G ≃g H) (Φ : G.SurfaceEmbedding.{u, w}) (f : Φ.Face) :
    (e.mapSurfaceEmbedding Φ).faceEdges f = Sym2.map e '' Φ.faceEdges f := by
  ext x
  refine ((e.mapSurfaceEmbedding Φ).mem_faceEdges_iff (f := f)).trans ?_
  simp only [Set.mem_image, Φ.mem_faceEdges_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨(Φ.side f i).edge, ⟨i, rfl⟩, hi⟩,
    fun ⟨_, ⟨i, rfl⟩, h⟩ ↦ ⟨i, h⟩⟩

/-- Transporting a surface embedding along a graph isomorphism preserves orientability. -/
theorem mapSurfaceEmbedding_isOrientable_iff (e : G ≃g H) (Φ : G.SurfaceEmbedding.{u, w}) :
    (e.mapSurfaceEmbedding Φ).IsOrientable ↔ Φ.IsOrientable := by
  rw [SurfaceEmbedding.isOrientable_iff, SurfaceEmbedding.isOrientable_iff,
    PolygonalComplex.isOrientable_iff, PolygonalComplex.isOrientable_iff]
  let S' := (e.mapSurfaceEmbedding Φ).toSurfaceModel
  let S := Φ.toSurfaceModel
  have hout : ∀ c : S.Corner, S'.outgoing c = e.mapDart (S.outgoing c) := fun ⟨f, i⟩ ↦
    (S'.outgoing_def ⟨f, i⟩).trans (congrArg e.mapDart (S.outgoing_def ⟨f, i⟩).symm)
  have hor : ∀ (σ : Φ.Face → Bool) (c : S.Corner),
      S'.orientedSide σ c = e.mapDart (S.orientedSide σ c) := fun σ c ↦ by
    cases h : σ c.1
    · have h1 : S'.orientedSide σ c = (S'.outgoing c).symm := orientedSide_of_eq_false _ h
      have h2 : S.orientedSide σ c = (S.outgoing c).symm := orientedSide_of_eq_false _ h
      exact h1.trans ((congrArg Dart.symm (hout c)).trans (congrArg e.mapDart h2.symm))
    · have h1 : S'.orientedSide σ c = S'.outgoing c := orientedSide_of_eq_true _ h
      have h2 : S.orientedSide σ c = S.outgoing c := orientedSide_of_eq_true _ h
      exact h1.trans ((hout c).trans (congrArg e.mapDart h2.symm))
  refine exists_congr fun σ ↦ forall_congr' fun c₁ ↦ forall_congr' fun c₂ ↦
    imp_congr_right fun _ ↦ imp_congr ?_ ?_
  · rw [S'.graph.toGeomEdge_eq_toGeomEdge_iff, S.graph.toGeomEdge_eq_toGeomEdge_iff]
    let d₁ : G.Dart := S.outgoing c₁
    let d₂ : G.Dart := S.outgoing c₂
    change S'.outgoing c₂ = S'.outgoing c₁ ∨ S'.outgoing c₂ = (S'.outgoing c₁).symm ↔
      d₂ = d₁ ∨ d₂ = d₁.symm
    rw [hout c₁, hout c₂, ← e.mapDart_symm_dart d₁]
    exact or_congr e.mapDart.injective.eq_iff e.mapDart.injective.eq_iff
  · let o₁ : G.Dart := S.orientedSide σ c₁
    let o₂ : G.Dart := S.orientedSide σ c₂
    change S'.orientedSide σ c₂ = (S'.orientedSide σ c₁).symm ↔ o₂ = o₁.symm
    rw [hor σ c₁, hor σ c₂, ← e.mapDart_symm_dart o₁]
    exact e.mapDart.injective.eq_iff

/-- Transporting a surface embedding along a graph isomorphism preserves Euler characteristic. -/
@[simp, grind =]
theorem mapSurfaceEmbedding_eulerChar (e : G ≃g H) (Φ : G.SurfaceEmbedding.{u, w}) :
    (e.mapSurfaceEmbedding Φ).eulerChar = Φ.eulerChar := by
  rw [SurfaceEmbedding.eulerChar_def, SurfaceEmbedding.eulerChar_def,
    PolygonalComplex.eulerChar_def, PolygonalComplex.eulerChar_def]
  change (Nat.card W : ℤ) - Nat.card H.toSerreGraph.GeomEdge + Nat.card Φ.Face =
    (Nat.card V : ℤ) - Nat.card G.toSerreGraph.GeomEdge + Nat.card Φ.Face
  have hE : Nat.card H.toSerreGraph.GeomEdge = Nat.card G.toSerreGraph.GeomEdge := by
    rw [SurfaceEmbedding.natCard_geomEdge_eq_ncard_edgeSet,
      SurfaceEmbedding.natCard_geomEdge_eq_ncard_edgeSet,
      ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr e.mapEdgeSet.symm
  rw [Nat.card_congr e.toEquiv.symm, hE]

/-- Transporting a surface embedding along a graph isomorphism preserves combinatorial genus. -/
@[simp, grind =]
theorem mapSurfaceEmbedding_genus (e : G ≃g H) (Φ : G.SurfaceEmbedding.{u, w}) :
    (e.mapSurfaceEmbedding Φ).genus = Φ.genus := by
  have hχ := e.mapSurfaceEmbedding_eulerChar Φ
  have ho := e.mapSurfaceEmbedding_isOrientable_iff Φ
  by_cases h : Φ.IsOrientable
  · have := (e.mapSurfaceEmbedding Φ).eulerChar_eq_two_sub_two_mul_genus (ho.mpr h)
    have := Φ.eulerChar_eq_two_sub_two_mul_genus h
    omega
  · have := (e.mapSurfaceEmbedding Φ).eulerChar_eq_two_sub_genus (mt ho.mp h)
    have := Φ.eulerChar_eq_two_sub_genus h
    omega

/-- Transporting a surface embedding along a graph isomorphism preserves `IsStrong`. -/
theorem mapSurfaceEmbedding_isStrong_iff (e : G ≃g H) (Φ : G.SurfaceEmbedding.{u, w}) :
    (e.mapSurfaceEmbedding Φ).IsStrong ↔ Φ.IsStrong := by
  rw [SurfaceEmbedding.isStrong_iff, SurfaceEmbedding.isStrong_iff]
  refine forall_congr' fun f ↦ and_congr_right fun _ ↦ ?_
  change Function.Injective (e ∘ Φ.faceVertex f) ↔ Function.Injective (Φ.faceVertex f)
  exact e.injective.of_comp_iff (Φ.faceVertex f)

/-- Transporting a surface embedding along a graph isomorphism preserves induced cycle faces. -/
theorem mapSurfaceEmbedding_isInducedCycleFace_iff (e : G ≃g H) (Φ : G.SurfaceEmbedding.{u, w})
    (f : Φ.Face) :
    (e.mapSurfaceEmbedding Φ).IsInducedCycleFace f ↔ Φ.IsInducedCycleFace f := by
  have h1 := (e.mapSurfaceEmbedding Φ).isInducedCycleFace_iff f
  have h2 := Φ.isInducedCycleFace_iff f
  rw [h1, h2, e.mapSurfaceEmbedding_faceEdges Φ f]
  refine and_congr_right fun _ ↦ and_congr (e.injective.of_comp_iff (Φ.faceVertex f))
    (forall_congr' fun i ↦ forall_congr' fun j ↦ imp_congr e.map_adj_iff ?_)
  change Sym2.map e s(Φ.faceVertex f i, Φ.faceVertex f j) ∈ Sym2.map e '' Φ.faceEdges f ↔ _
  exact (Sym2.map.injective e.injective).mem_set_image

/-- Transporting a surface embedding along a graph isomorphism preserves nonseparating faces. -/
theorem mapSurfaceEmbedding_isNonseparatingFace_iff (e : G ≃g H) (Φ : G.SurfaceEmbedding.{u, w})
    (f : Φ.Face) :
    (e.mapSurfaceEmbedding Φ).IsNonseparatingFace f ↔ Φ.IsNonseparatingFace f := by
  have h1 := (e.mapSurfaceEmbedding Φ).isNonseparatingFace_iff f
  have h2 := Φ.isNonseparatingFace_iff f
  rw [h1, h2, e.mapSurfaceEmbedding_faceVertices Φ f]
  have hbij : Set.BijOn e (Φ.faceVertices f)ᶜ (e '' Φ.faceVertices f)ᶜ :=
    ⟨fun x hx hmem ↦ hx ((e.injective.mem_set_image).mp hmem), e.injective.injOn,
      fun y hy ↦ ⟨e.symm y, fun hx ↦ hy ⟨e.symm y, hx, e.apply_symm_apply y⟩,
        e.apply_symm_apply y⟩⟩
  exact (e.induce hbij).preconnected_iff.symm

/-- Transporting a surface embedding along a graph isomorphism preserves polyhedrality. -/
theorem mapSurfaceEmbedding_isPolyhedral_iff (e : G ≃g H) (Φ : G.SurfaceEmbedding.{u, w}) :
    (e.mapSurfaceEmbedding Φ).IsPolyhedral ↔ Φ.IsPolyhedral := by
  rw [SurfaceEmbedding.isPolyhedral_iff, SurfaceEmbedding.isPolyhedral_iff]
  exact forall_congr' fun f ↦ and_congr
    (e.mapSurfaceEmbedding_isInducedCycleFace_iff Φ f)
    (e.mapSurfaceEmbedding_isNonseparatingFace_iff Φ f)

/-- Transporting a surface embedding along a graph isomorphism preserves strong polyhedrality. -/
theorem mapSurfaceEmbedding_isStrongPolyhedral_iff (e : G ≃g H) (Φ : G.SurfaceEmbedding.{u, w}) :
    (e.mapSurfaceEmbedding Φ).IsStrongPolyhedral ↔ Φ.IsStrongPolyhedral := by
  rw [SurfaceEmbedding.isStrongPolyhedral_iff, SurfaceEmbedding.isStrongPolyhedral_iff]
  refine and_congr (e.mapSurfaceEmbedding_isPolyhedral_iff Φ)
    (forall_congr' fun f₁ ↦ forall_congr' fun f₂ ↦ imp_congr_right fun _ ↦ ?_)
  rw [e.mapSurfaceEmbedding_faceVertices Φ f₁, e.mapSurfaceEmbedding_faceVertices Φ f₂,
    ← Set.image_sdiff e.injective]
  exact (e.induce e.toEquiv.bijOn_image).connected_iff.symm

end MapSurfaceEmbedding

/-! ### Graph-Invariant Congruences for Genus and Cycle Double Covers -/

section InvariantCongruences

variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Existence of an orientable 2-cell embedding of genus at most `g` is invariant under graph
isomorphism. -/
theorem hasOrientableEmbedding_iff (e : G ≃g H) {g : ℕ} :
    G.HasOrientableEmbedding g ↔ H.HasOrientableEmbedding g := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨Φ, ho, hg⟩ := (G.hasOrientableEmbedding_iff g).mp h
    exact (H.hasOrientableEmbedding_iff g).mpr ⟨e.mapSurfaceEmbedding Φ,
      (e.mapSurfaceEmbedding_isOrientable_iff Φ).mpr ho, (e.mapSurfaceEmbedding_genus Φ) ▸ hg⟩
  · obtain ⟨Ψ, ho, hg⟩ := (H.hasOrientableEmbedding_iff g).mp h
    exact (G.hasOrientableEmbedding_iff g).mpr ⟨e.symm.mapSurfaceEmbedding Ψ,
      (e.symm.mapSurfaceEmbedding_isOrientable_iff Ψ).mpr ho,
      (e.symm.mapSurfaceEmbedding_genus Ψ) ▸ hg⟩

/-- Existence of a nonorientable 2-cell embedding of genus at most `g` is invariant under graph
isomorphism. -/
theorem hasNonorientableEmbedding_iff (e : G ≃g H) {g : ℕ} :
    G.HasNonorientableEmbedding g ↔ H.HasNonorientableEmbedding g := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨Φ, hno, hg⟩ := (G.hasNonorientableEmbedding_iff g).mp h
    exact (H.hasNonorientableEmbedding_iff g).mpr ⟨e.mapSurfaceEmbedding Φ,
      mt (e.mapSurfaceEmbedding_isOrientable_iff Φ).mp hno, (e.mapSurfaceEmbedding_genus Φ) ▸ hg⟩
  · obtain ⟨Ψ, hno, hg⟩ := (H.hasNonorientableEmbedding_iff g).mp h
    exact (G.hasNonorientableEmbedding_iff g).mpr ⟨e.symm.mapSurfaceEmbedding Ψ,
      mt (e.symm.mapSurfaceEmbedding_isOrientable_iff Ψ).mp hno,
      (e.symm.mapSurfaceEmbedding_genus Ψ) ▸ hg⟩

/-- Existence of a strong 2-cell embedding of genus at most `g` is invariant under graph
isomorphism. -/
theorem hasStrongEmbedding_iff (e : G ≃g H) {g : ℕ} :
    G.HasStrongEmbedding g ↔ H.HasStrongEmbedding g := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨Φ, hs, hg⟩ := (G.hasStrongEmbedding_iff g).mp h
    exact (H.hasStrongEmbedding_iff g).mpr ⟨e.mapSurfaceEmbedding Φ,
      (e.mapSurfaceEmbedding_isStrong_iff Φ).mpr hs, (e.mapSurfaceEmbedding_genus Φ) ▸ hg⟩
  · obtain ⟨Ψ, hs, hg⟩ := (H.hasStrongEmbedding_iff g).mp h
    exact (G.hasStrongEmbedding_iff g).mpr ⟨e.symm.mapSurfaceEmbedding Ψ,
      (e.symm.mapSurfaceEmbedding_isStrong_iff Ψ).mpr hs,
      (e.symm.mapSurfaceEmbedding_genus Ψ) ▸ hg⟩

/-- Existence of an orientable strong 2-cell embedding of genus at most `g` is invariant under
graph isomorphism. -/
theorem hasOrientableStrongEmbedding_iff (e : G ≃g H) {g : ℕ} :
    G.HasOrientableStrongEmbedding g ↔ H.HasOrientableStrongEmbedding g := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨Φ, ho, hs, hg⟩ := (G.hasOrientableStrongEmbedding_iff g).mp h
    exact (H.hasOrientableStrongEmbedding_iff g).mpr ⟨e.mapSurfaceEmbedding Φ,
      (e.mapSurfaceEmbedding_isOrientable_iff Φ).mpr ho,
      (e.mapSurfaceEmbedding_isStrong_iff Φ).mpr hs, (e.mapSurfaceEmbedding_genus Φ) ▸ hg⟩
  · obtain ⟨Ψ, ho, hs, hg⟩ := (H.hasOrientableStrongEmbedding_iff g).mp h
    exact (G.hasOrientableStrongEmbedding_iff g).mpr ⟨e.symm.mapSurfaceEmbedding Ψ,
      (e.symm.mapSurfaceEmbedding_isOrientable_iff Ψ).mpr ho,
      (e.symm.mapSurfaceEmbedding_isStrong_iff Ψ).mpr hs,
      (e.symm.mapSurfaceEmbedding_genus Ψ) ▸ hg⟩

/-- Graph isomorphisms preserve the `ℕ∞`-valued orientable genus. -/
theorem orientableGenus_eq (e : G ≃g H) : G.orientableGenus = H.orientableGenus := by
  rw [orientableGenus_def, orientableGenus_def]
  exact le_antisymm
    (le_iInf₂ fun g hg ↦ iInf₂_le g (e.hasOrientableEmbedding_iff.mpr hg))
    (le_iInf₂ fun g hg ↦ iInf₂_le g (e.hasOrientableEmbedding_iff.mp hg))

/-- Graph isomorphisms preserve the `ℕ∞`-valued nonorientable genus. -/
theorem nonorientableGenus_eq (e : G ≃g H) : G.nonorientableGenus = H.nonorientableGenus := by
  rw [nonorientableGenus_def, nonorientableGenus_def]
  exact le_antisymm
    (le_iInf₂ fun g hg ↦ iInf₂_le g (e.hasNonorientableEmbedding_iff.mpr hg))
    (le_iInf₂ fun g hg ↦ iInf₂_le g (e.hasNonorientableEmbedding_iff.mp hg))

/-- Graph isomorphisms preserve the `ℕ∞`-valued strong genus. -/
theorem strongGenus_eq (e : G ≃g H) : G.strongGenus = H.strongGenus := by
  rw [strongGenus_def, strongGenus_def]
  exact le_antisymm
    (le_iInf₂ fun g hg ↦ iInf₂_le g (e.hasStrongEmbedding_iff.mpr hg))
    (le_iInf₂ fun g hg ↦ iInf₂_le g (e.hasStrongEmbedding_iff.mp hg))

/-- Graph isomorphisms preserve the `ℕ∞`-valued orientable strong genus. -/
theorem orientableStrongGenus_eq (e : G ≃g H) :
    G.orientableStrongGenus = H.orientableStrongGenus := by
  rw [orientableStrongGenus_def, orientableStrongGenus_def]
  exact le_antisymm
    (le_iInf₂ fun g hg ↦ iInf₂_le g (e.hasOrientableStrongEmbedding_iff.mpr hg))
    (le_iInf₂ fun g hg ↦ iInf₂_le g (e.hasOrientableStrongEmbedding_iff.mp hg))

private lemma hasCycleDoubleCover_map {X : Type*} {Y : Type*}
    {G₁ : SimpleGraph X} {G₂ : SimpleGraph Y} (e : G₁ ≃g G₂) (h : G₁.HasCycleDoubleCover) :
    G₂.HasCycleDoubleCover := by
  obtain ⟨ι, hfin, base, cyc, hcyc, hcov⟩ := G₁.hasCycleDoubleCover_iff.mp h
  refine G₂.hasCycleDoubleCover_iff.mpr
    ⟨ι, hfin, fun i ↦ e (base i), fun i ↦ (cyc i).map e.toHom,
      fun i ↦ (hcyc i).map e.injective, fun x hx ↦ ?_⟩
  have hmem : ∀ i : ι, x ∈ ((cyc i).map e.toHom).edges ↔ Sym2.map e.symm x ∈ (cyc i).edges := by
    intro i
    rw [Walk.edges_map, List.mem_map]
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hy ↦ ⟨Sym2.map e.symm x, hy, by simp [Sym2.map_map]⟩⟩
    have : Sym2.map e.symm x = y := by rw [← hyx, Sym2.map_map]; simp
    exact this ▸ hy
  exact (Nat.card_congr (Equiv.subtypeEquivRight hmem)).trans
    (hcov _ (e.symm.map_mem_edgeSet_iff.mpr hx))

/-- Existence of a cycle double cover is invariant under graph isomorphism. -/
theorem hasCycleDoubleCover_iff (e : G ≃g H) :
    G.HasCycleDoubleCover ↔ H.HasCycleDoubleCover :=
  ⟨hasCycleDoubleCover_map e, hasCycleDoubleCover_map e.symm⟩

private lemma hasOrientableCycleDoubleCover_map {X : Type*} {Y : Type*}
    {G₁ : SimpleGraph X} {G₂ : SimpleGraph Y} (e : G₁ ≃g G₂)
    (h : G₁.HasOrientableCycleDoubleCover) : G₂.HasOrientableCycleDoubleCover := by
  obtain ⟨ι, hfin, base, cyc, hcyc, hcov⟩ := G₁.hasOrientableCycleDoubleCover_iff.mp h
  refine G₂.hasOrientableCycleDoubleCover_iff.mpr
    ⟨ι, hfin, fun i ↦ e (base i), fun i ↦ (cyc i).map e.toHom,
      fun i ↦ (hcyc i).map e.injective, fun d ↦ ?_⟩
  have hmem : ∀ i : ι, d ∈ ((cyc i).map e.toHom).darts ↔ e.symm.mapDart d ∈ (cyc i).darts := by
    intro i
    rw [Walk.darts_map, List.mem_map]
    refine ⟨fun ⟨d', hd', hdd'⟩ ↦ ?_, fun hd ↦ ⟨e.symm.mapDart d, hd,
      e.mapDart.apply_symm_apply d⟩⟩
    have hEq : d' = e.symm.mapDart d := (e.mapDart.symm_apply_eq.mpr hdd'.symm).symm
    exact hEq ▸ hd'
  exact (Nat.card_congr (Equiv.subtypeEquivRight hmem)).trans (hcov (e.symm.mapDart d))

/-- Existence of an orientable cycle double cover is invariant under graph isomorphism. -/
theorem hasOrientableCycleDoubleCover_iff (e : G ≃g H) :
    G.HasOrientableCycleDoubleCover ↔ H.HasOrientableCycleDoubleCover :=
  ⟨hasOrientableCycleDoubleCover_map e, hasOrientableCycleDoubleCover_map e.symm⟩

end InvariantCongruences

end Iso

end SimpleGraph
