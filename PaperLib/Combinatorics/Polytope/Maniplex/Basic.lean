/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import PaperLib.Combinatorics.Polytope.Maniplex.DartGraph
public import Mathlib.Data.Nat.Dist
public import Mathlib.GroupTheory.Coxeter.Basic

/-!
# Edge-Colored Graphs, Premaniplexes, Maniplexes, and Symmetry Types

Foundational theory of properly `n`-edge-colored dart graphs, color-preserving morphisms and
right-acting automorphism groups, premaniplexes and maniplexes, string Coxeter monodromy
actions, sections, faces, facets, vertex-figures and induced subgraphs, graph duality, symmetry
classification (regular, chiral, `k`-orbit, and `2_{\overline{k}}`), and concrete benchmark
witnesses (`uniqueOneManiplex` and `polygonManiplex`).

## Main declarations

* `PaperLib.Maniplex.EdgeColoredGraph`, `PaperLib.Maniplex.EdgeColoredGraph.dartAt`,
  `PaperLib.Maniplex.EdgeColoredGraph.adj`, `PaperLib.Maniplex.EdgeColoredGraph.adjPerm`,
  `PaperLib.Maniplex.EdgeColoredGraph.dartEquivProd`,
  `PaperLib.Maniplex.EdgeColoredGraph.not_isLoopDart`,
  `PaperLib.Maniplex.EdgeColoredGraph.ofAdj`.
* `PaperLib.Maniplex.ColorHom`, `PaperLib.Maniplex.ColorIso`, `PaperLib.Maniplex.ColorAut`,
  `PaperLib.Maniplex.ColorAut.toDartAutHom`, `PaperLib.Maniplex.ColorHom.eq_of_apply_eq`,
  `PaperLib.Maniplex.ColorAut.free_of_connected`.
* `PaperLib.Maniplex.IsPremaniplex`, `PaperLib.Maniplex.IsManiplex`,
  `PaperLib.Maniplex.isManiplex_iff_noSemiedge_noParallel`,
  `PaperLib.Maniplex.isManiplex_iff_fixedPointFree`.
* `PaperLib.Maniplex.stringCoxeterMatrix`, `PaperLib.Maniplex.UniversalStringGroup`,
  `PaperLib.Maniplex.UniversalStringGroup.gen`, `PaperLib.Maniplex.monodromyHom`,
  `PaperLib.Maniplex.monodromyGroup`, `PaperLib.Maniplex.pathColors`,
  `PaperLib.Maniplex.pathWord`,
  `PaperLib.Maniplex.monodromyGroup_isPretransitive_iff_connected`.
* `PaperLib.Maniplex.sectionGroup`, `PaperLib.Maniplex.ISection`,
  `PaperLib.Maniplex.sectionOf`, `PaperLib.Maniplex.IFace`, `PaperLib.Maniplex.faceOf`,
  `PaperLib.Maniplex.topColor`, `PaperLib.Maniplex.Facet`, `PaperLib.Maniplex.facetOf`,
  `PaperLib.Maniplex.Vertex`, `PaperLib.Maniplex.vertexOf`,
  `PaperLib.Maniplex.sectionSubgraph`, `PaperLib.Maniplex.facetSubgraph`,
  `PaperLib.Maniplex.vertexFigureSubgraph`.
* `PaperLib.Maniplex.EdgeColoredGraph.dual`, `PaperLib.Maniplex.EdgeColoredGraph.dual_dual`,
  `PaperLib.Maniplex.EdgeColoredGraph.dual_isPremaniplex`,
  `PaperLib.Maniplex.EdgeColoredGraph.dual_isManiplex`,
  `PaperLib.Maniplex.EdgeColoredGraph.dualAutMulEquiv`,
  `PaperLib.Maniplex.dualFacetEquivVertex`, `PaperLib.Maniplex.facetSubgraphDualIso`.
* `PaperLib.Maniplex.IsKOrbit`, `PaperLib.Maniplex.IsRegularGraph`,
  `PaperLib.Maniplex.IsChiral`, `PaperLib.Maniplex.SymmetryTypeTwoCompl`,
  `PaperLib.Maniplex.IsRegularGraph.existsUnique_rho`,
  `PaperLib.Maniplex.IsRegularGraph.rho`,
  `PaperLib.Maniplex.IsRegularGraph.closure_range_rho`.
* `PaperLib.Maniplex.uniqueOneManiplex`, `PaperLib.Maniplex.isManiplex_uniqueOneManiplex`,
  `PaperLib.Maniplex.isRegular_uniqueOneManiplex`, `PaperLib.Maniplex.polygonManiplex`,
  `PaperLib.Maniplex.isManiplex_polygonManiplex`,
  `PaperLib.Maniplex.not_isManiplex_polygonManiplex_one`,
  `PaperLib.Maniplex.isRegular_polygonManiplex`.

## References

* S. Wilson, *Maniplexes: Part 1: Maps, Polytopes, Symmetry and Operators*, Symmetry 4 (2012),
  265–275, DOI: 10.3390/sym4020265.
* G. Cunningham, M. Del Río-Francos, I. Hubard, M. Toledo, *Symmetry Type Graphs of Polytopes
  and Maniplexes*, Annals of Combinatorics 19 (2015), 243–268, DOI: 10.1007/s00026-015-0263-z.
-/

public section

universe u v w x y z

namespace PaperLib.Maniplex

/-! ### 1. Properly `n`-edge-colored dart graphs -/

/-- A properly `n`-edge-colored dart graph: a `DartGraph` with a reversal-invariant coloring
`color : D → Fin n` such that each vertex has a unique outgoing dart of each color. -/
@[ext]
structure EdgeColoredGraph (n : ℕ) extends DartGraph.{u, v} where
  /-- Edge-coloring of darts by `n` colors. -/
  color : D → Fin n
  /-- Dart reversal preserves dart color. -/
  color_inv : ∀ d : D, color (inv d) = color d
  /-- Every vertex has a unique outgoing dart of each color. -/
  existsUnique_dart_color : ∀ (v : V) (i : Fin n), ∃! d : D, src d = v ∧ color d = i

namespace EdgeColoredGraph

section
variable {n : ℕ} (X : EdgeColoredGraph.{u, v} n)

@[simp, grind =] theorem color_inv_apply (d : X.D) : X.color (X.inv d) = X.color d :=
  X.color_inv d

/-- The unique dart starting at vertex `v` of color `i`. -/
@[expose] noncomputable def dartAt (v : X.V) (i : Fin n) : X.D :=
  (X.existsUnique_dart_color v i).choose
theorem dartAt_def (v : X.V) (i : Fin n) :
    X.dartAt v i = (X.existsUnique_dart_color v i).choose := rfl
@[simp, grind =] theorem src_dartAt (v : X.V) (i : Fin n) : X.src (X.dartAt v i) = v :=
  (X.existsUnique_dart_color v i).choose_spec.1.1
@[simp, grind =] theorem color_dartAt (v : X.V) (i : Fin n) : X.color (X.dartAt v i) = i :=
  (X.existsUnique_dart_color v i).choose_spec.1.2

/-- Uniqueness characterization of `X.dartAt v i`. -/
theorem dartAt_eq_of_src_color {v : X.V} {i : Fin n} {d : X.D}
    (hs : X.src d = v) (hc : X.color d = i) : X.dartAt v i = d :=
  ((X.existsUnique_dart_color v i).choose_spec.2 d ⟨hs, hc⟩).symm
theorem dartAt_eq_iff {v : X.V} {i : Fin n} {d : X.D} :
    X.dartAt v i = d ↔ X.src d = v ∧ X.color d = i :=
  ⟨fun h ↦ h ▸ ⟨X.src_dartAt v i, X.color_dartAt v i⟩,
    fun ⟨hs, hc⟩ ↦ X.dartAt_eq_of_src_color hs hc⟩
@[simp, grind =] theorem dartAt_src_color (d : X.D) : X.dartAt (X.src d) (X.color d) = d :=
  X.dartAt_eq_of_src_color rfl rfl

/-- The `i`-adjacent vertex `v^i` of `v : X.V`, defined as the target of `X.dartAt v i`. -/
@[expose] noncomputable def adj (v : X.V) (i : Fin n) : X.V := X.tgt (X.dartAt v i)
theorem adj_def (v : X.V) (i : Fin n) : X.adj v i = X.tgt (X.dartAt v i) := rfl
@[simp, grind =] theorem tgt_dartAt (v : X.V) (i : Fin n) : X.tgt (X.dartAt v i) = X.adj v i :=
  rfl
@[simp, grind =] theorem inv_dartAt (v : X.V) (i : Fin n) :
    X.inv (X.dartAt v i) = X.dartAt (X.adj v i) i :=
  (X.dartAt_eq_of_src_color (by rw [DartGraph.src_inv, tgt_dartAt]) (by simp)).symm
@[simp, grind =] theorem adj_adj (v : X.V) (i : Fin n) : X.adj (X.adj v i) i = v := by
  calc X.adj (X.adj v i) i = X.tgt (X.inv (X.dartAt v i)) := by rw [adj_def, ← X.inv_dartAt]
    _ = X.src (X.dartAt v i) := X.toDartGraph.tgt_inv _
    _ = v := X.src_dartAt v i
/-- Adjacency of color `i` is injective. -/
theorem adj_injective (i : Fin n) : Function.Injective (fun v ↦ X.adj v i) :=
  fun _ _ h ↦ by simpa only [X.adj_adj] using congrArg (fun x ↦ X.adj x i) h
@[simp, grind =] theorem adj_src_color (d : X.D) : X.adj (X.src d) (X.color d) = X.tgt d := by
  rw [adj_def, X.dartAt_src_color]
@[simp, grind =] theorem adj_tgt_color (d : X.D) : X.adj (X.tgt d) (X.color d) = X.src d := by
  rw [← X.adj_src_color d, X.adj_adj]
theorem isSemiedge_dartAt_iff (v : X.V) (i : Fin n) :
    X.toDartGraph.IsSemiedge (X.dartAt v i) ↔ X.adj v i = v := by
  rw [DartGraph.isSemiedge_iff, X.inv_dartAt, X.dartAt_eq_iff, X.src_dartAt, X.color_dartAt]
  exact ⟨fun ⟨h, _⟩ ↦ h.symm, fun h ↦ ⟨h.symm, rfl⟩⟩

/-- The involutive permutation of `X.V` induced by `i`-adjacency. -/
@[expose] noncomputable def adjPerm (i : Fin n) : Equiv.Perm X.V where
  toFun v := X.adj v i; invFun v := X.adj v i
  left_inv v := X.adj_adj v i; right_inv v := X.adj_adj v i
theorem adjPerm_def (i : Fin n) : (X.adjPerm i : X.V → X.V) = fun v ↦ X.adj v i := rfl
@[simp, grind =] theorem adjPerm_apply (i : Fin n) (v : X.V) : X.adjPerm i v = X.adj v i := rfl
@[simp, grind =] theorem adjPerm_symm (i : Fin n) : (X.adjPerm i).symm = X.adjPerm i := rfl
@[simp, grind =] theorem adjPerm_sq (i : Fin n) : X.adjPerm i * X.adjPerm i = 1 := by ext v; simp

/-- Canonical equivalence between darts `X.D` and pairs `(v, i) : X.V × Fin n`. -/
@[expose] noncomputable def dartEquivProd : X.D ≃ X.V × Fin n where
  toFun d := (X.src d, X.color d); invFun vi := X.dartAt vi.1 vi.2
  left_inv d := X.dartAt_src_color d
  right_inv vi := Prod.ext (X.src_dartAt vi.1 vi.2) (X.color_dartAt vi.1 vi.2)
theorem dartEquivProd_def (d : X.D) : X.dartEquivProd d = (X.src d, X.color d) := rfl
@[simp, grind =] theorem dartEquivProd_apply (d : X.D) :
    X.dartEquivProd d = (X.src d, X.color d) := rfl
@[simp, grind =] theorem dartEquivProd_symm_apply (vi : X.V × Fin n) :
    X.dartEquivProd.symm vi = X.dartAt vi.1 vi.2 := rfl

/-- A properly `n`-edge-colored graph contains no loop darts. -/
theorem not_isLoopDart (d : X.D) : ¬ X.toDartGraph.IsLoopDart d := by
  rw [DartGraph.isLoopDart_iff]; rintro ⟨hne, hsrc⟩
  exact hne ((X.dartAt_eq_of_src_color hsrc (X.color_inv d)).symm.trans (X.dartAt_src_color d))

end

section

/-- Construct an `EdgeColoredGraph n` on computable dart type `V × Fin n` from an involutive
color-indexed adjacency map `adj : V → Fin n → V`. -/
@[expose] def ofAdj {n : ℕ} {V : Type u} (adj : V → Fin n → V)
    (adj_adj : ∀ v i, adj (adj v i) i = v) : EdgeColoredGraph.{u, u} n where
  V := V; D := V × Fin n; src vi := vi.1; inv vi := (adj vi.1 vi.2, vi.2)
  inv_inv vi := Prod.ext (adj_adj vi.1 vi.2) rfl; color vi := vi.2; color_inv _ := rfl
  existsUnique_dart_color v i := ⟨(v, i), ⟨rfl, rfl⟩, fun ⟨_, _⟩ ⟨hu, hj⟩ ↦ Prod.ext hu hj⟩

theorem ofAdj_def {n : ℕ} {V : Type u} (adj : V → Fin n → V)
    (adj_adj : ∀ v i, adj (adj v i) i = v) (v : V) (i : Fin n) :
    (ofAdj adj adj_adj).adj v i = adj v i := by
  have hd : (ofAdj adj adj_adj).dartAt v i = (v, i) :=
    (ofAdj adj adj_adj).dartAt_eq_of_src_color rfl rfl
  change (ofAdj adj adj_adj).tgt ((ofAdj adj adj_adj).dartAt v i) = adj v i; rw [hd]; rfl
@[simp, grind =] theorem ofAdj_src {n : ℕ} {V : Type u} (adj : V → Fin n → V)
    (h : ∀ v i, adj (adj v i) i = v) (d : V × Fin n) : (ofAdj adj h).src d = d.1 := rfl
@[simp, grind =] theorem ofAdj_inv {n : ℕ} {V : Type u} (adj : V → Fin n → V)
    (h : ∀ v i, adj (adj v i) i = v) (d : V × Fin n) :
    (ofAdj adj h).inv d = (adj d.1 d.2, d.2) := rfl
@[simp, grind =] theorem ofAdj_tgt {n : ℕ} {V : Type u} (adj : V → Fin n → V)
    (h : ∀ v i, adj (adj v i) i = v) (d : V × Fin n) :
    (ofAdj adj h).tgt d = adj d.1 d.2 := rfl
@[simp, grind =] theorem ofAdj_color {n : ℕ} {V : Type u} (adj : V → Fin n → V)
    (h : ∀ v i, adj (adj v i) i = v) (d : V × Fin n) : (ofAdj adj h).color d = d.2 := rfl
@[simp, grind =] theorem ofAdj_dartAt {n : ℕ} {V : Type u} (adj : V → Fin n → V)
    (h : ∀ v i, adj (adj v i) i = v) (v : V) (i : Fin n) : (ofAdj adj h).dartAt v i = (v, i) :=
  (ofAdj adj h).dartAt_eq_of_src_color rfl rfl
@[simp, grind =] theorem ofAdj_adj {n : ℕ} {V : Type u} (adj : V → Fin n → V)
    (h : ∀ v i, adj (adj v i) i = v) (v : V) (i : Fin n) : (ofAdj adj h).adj v i = adj v i :=
  ofAdj_def adj h v i

end
end EdgeColoredGraph

/-! ### 2. Color-preserving homomorphisms, isomorphisms, and automorphism groups -/

section

/-- A color-preserving homomorphism between `n`-edge-colored graphs. -/
@[ext]
structure ColorHom {n : ℕ} (X : EdgeColoredGraph.{u, v} n) (Y : EdgeColoredGraph.{w, x} n)
    extends X.toDartGraph.Hom Y.toDartGraph where
  /-- Preservation of dart colors. -/
  map_color : ∀ d : X.D, Y.color (mapD d) = X.color d

namespace ColorHom
attribute [simp, grind =] map_color
variable {n : ℕ} {X : EdgeColoredGraph.{u, v} n} {Y : EdgeColoredGraph.{w, x} n}
  {Z : EdgeColoredGraph.{y, z} n}

@[simp, grind =] theorem map_dartAt (f : ColorHom X Y) (v : X.V) (i : Fin n) :
    f.mapD (X.dartAt v i) = Y.dartAt (f.mapV v) i :=
  (Y.dartAt_eq_of_src_color (by simp) (by simp)).symm
@[simp, grind =] theorem map_adj (f : ColorHom X Y) (v : X.V) (i : Fin n) :
    f.mapV (X.adj v i) = Y.adj (f.mapV v) i := by
  calc f.mapV (X.adj v i) = Y.tgt (f.mapD (X.dartAt v i)) := (f.toHom.map_tgt _).symm
    _ = Y.adj (f.mapV v) i := by rw [f.map_dartAt]; rfl

/-- Two color-preserving homomorphisms with equal vertex maps are equal. -/
theorem ext_mapV {f g : ColorHom X Y} (h : ∀ v : X.V, f.mapV v = g.mapV v) : f = g := by
  refine ColorHom.ext (funext h) (funext fun d ↦ ?_)
  rw [← X.dartAt_src_color d, f.map_dartAt, g.map_dartAt, h]

/-- Identity color-preserving homomorphism. -/
@[expose] def id (X : EdgeColoredGraph.{u, v} n) : ColorHom X X where
  toHom := DartGraph.Hom.id X.toDartGraph; map_color _ := rfl
/-- Composition `g.comp f : ColorHom X Z` (`f` followed by `g`). -/
@[expose] def comp (g : ColorHom Y Z) (f : ColorHom X Y) : ColorHom X Z where
  toHom := g.toHom.comp f.toHom; map_color d := by simp

@[simp, grind =] theorem id_mapV (X : EdgeColoredGraph.{u, v} n) (v : X.V) :
    (ColorHom.id X).mapV v = v := rfl
@[simp, grind =] theorem id_mapD (X : EdgeColoredGraph.{u, v} n) (d : X.D) :
    (ColorHom.id X).mapD d = d := rfl
@[simp, grind =] theorem comp_mapV (g : ColorHom Y Z) (f : ColorHom X Y) (v : X.V) :
    (g.comp f).mapV v = g.mapV (f.mapV v) := rfl
@[simp, grind =] theorem comp_mapD (g : ColorHom Y Z) (f : ColorHom X Y) (d : X.D) :
    (g.comp f).mapD d = g.mapD (f.mapD d) := rfl
@[simp, grind =] theorem id_comp (f : ColorHom X Y) : (ColorHom.id Y).comp f = f :=
  ext_mapV fun _ ↦ rfl
@[simp, grind =] theorem comp_id (f : ColorHom X Y) : f.comp (ColorHom.id X) = f :=
  ext_mapV fun _ ↦ rfl
theorem comp_assoc {W : EdgeColoredGraph n} (h : ColorHom Z W) (g : ColorHom Y Z)
    (f : ColorHom X Y) : (h.comp g).comp f = h.comp (g.comp f) := ext_mapV fun _ ↦ rfl

/-- Construct a `ColorHom X Y` from a vertex map commuting with `adj`. -/
@[expose] noncomputable def ofMapV (fV : X.V → Y.V)
    (hf : ∀ v i, fV (X.adj v i) = Y.adj (fV v) i) : ColorHom X Y where
  mapV := fV; mapD d := Y.dartAt (fV (X.src d)) (X.color d); map_src _ := by simp
  map_inv d := by rw [X.color_inv_apply, DartGraph.src_inv, ← X.adj_src_color d, hf]; simp
  map_color _ := by simp
@[simp, grind =] theorem ofMapV_mapV (fV : X.V → Y.V)
    (hf : ∀ v i, fV (X.adj v i) = Y.adj (fV v) i) (v : X.V) :
    (ofMapV fV hf).mapV v = fV v := rfl

private theorem mapV_eq_of_path {f g : ColorHom X Y} {u v : X.V}
    (p : X.toDartGraph.Path u v) (hu : f.mapV u = g.mapV u) : f.mapV v = g.mapV v := by
  induction p with
  | nil => exact hu
  | cons _ d hsrc htgt ih => rw [← htgt, ← X.adj_src_color d, hsrc, f.map_adj, g.map_adj, ih]

/-- On a connected `n`-edge-colored graph, two `ColorHom`s agreeing at one vertex are equal. -/
theorem eq_of_apply_eq (hconn : X.toDartGraph.Connected) {f g : ColorHom X Y} {v₀ : X.V}
    (hv : f.mapV v₀ = g.mapV v₀) : f = g :=
  ext_mapV fun v ↦ mapV_eq_of_path (hconn.2 v₀ v).some hv

/-- Every color homomorphism into a connected graph from a nonempty domain is vertex-surjective. -/
theorem surjective_of_connected (f : ColorHom X Y) [Nonempty X.V]
    (hconn : Y.toDartGraph.Connected) : Function.Surjective f.mapV := by
  intro y; obtain ⟨x₀⟩ := ‹Nonempty X.V›; obtain ⟨p⟩ := hconn.2 (f.mapV x₀) y
  induction p with
  | nil => exact ⟨x₀, rfl⟩
  | cons _ d hsrc htgt ih =>
    obtain ⟨x, hx⟩ := ih
    exact ⟨X.adj x (Y.color d), by rw [f.map_adj, hx, ← hsrc, Y.adj_src_color, htgt]⟩

end ColorHom

/-- A color-preserving isomorphism between `n`-edge-colored graphs. -/
@[ext]
structure ColorIso {n : ℕ} (X : EdgeColoredGraph.{u, v} n) (Y : EdgeColoredGraph.{w, x} n)
    extends X.toDartGraph.Iso Y.toDartGraph where
  /-- Preservation of dart colors. -/
  map_color : ∀ d : X.D, Y.color (equivD d) = X.color d

namespace ColorIso
attribute [simp, grind =] map_color
variable {n : ℕ} {X : EdgeColoredGraph.{u, v} n} {Y : EdgeColoredGraph.{w, x} n}
  {Z : EdgeColoredGraph.{y, z} n}

/-- Underlying `ColorHom` of a `ColorIso`. -/
@[expose] def toColorHom (φ : ColorIso X Y) : ColorHom X Y where
  toHom := φ.toIso.toHom; map_color := φ.map_color
@[simp, grind =] theorem toColorHom_mapV (φ : ColorIso X Y) (v : X.V) :
    φ.toColorHom.mapV v = φ.equivV v := rfl
@[simp, grind =] theorem toColorHom_mapD (φ : ColorIso X Y) (d : X.D) :
    φ.toColorHom.mapD d = φ.equivD d := rfl
@[simp, grind =] theorem map_dartAt (φ : ColorIso X Y) (v : X.V) (i : Fin n) :
    φ.equivD (X.dartAt v i) = Y.dartAt (φ.equivV v) i := φ.toColorHom.map_dartAt v i
@[simp, grind =] theorem map_adj (φ : ColorIso X Y) (v : X.V) (i : Fin n) :
    φ.equivV (X.adj v i) = Y.adj (φ.equivV v) i := φ.toColorHom.map_adj v i

/-- Two color-preserving isomorphisms with equal vertex equivalences are equal. -/
theorem ext_equivV {φ ψ : ColorIso X Y} (h : ∀ v : X.V, φ.equivV v = ψ.equivV v) : φ = ψ := by
  have hc : φ.toColorHom = ψ.toColorHom := ColorHom.ext_mapV h
  refine ColorIso.ext (Equiv.ext h)
    (Equiv.ext fun d ↦ congrArg (fun f : ColorHom X Y ↦ f.mapD d) hc)

/-- Identity color isomorphism. -/
@[expose, refl] def refl (X : EdgeColoredGraph.{u, v} n) : ColorIso X X where
  toIso := DartGraph.Iso.refl X.toDartGraph; map_color _ := rfl
/-- Inverse of a color isomorphism. -/
@[expose, symm] def symm (φ : ColorIso X Y) : ColorIso Y X where
  toIso := φ.toIso.symm
  map_color d := by
    change X.color (φ.equivD.symm d) = Y.color d
    rw [← φ.map_color (φ.equivD.symm d), φ.equivD.apply_symm_apply]
/-- Composition of color isomorphisms (`φ` followed by `ψ`). -/
@[expose, trans] def trans (φ : ColorIso X Y) (ψ : ColorIso Y Z) : ColorIso X Z where
  toIso := φ.toIso.trans ψ.toIso
  map_color d := by
    change Z.color (ψ.equivD (φ.equivD d)) = X.color d
    rw [ψ.map_color, φ.map_color]

@[simp, grind =] theorem refl_toColorHom (X : EdgeColoredGraph.{u, v} n) :
    (refl X).toColorHom = ColorHom.id X := rfl
@[simp, grind =] theorem symm_symm (φ : ColorIso X Y) : φ.symm.symm = φ := ext_equivV fun _ ↦ rfl
@[simp, grind =] theorem trans_toColorHom (φ : ColorIso X Y) (ψ : ColorIso Y Z) :
    (φ.trans ψ).toColorHom = ψ.toColorHom.comp φ.toColorHom := rfl
@[simp, grind =] theorem refl_trans (φ : ColorIso X Y) : (refl X).trans φ = φ :=
  ext_equivV fun _ ↦ rfl
@[simp, grind =] theorem trans_refl (φ : ColorIso X Y) : φ.trans (refl Y) = φ :=
  ext_equivV fun _ ↦ rfl
@[simp, grind =] theorem self_trans_symm (φ : ColorIso X Y) : φ.trans φ.symm = refl X :=
  ext_equivV fun v ↦ φ.equivV.symm_apply_apply v
@[simp, grind =] theorem symm_trans_self (φ : ColorIso X Y) : φ.symm.trans φ = refl Y :=
  ext_equivV fun v ↦ φ.equivV.apply_symm_apply v

end ColorIso

/-- Upgrade a vertex-bijective `ColorHom` to a `ColorIso`. -/
@[expose] noncomputable def ColorHom.toColorIsoOfBijective {n : ℕ}
    {X : EdgeColoredGraph.{u, v} n} {Y : EdgeColoredGraph.{w, x} n}
    (f : ColorHom X Y) (hV : Function.Bijective f.mapV) : ColorIso X Y where
  toIso := f.toHom.toIsoOfBijective hV <| by
    have heq : f.mapD = Y.dartEquivProd.symm ∘ Prod.map f.mapV _root_.id ∘ X.dartEquivProd := by
      ext d; simp [← f.map_dartAt]
    rw [heq]
    exact Y.dartEquivProd.symm.bijective.comp ((hV.prodMap Function.bijective_id).comp
      X.dartEquivProd.bijective)
  map_color := f.map_color

/-- Canonical `ColorIso` between any `EdgeColoredGraph` and `EdgeColoredGraph.ofAdj X.adj`. -/
@[expose] noncomputable def EdgeColoredGraph.isoOfAdj {n : ℕ} (X : EdgeColoredGraph.{u, v} n) :
    ColorIso X (EdgeColoredGraph.ofAdj X.adj X.adj_adj) where
  equivV := Equiv.refl X.V; equivD := X.dartEquivProd; map_src _ := rfl; map_color _ := rfl
  map_inv d := by
    change (X.dartEquivProd (X.inv d) : X.V × Fin n) = (X.adj (X.dartEquivProd d).1
      (X.dartEquivProd d).2, (X.dartEquivProd d).2)
    simp [X.color_inv_apply]

/-- Automorphism group of an `n`-edge-colored graph, i.e., self-isomorphisms `ColorIso X X`. -/
abbrev ColorAut {n : ℕ} (X : EdgeColoredGraph.{u, v} n) : Type (max u v) := ColorIso X X

/-- Group structure on `ColorAut X` with **right-action composition**: `(φ * ψ).equivV v =
ψ.equivV (φ.equivV v)`. -/
instance instGroupColorAut {n : ℕ} {X : EdgeColoredGraph.{u, v} n} : Group (ColorAut X) where
  one := ColorIso.refl X; mul := ColorIso.trans; inv := ColorIso.symm
  mul_assoc _ _ _ := rfl; one_mul _ := rfl; mul_one _ := rfl
  inv_mul_cancel := ColorIso.symm_trans_self

namespace ColorAut
variable {n : ℕ} {X : EdgeColoredGraph.{u, v} n}

/-- Evaluate a color automorphism on a vertex (right action `v ↦ v φ`). -/
@[expose] def actV (φ : ColorAut X) (v : X.V) : X.V := φ.equivV v
/-- Evaluate a color automorphism on a dart (right action `d ↦ d φ`). -/
@[expose] def actD (φ : ColorAut X) (d : X.D) : X.D := φ.equivD d

@[simp, grind =] theorem actV_one (v : X.V) : (1 : ColorAut X).actV v = v := rfl
@[simp, grind =] theorem actV_mul (φ ψ : ColorAut X) (v : X.V) :
    (φ * ψ).actV v = ψ.actV (φ.actV v) := rfl
@[simp, grind =] theorem actD_one (d : X.D) : (1 : ColorAut X).actD d = d := rfl
@[simp, grind =] theorem actD_mul (φ ψ : ColorAut X) (d : X.D) :
    (φ * ψ).actD d = ψ.actD (φ.actD d) := rfl
@[simp, grind =] theorem actV_inv_cancel (φ : ColorAut X) (v : X.V) :
    φ.actV (φ⁻¹.actV v) = v := φ.equivV.apply_symm_apply v
@[simp, grind =] theorem actV_cancel_inv (φ : ColorAut X) (v : X.V) :
    φ⁻¹.actV (φ.actV v) = v := φ.equivV.symm_apply_apply v
@[simp, grind =] theorem actD_inv_cancel (φ : ColorAut X) (d : X.D) :
    φ.actD (φ⁻¹.actD d) = d := φ.equivD.apply_symm_apply d
@[simp, grind =] theorem actD_cancel_inv (φ : ColorAut X) (d : X.D) :
    φ⁻¹.actD (φ.actD d) = d := φ.equivD.symm_apply_apply d
@[simp, grind =] theorem src_actD (φ : ColorAut X) (d : X.D) :
    X.src (φ.actD d) = φ.actV (X.src d) := φ.map_src d
@[simp, grind =] theorem inv_actD (φ : ColorAut X) (d : X.D) :
    X.inv (φ.actD d) = φ.actD (X.inv d) := (φ.map_inv d).symm
@[simp, grind =] theorem tgt_actD (φ : ColorAut X) (d : X.D) :
    X.tgt (φ.actD d) = φ.actV (X.tgt d) := φ.toIso.map_tgt d
@[simp, grind =] theorem color_actD (φ : ColorAut X) (d : X.D) :
    X.color (φ.actD d) = X.color d := φ.map_color d
@[simp, grind =] theorem actD_dartAt (φ : ColorAut X) (v : X.V) (i : Fin n) :
    φ.actD (X.dartAt v i) = X.dartAt (φ.actV v) i := φ.map_dartAt v i
@[simp, grind =] theorem actV_adj (φ : ColorAut X) (v : X.V) (i : Fin n) :
    φ.actV (X.adj v i) = X.adj (φ.actV v) i := φ.map_adj v i
@[simp, grind =] theorem toColorHom_one : (1 : ColorAut X).toColorHom = ColorHom.id X := rfl
@[simp, grind =] theorem toColorHom_mul (φ ψ : ColorAut X) :
    (φ * ψ).toColorHom = ψ.toColorHom.comp φ.toColorHom := rfl

theorem ext_actV {φ ψ : ColorAut X} (h : ∀ v : X.V, φ.actV v = ψ.actV v) : φ = ψ :=
  ColorIso.ext_equivV h

/-- Construct a `ColorAut X` from a vertex bijection commuting with `X.adj`. -/
@[expose] noncomputable def ofEquivV (e : Equiv.Perm X.V)
    (he : ∀ v i, e (X.adj v i) = X.adj (e v) i) : ColorAut X :=
  (ColorHom.ofMapV e he).toColorIsoOfBijective e.bijective
@[simp, grind =] theorem ofEquivV_actV (e : Equiv.Perm X.V)
    (he : ∀ v i, e (X.adj v i) = X.adj (e v) i) (v : X.V) : (ofEquivV e he).actV v = e v := rfl

/-- Canonical injective group homomorphism `ColorAut X →* X.toDartGraph.Aut`. -/
@[expose] def toDartAutHom (X : EdgeColoredGraph.{u, v} n) : ColorAut X →* X.toDartGraph.Aut where
  toFun := ColorIso.toIso; map_one' := rfl; map_mul' _ _ := rfl
@[simp, grind =] theorem toDartAutHom_actV (φ : ColorAut X) (v : X.V) :
    (toDartAutHom X φ).actV v = φ.actV v := rfl
@[simp, grind =] theorem toDartAutHom_actD (φ : ColorAut X) (d : X.D) :
    (toDartAutHom X φ).actD d = φ.actD d := rfl
theorem toDartAutHom_injective : Function.Injective (toDartAutHom X) := fun _ _ h ↦
  ext_actV fun v ↦ congrArg (fun τ : X.toDartGraph.Aut ↦ τ.actV v) h

/-- Right action of `ColorAut X` on vertices as `MulAction (ColorAut X)ᵐᵒᵖ X.V`. -/
instance instMulActionOpV : MulAction (ColorAut X)ᵐᵒᵖ X.V where
  smul φ v := φ.unop.actV v; one_smul _ := rfl; mul_smul _ _ _ := rfl
/-- Right action of `ColorAut X` on darts as `MulAction (ColorAut X)ᵐᵒᵖ X.D`. -/
instance instMulActionOpD : MulAction (ColorAut X)ᵐᵒᵖ X.D where
  smul φ d := φ.unop.actD d; one_smul _ := rfl; mul_smul _ _ _ := rfl

@[simp, grind =] theorem op_smul_eq_actV (φ : ColorAut X) (v : X.V) :
    (MulOpposite.op φ) • v = φ.actV v := rfl
@[simp, grind =] theorem op_smul_eq_actD (φ : ColorAut X) (d : X.D) :
    (MulOpposite.op φ) • d = φ.actD d := rfl

/-- On a connected graph, two automorphisms agreeing at a single vertex are equal. -/
theorem eq_of_actV_eq (hconn : X.toDartGraph.Connected) {φ ψ : ColorAut X} {v₀ : X.V}
    (hv : φ.actV v₀ = ψ.actV v₀) : φ = ψ :=
  ext_actV fun v ↦ congrArg (fun f : ColorHom X X ↦ f.mapV v)
    (ColorHom.eq_of_apply_eq hconn (f := φ.toColorHom) (g := ψ.toColorHom) hv)

/-- On a connected graph, `ColorAut X` acts freely on vertices. -/
theorem free_of_connected (hconn : X.toDartGraph.Connected) {φ : ColorAut X} {v₀ : X.V}
    (hv : φ.actV v₀ = v₀) : φ = 1 := eq_of_actV_eq hconn hv

end ColorAut
end

/-! ### 3. Premaniplexes and maniplexes -/

section

/-- An `n`-premaniplex is a properly `n`-edge-colored graph in which every alternating
`(i, j, i, j)`-path closes whenever `|i - j| > 1`. -/
class IsPremaniplex {n : ℕ} (X : EdgeColoredGraph.{u, v} n) : Prop where
  /-- Commutation of non-consecutive adjacency involutions. -/
  comm_nonadj : ∀ (i j : Fin n), 1 < Nat.dist i.1 j.1 →
    ∀ v : X.V, X.adj (X.adj v i) j = X.adj (X.adj v j) i

/-- An `n`-maniplex is a connected `n`-premaniplex without semi-edges or parallel edges. -/
class IsManiplex {n : ℕ} (X : EdgeColoredGraph.{u, v} n) : Prop extends IsPremaniplex X where
  /-- Underlying dart graph is connected (in particular `X.V` is nonempty). -/
  connected : X.toDartGraph.Connected
  /-- No `i`-adjacency fixes a vertex (no semi-edges). -/
  adj_ne_self : ∀ (i : Fin n) (v : X.V), X.adj v i ≠ v
  /-- Distinct colors lead to distinct adjacent vertices (no parallel edges). -/
  adj_ne_adj : ∀ {i j : Fin n}, i ≠ j → ∀ v : X.V, X.adj v i ≠ X.adj v j

section
variable {n : ℕ} (X : EdgeColoredGraph.{u, v} n)

theorem IsPremaniplex.adj_four_cycle [IsPremaniplex X] {i j : Fin n}
    (h : 1 < Nat.dist i.1 j.1) (v : X.V) :
    X.adj (X.adj (X.adj (X.adj v i) j) i) j = v := by
  rw [IsPremaniplex.comm_nonadj i j h (X.adj (X.adj v i) j), X.adj_adj, X.adj_adj]

/-- An `n`-maniplex is a connected `n`-premaniplex with no semi-edges and no parallel darts. -/
theorem isManiplex_iff_noSemiedge_noParallel :
    IsManiplex X ↔ IsPremaniplex X ∧ X.toDartGraph.Connected ∧
      (∀ d : X.D, ¬ X.toDartGraph.IsSemiedge d) ∧
      (∀ d₁ d₂ : X.D, X.src d₁ = X.src d₂ → X.tgt d₁ = X.tgt d₂ → d₁ = d₂) := by
  refine ⟨fun h ↦ ⟨h.toIsPremaniplex, h.connected, fun d hs ↦ ?_, fun d₁ d₂ hs ht ↦ ?_⟩, ?_⟩
  · rw [← X.dartAt_src_color d, X.isSemiedge_dartAt_iff] at hs
    exact h.adj_ne_self (X.color d) (X.src d) hs
  · by_cases hc : X.color d₁ = X.color d₂
    · rw [← X.dartAt_src_color d₁, ← X.dartAt_src_color d₂, hs, hc]
    · exact False.elim (h.adj_ne_adj hc (X.src d₁)
        (by rw [X.adj_src_color, ht, hs, X.adj_src_color]))
  · rintro ⟨hp, hconn, hnoSemi, hnoPar⟩
    refine { toIsPremaniplex := hp, connected := hconn, adj_ne_self := ?_, adj_ne_adj := ?_ }
    · intro i v hadj; exact hnoSemi (X.dartAt v i) ((X.isSemiedge_dartAt_iff v i).mpr hadj)
    · intro i j hij v hadj
      exact hij (by simpa using congrArg X.color (hnoPar (X.dartAt v i) (X.dartAt v j)
        (by simp) hadj))

/-- A connected `n`-premaniplex is a maniplex iff `X.adjPerm i` and `X.adjPerm i * X.adjPerm j`
(`i ≠ j`) are fixed-point-free. -/
theorem isManiplex_iff_fixedPointFree [IsPremaniplex X] :
    IsManiplex X ↔ X.toDartGraph.Connected ∧ (∀ (i : Fin n) (v : X.V), X.adjPerm i v ≠ v) ∧
      (∀ {i j : Fin n}, i ≠ j → ∀ v : X.V, (X.adjPerm i * X.adjPerm j) v ≠ v) := by
  refine ⟨fun h ↦ ⟨h.connected, fun i v ↦ h.adj_ne_self i v, fun {i j} hij v hv ↦ ?_⟩, ?_⟩
  · rw [Equiv.Perm.mul_apply, X.adjPerm_apply, X.adjPerm_apply] at hv
    have hv' := congrArg (fun x ↦ X.adj x i) hv; rw [X.adj_adj] at hv'
    exact h.adj_ne_adj hij.symm v hv'
  · rintro ⟨hconn, h1, h2⟩
    refine { connected := hconn, adj_ne_self := h1, adj_ne_adj := ?_ }
    intro i j hij v hv; apply h2 hij.symm v
    rw [Equiv.Perm.mul_apply, X.adjPerm_apply, X.adjPerm_apply, hv, X.adj_adj]

/-- Every alternating `(i, j, i, j)`-walk in a maniplex with `|i - j| > 1` forms a `4`-cycle
of pairwise distinct flags. -/
theorem IsManiplex.four_cycle_distinct [IsManiplex X] {i j : Fin n}
    (h : 1 < Nat.dist i.1 j.1) (v : X.V) :
    v ≠ X.adj v i ∧ v ≠ X.adj (X.adj v i) j ∧ v ≠ X.adj v j ∧
      X.adj v i ≠ X.adj (X.adj v i) j ∧ X.adj v i ≠ X.adj v j ∧
      X.adj (X.adj v i) j ≠ X.adj v j := by
  have hij : i ≠ j := fun e ↦ by subst e; simp at h
  have hcomm : X.adj (X.adj v i) j = X.adj (X.adj v j) i := IsPremaniplex.comm_nonadj i j h v
  refine ⟨(IsManiplex.adj_ne_self i v).symm, ?_, (IsManiplex.adj_ne_self j v).symm, ?_,
    IsManiplex.adj_ne_adj hij v, ?_⟩
  · intro heq; have heq' := congrArg (fun x ↦ X.adj x j) heq; rw [X.adj_adj] at heq'
    exact IsManiplex.adj_ne_adj hij v heq'.symm
  · exact (IsManiplex.adj_ne_self j (X.adj v i)).symm
  · rw [hcomm]; exact IsManiplex.adj_ne_self i (X.adj v j)

end
end

/-! ### 4. Universal string Coxeter group, monodromy, and path words -/

section

/-- Coxeter matrix of the universal string Coxeter group of rank `n`: diagonal `1`,
consecutive entries (`dist = 1`) equal `0` (`∞`), and non-consecutive entries equal `2`. -/
@[expose] def stringCoxeterMatrix (n : ℕ) : CoxeterMatrix (Fin n) where
  M := Matrix.of fun i j : Fin n ↦
    if i = j then 1 else if Nat.dist i.1 j.1 = 1 then 0 else 2
  isSymm := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases hij : i = j <;> simp [hij, eq_comm, Nat.dist_comm]
  diagonal i := by simp
  off_diagonal i j hij := by simp only [Matrix.of_apply, hij, ↓reduceIte]; split_ifs <;> decide

@[simp, grind =] theorem stringCoxeterMatrix_apply (n : ℕ) (i j : Fin n) :
    stringCoxeterMatrix n i j =
      if i = j then 1 else if Nat.dist i.1 j.1 = 1 then 0 else 2 := rfl

/-- The universal string Coxeter group `W^n` of rank `n`. -/
abbrev UniversalStringGroup (n : ℕ) : Type := (stringCoxeterMatrix n).Group

namespace UniversalStringGroup

/-- Canonical Coxeter system on `UniversalStringGroup n`. -/
@[expose] def coxeterSystem (n : ℕ) :
    CoxeterSystem (stringCoxeterMatrix n) (UniversalStringGroup n) :=
  (stringCoxeterMatrix n).toCoxeterSystem
/-- The `i`-th distinguished generator `r_i` of `UniversalStringGroup n`. -/
@[expose] def gen {n : ℕ} (i : Fin n) : UniversalStringGroup n := (stringCoxeterMatrix n).simple i
theorem gen_def {n : ℕ} (i : Fin n) :
    (gen i : UniversalStringGroup n) = (coxeterSystem n).simple i := rfl
@[simp, grind =] theorem gen_mul_gen_self {n : ℕ} (i : Fin n) :
    (gen i : UniversalStringGroup n) * gen i = 1 := (coxeterSystem n).simple_mul_simple_self i
@[simp, grind =] theorem gen_sq {n : ℕ} (i : Fin n) : (gen i : UniversalStringGroup n) ^ 2 = 1 :=
  (coxeterSystem n).simple_sq i
@[simp, grind =] theorem gen_inv {n : ℕ} (i : Fin n) : (gen i : UniversalStringGroup n)⁻¹ = gen i :=
  (coxeterSystem n).inv_simple i

/-- Non-consecutive generators `r_i` and `r_j` (`|i - j| > 1`) commute. -/
theorem gen_comm {n : ℕ} {i j : Fin n} (h : 1 < Nat.dist i.1 j.1) :
    (gen i : UniversalStringGroup n) * gen j = gen j * gen i := by
  have hij : i ≠ j := fun e ↦ by subst e; simp at h
  have hne : Nat.dist i.1 j.1 ≠ 1 := Nat.ne_of_gt h
  have hpow : ((gen i : UniversalStringGroup n) * gen j) ^ 2 = 1 := by
    have hp : ((coxeterSystem n).simple i * (coxeterSystem n).simple j) ^
        stringCoxeterMatrix n i j = 1 := (coxeterSystem n).simple_mul_simple_pow i j
    simpa [← gen_def, stringCoxeterMatrix_apply, hij, hne] using hp
  have hinv : ((gen i : UniversalStringGroup n) * gen j)⁻¹ = gen i * gen j :=
    inv_eq_of_mul_eq_one_right (by simpa [pow_two] using hpow)
  rw [← hinv, mul_inv_rev, gen_inv, gen_inv]

/-- Two monoid homomorphisms out of `UniversalStringGroup n` agreeing on all `gen i` are equal. -/
theorem ext_gen {n : ℕ} {G : Type*} [Monoid G] {φ₁ φ₂ : UniversalStringGroup n →* G}
    (h : ∀ i : Fin n, φ₁ (gen i) = φ₂ (gen i)) : φ₁ = φ₂ := (coxeterSystem n).ext_simple h

/-- Left-multiplication induction on `UniversalStringGroup n`. -/
@[elab_as_elim] theorem induction_left {n : ℕ} {P : UniversalStringGroup n → Prop}
    (w : UniversalStringGroup n) (one : P 1)
    (mul_gen_left : ∀ (w : UniversalStringGroup n) (i : Fin n), P w → P (gen i * w)) : P w :=
  (coxeterSystem n).simple_induction_left w one mul_gen_left

end UniversalStringGroup

section
variable {n : ℕ} (X : EdgeColoredGraph.{u, v} n)

/-- Adjacency permutations of an `n`-premaniplex satisfy the defining relations of
`stringCoxeterMatrix n`. -/
theorem IsPremaniplex.isLiftable_adjPerm [IsPremaniplex X] :
    (stringCoxeterMatrix n).IsLiftable X.adjPerm := by
  intro i j; rw [stringCoxeterMatrix_apply]
  split_ifs with hij hdist
  · subst hij; simp
  · simp
  · have hgt : 1 < Nat.dist i.1 j.1 :=
      Nat.lt_of_le_of_ne (Nat.dist_pos_of_ne (Fin.val_ne_of_ne hij)) (Ne.symm hdist)
    ext v; simp only [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, X.adjPerm_apply]
    rw [IsPremaniplex.comm_nonadj j i (by rwa [Nat.dist_comm]) v, X.adj_adj, X.adj_adj]

/-- Left monodromy representation `W^n →* Perm X.V` of an `n`-premaniplex. -/
@[expose] noncomputable def monodromyHom [IsPremaniplex X] :
    UniversalStringGroup n →* Equiv.Perm X.V :=
  (UniversalStringGroup.coxeterSystem n).lift ⟨X.adjPerm, IsPremaniplex.isLiftable_adjPerm X⟩
theorem monodromyHom_def [IsPremaniplex X] : monodromyHom X =
    (UniversalStringGroup.coxeterSystem n).lift
      ⟨X.adjPerm, IsPremaniplex.isLiftable_adjPerm X⟩ := rfl
@[simp, grind =] theorem monodromyHom_gen [IsPremaniplex X] (i : Fin n) :
    monodromyHom X (UniversalStringGroup.gen i) = X.adjPerm i :=
  (UniversalStringGroup.coxeterSystem n).lift_apply_simple _ i
theorem monodromyHom_gen_apply [IsPremaniplex X] (i : Fin n) (v : X.V) :
    monodromyHom X (UniversalStringGroup.gen i) v = X.adj v i := by simp

/-- The monodromy group `Mon(X) ≤ Perm X.V` of an `n`-premaniplex `X`. -/
@[expose] noncomputable def monodromyGroup [IsPremaniplex X] : Subgroup (Equiv.Perm X.V) :=
  (monodromyHom X).range
theorem monodromyGroup_def [IsPremaniplex X] : monodromyGroup X = (monodromyHom X).range := rfl
@[grind =] theorem mem_monodromyGroup [IsPremaniplex X] (g : Equiv.Perm X.V) :
    g ∈ monodromyGroup X ↔ ∃ w : UniversalStringGroup n, monodromyHom X w = g := Iff.rfl
theorem adjPerm_mem_monodromyGroup [IsPremaniplex X] (i : Fin n) :
    X.adjPerm i ∈ monodromyGroup X := ⟨UniversalStringGroup.gen i, monodromyHom_gen X i⟩

/-- Forward color sequence `(i₁, …, i_k)` of a directed dart path in `X`. -/
@[expose] def pathColors {u : X.V} : ∀ {v : X.V}, X.toDartGraph.Path u v → List (Fin n)
  | _, .nil => []
  | _, .cons p d _ _ => pathColors p ++ [X.color d]

@[simp, grind =] theorem pathColors_nil (u : X.V) :
    pathColors X (.nil : X.toDartGraph.Path u u) = [] := rfl
@[simp, grind =] theorem pathColors_cons {u v w : X.V} (p : X.toDartGraph.Path u v) (d : X.D)
    (hsrc : X.src d = v) (htgt : X.tgt d = w) :
    pathColors X (p.cons d hsrc htgt) = pathColors X p ++ [X.color d] := rfl
@[simp, grind =] theorem pathColors_single (d : X.D) :
    pathColors X (DartGraph.Path.single d) = [X.color d] := rfl
@[simp, grind =] theorem pathColors_append {u v w : X.V} (p : X.toDartGraph.Path u v)
    (q : X.toDartGraph.Path v w) :
    pathColors X (p.append q) = pathColors X p ++ pathColors X q := by
  induction q with | nil => simp | cons _ _ _ _ ih => simp [ih, List.append_assoc]
@[simp, grind =] theorem pathColors_reverse {u v : X.V} (p : X.toDartGraph.Path u v) :
    pathColors X p.reverse = (pathColors X p).reverse := by
  induction p with
  | nil => rfl
  | cons _ d _ _ ih =>
    simp only [DartGraph.Path.reverse_cons, pathColors_append, pathColors_cons, pathColors_nil,
      List.nil_append, X.color_inv_apply, ih, List.reverse_append, List.reverse_singleton]
@[simp, grind =] theorem length_pathColors {u v : X.V} (p : X.toDartGraph.Path u v) :
    (pathColors X p).length = p.length := by
  induction p with | nil => rfl | cons _ _ _ _ ih => simp [ih]

/-- Word element `r_{i_k} ⋯ r_{i_1} ∈ UniversalStringGroup n` associated to a path. -/
@[expose] def pathWord {u : X.V} : ∀ {v : X.V}, X.toDartGraph.Path u v → UniversalStringGroup n
  | _, .nil => 1
  | _, .cons p d _ _ => UniversalStringGroup.gen (X.color d) * pathWord p

@[simp, grind =] theorem pathWord_nil (u : X.V) :
    pathWord X (.nil : X.toDartGraph.Path u u) = 1 := rfl
@[simp, grind =] theorem pathWord_cons {u v w : X.V} (p : X.toDartGraph.Path u v) (d : X.D)
    (hsrc : X.src d = v) (htgt : X.tgt d = w) :
    pathWord X (p.cons d hsrc htgt) = UniversalStringGroup.gen (X.color d) * pathWord X p := rfl
@[simp, grind =] theorem pathWord_single (d : X.D) :
    pathWord X (DartGraph.Path.single d) = UniversalStringGroup.gen (X.color d) := by
  change pathWord X (DartGraph.Path.cons .nil d rfl rfl) = _
  rw [pathWord_cons, pathWord_nil, mul_one]
@[simp, grind =] theorem pathWord_append {u v w : X.V} (p : X.toDartGraph.Path u v)
    (q : X.toDartGraph.Path v w) : pathWord X (p.append q) = pathWord X q * pathWord X p := by
  induction q with | nil => simp | cons _ _ _ _ ih => simp [ih, mul_assoc]
@[simp, grind =] theorem pathWord_reverse {u v : X.V} (p : X.toDartGraph.Path u v) :
    pathWord X p.reverse = (pathWord X p)⁻¹ := by
  induction p with | nil => simp | cons _ d _ _ ih => simp [ih, mul_inv_rev]
@[simp, grind =] theorem pathWord_cast {u v u' v' : X.V} (hu : u = u') (hv : v = v')
    (p : X.toDartGraph.Path u v) : pathWord X (p.cast hu hv) = pathWord X p := by
  subst hu; subst hv; rfl

/-- `pathWord X p` equals the Coxeter `wordProd` of `(pathColors X p).reverse`. -/
theorem pathWord_eq_wordProd {u v : X.V} (p : X.toDartGraph.Path u v) :
    pathWord X p = (UniversalStringGroup.coxeterSystem n).wordProd (pathColors X p).reverse := by
  induction p with
  | nil => simp
  | cons _ d _ _ ih =>
    simp only [pathWord_cons, pathColors_cons, List.reverse_append, List.reverse_singleton,
      List.singleton_append, CoxeterSystem.wordProd_cons, ih]; rfl

theorem pathWord_eq_pathVoltage {u v : X.V} (p : X.toDartGraph.Path u v) :
    pathWord X p = X.toDartGraph.pathVoltage (fun d ↦ UniversalStringGroup.gen (X.color d)) p := by
  induction p with | nil => simp | cons _ _ _ _ ih => simp [ih]

/-- Applying the monodromy of `pathWord X p` to the starting vertex `u` produces `v`. -/
@[simp, grind =] theorem monodromyHom_pathWord [IsPremaniplex X] {u v : X.V}
    (p : X.toDartGraph.Path u v) : monodromyHom X (pathWord X p) u = v := by
  induction p with
  | nil => simp
  | cons _ d hsrc htgt ih =>
    simp only [pathWord_cons, map_mul, Equiv.Perm.mul_apply, ih, monodromyHom_gen_apply, ← hsrc,
      X.adj_src_color, htgt]

/-- Every element `w : UniversalStringGroup n` is realized by a path from `u` to
`monodromyHom X w u`. -/
theorem exists_path_of_monodromy [IsPremaniplex X] (u : X.V) (w : UniversalStringGroup n) :
    ∃ p : X.toDartGraph.Path u (monodromyHom X w u), pathWord X p = w := by
  induction w using UniversalStringGroup.induction_left with
  | one =>
    let p0 : X.toDartGraph.Path u (monodromyHom X 1 u) :=
      (DartGraph.Path.nil : X.toDartGraph.Path u u).cast rfl (by simp)
    exact ⟨p0, by simp [p0]⟩
  | mul_gen_left w i ih =>
    obtain ⟨p, hp⟩ := ih
    have htgt : X.tgt (X.dartAt (monodromyHom X w u) i) =
        monodromyHom X (UniversalStringGroup.gen i * w) u := by
      rw [X.tgt_dartAt, ← monodromyHom_gen_apply, ← Equiv.Perm.mul_apply, ← map_mul]
    exact ⟨p.cons (X.dartAt (monodromyHom X w u) i) (by simp) htgt, by simp [hp]⟩

end

section
variable {n : ℕ} {X : EdgeColoredGraph.{u, v} n} {Y : EdgeColoredGraph.{w, x} n}

/-- A color-preserving homomorphism intertwines the left monodromy actions of `W^n`. -/
theorem ColorHom.map_monodromyHom [IsPremaniplex X] [IsPremaniplex Y]
    (f : ColorHom X Y) (w : UniversalStringGroup n) (v : X.V) :
    f.mapV (monodromyHom X w v) = monodromyHom Y w (f.mapV v) := by
  induction w using UniversalStringGroup.induction_left with
  | one => simp
  | mul_gen_left w i ih => simp [ih]

/-- Right-acting color automorphisms commute with left-acting monodromy elements. -/
theorem ColorAut.actV_monodromyHom [IsPremaniplex X] (φ : ColorAut X)
    (w : UniversalStringGroup n) (v : X.V) :
    φ.actV (monodromyHom X w v) = monodromyHom X w (φ.actV v) :=
  φ.toColorHom.map_monodromyHom w v

/-- Connectedness of a premaniplex together with `Nonempty X.V` characterizes pretransitivity of
its monodromy group. -/
theorem connected_iff_nonempty_and_isPretransitive (X : EdgeColoredGraph.{u, v} n)
    [IsPremaniplex X] :
    X.toDartGraph.Connected ↔
      Nonempty X.V ∧ MulAction.IsPretransitive (monodromyGroup X) X.V := by
  refine ⟨fun hconn ↦ ⟨hconn.1, ⟨fun u v ↦ ?_⟩⟩, fun ⟨hne, htr⟩ ↦ ⟨hne, fun u v ↦ ?_⟩⟩
  · obtain ⟨p⟩ := hconn.2 u v
    exact ⟨⟨monodromyHom X (pathWord X p), pathWord X p, rfl⟩, monodromyHom_pathWord X p⟩
  · obtain ⟨⟨_, w, rfl⟩, hw⟩ := htr.exists_smul_eq u v
    obtain ⟨p, _⟩ := exists_path_of_monodromy X u w
    exact ⟨hw ▸ p⟩

/-- When `X.V` is nonempty, `monodromyGroup X` acts transitively iff `X` is connected. -/
theorem monodromyGroup_isPretransitive_iff_connected (X : EdgeColoredGraph.{u, v} n)
    [IsPremaniplex X] [Nonempty X.V] :
    MulAction.IsPretransitive (monodromyGroup X) X.V ↔ X.toDartGraph.Connected := by
  rw [connected_iff_nonempty_and_isPretransitive]
  exact ⟨fun h ↦ ⟨‹Nonempty X.V›, h⟩, fun h ↦ h.2⟩

end
end

/-! ### 5. Sections, faces, facets, vertex-figures, and induced subgraphs -/

section

section
variable {n : ℕ} (X : EdgeColoredGraph.{u, v} n)

/-- Subgroup of `Equiv.Perm X.V` generated by adjacency permutations of colors in `I`. -/
@[expose] noncomputable def sectionGroup (I : Set (Fin n)) : Subgroup (Equiv.Perm X.V) :=
  Subgroup.closure (X.adjPerm '' I)
theorem sectionGroup_def (I : Set (Fin n)) :
    sectionGroup X I = Subgroup.closure (X.adjPerm '' I) := rfl
theorem adjPerm_mem_sectionGroup {I : Set (Fin n)} {i : Fin n} (hi : i ∈ I) :
    X.adjPerm i ∈ sectionGroup X I := Subgroup.subset_closure ⟨i, hi, rfl⟩

/-- When `I = Set.univ` on a premaniplex, `sectionGroup` coincides with `monodromyGroup`. -/
theorem sectionGroup_univ [IsPremaniplex X] : sectionGroup X Set.univ = monodromyGroup X := by
  apply le_antisymm
  · rw [sectionGroup_def, Subgroup.closure_le]
    rintro _ ⟨i, -, rfl⟩; exact adjPerm_mem_monodromyGroup X i
  · rintro _ ⟨w, rfl⟩
    induction w using UniversalStringGroup.induction_left with
    | one => simp
    | mul_gen_left w i ih =>
      rw [map_mul, monodromyHom_gen]
      exact Subgroup.mul_mem _ (adjPerm_mem_sectionGroup X (Set.mem_univ i)) ih

/-- Right-acting color automorphisms commute with every element of `sectionGroup X I`. -/
theorem ColorAut.actV_mem_sectionGroup {X : EdgeColoredGraph.{u, v} n} (φ : ColorAut X)
    {I : Set (Fin n)} {g : Equiv.Perm X.V} (hg : g ∈ sectionGroup X I) (v : X.V) :
    φ.actV (g v) = g (φ.actV v) := by
  induction hg using Subgroup.closure_induction generalizing v with
  | mem _ h => rcases h with ⟨i, _, rfl⟩; exact φ.actV_adj v i
  | one => rfl
  | mul _ _ _ _ ih1 ih2 => simp [ih1, ih2]
  | inv x _ ih =>
    have h1 := ih (x⁻¹ v)
    have hinv : x (x⁻¹ v) = v := by
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    rw [hinv] at h1; exact Equiv.Perm.eq_inv_iff_eq.mpr h1.symm

/-- The type of `I`-sections of `X`, i.e., connected components using only colors in `I`. -/
@[expose] noncomputable def ISection (I : Set (Fin n)) : Type u :=
  MulAction.orbitRel.Quotient (sectionGroup X I) X.V
/-- The `I`-section of `X` containing flag `v : X.V`. -/
@[expose] noncomputable def sectionOf (I : Set (Fin n)) (v : X.V) : ISection X I := Quotient.mk'' v

@[elab_as_elim] theorem ISection.ind {I : Set (Fin n)} {P : ISection X I → Prop}
    (h : ∀ v : X.V, P (sectionOf X I v)) (s : ISection X I) : P s := Quotient.ind h s
theorem sectionOf_eq_iff {I : Set (Fin n)} {u v : X.V} :
    sectionOf X I u = sectionOf X I v ↔ ∃ g ∈ sectionGroup X I, g v = u := by
  change (Quotient.mk'' u : MulAction.orbitRel.Quotient (sectionGroup X I) X.V) =
    Quotient.mk'' v ↔ _
  rw [Quotient.eq'']; exact ⟨fun ⟨g, hg⟩ ↦ ⟨g.1, g.2, hg⟩, fun ⟨g, hg, hgu⟩ ↦ ⟨⟨g, hg⟩, hgu⟩⟩
theorem sectionOf_surjective (I : Set (Fin n)) : Function.Surjective (sectionOf X I) :=
  Quotient.mk''_surjective
@[simp, grind =] theorem sectionOf_adj_of_mem {I : Set (Fin n)} {i : Fin n} (hi : i ∈ I)
    (v : X.V) : sectionOf X I (X.adj v i) = sectionOf X I v :=
  (sectionOf_eq_iff X).mpr ⟨X.adjPerm i, adjPerm_mem_sectionGroup X hi, rfl⟩

/-- The `i`-faces of `X`: connected components obtained by deleting color `i`. -/
noncomputable abbrev IFace (i : Fin n) : Type u := ISection X {i}ᶜ
/-- The `i`-face containing flag `v : X.V`. -/
noncomputable abbrev faceOf (i : Fin n) (v : X.V) : IFace X i := sectionOf X {i}ᶜ v

/-- Top color `n - 1 : Fin n` for `n ≥ 1`. -/
@[expose] def topColor {n : ℕ} [NeZero n] : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
@[simp, grind =] theorem val_topColor {n : ℕ} [NeZero n] : (topColor : Fin n).1 = n - 1 := rfl
@[simp, grind =] theorem rev_topColor {n : ℕ} [NeZero n] : (topColor : Fin n).rev = 0 := by
  ext; simp [Fin.rev]; omega
@[simp, grind =] theorem rev_zero {n : ℕ} [NeZero n] : (0 : Fin n).rev = topColor := by
  ext; simp [Fin.rev]

/-- The facets (`(n - 1)`-faces) of `X` for `n ≥ 1`. -/
noncomputable abbrev Facet [NeZero n] : Type u := IFace X topColor
/-- The facet containing flag `v : X.V`. -/
noncomputable abbrev facetOf [NeZero n] (v : X.V) : Facet X := faceOf X topColor v
/-- The vertices (`0`-faces) of `X` for `n ≥ 1`. -/
noncomputable abbrev Vertex [NeZero n] : Type u := IFace X 0
/-- The vertex containing flag `v : X.V`. -/
noncomputable abbrev vertexOf [NeZero n] (v : X.V) : Vertex X := faceOf X 0 v

/-- Induced right action of `ColorAut X` on `ISection X I` (and on `IFace`, `Facet`, `Vertex`). -/
noncomputable instance instMulActionColorAutOpISection (I : Set (Fin n)) :
    MulAction (ColorAut X)ᵐᵒᵖ (ISection X I) where
  smul φ := Quotient.map' (fun v ↦ φ.unop.actV v) fun u v ⟨g, hg⟩ ↦
    ⟨g, by change (g : Equiv.Perm X.V) (φ.unop.actV v) = φ.unop.actV u
           rw [← ColorAut.actV_mem_sectionGroup φ.unop g.2]; exact congrArg φ.unop.actV hg⟩
  one_smul s := by induction s using ISection.ind X with | h v => rfl
  mul_smul φ ψ s := by induction s using ISection.ind X with | h v => rfl

@[simp, grind =] theorem smul_sectionOf (I : Set (Fin n)) (φ : (ColorAut X)ᵐᵒᵖ) (v : X.V) :
    φ • sectionOf X I v = sectionOf X I (φ.unop.actV v) := rfl

end

section

/-- Interval subset `[k, l]` of colors in `Fin n`. -/
@[expose] def intervalColors (n k l : ℕ) : Set (Fin n) := {i : Fin n | k ≤ i.1 ∧ i.1 ≤ l}
@[grind =] theorem mem_intervalColors (n k l : ℕ) (i : Fin n) :
    i ∈ intervalColors n k l ↔ k ≤ i.1 ∧ i.1 ≤ l := Iff.rfl

/-- Induced `m`-edge-colored graph on an `I`-section `S` along `f : Fin m → Fin n` into `I`. -/
@[expose] noncomputable def colorSubgraph {n m : ℕ} (X : EdgeColoredGraph.{u, v} n)
    {I : Set (Fin n)} (S : ISection X I) (f : Fin m → Fin n) (hf : ∀ j, f j ∈ I) :
    EdgeColoredGraph.{u, u} m :=
  EdgeColoredGraph.ofAdj
    (fun (v : {v : X.V // sectionOf X I v = S}) (j : Fin m) ↦
      ⟨X.adj v.1 (f j), (sectionOf_adj_of_mem X (hf j) v.1).trans v.2⟩)
    (fun v j ↦ Subtype.ext (X.adj_adj v.1 (f j)))

@[simp, grind =] theorem colorSubgraph_adj {n m : ℕ} (X : EdgeColoredGraph.{u, v} n)
    {I : Set (Fin n)} (S : ISection X I) (f : Fin m → Fin n) (hf : ∀ j, f j ∈ I)
    (v : (colorSubgraph X S f hf).V) (j : Fin m) :
    Subtype.val ((colorSubgraph X S f hf).adj v j) = X.adj (Subtype.val v) (f j) :=
  congrArg Subtype.val (EdgeColoredGraph.ofAdj_adj _ _ v j)

private theorem isPremaniplex_colorSubgraph {n m : ℕ} (X : EdgeColoredGraph.{u, v} n)
    [IsPremaniplex X] {I : Set (Fin n)} (S : ISection X I) (f : Fin m → Fin n)
    (hf : ∀ j, f j ∈ I)
    (hdist : ∀ i j : Fin m, 1 < Nat.dist i.1 j.1 → 1 < Nat.dist (f i).1 (f j).1) :
    IsPremaniplex (colorSubgraph X S f hf) where
  comm_nonadj i j hij v := by
    apply Subtype.ext
    rw [colorSubgraph_adj, colorSubgraph_adj, colorSubgraph_adj, colorSubgraph_adj]
    exact IsPremaniplex.comm_nonadj (f i) (f j) (hdist i j hij) (Subtype.val v)

private theorem isManiplex_colorSubgraph {n m : ℕ} (X : EdgeColoredGraph.{u, v} n)
    [IsManiplex X] {I : Set (Fin n)} (S : ISection X I) (f : Fin m → Fin n)
    (hf : ∀ j, f j ∈ I) (hf_inj : Function.Injective f) (hf_range : Set.range f = I)
    (hdist : ∀ i j : Fin m, 1 < Nat.dist i.1 j.1 → 1 < Nat.dist (f i).1 (f j).1) :
    IsManiplex (colorSubgraph X S f hf) := by
  have hp := isPremaniplex_colorSubgraph X S f hf hdist
  let G := colorSubgraph X S f hf
  have hstep : ∀ (v : G.V) (j : Fin m),
      Nonempty (G.toDartGraph.Path v (Subtype.mk (X.adj (Subtype.val v) (f j))
        ((sectionOf_adj_of_mem X (hf j) (Subtype.val v)).trans v.2))) := fun v j ↦
    ⟨DartGraph.Path.cons .nil (G.dartAt v j) (G.src_dartAt v j)
      (Subtype.ext (colorSubgraph_adj X S f hf v j))⟩
  have hreach : ∀ {g : Equiv.Perm X.V} (hg : g ∈ sectionGroup X I) (a : G.V),
      Nonempty (G.toDartGraph.Path a (Subtype.mk (g (Subtype.val a))
        (((sectionOf_eq_iff X).mpr ⟨g, hg, rfl⟩).trans a.2))) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem _ h =>
      intro a; rcases h with ⟨c, hc, rfl⟩; obtain ⟨j, rfl⟩ := hf_range ▸ hc; exact hstep a j
    | one => intro a; exact ⟨.nil⟩
    | mul x y hx hy ihx ihy =>
      intro a; obtain ⟨py⟩ := ihy a
      obtain ⟨px⟩ := ihx (Subtype.mk (y (Subtype.val a))
        (((sectionOf_eq_iff X).mpr ⟨y, hy, rfl⟩).trans a.2))
      exact ⟨py.append px⟩
    | inv x hx ih =>
      intro a
      obtain ⟨p⟩ := ih (Subtype.mk (x⁻¹ (Subtype.val a))
        (((sectionOf_eq_iff X).mpr ⟨x⁻¹, Subgroup.inv_mem _ hx, rfl⟩).trans a.2))
      exact ⟨p.reverse.cast (Subtype.ext (by
        dsimp only; rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply])) rfl⟩
  have hconn : G.toDartGraph.Connected := by
    obtain ⟨v₀, hv₀⟩ := Quotient.exists_rep S
    refine DartGraph.connected_of_forall_path (Subtype.mk v₀ hv₀) fun u ↦ ?_
    obtain ⟨g, hg, hgu⟩ := (sectionOf_eq_iff X).mp (u.2.trans hv₀.symm)
    obtain ⟨p⟩ := hreach hg (Subtype.mk v₀ hv₀)
    exact ⟨p.cast rfl (Subtype.ext hgu)⟩
  refine { toIsPremaniplex := hp, connected := hconn, adj_ne_self := ?_, adj_ne_adj := ?_ }
  · intro i v heq
    exact IsManiplex.adj_ne_self (f i) (Subtype.val v)
      ((colorSubgraph_adj X S f hf v i).symm.trans (congrArg Subtype.val heq))
  · intro i j hij v heq
    exact IsManiplex.adj_ne_adj (hf_inj.ne hij) (Subtype.val v)
      ((colorSubgraph_adj X S f hf v i).symm.trans
        ((congrArg Subtype.val heq).trans (colorSubgraph_adj X S f hf v j)))

/-- Induced `EdgeColoredGraph (l - k + 1)` on an `[k, l]`-section `S` of `X` (`k ≤ l < n`). -/
@[expose] noncomputable def sectionSubgraph {n : ℕ} (X : EdgeColoredGraph.{u, v} n) (k l : ℕ)
    (hk : k ≤ l) (hl : l < n) (S : ISection X (intervalColors n k l)) :
    EdgeColoredGraph.{u, u} (l - k + 1) :=
  colorSubgraph X S (fun j : Fin (l - k + 1) ↦ ⟨k + j.1, by omega⟩)
    (fun j ↦ by simp only [mem_intervalColors]; omega)
@[simp, grind =] theorem sectionSubgraph_adj {n : ℕ} (X : EdgeColoredGraph.{u, v} n) (k l : ℕ)
    (hk : k ≤ l) (hl : l < n) (S : ISection X (intervalColors n k l))
    (v : (sectionSubgraph X k l hk hl S).V) (j : Fin (l - k + 1)) :
    Subtype.val ((sectionSubgraph X k l hk hl S).adj v j) =
      X.adj (Subtype.val v) ⟨k + j.1, by omega⟩ := colorSubgraph_adj X S _ _ v j
instance isPremaniplex_sectionSubgraph {n : ℕ} (X : EdgeColoredGraph.{u, v} n)
    [IsPremaniplex X] (k l : ℕ) (hk : k ≤ l) (hl : l < n)
    (S : ISection X (intervalColors n k l)) : IsPremaniplex (sectionSubgraph X k l hk hl S) := by
  exact isPremaniplex_colorSubgraph X S _ _ fun i j hij ↦ by
    simpa only [Nat.dist_add_add_left] using hij
instance isManiplex_sectionSubgraph {n : ℕ} (X : EdgeColoredGraph.{u, v} n)
    [IsManiplex X] (k l : ℕ) (hk : k ≤ l) (hl : l < n)
    (S : ISection X (intervalColors n k l)) : IsManiplex (sectionSubgraph X k l hk hl S) := by
  refine isManiplex_colorSubgraph X S _ _ ?_ ?_ fun i j hij ↦ ?_
  · intro i j hij; exact Fin.ext (by have h := congrArg Fin.val hij; dsimp only at h; omega)
  · ext i; simp only [Set.mem_range, mem_intervalColors]
    refine ⟨?_, fun ⟨_hki, _hil⟩ ↦ ⟨⟨i.1 - k, by omega⟩, Fin.ext (by dsimp only; omega)⟩⟩
    rintro ⟨j, hj⟩; have hji := congrArg Fin.val hj; dsimp only at hji; omega
  · simpa only [Nat.dist_add_add_left] using hij

/-- Induced `(n - 1)`-edge-colored graph on a facet `F : Facet X`. -/
@[expose] noncomputable def facetSubgraph {n : ℕ} [NeZero n] (X : EdgeColoredGraph.{u, v} n)
    (F : Facet X) : EdgeColoredGraph.{u, u} (n - 1) :=
  colorSubgraph X F (fun j : Fin (n - 1) ↦ ⟨j.1, by omega⟩) fun j ↦ by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Fin.ext_iff, val_topColor]; omega
@[simp, grind =] theorem facetSubgraph_adj {n : ℕ} [NeZero n] (X : EdgeColoredGraph.{u, v} n)
    (F : Facet X) (v : (facetSubgraph X F).V) (j : Fin (n - 1)) :
    Subtype.val ((facetSubgraph X F).adj v j) = X.adj (Subtype.val v) ⟨j.1, by omega⟩ :=
  colorSubgraph_adj X F _ _ v j
instance isPremaniplex_facetSubgraph {n : ℕ} [NeZero n] (X : EdgeColoredGraph.{u, v} n)
    [IsPremaniplex X] (F : Facet X) : IsPremaniplex (facetSubgraph X F) := by
  exact isPremaniplex_colorSubgraph X F _ _ fun _ _ hij ↦ hij
instance isManiplex_facetSubgraph {n : ℕ} [NeZero n] (X : EdgeColoredGraph.{u, v} n)
    [IsManiplex X] (F : Facet X) : IsManiplex (facetSubgraph X F) := by
  refine isManiplex_colorSubgraph X F _ _ ?_ ?_ fun _ _ hij ↦ hij
  · intro i j hij; exact Fin.ext (by simpa only [Fin.ext_iff] using hij)
  · ext i; simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff, Fin.ext_iff,
      val_topColor]
    refine ⟨?_, fun hi ↦ ⟨⟨i.1, by omega⟩, rfl⟩⟩; rintro ⟨j, hj⟩; omega

/-- Induced `(n - 1)`-edge-colored graph on a vertex-figure `v₀ : Vertex X`. -/
@[expose] noncomputable def vertexFigureSubgraph {n : ℕ} [NeZero n] (X : EdgeColoredGraph.{u, v} n)
    (v₀ : Vertex X) : EdgeColoredGraph.{u, u} (n - 1) :=
  colorSubgraph X v₀ (fun j : Fin (n - 1) ↦ ⟨j.1 + 1, by omega⟩) fun j ↦ by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Fin.ext_iff, Fin.val_zero]; omega
@[simp, grind =] theorem vertexFigureSubgraph_adj {n : ℕ} [NeZero n]
    (X : EdgeColoredGraph.{u, v} n) (v₀ : Vertex X) (v : (vertexFigureSubgraph X v₀).V)
    (j : Fin (n - 1)) :
    Subtype.val ((vertexFigureSubgraph X v₀).adj v j) =
      X.adj (Subtype.val v) ⟨j.1 + 1, by omega⟩ := colorSubgraph_adj X v₀ _ _ v j
instance isPremaniplex_vertexFigureSubgraph {n : ℕ} [NeZero n]
    (X : EdgeColoredGraph.{u, v} n) [IsPremaniplex X] (v₀ : Vertex X) :
    IsPremaniplex (vertexFigureSubgraph X v₀) := by
  exact isPremaniplex_colorSubgraph X v₀ _ _ fun i j hij ↦ by
    simpa only [Nat.dist_succ_succ] using hij
instance isManiplex_vertexFigureSubgraph {n : ℕ} [NeZero n]
    (X : EdgeColoredGraph.{u, v} n) [IsManiplex X] (v₀ : Vertex X) :
    IsManiplex (vertexFigureSubgraph X v₀) := by
  refine isManiplex_colorSubgraph X v₀ _ _ ?_ ?_ fun i j hij ↦ ?_
  · intro i j hij; exact Fin.ext (by have h := congrArg Fin.val hij; dsimp only at h; omega)
  · ext i; simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff, Fin.ext_iff,
      Fin.val_zero]
    refine ⟨?_, fun hi ↦ ⟨⟨i.1 - 1, by omega⟩, by dsimp only; omega⟩⟩; rintro ⟨j, hj⟩; omega
  · simpa only [Nat.dist_succ_succ] using hij

end
end

/-! ### 6. Graph duality and facet/vertex-figure duality -/

section

namespace EdgeColoredGraph
variable {n : ℕ} (X : EdgeColoredGraph.{u, v} n)

/-- The dual `X^*` of an `n`-edge-colored graph, obtained by reversing colors `i ↦ n - 1 - i`. -/
@[expose] def dual : EdgeColoredGraph.{u, v} n where
  toDartGraph := X.toDartGraph; color d := (X.color d).rev
  color_inv d := by rw [X.color_inv]
  existsUnique_dart_color v i := by
    simpa only [Fin.rev_eq_iff] using X.existsUnique_dart_color v i.rev

@[simp, grind =] theorem dual_toDartGraph : X.dual.toDartGraph = X.toDartGraph := rfl
@[simp, grind =] theorem dual_color (d : X.D) : X.dual.color d = (X.color d).rev := rfl
@[simp, grind =] theorem dual_dartAt (v : X.V) (i : Fin n) :
    X.dual.dartAt v i = X.dartAt v i.rev :=
  X.dual.dartAt_eq_of_src_color (X.src_dartAt v i.rev) (by simp)
@[simp, grind =] theorem dual_adj (v : X.V) (i : Fin n) : X.dual.adj v i = X.adj v i.rev := by
  change X.dual.tgt (X.dual.dartAt v i) = X.tgt (X.dartAt v i.rev); rw [dual_dartAt]; rfl
@[simp, grind =] theorem dual_adjPerm (i : Fin n) : X.dual.adjPerm i = X.adjPerm i.rev :=
  Equiv.ext fun (v : X.V) ↦ X.dual_adj v i
@[simp, grind =] theorem dual_dual : X.dual.dual = X := by
  rcases X with ⟨⟨V, D, src, inv, hinv⟩, col, hcol, hun⟩
  exact EdgeColoredGraph.ext rfl rfl HEq.rfl HEq.rfl
    (heq_of_eq (funext fun d ↦ Fin.rev_rev (col d)))

private theorem natDist_rev {n : ℕ} (i j : Fin n) :
    Nat.dist i.rev.1 j.rev.1 = Nat.dist i.1 j.1 := by
  have h : i.1 + i.rev.1 = j.1 + j.rev.1 := by simp only [Fin.rev]; omega
  rw [Nat.dist_eq_intro h, Nat.dist_comm]

theorem dual_isPremaniplex [IsPremaniplex X] : IsPremaniplex X.dual where
  comm_nonadj i j hij (v : X.V) := by
    rw [dual_adj, dual_adj, dual_adj, dual_adj]
    exact IsPremaniplex.comm_nonadj i.rev j.rev (by rwa [natDist_rev]) v

theorem dual_isManiplex [IsManiplex X] : IsManiplex X.dual :=
  { toIsPremaniplex := X.dual_isPremaniplex, connected := ‹IsManiplex X›.connected
    adj_ne_self := fun i (v : X.V) ↦ by rw [dual_adj]; exact IsManiplex.adj_ne_self i.rev v
    adj_ne_adj := fun {i j} hij (v : X.V) ↦ by
      rw [dual_adj, dual_adj]; exact IsManiplex.adj_ne_adj (Fin.rev_injective.ne hij) v }

/-- Canonical group isomorphism `ColorAut X ≃* ColorAut X.dual`. -/
@[expose] def dualAutMulEquiv : ColorAut X ≃* ColorAut X.dual where
  toFun φ := { toIso := φ.toIso, map_color := fun d ↦ congrArg Fin.rev (φ.map_color d) }
  invFun ψ := { toIso := ψ.toIso, map_color := fun d ↦ Fin.rev_injective (ψ.map_color d) }
  left_inv _ := ColorAut.ext_actV fun _ ↦ rfl; right_inv _ := ColorAut.ext_actV fun _ ↦ rfl
  map_mul' _ _ := ColorAut.ext_actV fun _ ↦ rfl

@[simp, grind =] theorem dualAutMulEquiv_actV (φ : ColorAut X) (v : X.V) :
    (X.dualAutMulEquiv φ).actV v = φ.actV v := rfl
@[simp, grind =] theorem dualAutMulEquiv_symm_actV (ψ : ColorAut X.dual) (v : X.V) :
    (X.dualAutMulEquiv.symm ψ).actV v = ψ.actV v := rfl

end EdgeColoredGraph

section
variable {n : ℕ} [NeZero n] (X : EdgeColoredGraph.{u, v} n)

private theorem sectionGroup_dual_zero :
    sectionGroup X.dual {(0 : Fin n)}ᶜ = sectionGroup X {topColor}ᶜ := by
  rw [sectionGroup_def, sectionGroup_def]; congr 1; ext p
  simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, EdgeColoredGraph.dual_adjPerm]
  refine ⟨fun ⟨i, hi, hp⟩ ↦ ⟨i.rev, ?_, hp⟩, fun ⟨i, hi, hp⟩ ↦ ⟨i.rev, ?_, by simpa using hp⟩⟩
  · change i.rev ≠ topColor; rw [Fin.rev_ne_iff, rev_topColor]; exact hi
  · change i.rev ≠ 0; rw [Fin.rev_ne_iff, rev_zero]; exact hi

/-- Canonical bijection between facets of `X` and vertices of `X.dual`. -/
noncomputable def dualFacetEquivVertex : Facet X ≃ Vertex X.dual where
  toFun := Quotient.lift (vertexOf X.dual) fun (u v : X.V) h ↦ by
    have h1 : sectionOf X {topColor}ᶜ u = sectionOf X {topColor}ᶜ v := Quotient.sound h
    rw [sectionOf_eq_iff] at h1; rcases h1 with ⟨g, hg, hgu⟩
    exact (sectionOf_eq_iff X.dual).mpr ⟨g, (sectionGroup_dual_zero X).symm ▸ hg, hgu⟩
  invFun := Quotient.lift (facetOf X) fun (u v : X.dual.V) h ↦ by
    have h1 : sectionOf X.dual {0}ᶜ u = sectionOf X.dual {0}ᶜ v := Quotient.sound h
    rw [sectionOf_eq_iff X.dual] at h1; rcases h1 with ⟨g, hg, hgu⟩
    exact (sectionOf_eq_iff X).mpr ⟨g, (sectionGroup_dual_zero X) ▸ hg, hgu⟩
  left_inv F := by induction F using ISection.ind X with | h v => rfl
  right_inv v₀ := by induction v₀ using ISection.ind X.dual with | h v => rfl

@[simp, grind =] theorem dualFacetEquivVertex_facetOf (v : X.V) :
    dualFacetEquivVertex X (facetOf X v) = vertexOf X.dual v := by rfl
@[simp, grind =] theorem dualFacetEquivVertex_symm_vertexOf (v : X.V) :
    (dualFacetEquivVertex X).symm (vertexOf X.dual v) = facetOf X v := by rfl

/-- The dual of the facet subgraph of `F : Facet X` is color-isomorphic to the vertex-figure
subgraph of `dualFacetEquivVertex X F` in `X.dual`. -/
noncomputable def facetSubgraphDualIso (F : Facet X) :
    ColorIso (facetSubgraph X F).dual
      (vertexFigureSubgraph X.dual (dualFacetEquivVertex X F)) := by
  let toV : (facetSubgraph X F).dual.V →
      (vertexFigureSubgraph X.dual (dualFacetEquivVertex X F)).V := fun v ↦
    let v' : {w : X.V // facetOf X w = F} := v
    Subtype.mk (v'.1 : X.dual.V) ((dualFacetEquivVertex_facetOf X v'.1).symm.trans
      (congrArg (dualFacetEquivVertex X) v'.2))
  refine (ColorHom.ofMapV toV fun v j ↦ ?_).toColorIsoOfBijective ?_
  · apply Subtype.ext
    have h1 : Subtype.val ((facetSubgraph X F).dual.adj v j) =
        X.adj (Subtype.val (v : {w : X.V // facetOf X w = F})) ⟨j.rev.1, by omega⟩ := by
      rw [EdgeColoredGraph.dual_adj (X := facetSubgraph X F) v j]
      exact facetSubgraph_adj X F (v : (facetSubgraph X F).V) j.rev
    have h2 : Subtype.val ((vertexFigureSubgraph X.dual (dualFacetEquivVertex X F)).adj
        (toV v) j) = X.dual.adj (Subtype.val (toV v)) ⟨j.1 + 1, by omega⟩ :=
      vertexFigureSubgraph_adj X.dual (dualFacetEquivVertex X F) (toV v) j
    have hrev : (⟨j.1 + 1, by omega⟩ : Fin n).rev = ⟨j.rev.1, by omega⟩ := by
      ext; simp only [Fin.rev]; omega
    change Subtype.val ((facetSubgraph X F).dual.adj v j) = _
    rw [h1, h2, EdgeColoredGraph.dual_adj, hrev]
  · refine ⟨fun u v h ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
    · exact Subtype.ext (congrArg
        (fun x : (vertexFigureSubgraph X.dual (dualFacetEquivVertex X F)).V ↦
          (Subtype.val x : X.V)) h)
    have hv' : facetOf X (v : X.V) = F :=
      (dualFacetEquivVertex_symm_vertexOf X (v : X.V)).symm.trans
        ((congrArg (dualFacetEquivVertex X).symm hv).trans
          ((dualFacetEquivVertex X).symm_apply_apply F))
    exact ⟨(Subtype.mk (v : X.V) hv' : {w : X.V // facetOf X w = F}), rfl⟩

end
end

/-! ### 7. Symmetry types: regular, chiral, `k`-orbit, and `2_{\overline{k}}` -/

section
variable {n : ℕ} (X : EdgeColoredGraph.{u, v} n)

/-- `X` is a `k`-orbit graph if `ColorAut X` has exactly `k` flag orbits on `X.V`. -/
@[expose] def IsKOrbit (k : ℕ) : Prop :=
  Nonempty (MulAction.orbitRel.Quotient (ColorAut X)ᵐᵒᵖ X.V ≃ Fin k)
/-- `X` is regular if `X` is connected and `ColorAut X` acts transitively on `X.V`. -/
@[expose] def IsRegularGraph : Prop :=
  X.toDartGraph.Connected ∧ MulAction.IsPretransitive (ColorAut X)ᵐᵒᵖ X.V
/-- `X` is chiral if `X` is connected, `ColorAut X` has `2` flag orbits, and adjacent flags lie in
different orbits. -/
@[expose] def IsChiral : Prop :=
  X.toDartGraph.Connected ∧ IsKOrbit X 2 ∧ ∀ (v : X.V) (i : Fin n),
    (⟦X.adj v i⟧ : MulAction.orbitRel.Quotient (ColorAut X)ᵐᵒᵖ X.V) ≠ ⟦v⟧
/-- Symmetry type `2_{\overline{k}}`: `X` is connected, `k < n`, `ColorAut X` has `2` flag
orbits, and `v` and `X.adj v i` lie in the same orbit iff `i.1 ≠ k`. -/
@[expose] def SymmetryTypeTwoCompl (k : ℕ) : Prop :=
  X.toDartGraph.Connected ∧ k < n ∧ IsKOrbit X 2 ∧ ∀ (v : X.V) (i : Fin n),
    ((⟦X.adj v i⟧ : MulAction.orbitRel.Quotient (ColorAut X)ᵐᵒᵖ X.V) = ⟦v⟧) ↔ i.1 ≠ k

section
variable {X}

/-- A regular graph has a single flag orbit (`IsKOrbit X 1`). -/
theorem IsRegularGraph.isKOrbit_one (hreg : IsRegularGraph X) : IsKOrbit X 1 := by
  have hne : Nonempty X.V := hreg.1.1
  have hpre : MulAction.IsPretransitive (ColorAut X)ᵐᵒᵖ X.V := hreg.2
  have hsub := (MulAction.pretransitive_iff_subsingleton_quotient (ColorAut X)ᵐᵒᵖ X.V).mp hpre
  exact ⟨⟨fun _ ↦ 0, fun _ ↦ ⟦hne.some⟧, fun q ↦ hsub.elim _ q, fun j ↦ Subsingleton.elim _ j⟩⟩

theorem isRegular_iff_isKOrbit_one_of_connected (hconn : X.toDartGraph.Connected) :
    IsRegularGraph X ↔ IsKOrbit X 1 := by
  refine ⟨IsRegularGraph.isKOrbit_one, fun ⟨e⟩ ↦ ⟨hconn, ?_⟩⟩
  rw [MulAction.pretransitive_iff_subsingleton_quotient]; exact e.subsingleton

/-- In a regular graph, for each base flag `v₀` and color `i`, there exists a unique
automorphism `ρ_i` sending `v₀` to `X.adj v₀ i`. -/
theorem IsRegularGraph.existsUnique_rho (hreg : IsRegularGraph X) (v₀ : X.V) (i : Fin n) :
    ∃! ρ : ColorAut X, ρ.actV v₀ = X.adj v₀ i := by
  have hpre : MulAction.IsPretransitive (ColorAut X)ᵐᵒᵖ X.V := hreg.2
  obtain ⟨φ, hφ⟩ := MulAction.exists_smul_eq (ColorAut X)ᵐᵒᵖ v₀ (X.adj v₀ i)
  exact ⟨φ.unop, hφ, fun ψ hψ ↦ ColorAut.eq_of_actV_eq hreg.1 (hψ.trans hφ.symm)⟩

/-- Distinguished generating automorphism `ρ_i` of a regular graph at base flag `v₀`. -/
noncomputable def IsRegularGraph.rho (hreg : IsRegularGraph X) (v₀ : X.V) (i : Fin n) :
    ColorAut X :=
  (hreg.existsUnique_rho v₀ i).choose
@[simp, grind =] theorem IsRegularGraph.rho_actV (hreg : IsRegularGraph X) (v₀ : X.V) (i : Fin n) :
    (hreg.rho v₀ i).actV v₀ = X.adj v₀ i := (hreg.existsUnique_rho v₀ i).choose_spec.1
theorem IsRegularGraph.rho_eq (hreg : IsRegularGraph X) (v₀ : X.V) (i : Fin n) {φ : ColorAut X}
    (hφ : φ.actV v₀ = X.adj v₀ i) : φ = hreg.rho v₀ i :=
  (hreg.existsUnique_rho v₀ i).choose_spec.2 φ hφ
@[simp, grind =] theorem IsRegularGraph.rho_sq (hreg : IsRegularGraph X) (v₀ : X.V) (i : Fin n) :
    hreg.rho v₀ i * hreg.rho v₀ i = 1 := by
  refine ColorAut.free_of_connected hreg.1 (v₀ := v₀) ?_
  rw [ColorAut.actV_mul, hreg.rho_actV, ColorAut.actV_adj, hreg.rho_actV, X.adj_adj]

/-- The distinguished involutions `{ρ_i | i : Fin n}` generate `ColorAut X`. -/
theorem IsRegularGraph.closure_range_rho (hreg : IsRegularGraph X) (v₀ : X.V) :
    Subgroup.closure (Set.range (hreg.rho v₀)) = ⊤ := by
  rw [eq_top_iff]; intro φ _
  have hpath : ∀ {u : X.V}, X.toDartGraph.Path v₀ u →
      ∀ ψ : ColorAut X, ψ.actV v₀ = u → ψ ∈ Subgroup.closure (Set.range (hreg.rho v₀)) := by
    intro u p
    induction p with
    | nil => intro ψ hψ; rw [ColorAut.free_of_connected hreg.1 hψ]; exact Subgroup.one_mem _
    | @cons v w _p d hsrc htgt ih =>
      intro ψ hψ
      have hpre : MulAction.IsPretransitive (ColorAut X)ᵐᵒᵖ X.V := hreg.2
      obtain ⟨τ, hτ⟩ := MulAction.exists_smul_eq (ColorAut X)ᵐᵒᵖ v₀ v
      change τ.unop.actV v₀ = v at hτ
      have hτ_mem := ih τ.unop hτ
      have hprod : (hreg.rho v₀ (X.color d) * τ.unop).actV v₀ = ψ.actV v₀ := by
        rw [ColorAut.actV_mul, hreg.rho_actV, ColorAut.actV_adj, hτ, ← hsrc, X.adj_src_color,
          htgt, hψ]
      rw [ColorAut.eq_of_actV_eq hreg.1 hprod.symm]
      exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨X.color d, rfl⟩) hτ_mem
  obtain ⟨p⟩ := hreg.1.2 v₀ (φ.actV v₀)
  exact hpath p φ rfl

theorem IsRegularGraph.dual (hreg : IsRegularGraph X) : IsRegularGraph X.dual := by
  refine ⟨hreg.1, ⟨fun (u v : X.V) ↦ ?_⟩⟩
  have hpre : MulAction.IsPretransitive (ColorAut X)ᵐᵒᵖ X.V := hreg.2
  obtain ⟨φ, hφ⟩ := MulAction.exists_smul_eq (ColorAut X)ᵐᵒᵖ u v
  exact ⟨MulOpposite.op (X.dualAutMulEquiv φ.unop), hφ⟩

end
end

/-! ### 8. Concrete benchmark witnesses: `uniqueOneManiplex` and `polygonManiplex` -/

section

/-- The unique `1`-maniplex on two flags (`Bool`). -/
@[expose] def uniqueOneManiplex : EdgeColoredGraph.{0, 0} 1 :=
  EdgeColoredGraph.ofAdj (fun (v : Bool) (_ : Fin 1) ↦ !v) fun v _ ↦ Bool.not_not v

@[simp, grind =] theorem uniqueOneManiplex_adj (v : uniqueOneManiplex.V) (i : Fin 1) :
    uniqueOneManiplex.adj v i = (!(v : Bool) : Bool) := EdgeColoredGraph.ofAdj_adj _ _ v i

/-- `uniqueOneManiplex` is a `1`-maniplex. -/
theorem isManiplex_uniqueOneManiplex : IsManiplex uniqueOneManiplex := by
  refine { comm_nonadj := fun i j hij ↦ ?_, connected := ?_, adj_ne_self := ?_, adj_ne_adj := ?_ }
  · have hij' : i = j := Subsingleton.elim i j; subst hij'; simp at hij
  · refine DartGraph.connected_of_forall_path (false : uniqueOneManiplex.V) fun v ↦ ?_
    dsimp only [uniqueOneManiplex, EdgeColoredGraph.ofAdj] at v
    cases v
    · exact ⟨.nil⟩
    · have hp : uniqueOneManiplex.toDartGraph.Path (false : uniqueOneManiplex.V)
          (uniqueOneManiplex.adj (false : uniqueOneManiplex.V) 0) :=
        DartGraph.Path.cons .nil (uniqueOneManiplex.dartAt (false : uniqueOneManiplex.V) 0)
          (uniqueOneManiplex.src_dartAt _ 0) rfl
      exact ⟨hp.cast rfl (uniqueOneManiplex_adj (false : uniqueOneManiplex.V) 0)⟩
  · intro i v; rw [uniqueOneManiplex_adj]; exact Bool.not_ne_self (v : Bool)
  · intro i j hij; exact False.elim (hij (Subsingleton.elim i j))

/-- `uniqueOneManiplex` is regular. -/
theorem isRegular_uniqueOneManiplex : IsRegularGraph uniqueOneManiplex := by
  refine ⟨isManiplex_uniqueOneManiplex.connected, ⟨fun u v ↦ ?_⟩⟩
  by_cases huv : u = v
  · subst huv; exact ⟨1, rfl⟩
  · let e : Equiv.Perm uniqueOneManiplex.V := ⟨not, not, Bool.not_not, Bool.not_not⟩
    let φ : ColorAut uniqueOneManiplex := ColorAut.ofEquivV e fun w i ↦ by
      rw [uniqueOneManiplex_adj, uniqueOneManiplex_adj]; rfl
    refine ⟨MulOpposite.op φ, ?_⟩
    rw [ColorAut.op_smul_eq_actV, ColorAut.ofEquivV_actV]; change not u = v
    cases hu : (u : Bool) <;> cases hv : (v : Bool) <;> simp_all

/-- The `2`-edge-colored polygon graph on `ZMod k × Bool`: finite `2k`-flag polygon for
`2 ≤ k`, and the infinite apeirogon `{∞}` on `ℤ × Bool` for `k = 0`. -/
@[expose] def polygonManiplex (k : ℕ) : EdgeColoredGraph.{0, 0} 2 :=
  EdgeColoredGraph.ofAdj
    (fun (v : ZMod k × Bool) (i : Fin 2) ↦ match i with
      | 0 => (v.1, !v.2)
      | 1 => (if v.2 then v.1 + 1 else v.1 - 1, !v.2))
    fun ⟨_, b⟩ i ↦ by fin_cases i <;> cases b <;> simp

private theorem polygonManiplex_adj_eq (k : ℕ) (v : (polygonManiplex k).V) (i : Fin 2) :
    (polygonManiplex k).adj v i = match i with
      | 0 => (((v : ZMod k × Bool).1, !(v : ZMod k × Bool).2) : (polygonManiplex k).V)
      | 1 => ((if (v : ZMod k × Bool).2 then (v : ZMod k × Bool).1 + 1
          else (v : ZMod k × Bool).1 - 1, !(v : ZMod k × Bool).2) : (polygonManiplex k).V) :=
  EdgeColoredGraph.ofAdj_adj _ _ v i

@[simp, grind =] theorem polygonManiplex_adj_zero (k : ℕ) (v : (polygonManiplex k).V) :
    (polygonManiplex k).adj v 0 =
      (((v : ZMod k × Bool).1, !(v : ZMod k × Bool).2) : ZMod k × Bool) :=
  EdgeColoredGraph.ofAdj_adj _ _ v 0
@[simp, grind =] theorem polygonManiplex_adj_one (k : ℕ) (v : (polygonManiplex k).V) :
    (polygonManiplex k).adj v 1 =
      ((if (v : ZMod k × Bool).2 then (v : ZMod k × Bool).1 + 1 else (v : ZMod k × Bool).1 - 1,
        !(v : ZMod k × Bool).2) : ZMod k × Bool) :=
  EdgeColoredGraph.ofAdj_adj _ _ v 1

/-- Every `polygonManiplex k` is a `2`-premaniplex. -/
theorem isPremaniplex_polygonManiplex (k : ℕ) : IsPremaniplex (polygonManiplex k) where
  comm_nonadj i j hij := by
    fin_cases i <;> fin_cases j <;> simp [Nat.dist_zero_left, Nat.dist_zero_right] at hij

private theorem polygonManiplex_connected (k : ℕ) : (polygonManiplex k).toDartGraph.Connected := by
  let pt (x : ZMod k) (b : Bool) : (polygonManiplex k).V := (x, b)
  refine DartGraph.connected_of_forall_path (pt 0 false) fun v ↦ ?_
  have step0 : ∀ a : ZMod k,
      Nonempty ((polygonManiplex k).toDartGraph.Path (pt a false) (pt a true)) := fun a ↦
    ⟨DartGraph.Path.cons .nil ((polygonManiplex k).dartAt (pt a false) 0)
      ((polygonManiplex k).src_dartAt _ 0)
      (by rw [EdgeColoredGraph.tgt_dartAt, polygonManiplex_adj_zero]; rfl)⟩
  have step1 : ∀ a : ZMod k,
      Nonempty ((polygonManiplex k).toDartGraph.Path (pt a false) (pt (a + 1) false)) :=
    fun a ↦ by
      obtain ⟨p0⟩ := step0 a
      exact ⟨p0.cons ((polygonManiplex k).dartAt (pt a true) 1)
        ((polygonManiplex k).src_dartAt _ 1)
        (by rw [EdgeColoredGraph.tgt_dartAt, polygonManiplex_adj_one]; rfl)⟩
  have stepm1 : ∀ a : ZMod k,
      Nonempty ((polygonManiplex k).toDartGraph.Path (pt a false) (pt (a - 1) false)) :=
    fun a ↦ by
      have p1 : (polygonManiplex k).toDartGraph.Path (pt a false) (pt (a - 1) true) :=
        DartGraph.Path.cons .nil ((polygonManiplex k).dartAt (pt a false) 1)
          ((polygonManiplex k).src_dartAt _ 1)
          (by rw [EdgeColoredGraph.tgt_dartAt, polygonManiplex_adj_one]; rfl)
      exact ⟨p1.cons ((polygonManiplex k).dartAt (pt (a - 1) true) 0)
        ((polygonManiplex k).src_dartAt _ 0)
        (by rw [EdgeColoredGraph.tgt_dartAt, polygonManiplex_adj_zero]; rfl)⟩
  have hpos : ∀ m : ℕ,
      Nonempty ((polygonManiplex k).toDartGraph.Path (pt 0 false) (pt (m : ZMod k) false)) := by
    intro m; induction m with
    | zero =>
      exact ⟨DartGraph.Path.cast rfl (congrArg (fun a ↦ pt a false) Nat.cast_zero.symm)
        (.nil : (polygonManiplex k).toDartGraph.Path (pt 0 false) (pt 0 false))⟩
    | succ m ih =>
      obtain ⟨p⟩ := ih; obtain ⟨q⟩ := step1 (m : ZMod k)
      exact ⟨(p.append q).cast rfl (congrArg (fun a ↦ pt a false) (by simp))⟩
  have hneg : ∀ m : ℕ, Nonempty
      ((polygonManiplex k).toDartGraph.Path (pt 0 false) (pt (-(m : ZMod k)) false)) := by
    intro m; induction m with
    | zero =>
      exact ⟨DartGraph.Path.cast rfl (congrArg (fun a ↦ pt a false) (by simp))
        (.nil : (polygonManiplex k).toDartGraph.Path (pt 0 false) (pt 0 false))⟩
    | succ m ih =>
      obtain ⟨p⟩ := ih; obtain ⟨q⟩ := stepm1 (-(m : ZMod k))
      exact ⟨(p.append q).cast rfl (congrArg (fun a ↦ pt a false) (by simp [Nat.cast_add]; ring))⟩
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective (v : ZMod k × Bool).1
  have hf :
      Nonempty ((polygonManiplex k).toDartGraph.Path (pt 0 false) (pt (z : ZMod k) false)) := by
    cases z with
    | ofNat m => simpa using hpos m
    | negSucc m => simpa [Int.negSucc_eq] using hneg (m + 1)
  obtain ⟨pf⟩ := hf
  cases hb : (v : ZMod k × Bool).2
  · exact ⟨pf.cast rfl (Prod.ext hz hb.symm)⟩
  · obtain ⟨q⟩ := step0 (z : ZMod k); exact ⟨(pf.append q).cast rfl (Prod.ext hz hb.symm)⟩

/-- `polygonManiplex k` is a `2`-maniplex iff `k = 0` (infinite apeirogon) or `2 ≤ k`
(finite `2k`-flag polygon). -/
theorem isManiplex_polygonManiplex {k : ℕ} (hk : k = 0 ∨ 2 ≤ k) :
    IsManiplex (polygonManiplex k) := by
  have hne1 : k ≠ 1 := by omega
  have h10 : (1 : ZMod k) ≠ 0 := by rwa [ne_eq, ZMod.one_eq_zero_iff]
  refine { toIsPremaniplex := isPremaniplex_polygonManiplex k
           connected := polygonManiplex_connected k, adj_ne_self := ?_, adj_ne_adj := ?_ }
  · intro i v; rw [polygonManiplex_adj_eq]
    fin_cases i <;> exact fun h ↦ Bool.not_ne_self _ (congrArg Prod.snd h)
  · intro i j hij v; rw [polygonManiplex_adj_eq, polygonManiplex_adj_eq]
    fin_cases i <;> fin_cases j <;> dsimp only
    · exact False.elim (hij rfl)
    · intro heq; have hx := congrArg Prod.fst heq
      cases hb : (v : ZMod k × Bool).2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hx
      · exact h10 (by simpa [sub_sub_cancel] using sub_eq_zero.mpr hx)
      · exact h10 (by simpa [add_sub_cancel_left] using sub_eq_zero.mpr hx.symm)
    · intro heq; have hx := congrArg Prod.fst heq
      cases hb : (v : ZMod k × Bool).2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hx
      · exact h10 (by simpa [sub_sub_cancel] using sub_eq_zero.mpr hx.symm)
      · exact h10 (by simpa [add_sub_cancel_left] using sub_eq_zero.mpr hx)
    · exact False.elim (hij rfl)

/-- For `k = 1`, `polygonManiplex 1` fails the no-parallel-edges condition and is not a
maniplex. -/
theorem not_isManiplex_polygonManiplex_one : ¬ IsManiplex (polygonManiplex 1) := by
  intro h; let v₀ : (polygonManiplex 1).V := ((0 : ZMod 1), false)
  have heq : (polygonManiplex 1).adj v₀ 0 = (polygonManiplex 1).adj v₀ 1 := by
    rw [polygonManiplex_adj_zero, polygonManiplex_adj_one]
    exact Prod.ext (Subsingleton.elim _ _) rfl
  exact h.adj_ne_adj (by decide : (0 : Fin 2) ≠ 1) v₀ heq

/-- Every `polygonManiplex k` is regular. -/
theorem isRegular_polygonManiplex (k : ℕ) : IsRegularGraph (polygonManiplex k) := by
  refine ⟨polygonManiplex_connected k, ⟨fun v₁ v₂ ↦ ?_⟩⟩
  let pt (x : ZMod k) (b : Bool) : (polygonManiplex k).V := (x, b)
  have hpt : ∀ v : (polygonManiplex k).V, ∃ x b, v = pt x b := fun v ↦ ⟨Prod.fst v, Prod.snd v, rfl⟩
  have hadj0 : ∀ x b, (polygonManiplex k).adj (pt x b) 0 = pt x (!b) :=
    fun x b ↦ polygonManiplex_adj_zero k (pt x b)
  have hadj1 : ∀ x b,
      (polygonManiplex k).adj (pt x b) 1 = pt (if b then x + 1 else x - 1) (!b) :=
    fun x b ↦ polygonManiplex_adj_one k (pt x b)
  let rotEquiv (c : ZMod k) : Equiv.Perm (polygonManiplex k).V :=
    ⟨fun v ↦ pt (Prod.fst v + c) (Prod.snd v), fun v ↦ pt (Prod.fst v - c) (Prod.snd v),
      fun _ ↦ Prod.ext (add_sub_cancel_right _ _) rfl,
      fun _ ↦ Prod.ext (sub_add_cancel _ _) rfl⟩
  have hrot : ∀ c x b, rotEquiv c (pt x b) = pt (x + c) b := fun _ _ _ ↦ rfl
  let rot (c : ZMod k) : ColorAut (polygonManiplex k) :=
    ColorAut.ofEquivV (rotEquiv c) fun v i ↦ by
      obtain ⟨x, b, rfl⟩ := hpt v
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hi with rfl | rfl
      · rw [hadj0, hrot, hrot, hadj0]
      · rw [hadj1, hrot, hrot, hadj1]
        cases b <;> (simp [pt, add_comm, sub_eq_add_neg, add_assoc]; rfl)
  let flipEquiv : Equiv.Perm (polygonManiplex k).V :=
    ⟨fun v ↦ pt (-Prod.fst v) (!Prod.snd v), fun v ↦ pt (-Prod.fst v) (!Prod.snd v),
      fun _ ↦ Prod.ext (neg_neg _) (Bool.not_not _), fun _ ↦ Prod.ext (neg_neg _) (Bool.not_not _)⟩
  have hflip : ∀ x b, flipEquiv (pt x b) = pt (-x) (!b) := fun _ _ ↦ rfl
  let flip : ColorAut (polygonManiplex k) :=
    ColorAut.ofEquivV flipEquiv fun v i ↦ by
      obtain ⟨x, b, rfl⟩ := hpt v
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hi with rfl | rfl
      · rw [hadj0, hflip, hflip, hadj0]
      · rw [hadj1, hflip, hflip, hadj1]; cases b <;> (simp [pt, sub_eq_add_neg, add_comm]; rfl)
  have hfrom0 : ∀ v : (polygonManiplex k).V,
      ∃ φ : ColorAut (polygonManiplex k), φ.actV (pt 0 false) = v := by
    intro v; obtain ⟨x, b, rfl⟩ := hpt v
    cases b
    · exact ⟨rot x, by rw [ColorAut.ofEquivV_actV, hrot, zero_add]⟩
    · refine ⟨flip * rot x, ?_⟩
      rw [ColorAut.actV_mul, ColorAut.ofEquivV_actV, ColorAut.ofEquivV_actV, hflip, hrot]
      simp [pt]; rfl
  obtain ⟨φ₁, hφ₁⟩ := hfrom0 v₁; obtain ⟨φ₂, hφ₂⟩ := hfrom0 v₂
  refine ⟨MulOpposite.op (φ₁⁻¹ * φ₂), ?_⟩
  rw [ColorAut.op_smul_eq_actV, ColorAut.actV_mul, ← hφ₁, ColorAut.actV_cancel_inv, hφ₂]

end

end PaperLib.Maniplex
