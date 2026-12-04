module

public import PaperLib.AlgebraicTopology.SimplicialComplex.EdgePathGroup.Basic
public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Neighborhood

import PaperLib.AlgebraicTopology.SimplicialComplex.EdgePathGroup.Realization
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Set.Image
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.UnitInterval
import TauCeti.AlgebraicTopology.SimplicialComplex.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Maps
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Subcomplex
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Basic
import TauCeti.Topology.Homotopy.HomotopyEquiv

/-!
# Open Simplicial Neighborhood, Barycentric Subdivision, and Edge-Path Bridge

This module bridges combinatorial edge-path theory (`AbstractSimplicialComplex.EdgePath`,
`AbstractSimplicialComplex.EdgePathClass`, and `AbstractSimplicialComplex.EdgePathGroup`) with
barycentric subdivision maps (`barycentricSubdivisionMap`) and the open simplicial neighborhood
deformation retraction (`openSimplicialNeighborhood`, `openSimplicialNeighborhoodRetraction`,
`openSimplicialNeighborhoodDeformation`).

## Main declarations

* `PaperLib.AlgebraicTopology.SubdivEdgePathDGInterop.simplicialMapEdgePath`,
  `PaperLib.AlgebraicTopology.SubdivEdgePathDGInterop.simplicialMapEdgePathClass`,
  `PaperLib.AlgebraicTopology.SubdivEdgePathDGInterop.simplicialMapEdgePathGroup`:
  functoriality of edge paths, homotopy classes, and edge-path groups under simplicial maps.
* `PaperLib.AlgebraicTopology.SubdivEdgePathDGInterop.subcomplexEdgePath`,
  `PaperLib.AlgebraicTopology.SubdivEdgePathDGInterop.subcomplexEdgePathClass`,
  `PaperLib.AlgebraicTopology.SubdivEdgePathDGInterop.subcomplexEdgePathGroup`:
  functoriality along subcomplex inclusions `L ≤ K`.
* `PaperLib.AlgebraicTopology.SubdivEdgePathDGInterop.subdivisionMapEdgePath` and
  `PaperLib.AlgebraicTopology.SubdivEdgePathDGInterop.subdivisionMap_preservesEdgePath`:
  functoriality of edge paths in the barycentric subdivision under `barycentricSubdivisionMap`.
* `PaperLib.AlgebraicTopology.SubdivEdgePathDGInterop.edgePathToBarycentricSubdivision` and
  `PaperLib.AlgebraicTopology.SubdivEdgePathDGInterop.edgePathGroupToBarycentricSubdivision`:
  canonical 2-step subdivision sending an edge `(u, v)` to `{u} — {u, v} — {v}`, preserving
  combinatorial homotopy and descending to a group homomorphism.
* `PaperLib.AlgebraicTopology.SubdivEdgePathDGInterop.openSimplicialNbhd_retraction_idempotent`,
  `PaperLib.AlgebraicTopology.SubdivEdgePathDGInterop.openSimplicialNbhdHomotopyEquiv`,
  `PaperLib.AlgebraicTopology.SubdivEdgePathDGInterop.openSimplicialNbhdZerothHomotopyEquiv`,
  `PaperLib.AlgebraicTopology.SubdivEdgePathDGInterop.openSimplicialNbhd_pathConnectedSpace_iff`:
  idempotence, homotopy equivalence, and path-component invariance for open simplicial
  neighborhoods.
* Edge-path connectedness: `pathConnectedSpace_openSimplicialNbhd_of_edgePath` implies path
  connectedness of both the polyhedron of a subcomplex `L ≤ K` and its open simplicial
  neighborhood in `K.Realization`.
-/

public section

open Set Topology TauCeti.SetLike

namespace PaperLib.AlgebraicTopology.SubdivEdgePathDGInterop

open AbstractSimplicialComplex PreAbstractSimplicialComplex

private def edgePathCast {ι : Type*} {S : AbstractSimplicialComplex ι}
    {a a' b b' : ι} (ha : a = a') (hb : b = b') (p : S.EdgePath a b) : S.EdgePath a' b' :=
  ha ▸ hb ▸ p

private theorem edgePathCast_heq {ι : Type*} {S : AbstractSimplicialComplex ι}
    {a a' b b' : ι} (ha : a = a') (hb : b = b') (p : S.EdgePath a b) :
    HEq (edgePathCast ha hb p) p := by subst ha hb; rfl

private theorem edgePathCast_nil {ι : Type*} {S : AbstractSimplicialComplex ι}
    {a a' : ι} (ha : a = a') : edgePathCast ha ha (.nil : S.EdgePath a a) = .nil := by subst ha; rfl

private theorem edgePathCast_cons {ι : Type*} {S : AbstractSimplicialComplex ι}
    {a a' b b' c c' : ι} (ha : a = a') (hb : b = b') (hc : c = c')
    (h : S.IsEdge a b) (h' : S.IsEdge a' b') (p : S.EdgePath b c) :
    edgePathCast ha hc (.cons h p) = .cons h' (edgePathCast hb hc p) := by subst ha hb hc; rfl

private theorem edgePathCast_append {ι : Type*} {S : AbstractSimplicialComplex ι}
    {a a' b b' c c' : ι} (ha : a = a') (hb : b = b') (hc : c = c')
    (p : S.EdgePath a b) (q : S.EdgePath b c) :
    edgePathCast ha hc (p.append q) =
      (edgePathCast ha hb p).append (edgePathCast hb hc q) := by subst ha hb hc; rfl

private theorem edgePathCast_cons₂ {ι : Type*} {S : AbstractSimplicialComplex ι}
    {a a' m m' b b' : ι} (ha : a = a') (hm : m = m') (hb : b = b')
    (e₁ : S.IsEdge a m) (e₂ : S.IsEdge m b) (e₁' : S.IsEdge a' m') (e₂' : S.IsEdge m' b') :
    edgePathCast ha hb (.cons e₁ (.cons e₂ .nil)) = .cons e₁' (.cons e₂' .nil) := by
  subst ha hm hb; rfl

private theorem edgePathClass_mk_heq {ι : Type*} {S : AbstractSimplicialComplex ι}
    {u₁ u₂ v₁ v₂ : ι} (hu : u₁ = u₂) (hv : v₁ = v₂)
    {p₁ : S.EdgePath u₁ v₁} {p₂ : S.EdgePath u₂ v₂} (hp : HEq p₁ p₂) :
    HEq (EdgePathClass.mk p₁) (EdgePathClass.mk p₂) := by subst hu hv; cases hp; rfl

/-- Reindex an edge-path group along a vertex equality as a multiplicative equivalence. -/
def edgePathGroupCast {ι : Type*} {K : AbstractSimplicialComplex ι} {u v : ι} (h : u = v) :
    K.EdgePathGroup u ≃* K.EdgePathGroup v where
  toFun x := x.cast h h
  invFun y := y.cast h.symm h.symm
  left_inv x := by subst h; simp [EdgePathClass.cast_rfl]
  right_inv y := by subst h; simp [EdgePathClass.cast_rfl]
  map_mul' x y := by subst h; simp [EdgePathClass.cast_rfl, EdgePathGroup.mul_def]

@[simp] theorem edgePathGroupCast_apply {ι : Type*} {K : AbstractSimplicialComplex ι} {u v : ι}
    (h : u = v) (x : K.EdgePathGroup u) : edgePathGroupCast h x = x.cast h h := by rfl

/-! ### Section 1: Simplicial-map and subcomplex-inclusion functoriality -/

section SimplicialMapFunctoriality

variable {α : Type*} {β : Type*} {γ : Type*}
variable {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
  {M : AbstractSimplicialComplex γ}

section SingleMap

variable [DecidableEq β]
  (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)

/-- A simplicial map carries edges in `K` to edges in `L`. -/
theorem simplicialMap_preservesIsEdge {u v : α} (h : K.IsEdge u v) : L.IsEdge (f u) (f v) := by
  obtain ⟨σ, hσ, hu, hv⟩ := K.isEdge_iff.mp h
  exact L.isEdge_iff.mpr
    ⟨σ.image f, f.map_face hσ, Finset.mem_image_of_mem f hu, Finset.mem_image_of_mem f hv⟩

/-- A simplicial map carries `2`-simplices in `K` to `2`-simplices in `L`. -/
theorem simplicialMap_preservesIsTriangle {u v w : α} (h : K.IsTriangle u v w) :
    L.IsTriangle (f u) (f v) (f w) := by
  obtain ⟨σ, hσ, hu, hv, hw⟩ := K.isTriangle_iff.mp h
  exact L.isTriangle_iff.mpr ⟨σ.image f, f.map_face hσ, Finset.mem_image_of_mem f hu,
    Finset.mem_image_of_mem f hv, Finset.mem_image_of_mem f hw⟩

/-- Push forward a combinatorial edge path along a simplicial map. -/
def simplicialMapEdgePath : ∀ {u v : α}, K.EdgePath u v → L.EdgePath (f u) (f v)
  | _, _, .nil => .nil
  | _, _, .cons h p => .cons (simplicialMap_preservesIsEdge f h) (simplicialMapEdgePath p)

theorem simplicialMapEdgePath_def :
    @simplicialMapEdgePath α β K L _ f = fun {_ _} p ↦ match p with
      | .nil => .nil
      | .cons h q => .cons (simplicialMap_preservesIsEdge f h) (simplicialMapEdgePath f q) := by
  funext _ _ p; cases p <;> rfl

@[simp] theorem simplicialMapEdgePath_nil (u : α) :
    simplicialMapEdgePath f (.nil : K.EdgePath u u) = .nil := by rfl

@[simp] theorem simplicialMapEdgePath_cons {u v w : α} (h : K.IsEdge u v)
    (p : K.EdgePath v w) : simplicialMapEdgePath f (.cons h p) =
      .cons (simplicialMap_preservesIsEdge f h) (simplicialMapEdgePath f p) := by rfl

@[simp] theorem simplicialMapEdgePath_single {u v : α} (h : K.IsEdge u v) :
    simplicialMapEdgePath f (EdgePath.single h) =
      EdgePath.single (simplicialMap_preservesIsEdge f h) := by
  rw [EdgePath.single_def, EdgePath.single_def]; rfl

@[simp] theorem simplicialMapEdgePath_append {u v w : α}
    (p : K.EdgePath u v) (q : K.EdgePath v w) : simplicialMapEdgePath f (p.append q) =
      (simplicialMapEdgePath f p).append (simplicialMapEdgePath f q) := by
  induction p with | nil => simp | cons h p ih => simp [ih]

@[simp] theorem simplicialMapEdgePath_reverse {u v : α} (p : K.EdgePath u v) :
    simplicialMapEdgePath f p.reverse = (simplicialMapEdgePath f p).reverse := by
  induction p with | nil => simp | cons h p ih => simp [ih]

/-- Pushing forward along a simplicial map preserves elementary edge-path steps. -/
theorem simplicialMapEdgePath_step {u v : α} {p q : K.EdgePath u v} (h : K.EdgePathStep p q) :
    L.EdgePathStep (simplicialMapEdgePath f p) (simplicialMapEdgePath f q) := by
  cases h with
  | loop_del p ha q =>
    simpa only [simplicialMapEdgePath_append, simplicialMapEdgePath_cons] using
      EdgePathStep.loop_del _ (simplicialMap_preservesIsEdge f ha) _
  | loop_ins p ha q =>
    simpa only [simplicialMapEdgePath_append, simplicialMapEdgePath_cons] using
      EdgePathStep.loop_ins _ (simplicialMap_preservesIsEdge f ha) _
  | triangle_contract p hab hbc hac ht q =>
    simpa only [simplicialMapEdgePath_append, simplicialMapEdgePath_cons] using
      EdgePathStep.triangle_contract _ (simplicialMap_preservesIsEdge f hab)
        (simplicialMap_preservesIsEdge f hbc) (simplicialMap_preservesIsEdge f hac)
        (simplicialMap_preservesIsTriangle f ht) _
  | triangle_expand p hab hbc hac ht q =>
    simpa only [simplicialMapEdgePath_append, simplicialMapEdgePath_cons] using
      EdgePathStep.triangle_expand _ (simplicialMap_preservesIsEdge f hab)
        (simplicialMap_preservesIsEdge f hbc) (simplicialMap_preservesIsEdge f hac)
        (simplicialMap_preservesIsTriangle f ht) _

/-- Pushing forward along a simplicial map preserves combinatorial homotopy of edge paths. -/
theorem simplicialMapEdgePath_homotopic {u v : α} {p q : K.EdgePath u v}
    (h : K.EdgePathHomotopic p q) :
    L.EdgePathHomotopic (simplicialMapEdgePath f p) (simplicialMapEdgePath f q) := by
  rw [K.edgePathHomotopic_iff] at h; rw [L.edgePathHomotopic_iff]
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact ih.trans (Relation.ReflTransGen.single (simplicialMapEdgePath_step f hs))

/-- Push forward homotopy classes of edge paths along a simplicial map. -/
def simplicialMapEdgePathClass {u v : α} :
    K.EdgePathClass u v → L.EdgePathClass (f u) (f v) :=
  EdgePathClass.lift (fun p ↦ EdgePathClass.mk (simplicialMapEdgePath f p))
    fun _ _ h ↦ EdgePathClass.sound (simplicialMapEdgePath_homotopic f h)

@[simp] theorem simplicialMapEdgePathClass_mk {u v : α} (p : K.EdgePath u v) :
    simplicialMapEdgePathClass f (EdgePathClass.mk p) =
      EdgePathClass.mk (simplicialMapEdgePath f p) := EdgePathClass.lift_mk _ _ p

@[simp] theorem simplicialMapEdgePathClass_id (u : α) :
    simplicialMapEdgePathClass f (EdgePathClass.id u) = EdgePathClass.id (f u) := by
  simp [EdgePathClass.id_def]

@[simp] theorem simplicialMapEdgePathClass_ofEdge {u v : α} (h : K.IsEdge u v) :
    simplicialMapEdgePathClass f (EdgePathClass.ofEdge h) =
      EdgePathClass.ofEdge (simplicialMap_preservesIsEdge f h) := by
  simp [EdgePathClass.ofEdge_def]

@[simp] theorem simplicialMapEdgePathClass_comp {u v w : α}
    (x : K.EdgePathClass u v) (y : K.EdgePathClass v w) : simplicialMapEdgePathClass f (x.comp y) =
      (simplicialMapEdgePathClass f x).comp (simplicialMapEdgePathClass f y) := by
  induction x, y using EdgePathClass.ind₂ with | hmk p q => simp

@[simp] theorem simplicialMapEdgePathClass_inv {u v : α} (x : K.EdgePathClass u v) :
    simplicialMapEdgePathClass f x.inv = (simplicialMapEdgePathClass f x).inv := by
  induction x using EdgePathClass.ind with | hmk p => simp

/-- Group homomorphism on edge-path groups induced by a simplicial map. -/
def simplicialMapEdgePathGroup (v₀ : α) : K.EdgePathGroup v₀ →* L.EdgePathGroup (f v₀) where
  toFun := simplicialMapEdgePathClass f
  map_one' := simplicialMapEdgePathClass_id f v₀
  map_mul' := simplicialMapEdgePathClass_comp f

@[simp] theorem simplicialMapEdgePathGroup_apply (v₀ : α) (x : K.EdgePathGroup v₀) :
    simplicialMapEdgePathGroup f v₀ x = simplicialMapEdgePathClass f x := by rfl

theorem simplicialMapEdgePathGroup_mk {v₀ : α} (p : K.EdgePath v₀ v₀) :
    simplicialMapEdgePathGroup f v₀ (EdgePathGroup.mk p) =
      EdgePathGroup.mk (simplicialMapEdgePath f p) := by simp [EdgePathGroup.mk_def]

end SingleMap

/-- Pushing forward along the identity simplicial map is heterogeneously equal to the identity. -/
theorem simplicialMapEdgePath_id_heq [DecidableEq α] {u v : α} (p : K.EdgePath u v) :
    HEq (simplicialMapEdgePath (SimplicialMap.id K.toPreAbstractSimplicialComplex) p) p := by
  let idf := SimplicialMap.id K.toPreAbstractSimplicialComplex
  suffices h : ∀ {a b : α} (q : K.EdgePath a b),
      edgePathCast (SimplicialMap.id_apply (K := K.toPreAbstractSimplicialComplex) a)
        (SimplicialMap.id_apply (K := K.toPreAbstractSimplicialComplex) b)
        (simplicialMapEdgePath idf q) = q from
    (edgePathCast_heq _ _ _).symm.trans (heq_of_eq (h p))
  intro a b q; induction q with
  | nil => exact edgePathCast_nil _
  | cons h q ih =>
    rw [simplicialMapEdgePath_cons]
    exact (edgePathCast_cons _ _ _ _ h _).trans (congrArg (EdgePath.cons h) ih)

/-- Pushing forward along a composite simplicial map agrees heterogeneously with iterated
pushforward. -/
theorem simplicialMapEdgePath_comp_heq [DecidableEq β] [DecidableEq γ]
    (g : SimplicialMap L.toPreAbstractSimplicialComplex M.toPreAbstractSimplicialComplex)
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {u v : α} (p : K.EdgePath u v) :
    HEq (simplicialMapEdgePath (g.comp f) p)
      (simplicialMapEdgePath g (simplicialMapEdgePath f p)) := by
  suffices h : ∀ {a b : α} (q : K.EdgePath a b),
      edgePathCast (SimplicialMap.comp_apply g f a) (SimplicialMap.comp_apply g f b)
        (simplicialMapEdgePath (g.comp f) q) =
        simplicialMapEdgePath g (simplicialMapEdgePath f q) from
    (edgePathCast_heq _ _ _).symm.trans (heq_of_eq (h p))
  intro a b q; induction q with
  | nil => exact edgePathCast_nil _
  | cons h q ih =>
    rw [simplicialMapEdgePath_cons, simplicialMapEdgePath_cons, simplicialMapEdgePath_cons]
    exact (edgePathCast_cons _ _ _ _ _ _).trans (congrArg (EdgePath.cons _) ih)

@[simp] theorem simplicialMapEdgePathClass_id_map [DecidableEq α] {u v : α}
    (x : K.EdgePathClass u v) :
    (simplicialMapEdgePathClass (SimplicialMap.id K.toPreAbstractSimplicialComplex) x).cast
      (SimplicialMap.id_apply u) (SimplicialMap.id_apply v) = x := by
  induction x using EdgePathClass.ind with | hmk p =>
    rw [EdgePathClass.cast_eq_iff_heq, simplicialMapEdgePathClass_mk]
    exact edgePathClass_mk_heq (SimplicialMap.id_apply _) (SimplicialMap.id_apply _)
      (simplicialMapEdgePath_id_heq p)

@[simp] theorem simplicialMapEdgePathClass_comp_map [DecidableEq β] [DecidableEq γ]
    (g : SimplicialMap L.toPreAbstractSimplicialComplex M.toPreAbstractSimplicialComplex)
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {u v : α} (x : K.EdgePathClass u v) :
    (simplicialMapEdgePathClass (g.comp f) x).cast
      (SimplicialMap.comp_apply g f u) (SimplicialMap.comp_apply g f v) =
      simplicialMapEdgePathClass g (simplicialMapEdgePathClass f x) := by
  induction x using EdgePathClass.ind with | hmk p =>
    rw [EdgePathClass.cast_eq_iff_heq, simplicialMapEdgePathClass_mk,
      simplicialMapEdgePathClass_mk, simplicialMapEdgePathClass_mk]
    exact edgePathClass_mk_heq (SimplicialMap.comp_apply g f _) (SimplicialMap.comp_apply g f _)
      (simplicialMapEdgePath_comp_heq g f p)

theorem simplicialMapEdgePathGroup_id [DecidableEq α] (v₀ : α) :
    (edgePathGroupCast
      (SimplicialMap.id_apply (K := K.toPreAbstractSimplicialComplex) v₀)).toMonoidHom.comp
      (simplicialMapEdgePathGroup (SimplicialMap.id K.toPreAbstractSimplicialComplex) v₀) =
      MonoidHom.id (K.EdgePathGroup v₀) := by ext x; simp

theorem simplicialMapEdgePathGroup_comp [DecidableEq β] [DecidableEq γ]
    (g : SimplicialMap L.toPreAbstractSimplicialComplex M.toPreAbstractSimplicialComplex)
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (v₀ : α) :
    (edgePathGroupCast (SimplicialMap.comp_apply g f v₀)).toMonoidHom.comp
      (simplicialMapEdgePathGroup (g.comp f) v₀) =
      (simplicialMapEdgePathGroup g (f v₀)).comp (simplicialMapEdgePathGroup f v₀) := by
  ext x; simp

end SimplicialMapFunctoriality

section SubcomplexFunctoriality

variable {ι : Type*} {K L M : AbstractSimplicialComplex ι}

/-- An edge in a subcomplex `L ≤ K` is an edge in `K`. -/
theorem subcomplex_isEdge (hLK : L ≤ K) {u v : ι} (h : L.IsEdge u v) : K.IsEdge u v := by
  obtain ⟨σ, hσ, hu, hv⟩ := L.isEdge_iff.mp h; exact K.isEdge_iff.mpr ⟨σ, hLK hσ, hu, hv⟩

/-- A `2`-simplex in a subcomplex `L ≤ K` is a `2`-simplex in `K`. -/
theorem subcomplex_isTriangle (hLK : L ≤ K) {u v w : ι} (h : L.IsTriangle u v w) :
    K.IsTriangle u v w := by
  obtain ⟨σ, hσ, hu, hv, hw⟩ := L.isTriangle_iff.mp h
  exact K.isTriangle_iff.mpr ⟨σ, hLK hσ, hu, hv, hw⟩

/-- Include a combinatorial edge path from a subcomplex `L ≤ K` into `K`. -/
def subcomplexEdgePath (hLK : L ≤ K) : ∀ {u v : ι}, L.EdgePath u v → K.EdgePath u v
  | _, _, .nil => .nil
  | _, _, .cons h p => .cons (subcomplex_isEdge hLK h) (subcomplexEdgePath hLK p)

theorem subcomplexEdgePath_def (hLK : L ≤ K) :
    @subcomplexEdgePath ι K L hLK = fun {_ _} p ↦ match p with
      | .nil => .nil
      | .cons h q => .cons (subcomplex_isEdge hLK h) (subcomplexEdgePath hLK q) := by
  funext _ _ p; cases p <;> rfl

@[simp] theorem subcomplexEdgePath_nil (hLK : L ≤ K) (u : ι) :
    subcomplexEdgePath hLK (.nil : L.EdgePath u u) = .nil := by rfl

@[simp] theorem subcomplexEdgePath_cons (hLK : L ≤ K) {u v w : ι} (h : L.IsEdge u v)
    (p : L.EdgePath v w) : subcomplexEdgePath hLK (.cons h p) =
      .cons (subcomplex_isEdge hLK h) (subcomplexEdgePath hLK p) := by rfl

@[simp] theorem subcomplexEdgePath_single (hLK : L ≤ K) {u v : ι} (h : L.IsEdge u v) :
    subcomplexEdgePath hLK (EdgePath.single h) = EdgePath.single (subcomplex_isEdge hLK h) := by
  rw [EdgePath.single_def, EdgePath.single_def]; rfl

@[simp] theorem subcomplexEdgePath_append (hLK : L ≤ K) {u v w : ι}
    (p : L.EdgePath u v) (q : L.EdgePath v w) : subcomplexEdgePath hLK (p.append q) =
      (subcomplexEdgePath hLK p).append (subcomplexEdgePath hLK q) := by
  induction p with | nil => simp | cons h p ih => simp [ih]

@[simp] theorem subcomplexEdgePath_reverse (hLK : L ≤ K) {u v : ι} (p : L.EdgePath u v) :
    subcomplexEdgePath hLK p.reverse = (subcomplexEdgePath hLK p).reverse := by
  induction p with | nil => simp | cons h p ih => simp [ih]

/-- Subcomplex inclusion preserves elementary edge-path moves. -/
theorem subcomplexEdgePath_step (hLK : L ≤ K) {u v : ι} {p q : L.EdgePath u v}
    (h : L.EdgePathStep p q) :
    K.EdgePathStep (subcomplexEdgePath hLK p) (subcomplexEdgePath hLK q) := by
  cases h with
  | loop_del p ha q =>
    simpa only [subcomplexEdgePath_append, subcomplexEdgePath_cons] using
      EdgePathStep.loop_del _ (subcomplex_isEdge hLK ha) _
  | loop_ins p ha q =>
    simpa only [subcomplexEdgePath_append, subcomplexEdgePath_cons] using
      EdgePathStep.loop_ins _ (subcomplex_isEdge hLK ha) _
  | triangle_contract p hab hbc hac ht q =>
    simpa only [subcomplexEdgePath_append, subcomplexEdgePath_cons] using
      EdgePathStep.triangle_contract _ (subcomplex_isEdge hLK hab) (subcomplex_isEdge hLK hbc)
        (subcomplex_isEdge hLK hac) (subcomplex_isTriangle hLK ht) _
  | triangle_expand p hab hbc hac ht q =>
    simpa only [subcomplexEdgePath_append, subcomplexEdgePath_cons] using
      EdgePathStep.triangle_expand _ (subcomplex_isEdge hLK hab) (subcomplex_isEdge hLK hbc)
        (subcomplex_isEdge hLK hac) (subcomplex_isTriangle hLK ht) _

/-- Subcomplex inclusion preserves combinatorial edge-path homotopy. -/
theorem subcomplexEdgePath_homotopic (hLK : L ≤ K) {u v : ι} {p q : L.EdgePath u v}
    (h : L.EdgePathHomotopic p q) :
    K.EdgePathHomotopic (subcomplexEdgePath hLK p) (subcomplexEdgePath hLK q) := by
  rw [L.edgePathHomotopic_iff] at h; rw [K.edgePathHomotopic_iff]
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact ih.trans (Relation.ReflTransGen.single (subcomplexEdgePath_step hLK hs))

/-- Map edge-path homotopy classes along a subcomplex inclusion `L ≤ K`. -/
def subcomplexEdgePathClass (hLK : L ≤ K) {u v : ι} :
    L.EdgePathClass u v → K.EdgePathClass u v :=
  EdgePathClass.lift (fun p ↦ EdgePathClass.mk (subcomplexEdgePath hLK p))
    fun _ _ h ↦ EdgePathClass.sound (subcomplexEdgePath_homotopic hLK h)

@[simp] theorem subcomplexEdgePathClass_mk (hLK : L ≤ K) {u v : ι} (p : L.EdgePath u v) :
    subcomplexEdgePathClass hLK (EdgePathClass.mk p) =
      EdgePathClass.mk (subcomplexEdgePath hLK p) := EdgePathClass.lift_mk _ _ p

@[simp] theorem subcomplexEdgePathClass_id (hLK : L ≤ K) (u : ι) :
    subcomplexEdgePathClass hLK (EdgePathClass.id u) = EdgePathClass.id u := by
  simp [EdgePathClass.id_def]

@[simp] theorem subcomplexEdgePathClass_ofEdge (hLK : L ≤ K) {u v : ι} (h : L.IsEdge u v) :
    subcomplexEdgePathClass hLK (EdgePathClass.ofEdge h) =
      EdgePathClass.ofEdge (subcomplex_isEdge hLK h) := by simp [EdgePathClass.ofEdge_def]

@[simp] theorem subcomplexEdgePathClass_comp (hLK : L ≤ K) {u v w : ι}
    (x : L.EdgePathClass u v) (y : L.EdgePathClass v w) : subcomplexEdgePathClass hLK (x.comp y) =
      (subcomplexEdgePathClass hLK x).comp (subcomplexEdgePathClass hLK y) := by
  induction x, y using EdgePathClass.ind₂ with | hmk p q => simp

@[simp] theorem subcomplexEdgePathClass_inv (hLK : L ≤ K) {u v : ι} (x : L.EdgePathClass u v) :
    subcomplexEdgePathClass hLK x.inv = (subcomplexEdgePathClass hLK x).inv := by
  induction x using EdgePathClass.ind with | hmk p => simp

/-- Group homomorphism on edge-path groups induced by a subcomplex inclusion `L ≤ K`. -/
def subcomplexEdgePathGroup (hLK : L ≤ K) (v₀ : ι) :
    L.EdgePathGroup v₀ →* K.EdgePathGroup v₀ where
  toFun := subcomplexEdgePathClass hLK
  map_one' := subcomplexEdgePathClass_id hLK v₀
  map_mul' := subcomplexEdgePathClass_comp hLK

@[simp] theorem subcomplexEdgePathGroup_apply (hLK : L ≤ K) (v₀ : ι) (x : L.EdgePathGroup v₀) :
    subcomplexEdgePathGroup hLK v₀ x = subcomplexEdgePathClass hLK x := by rfl

theorem subcomplexEdgePathGroup_mk (hLK : L ≤ K) {v₀ : ι} (p : L.EdgePath v₀ v₀) :
    subcomplexEdgePathGroup hLK v₀ (EdgePathGroup.mk p) =
      EdgePathGroup.mk (subcomplexEdgePath hLK p) := by simp [EdgePathGroup.mk_def]

@[simp] theorem subcomplexEdgePath_le_refl {u v : ι} (p : K.EdgePath u v) :
    subcomplexEdgePath (le_refl K) p = p := by
  induction p with
  | nil => rfl
  | cons h p ih => simpa only [subcomplexEdgePath_cons] using congrArg (EdgePath.cons h) ih

theorem subcomplexEdgePath_le_trans (hML : M ≤ L) (hLK : L ≤ K) {u v : ι}
    (p : M.EdgePath u v) :
    subcomplexEdgePath (hML.trans hLK) p = subcomplexEdgePath hLK (subcomplexEdgePath hML p) := by
  induction p with | nil => rfl | cons h p ih => simp [ih]

@[simp] theorem subcomplexEdgePathClass_le_refl {u v : ι} (x : K.EdgePathClass u v) :
    subcomplexEdgePathClass (le_refl K) x = x := by
  induction x using EdgePathClass.ind with | hmk p => simp

theorem subcomplexEdgePathClass_le_trans (hML : M ≤ L) (hLK : L ≤ K) {u v : ι}
    (x : M.EdgePathClass u v) : subcomplexEdgePathClass (hML.trans hLK) x =
      subcomplexEdgePathClass hLK (subcomplexEdgePathClass hML x) := by
  induction x using EdgePathClass.ind with | hmk p =>
    rw [subcomplexEdgePathClass_mk, subcomplexEdgePathClass_mk,
      subcomplexEdgePathClass_mk, subcomplexEdgePath_le_trans]

@[simp] theorem subcomplexEdgePathGroup_le_refl (v₀ : ι) :
    subcomplexEdgePathGroup (le_refl K) v₀ = MonoidHom.id (K.EdgePathGroup v₀) := by ext x; simp

theorem subcomplexEdgePathGroup_le_trans (hML : M ≤ L) (hLK : L ≤ K) (v₀ : ι) :
    subcomplexEdgePathGroup (hML.trans hLK) v₀ =
      (subcomplexEdgePathGroup hLK v₀).comp (subcomplexEdgePathGroup hML v₀) := by
  ext x; simp only [subcomplexEdgePathGroup_apply, MonoidHom.comp_apply]
  exact subcomplexEdgePathClass_le_trans hML hLK x

end SubcomplexFunctoriality

/-! ### Section 2: Barycentric subdivision edge-path functoriality and 2-step subdivision -/

noncomputable section BarycentricSubdivisionEdgePaths

open TauCeti.PreAbstractSimplicialComplex
open TauCeti.PreAbstractSimplicialComplex.SimplicialMap

variable {α : Type*} {β : Type*} {γ : Type*}
variable {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
  {M : AbstractSimplicialComplex γ}

/-- Two faces of `K` span an edge in `barycentricSubdivision K` iff one contains the other. -/
theorem barycentricSubdivision_isEdge_iff {σ τ : Face K.toPreAbstractSimplicialComplex} :
    (barycentricSubdivision K.toPreAbstractSimplicialComplex).IsEdge σ τ ↔
      (σ : Finset α) ⊆ τ ∨ (τ : Finset α) ⊆ σ := by
  classical
  rw [isEdge_iff]; constructor
  · rintro ⟨ρ, hρ, hσ, hτ⟩; exact subset_or_subset_of_mem_barycentricSubdivision hρ hσ hτ
  · intro h
    refine ⟨{σ, τ}, (pair_mem_barycentricSubdivision_iff σ τ).mpr h,
      Finset.mem_insert_self σ {τ}, Finset.mem_insert_of_mem (Finset.mem_singleton_self τ)⟩

/-- If `σ ⊆ τ` as faces of `K`, then `σ` and `τ` span an edge in `barycentricSubdivision K`. -/
theorem barycentricSubdivision_isEdge_of_subset {σ τ : Face K.toPreAbstractSimplicialComplex}
    (hsub : (σ : Finset α) ⊆ τ) :
    (barycentricSubdivision K.toPreAbstractSimplicialComplex).IsEdge σ τ :=
  barycentricSubdivision_isEdge_iff.mpr (Or.inl hsub)

/-- Three faces of `K` with `σ₁, σ₂ ⊆ T` and `σ₁ ⊆ σ₂ ∨ σ₂ ⊆ σ₁` span a `2`-simplex in `sd K`. -/
theorem barycentricSubdivision_isTriangle_of_subset_top
    {σ₁ σ₂ T : Face K.toPreAbstractSimplicialComplex}
    (h₁T : (σ₁ : Finset α) ⊆ T) (h₂T : (σ₂ : Finset α) ⊆ T)
    (h₁₂ : (σ₁ : Finset α) ⊆ σ₂ ∨ (σ₂ : Finset α) ⊆ σ₁) :
    (barycentricSubdivision K.toPreAbstractSimplicialComplex).IsTriangle σ₁ σ₂ T := by
  classical
  refine (barycentricSubdivision K.toPreAbstractSimplicialComplex).isTriangle_iff.mpr
    ⟨{σ₁, σ₂, T}, mem_barycentricSubdivision_iff'.mpr ⟨⟨σ₁, by simp⟩, ?_⟩,
      by simp, by simp, by simp⟩
  intro x hx y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> first
    | exact Or.inl Finset.Subset.rfl | exact h₁₂ | exact h₁₂.symm
    | exact Or.inl h₁T | exact Or.inr h₁T | exact Or.inl h₂T | exact Or.inr h₂T

section SubdivisionMap

variable [DecidableEq β]
  (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)

/-- Pushforward of edge paths under `barycentricSubdivisionMap`. -/
def subdivisionMapEdgePath {σ τ : Face K.toPreAbstractSimplicialComplex}
    (p : (barycentricSubdivision K.toPreAbstractSimplicialComplex).EdgePath σ τ) :
    (barycentricSubdivision L.toPreAbstractSimplicialComplex).EdgePath
      (barycentricSubdivisionMap f σ) (barycentricSubdivisionMap f τ) :=
  simplicialMapEdgePath (barycentricSubdivisionMap f) p

theorem subdivisionMapEdgePath_def {σ τ : Face K.toPreAbstractSimplicialComplex}
    (p : (barycentricSubdivision K.toPreAbstractSimplicialComplex).EdgePath σ τ) :
    subdivisionMapEdgePath f p =
      simplicialMapEdgePath (barycentricSubdivisionMap f) p := by rfl

@[simp] theorem subdivisionMapEdgePath_nil (σ : Face K.toPreAbstractSimplicialComplex) :
    subdivisionMapEdgePath f
      (.nil : (barycentricSubdivision K.toPreAbstractSimplicialComplex).EdgePath σ σ) =
      .nil := by rfl

@[simp] theorem subdivisionMapEdgePath_cons
    {σ τ ρ : Face K.toPreAbstractSimplicialComplex}
    (h : (barycentricSubdivision K.toPreAbstractSimplicialComplex).IsEdge σ τ)
    (p : (barycentricSubdivision K.toPreAbstractSimplicialComplex).EdgePath τ ρ) :
    subdivisionMapEdgePath f (.cons h p) =
      .cons (simplicialMap_preservesIsEdge (barycentricSubdivisionMap f) h)
        (subdivisionMapEdgePath f p) := by rfl

@[simp] theorem subdivisionMapEdgePath_single
    {σ τ : Face K.toPreAbstractSimplicialComplex}
    (h : (barycentricSubdivision K.toPreAbstractSimplicialComplex).IsEdge σ τ) :
    subdivisionMapEdgePath f (EdgePath.single h) =
      EdgePath.single (simplicialMap_preservesIsEdge (barycentricSubdivisionMap f) h) := by
  rw [EdgePath.single_def, EdgePath.single_def]; rfl

/-- `barycentricSubdivisionMap` preserves edge-path concatenation. -/
@[simp] theorem subdivisionMap_preservesEdgePath
    {σ τ ρ : Face K.toPreAbstractSimplicialComplex}
    (p : (barycentricSubdivision K.toPreAbstractSimplicialComplex).EdgePath σ τ)
    (q : (barycentricSubdivision K.toPreAbstractSimplicialComplex).EdgePath τ ρ) :
    subdivisionMapEdgePath f (p.append q) =
      (subdivisionMapEdgePath f p).append (subdivisionMapEdgePath f q) :=
  simplicialMapEdgePath_append _ p q

@[simp] theorem subdivisionMapEdgePath_reverse
    {σ τ : Face K.toPreAbstractSimplicialComplex}
    (p : (barycentricSubdivision K.toPreAbstractSimplicialComplex).EdgePath σ τ) :
    subdivisionMapEdgePath f p.reverse =
      (subdivisionMapEdgePath f p).reverse := simplicialMapEdgePath_reverse _ p

/-- `subdivisionMapEdgePath` preserves elementary combinatorial homotopy steps. -/
theorem subdivisionMapEdgePath_step {σ τ : Face K.toPreAbstractSimplicialComplex}
    {p q : (barycentricSubdivision K.toPreAbstractSimplicialComplex).EdgePath σ τ}
    (h : (barycentricSubdivision K.toPreAbstractSimplicialComplex).EdgePathStep p q) :
    (barycentricSubdivision L.toPreAbstractSimplicialComplex).EdgePathStep
      (subdivisionMapEdgePath f p) (subdivisionMapEdgePath f q) :=
  simplicialMapEdgePath_step _ h

/-- `subdivisionMapEdgePath` preserves combinatorial edge-path homotopy. -/
theorem subdivisionMapEdgePath_homotopic {σ τ : Face K.toPreAbstractSimplicialComplex}
    {p q : (barycentricSubdivision K.toPreAbstractSimplicialComplex).EdgePath σ τ}
    (h : (barycentricSubdivision K.toPreAbstractSimplicialComplex).EdgePathHomotopic p q) :
    (barycentricSubdivision L.toPreAbstractSimplicialComplex).EdgePathHomotopic
      (subdivisionMapEdgePath f p) (subdivisionMapEdgePath f q) :=
  simplicialMapEdgePath_homotopic _ h

/-- Induced map on homotopy classes of edge paths in the barycentric subdivision under `f`. -/
def subdivisionMapEdgePathClass {σ τ : Face K.toPreAbstractSimplicialComplex} :
    (barycentricSubdivision K.toPreAbstractSimplicialComplex).EdgePathClass σ τ →
      (barycentricSubdivision L.toPreAbstractSimplicialComplex).EdgePathClass
        (barycentricSubdivisionMap f σ) (barycentricSubdivisionMap f τ) :=
  simplicialMapEdgePathClass (barycentricSubdivisionMap f)

@[simp] theorem subdivisionMapEdgePathClass_mk {σ τ : Face K.toPreAbstractSimplicialComplex}
    (p : (barycentricSubdivision K.toPreAbstractSimplicialComplex).EdgePath σ τ) :
    subdivisionMapEdgePathClass f (EdgePathClass.mk p) =
      EdgePathClass.mk (subdivisionMapEdgePath f p) :=
  simplicialMapEdgePathClass_mk _ p

@[simp] theorem subdivisionMapEdgePathClass_id (σ : Face K.toPreAbstractSimplicialComplex) :
    subdivisionMapEdgePathClass f (EdgePathClass.id σ) =
      EdgePathClass.id (barycentricSubdivisionMap f σ) := simplicialMapEdgePathClass_id _ σ

@[simp] theorem subdivisionMapEdgePathClass_comp {σ τ ρ : Face K.toPreAbstractSimplicialComplex}
    (x : (barycentricSubdivision K.toPreAbstractSimplicialComplex).EdgePathClass σ τ)
    (y : (barycentricSubdivision K.toPreAbstractSimplicialComplex).EdgePathClass τ ρ) :
    subdivisionMapEdgePathClass f (x.comp y) =
      (subdivisionMapEdgePathClass f x).comp (subdivisionMapEdgePathClass f y) :=
  simplicialMapEdgePathClass_comp _ x y

@[simp] theorem subdivisionMapEdgePathClass_inv {σ τ : Face K.toPreAbstractSimplicialComplex}
    (x : (barycentricSubdivision K.toPreAbstractSimplicialComplex).EdgePathClass σ τ) :
    subdivisionMapEdgePathClass f x.inv = (subdivisionMapEdgePathClass f x).inv :=
  simplicialMapEdgePathClass_inv _ x

/-- Induced group homomorphism on edge-path groups of barycentric subdivisions. -/
def subdivisionMapEdgePathGroup (σ₀ : Face K.toPreAbstractSimplicialComplex) :
    (barycentricSubdivision K.toPreAbstractSimplicialComplex).EdgePathGroup σ₀ →*
      (barycentricSubdivision L.toPreAbstractSimplicialComplex).EdgePathGroup
        (barycentricSubdivisionMap f σ₀) :=
  simplicialMapEdgePathGroup (barycentricSubdivisionMap f) σ₀

@[simp] theorem subdivisionMapEdgePathGroup_apply (σ₀ : Face K.toPreAbstractSimplicialComplex)
    (x : (barycentricSubdivision K.toPreAbstractSimplicialComplex).EdgePathGroup σ₀) :
    subdivisionMapEdgePathGroup f σ₀ x = subdivisionMapEdgePathClass f x := by rfl

theorem subdivisionMapEdgePathGroup_mk {σ₀ : Face K.toPreAbstractSimplicialComplex}
    (p : (barycentricSubdivision K.toPreAbstractSimplicialComplex).EdgePath σ₀ σ₀) :
    subdivisionMapEdgePathGroup f σ₀ (EdgePathGroup.mk p) =
      EdgePathGroup.mk (subdivisionMapEdgePath f p) :=
  simplicialMapEdgePathGroup_mk _ p

end SubdivisionMap

/-- `subdivisionMapEdgePath` sends the identity simplicial map to the identity. -/
theorem subdivisionMapEdgePath_id [DecidableEq α]
    {σ τ : Face K.toPreAbstractSimplicialComplex}
    (p : (barycentricSubdivision K.toPreAbstractSimplicialComplex).EdgePath σ τ) :
    HEq (subdivisionMapEdgePath
      (SimplicialMap.id K.toPreAbstractSimplicialComplex) p) p := by
  rw [subdivisionMapEdgePath_def, barycentricSubdivisionMap_id]
  exact simplicialMapEdgePath_id_heq p

/-- `subdivisionMapEdgePath` respects composition of simplicial maps. -/
theorem subdivisionMapEdgePath_comp [DecidableEq β] [DecidableEq γ]
    (g : SimplicialMap L.toPreAbstractSimplicialComplex M.toPreAbstractSimplicialComplex)
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {σ τ : Face K.toPreAbstractSimplicialComplex}
    (p : (barycentricSubdivision K.toPreAbstractSimplicialComplex).EdgePath σ τ) :
    HEq (subdivisionMapEdgePath (g.comp f) p)
      (subdivisionMapEdgePath g (subdivisionMapEdgePath f p)) := by
  rw [subdivisionMapEdgePath_def, subdivisionMapEdgePath_def,
    subdivisionMapEdgePath_def, barycentricSubdivisionMap_comp]
  exact simplicialMapEdgePath_comp_heq (barycentricSubdivisionMap g) (barycentricSubdivisionMap f) p

/-! #### Canonical 2-step barycentric subdivision of edge paths -/

variable (K) in
/-- The singleton face `{u}` regarded as a vertex of `barycentricSubdivision K`. -/
def vertexFace (u : α) : Face K.toPreAbstractSimplicialComplex := ⟨{u}, K.singleton_mem u⟩

@[simp] theorem vertexFace_coe (u : α) : (vertexFace K u : Finset α) = {u} := by rfl

private def edgePair {α : Type*} (u v : α) : Finset α :=
  @insert α (Finset α) (@Finset.instInsert α (Classical.decEq α)) u {v}

private theorem mem_edgePair_iff {α : Type*} {u v x : α} :
    x ∈ edgePair u v ↔ x = u ∨ x = v := by
  dsimp [edgePair]; simp only [Finset.mem_insert, Finset.mem_singleton]

private theorem edgePair_mem {u v : α} (h : K.IsEdge u v) :
    edgePair u v ∈ K.toPreAbstractSimplicialComplex := by
  obtain ⟨σ, hσ, hu, hv⟩ := K.isEdge_iff.mp h
  refine K.isRelLowerSet_faces.mem_of_le hσ ?_ ⟨u, mem_edgePair_iff.mpr (Or.inl rfl)⟩
  intro x hx; rcases mem_edgePair_iff.mp hx with rfl | rfl <;> assumption

/-- The pair face `{u, v}` spanning an edge `h : K.IsEdge u v` as a vertex of `sd K`. -/
def edgeFace {u v : α} (h : K.IsEdge u v) : Face K.toPreAbstractSimplicialComplex :=
  ⟨edgePair u v, edgePair_mem h⟩

private theorem edgeFace_coe {u v : α} (h : K.IsEdge u v) :
    (edgeFace h : Finset α) = edgePair u v := by rfl

private theorem edgeFace_comm {u v : α} (h : K.IsEdge u v) : edgeFace h = edgeFace h.symm := by
  apply Subtype.ext
  classical
  ext x; simp only [edgeFace_coe, mem_edgePair_iff]; tauto

private theorem edgeFace_self {a : α} (ha : K.IsEdge a a) : edgeFace ha = vertexFace K a := by
  apply Subtype.ext
  classical
  ext x; simp [edgeFace_coe, mem_edgePair_iff]

@[simp] theorem mem_edgeFace_iff {u v x : α} (h : K.IsEdge u v) :
    x ∈ (edgeFace h : Finset α) ↔ x = u ∨ x = v := by
  rw [edgeFace_coe, mem_edgePair_iff]

private theorem vertexFace_isEdge_edgeFace {u v : α} (h : K.IsEdge u v) :
    (barycentricSubdivision K.toPreAbstractSimplicialComplex).IsEdge
      (vertexFace K u) (edgeFace h) := by
  refine barycentricSubdivision_isEdge_of_subset ?_
  intro x hx; rw [vertexFace_coe, Finset.mem_singleton] at hx; subst hx
  exact mem_edgePair_iff.mpr (Or.inl rfl)

private theorem edgeFace_isEdge_vertexFace {u v : α} (h : K.IsEdge u v) :
    (barycentricSubdivision K.toPreAbstractSimplicialComplex).IsEdge
      (edgeFace h) (vertexFace K v) := by
  refine barycentricSubdivision_isEdge_iff.mpr (Or.inr ?_)
  intro x hx; rw [vertexFace_coe, Finset.mem_singleton] at hx; subst hx
  exact mem_edgePair_iff.mpr (Or.inr rfl)

/-- The canonical 2-step edge path `{u} — {u, v} — {v}` in `barycentricSubdivision K` along
`h : K.IsEdge u v`. -/
def edgeToBarycentricSubdivision {u v : α} (h : K.IsEdge u v) :
    (barycentricSubdivision K.toPreAbstractSimplicialComplex).EdgePath
      (vertexFace K u) (vertexFace K v) :=
  .cons (vertexFace_isEdge_edgeFace h) (.cons (edgeFace_isEdge_vertexFace h) .nil)

private theorem edgeToBarycentricSubdivision_reverse_eq {u v : α} (h : K.IsEdge u v) :
    edgeToBarycentricSubdivision h.symm = (edgeToBarycentricSubdivision h).reverse := by
  dsimp [edgeToBarycentricSubdivision]
  simp only [EdgePath.reverse_cons, EdgePath.reverse_nil, EdgePath.nil_append, EdgePath.cons_append]
  exact edgePathCast_cons₂ rfl (edgeFace_comm h.symm) rfl _ _ _ _

private theorem edgeToBarycentricSubdivision_self_homotopic {a : α} (ha : K.IsEdge a a) :
    (barycentricSubdivision K.toPreAbstractSimplicialComplex).EdgePathHomotopic
      (edgeToBarycentricSubdivision ha) .nil := by
  let sdK := barycentricSubdivision K.toPreAbstractSimplicialComplex
  let va := vertexFace K a
  have hs : sdK.IsEdge va va := sdK.isEdge_self va
  have heq : edgeToBarycentricSubdivision ha = .cons hs (.cons hs .nil) := by
    dsimp [edgeToBarycentricSubdivision]
    exact edgePathCast_cons₂ rfl (edgeFace_self ha) rfl _ _ _ _
  rw [heq]
  have h₁ : sdK.EdgePathHomotopic (.cons hs (.cons hs .nil)) (EdgePath.single hs) := by
    rw [EdgePath.single_def]
    simpa only [EdgePath.nil_append] using
      EdgePathHomotopic.single (EdgePathStep.loop_del (.nil : sdK.EdgePath va va) hs _)
  exact h₁.trans (EdgePathHomotopic.single_loop _)

private theorem sdEdge_split_through_top {σ₁ σ₂ T : Face K.toPreAbstractSimplicialComplex}
    (h₁T : (σ₁ : Finset α) ⊆ T) (h₂T : (σ₂ : Finset α) ⊆ T)
    (h₁₂ : (barycentricSubdivision K.toPreAbstractSimplicialComplex).IsEdge σ₁ σ₂) :
    EdgePathClass.ofEdge h₁₂ =
      (EdgePathClass.ofEdge (barycentricSubdivision_isEdge_of_subset h₁T)).comp
        (EdgePathClass.ofEdge (barycentricSubdivision_isEdge_iff.mpr (Or.inr h₂T))) := by
  have htri : (barycentricSubdivision K.toPreAbstractSimplicialComplex).IsTriangle σ₁ T σ₂ :=
    (barycentricSubdivision_isTriangle_of_subset_top h₁T h₂T
      (barycentricSubdivision_isEdge_iff.mp h₁₂)).perm₂₃₁.perm₂₃₁.perm₂₁₃
  exact (EdgePathClass.ofEdge_comp_ofEdge _ _ h₁₂ htri).symm

private theorem edgeToBarycentricSubdivision_mk_split {u v : α} (h : K.IsEdge u v)
    {T : Face K.toPreAbstractSimplicialComplex}
    (huT : (vertexFace K u : Finset α) ⊆ T) (hvT : (vertexFace K v : Finset α) ⊆ T)
    (huvT : (edgeFace h : Finset α) ⊆ T) :
    EdgePathClass.mk (edgeToBarycentricSubdivision h) =
      (EdgePathClass.ofEdge (barycentricSubdivision_isEdge_of_subset huT)).comp
        (EdgePathClass.ofEdge (barycentricSubdivision_isEdge_iff.mpr (Or.inr hvT))) := by
  dsimp [edgeToBarycentricSubdivision]
  rw [EdgePathClass.mk_cons, EdgePathClass.mk_cons, ← EdgePathClass.id_def, EdgePathClass.comp_id,
    sdEdge_split_through_top huT huvT _, sdEdge_split_through_top huvT hvT _,
    EdgePathClass.comp_assoc, ← EdgePathClass.comp_assoc (EdgePathClass.ofEdge
      (barycentricSubdivision_isEdge_iff.mpr (Or.inr huvT))),
    EdgePathClass.ofEdge_comp_symm _, EdgePathClass.id_comp]

private theorem edgeToBarycentricSubdivision_triangle_homotopic {a b c : α}
    (hab : K.IsEdge a b) (hbc : K.IsEdge b c) (hac : K.IsEdge a c) (ht : K.IsTriangle a b c) :
    (barycentricSubdivision K.toPreAbstractSimplicialComplex).EdgePathHomotopic
      ((edgeToBarycentricSubdivision hab).append (edgeToBarycentricSubdivision hbc))
      (edgeToBarycentricSubdivision hac) := by
  classical
  obtain ⟨σ, hσ, ha, hb, hc⟩ := K.isTriangle_iff.mp ht
  let T : Face K.toPreAbstractSimplicialComplex := ⟨σ, hσ⟩
  have haT : (vertexFace K a : Finset α) ⊆ T := by simpa using ha
  have hbT : (vertexFace K b : Finset α) ⊆ T := by simpa using hb
  have hcT : (vertexFace K c : Finset α) ⊆ T := by simpa using hc
  have hmemT : ∀ {u v : α} (h : K.IsEdge u v), u ∈ σ → v ∈ σ → (edgeFace h : Finset α) ⊆ T := by
    intro u v _ hu hv x hx
    rcases mem_edgePair_iff.mp (edgeFace_coe _ ▸ hx) with rfl | rfl <;> assumption
  apply EdgePathClass.exact
  rw [← EdgePathClass.comp_mk,
    edgeToBarycentricSubdivision_mk_split hab haT hbT (hmemT hab ha hb),
    edgeToBarycentricSubdivision_mk_split hbc hbT hcT (hmemT hbc hb hc),
    edgeToBarycentricSubdivision_mk_split hac haT hcT (hmemT hac ha hc),
    EdgePathClass.comp_assoc, ← EdgePathClass.comp_assoc (EdgePathClass.ofEdge
      (barycentricSubdivision_isEdge_iff.mpr (Or.inr hbT))),
    EdgePathClass.ofEdge_comp_symm _, EdgePathClass.id_comp]

/-- Canonical 2-step barycentric subdivision of an edge path in `K`, replacing each edge `(u, v)`
by `{u} — {u, v} — {v}` in `barycentricSubdivision K`. -/
def edgePathToBarycentricSubdivision : ∀ {u v : α}, K.EdgePath u v →
    (barycentricSubdivision K.toPreAbstractSimplicialComplex).EdgePath
      (vertexFace K u) (vertexFace K v)
  | _, _, .nil => .nil
  | _, _, .cons h p => (edgeToBarycentricSubdivision h).append (edgePathToBarycentricSubdivision p)

theorem edgePathToBarycentricSubdivision_def :
    @edgePathToBarycentricSubdivision α K = fun {_ _} p ↦ match p with
      | .nil => .nil
      | .cons h q => (edgeToBarycentricSubdivision h).append (edgePathToBarycentricSubdivision q) :=
  by funext _ _ p; cases p <;> rfl

@[simp] theorem edgePathToBarycentricSubdivision_nil (u : α) :
    edgePathToBarycentricSubdivision (.nil : K.EdgePath u u) = .nil := by rfl

@[simp] theorem edgePathToBarycentricSubdivision_cons {u v w : α} (h : K.IsEdge u v)
    (p : K.EdgePath v w) : edgePathToBarycentricSubdivision (.cons h p) =
      (edgeToBarycentricSubdivision h).append (edgePathToBarycentricSubdivision p) := by rfl

@[simp] theorem edgePathToBarycentricSubdivision_single {u v : α} (h : K.IsEdge u v) :
    edgePathToBarycentricSubdivision (EdgePath.single h) = edgeToBarycentricSubdivision h := by
  rw [EdgePath.single_def]; simp

@[simp] theorem edgePathToBarycentricSubdivision_append {u v w : α}
    (p : K.EdgePath u v) (q : K.EdgePath v w) : edgePathToBarycentricSubdivision (p.append q) =
      (edgePathToBarycentricSubdivision p).append (edgePathToBarycentricSubdivision q) := by
  induction p with | nil => simp | cons h p ih => simp [ih, EdgePath.append_assoc]

@[simp] theorem edgePathToBarycentricSubdivision_reverse {u v : α} (p : K.EdgePath u v) :
    edgePathToBarycentricSubdivision p.reverse = (edgePathToBarycentricSubdivision p).reverse := by
  induction p with
  | nil => simp
  | cons h p ih =>
    simp only [EdgePath.reverse_cons, edgePathToBarycentricSubdivision_append, ih,
      edgePathToBarycentricSubdivision_cons, edgePathToBarycentricSubdivision_nil,
      EdgePath.append_nil, EdgePath.reverse_append]
    rw [edgeToBarycentricSubdivision_reverse_eq]

/-- The 2-step barycentric edge-path subdivision preserves combinatorial homotopy. -/
theorem edgePathToBarycentricSubdivision_homotopic {u v : α} {p q : K.EdgePath u v}
    (h : K.EdgePathHomotopic p q) :
    (barycentricSubdivision K.toPreAbstractSimplicialComplex).EdgePathHomotopic
      (edgePathToBarycentricSubdivision p) (edgePathToBarycentricSubdivision q) := by
  rw [K.edgePathHomotopic_iff] at h
  induction h with
  | refl => exact EdgePathHomotopic.refl _
  | tail _ hs ih =>
    refine ih.trans ?_
    cases hs with
    | loop_del _ ha _ =>
      simp only [edgePathToBarycentricSubdivision_append, edgePathToBarycentricSubdivision_cons]
      refine EdgePathHomotopic.append_left _ ?_
      simpa only [EdgePath.nil_append] using
        EdgePathHomotopic.append_right (edgeToBarycentricSubdivision_self_homotopic ha) _
    | loop_ins _ ha _ =>
      simp only [edgePathToBarycentricSubdivision_append, edgePathToBarycentricSubdivision_cons]
      refine EdgePathHomotopic.append_left _ ?_
      simpa only [EdgePath.nil_append] using
        EdgePathHomotopic.append_right (edgeToBarycentricSubdivision_self_homotopic ha).symm _
    | triangle_contract _ hab hbc hac ht _ =>
      simp only [edgePathToBarycentricSubdivision_append, edgePathToBarycentricSubdivision_cons]
      refine EdgePathHomotopic.append_left _ ?_; rw [← EdgePath.append_assoc]
      exact EdgePathHomotopic.append_right
        (edgeToBarycentricSubdivision_triangle_homotopic hab hbc hac ht) _
    | triangle_expand _ hab hbc hac ht _ =>
      simp only [edgePathToBarycentricSubdivision_append, edgePathToBarycentricSubdivision_cons]
      refine EdgePathHomotopic.append_left _ ?_; rw [← EdgePath.append_assoc]
      exact EdgePathHomotopic.append_right
        (edgeToBarycentricSubdivision_triangle_homotopic hab hbc hac ht).symm _

/-- Descend 2-step barycentric subdivision to homotopy classes of edge paths. -/
def edgePathClassToBarycentricSubdivision {u v : α} : K.EdgePathClass u v →
    (barycentricSubdivision K.toPreAbstractSimplicialComplex).EdgePathClass
      (vertexFace K u) (vertexFace K v) :=
  EdgePathClass.lift (fun p ↦ EdgePathClass.mk (edgePathToBarycentricSubdivision p))
    fun _ _ h ↦ EdgePathClass.sound (edgePathToBarycentricSubdivision_homotopic h)

@[simp] theorem edgePathClassToBarycentricSubdivision_mk {u v : α} (p : K.EdgePath u v) :
    edgePathClassToBarycentricSubdivision (EdgePathClass.mk p) =
      EdgePathClass.mk (edgePathToBarycentricSubdivision p) := EdgePathClass.lift_mk _ _ p

@[simp] theorem edgePathClassToBarycentricSubdivision_id (u : α) :
    edgePathClassToBarycentricSubdivision (K := K) (EdgePathClass.id u) =
      EdgePathClass.id (vertexFace K u) := by simp [EdgePathClass.id_def]

@[simp] theorem edgePathClassToBarycentricSubdivision_comp {u v w : α}
    (x : K.EdgePathClass u v) (y : K.EdgePathClass v w) :
    edgePathClassToBarycentricSubdivision (x.comp y) =
      (edgePathClassToBarycentricSubdivision x).comp (edgePathClassToBarycentricSubdivision y) := by
  induction x, y using EdgePathClass.ind₂ with | hmk p q => simp

@[simp] theorem edgePathClassToBarycentricSubdivision_inv {u v : α} (x : K.EdgePathClass u v) :
    edgePathClassToBarycentricSubdivision x.inv =
      (edgePathClassToBarycentricSubdivision x).inv := by
  induction x using EdgePathClass.ind with | hmk p => simp

/-- Group homomorphism from `K.EdgePathGroup v₀` to the edge-path group of `sd K` at `{v₀}`. -/
def edgePathGroupToBarycentricSubdivision (v₀ : α) : K.EdgePathGroup v₀ →*
    (barycentricSubdivision K.toPreAbstractSimplicialComplex).EdgePathGroup
      (vertexFace K v₀) where
  toFun := edgePathClassToBarycentricSubdivision
  map_one' := edgePathClassToBarycentricSubdivision_id v₀
  map_mul' := edgePathClassToBarycentricSubdivision_comp

@[simp] theorem edgePathGroupToBarycentricSubdivision_apply (v₀ : α)
    (x : K.EdgePathGroup v₀) : edgePathGroupToBarycentricSubdivision v₀ x =
      edgePathClassToBarycentricSubdivision x := by rfl

theorem edgePathGroupToBarycentricSubdivision_mk {v₀ : α} (p : K.EdgePath v₀ v₀) :
    edgePathGroupToBarycentricSubdivision v₀ (EdgePathGroup.mk p) =
      EdgePathGroup.mk (edgePathToBarycentricSubdivision p) := by simp [EdgePathGroup.mk_def]

/-- Naturality of 2-step barycentric edge-path subdivision under simplicial maps (up to endpoint
singleton-face identification). -/
theorem subdivisionMap_edgePathToBarycentricSubdivision_heq [DecidableEq β]
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {u v : α} (p : K.EdgePath u v) :
    HEq (subdivisionMapEdgePath f (edgePathToBarycentricSubdivision p))
      (edgePathToBarycentricSubdivision (simplicialMapEdgePath f p)) := by
  have hvert (x : α) : barycentricSubdivisionMap f (vertexFace K x) = vertexFace L (f x) :=
    Subtype.ext (by simp)
  have hedge {x y : α} (h : K.IsEdge x y) :
      barycentricSubdivisionMap f (edgeFace h) = edgeFace (simplicialMap_preservesIsEdge f h) := by
    apply Subtype.ext
    classical
    rw [coe_barycentricSubdivisionMap_apply]; ext z
    simp only [Finset.mem_image, edgeFace_coe, mem_edgePair_iff]
    constructor
    · rintro ⟨a, rfl | rfl, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
    · rintro (rfl | rfl) <;> [exact ⟨x, Or.inl rfl, rfl⟩; exact ⟨y, Or.inr rfl, rfl⟩]
  suffices hcast : ∀ {a b : α} (q : K.EdgePath a b),
      edgePathCast (hvert a) (hvert b)
          (subdivisionMapEdgePath f (edgePathToBarycentricSubdivision q)) =
        edgePathToBarycentricSubdivision (simplicialMapEdgePath f q) from
    (edgePathCast_heq (hvert u) (hvert v) _).symm.trans (heq_of_eq (hcast p))
  intro a b q; induction q with
  | nil => exact edgePathCast_nil (hvert _)
  | @cons x y z h q ih =>
    rw [edgePathToBarycentricSubdivision_cons, subdivisionMap_preservesEdgePath,
      edgePathCast_append (hvert x) (hvert y) (hvert z), ih, simplicialMapEdgePath_cons,
      edgePathToBarycentricSubdivision_cons]
    have hstep : edgePathCast (hvert x) (hvert y)
        (subdivisionMapEdgePath f (edgeToBarycentricSubdivision h)) =
        edgeToBarycentricSubdivision (simplicialMap_preservesIsEdge f h) := by
      dsimp [edgeToBarycentricSubdivision]
      simp only [subdivisionMapEdgePath_cons, subdivisionMapEdgePath_nil]
      exact edgePathCast_cons₂ (hvert x) (hedge h) (hvert y) _ _ _ _
    rw [hstep]

end BarycentricSubdivisionEdgePaths

/-! ### Section 3: Open simplicial neighborhood retraction idempotence and equivalence -/

noncomputable section OpenSimplicialNbhdRetraction

variable {ι : Type*} (K : AbstractSimplicialComplex ι) (P Q : PreAbstractSimplicialComplex ι)

/-- The retraction `openSimplicialNeighborhoodRetraction` is a left inverse to the canonical
inclusion of the polyhedron of `P`. -/
theorem openSimplicialNbhd_retraction_inclusion_comp :
    (K.openSimplicialNeighborhoodRetraction P).comp
        (ContinuousMap.inclusion (K.setOf_support_mem_subset_openSimplicialNeighborhood P)) =
      ContinuousMap.id {y : K.Realization | y.1.support ∈ P} := by
  apply ContinuousMap.ext; intro y; exact K.openSimplicialNeighborhoodRetraction_inclusion P y

/-- Pointwise idempotence of the open simplicial neighborhood retraction. -/
theorem openSimplicialNbhd_retraction_idem_apply (x : K.openSimplicialNeighborhood P) :
    K.openSimplicialNeighborhoodRetraction P
        (ContinuousMap.inclusion (K.setOf_support_mem_subset_openSimplicialNeighborhood P)
          (K.openSimplicialNeighborhoodRetraction P x)) =
      K.openSimplicialNeighborhoodRetraction P x :=
  K.openSimplicialNeighborhoodRetraction_inclusion P (K.openSimplicialNeighborhoodRetraction P x)

/-- Idempotence of the composite `incl ∘ r` on `K.openSimplicialNeighborhood P`. -/
theorem openSimplicialNbhd_retraction_idempotent :
    ((ContinuousMap.inclusion (K.setOf_support_mem_subset_openSimplicialNeighborhood P)).comp
        (K.openSimplicialNeighborhoodRetraction P)).comp
      ((ContinuousMap.inclusion (K.setOf_support_mem_subset_openSimplicialNeighborhood P)).comp
        (K.openSimplicialNeighborhoodRetraction P)) =
      (ContinuousMap.inclusion (K.setOf_support_mem_subset_openSimplicialNeighborhood P)).comp
        (K.openSimplicialNeighborhoodRetraction P) := by
  apply ContinuousMap.ext; intro x
  exact congrArg
    (ContinuousMap.inclusion (K.setOf_support_mem_subset_openSimplicialNeighborhood P))
    (openSimplicialNbhd_retraction_idem_apply K P x)

/-- Homotopy equivalence between `K.openSimplicialNeighborhood P` and the polyhedron
`{y : K.Realization | y.1.support ∈ P}`. -/
def openSimplicialNbhdHomotopyEquiv :
    ContinuousMap.HomotopyEquiv
      (K.openSimplicialNeighborhood P) {y : K.Realization | y.1.support ∈ P} where
  toFun := K.openSimplicialNeighborhoodRetraction P
  invFun := ContinuousMap.inclusion (K.setOf_support_mem_subset_openSimplicialNeighborhood P)
  left_inv := ⟨(K.openSimplicialNeighborhoodDeformation P).toHomotopy.symm⟩
  right_inv := (openSimplicialNbhd_retraction_inclusion_comp K P) ▸ ContinuousMap.Homotopic.refl _

@[simp] theorem openSimplicialNbhdHomotopyEquiv_apply (x : K.openSimplicialNeighborhood P) :
    openSimplicialNbhdHomotopyEquiv K P x = K.openSimplicialNeighborhoodRetraction P x := by rfl

@[simp] theorem openSimplicialNbhdHomotopyEquiv_symm_apply
    (y : {y : K.Realization | y.1.support ∈ P}) :
    (openSimplicialNbhdHomotopyEquiv K P).symm y =
      ContinuousMap.inclusion (K.setOf_support_mem_subset_openSimplicialNeighborhood P) y := by rfl

/-- Explicit path joining any point `x` of `K.openSimplicialNeighborhood P` to `incl (r x)`. -/
theorem openSimplicialNbhd_joined_retraction (x : K.openSimplicialNeighborhood P) :
    Joined x (ContinuousMap.inclusion
      (K.setOf_support_mem_subset_openSimplicialNeighborhood P)
      (K.openSimplicialNeighborhoodRetraction P x)) :=
  ⟨(K.openSimplicialNeighborhoodDeformation P).toHomotopy.evalAt x⟩

/-- Two points in `K.openSimplicialNeighborhood P` are path-joined iff their retractions are. -/
theorem openSimplicialNbhd_joined_iff (x y : K.openSimplicialNeighborhood P) :
    Joined x y ↔
      Joined (K.openSimplicialNeighborhoodRetraction P x)
        (K.openSimplicialNeighborhoodRetraction P y) := by
  refine ⟨fun h ↦ h.map (K.openSimplicialNeighborhoodRetraction P).continuous, fun h ↦ ?_⟩
  exact (openSimplicialNbhd_joined_retraction K P x).trans
    ((h.map (ContinuousMap.inclusion
      (K.setOf_support_mem_subset_openSimplicialNeighborhood P)).continuous).trans
      (openSimplicialNbhd_joined_retraction K P y).symm)

/-- Two points in the polyhedron of `P` are path-joined in `K.openSimplicialNeighborhood P` iff
they are path-joined in the polyhedron itself. -/
theorem openSimplicialNbhd_inclusion_joined_iff (a b : {y : K.Realization | y.1.support ∈ P}) :
    Joined (ContinuousMap.inclusion (K.setOf_support_mem_subset_openSimplicialNeighborhood P) a)
        (ContinuousMap.inclusion (K.setOf_support_mem_subset_openSimplicialNeighborhood P) b) ↔
      Joined a b := by
  let incl := K.setOf_support_mem_subset_openSimplicialNeighborhood P
  refine ⟨fun h ↦ ?_, fun h ↦ h.map (ContinuousMap.inclusion incl).continuous⟩
  have hmap := h.map (K.openSimplicialNeighborhoodRetraction P).continuous
  change Joined ((K.openSimplicialNeighborhoodRetraction P) (Set.inclusion incl a))
    ((K.openSimplicialNeighborhoodRetraction P) (Set.inclusion incl b)) at hmap
  rwa [K.openSimplicialNeighborhoodRetraction_inclusion P,
    K.openSimplicialNeighborhoodRetraction_inclusion P] at hmap

/-- Bijection between path components of `K.openSimplicialNeighborhood P` and the polyhedron
of `P`. -/
def openSimplicialNbhdZerothHomotopyEquiv :
    ZerothHomotopy (K.openSimplicialNeighborhood P) ≃
      ZerothHomotopy {y : K.Realization | y.1.support ∈ P} where
  toFun := Quotient.map (K.openSimplicialNeighborhoodRetraction P) fun _ _ h ↦
    h.map (K.openSimplicialNeighborhoodRetraction P).continuous
  invFun := Quotient.map
    (ContinuousMap.inclusion (K.setOf_support_mem_subset_openSimplicialNeighborhood P))
    fun _ _ h ↦ h.map (ContinuousMap.inclusion
      (K.setOf_support_mem_subset_openSimplicialNeighborhood P)).continuous
  left_inv c := Quotient.inductionOn c fun a ↦
    Quotient.sound (openSimplicialNbhd_joined_retraction K P a).symm
  right_inv c := Quotient.inductionOn c fun b ↦ by
    change ZerothHomotopy.mk (K.openSimplicialNeighborhoodRetraction P
      (Set.inclusion (K.setOf_support_mem_subset_openSimplicialNeighborhood P) b)) =
      ZerothHomotopy.mk b
    rw [K.openSimplicialNeighborhoodRetraction_inclusion P]

@[simp] theorem openSimplicialNbhdZerothHomotopyEquiv_mk (x : K.openSimplicialNeighborhood P) :
    openSimplicialNbhdZerothHomotopyEquiv K P (ZerothHomotopy.mk x) =
      ZerothHomotopy.mk (K.openSimplicialNeighborhoodRetraction P x) := by rfl

@[simp] theorem openSimplicialNbhdZerothHomotopyEquiv_symm_mk
    (y : {y : K.Realization | y.1.support ∈ P}) :
    (openSimplicialNbhdZerothHomotopyEquiv K P).symm (ZerothHomotopy.mk y) = ZerothHomotopy.mk
      (ContinuousMap.inclusion
        (K.setOf_support_mem_subset_openSimplicialNeighborhood P) y) := by rfl

/-- `K.openSimplicialNeighborhood P` is path-connected iff the polyhedron of `P` is. -/
theorem openSimplicialNbhd_pathConnectedSpace_iff :
    PathConnectedSpace (K.openSimplicialNeighborhood P) ↔
      PathConnectedSpace {y : K.Realization | y.1.support ∈ P} :=
  ⟨fun _ ↦ (openSimplicialNbhdHomotopyEquiv K P).pathConnectedSpace,
    fun _ ↦ (openSimplicialNbhdHomotopyEquiv K P).symm.pathConnectedSpace⟩

variable {K P Q}

/-- Monotonicity of `openSimplicialNeighborhood` with respect to precomplex inclusion `P ≤ Q`. -/
theorem openSimplicialNeighborhood_mono (hPQ : P ≤ Q) :
    K.openSimplicialNeighborhood P ⊆ K.openSimplicialNeighborhood Q := by
  intro y hy; rw [K.mem_openSimplicialNeighborhood_iff] at hy ⊢
  rcases hy with ⟨σ, hσ, hchar⟩; exact ⟨σ, hPQ hσ, hchar⟩

/-- Monotonicity of the polyhedron `{y : K.Realization | y.1.support ∈ P}` in `P`. -/
theorem setOf_support_mem_mono (hPQ : P ≤ Q) :
    {y : K.Realization | y.1.support ∈ P} ⊆ {y : K.Realization | y.1.support ∈ Q} :=
  fun _ hy ↦ hPQ hy

end OpenSimplicialNbhdRetraction

/-! ### Section 4: Edge-path connectedness of a subcomplex and its open simplicial neighborhood -/

noncomputable section SubcomplexEdgePathRealization

variable {ι : Type*} (K L : AbstractSimplicialComplex ι)

/-- Every vertex of `K` has support `{v}`, which lies in any subcomplex `L`. -/
theorem vertex_mem_subcomplexPolyhedron (v : ι) :
    K.vertex v ∈ {y : K.Realization | y.1.support ∈ L.toPreAbstractSimplicialComplex} := by
  change (K.vertex v).1.support ∈ L; rw [K.support_vertex]; exact L.singleton_mem v

/-- Every vertex `K.vertex v` lies in `K.openSimplicialNeighborhood L`. -/
theorem vertex_mem_openSimplicialNeighborhood (v : ι) :
    K.vertex v ∈ K.openSimplicialNeighborhood L.toPreAbstractSimplicialComplex :=
  K.setOf_support_mem_subset_openSimplicialNeighborhood L.toPreAbstractSimplicialComplex
    (vertex_mem_subcomplexPolyhedron K L v)

/-- A vertex `K.vertex v` viewed as a point of the polyhedron of `L` inside `K.Realization`. -/
def subcomplexPolyhedronVertex (v : ι) :
    {y : K.Realization | y.1.support ∈ L.toPreAbstractSimplicialComplex} :=
  ⟨K.vertex v, vertex_mem_subcomplexPolyhedron K L v⟩

@[simp] theorem subcomplexPolyhedronVertex_coe (v : ι) :
    (subcomplexPolyhedronVertex K L v : K.Realization) = K.vertex v := by rfl

/-- A vertex `K.vertex v` viewed as a point of `K.openSimplicialNeighborhood L`. -/
def subcomplexNbhdVertex (v : ι) :
    K.openSimplicialNeighborhood L.toPreAbstractSimplicialComplex :=
  ⟨K.vertex v, vertex_mem_openSimplicialNeighborhood K L v⟩

@[simp] theorem subcomplexNbhdVertex_coe (v : ι) :
    (subcomplexNbhdVertex K L v : K.Realization) = K.vertex v := by rfl

/-- Every vertex `K.vertex v` is fixed by `openSimplicialNeighborhoodRetraction`. -/
@[simp] theorem openSimplicialNeighborhoodRetraction_vertex (v : ι) :
    K.openSimplicialNeighborhoodRetraction L.toPreAbstractSimplicialComplex
      (subcomplexNbhdVertex K L v) = subcomplexPolyhedronVertex K L v :=
  K.openSimplicialNeighborhoodRetraction_inclusion L.toPreAbstractSimplicialComplex
    (subcomplexPolyhedronVertex K L v)

variable {K L}

private theorem continuous_lineMap_simplex {σ : Finset ι} (a b : StandardSimplex σ) :
    Continuous (StandardSimplex.lineMap a b) := by
  apply continuous_induced_rng.mpr; apply continuous_pi; intro w
  have hc : Continuous (fun t : unitInterval ↦ (1 - (t : ℝ)) * a.1 w + (t : ℝ) * b.1 w) := by
    fun_prop
  exact hc.congr fun t ↦ by simp [StandardSimplex.coe_lineMap, AffineMap.lineMap_apply_module]

private noncomputable def vertexSimplexPoint {σ : Finset ι} {u : ι} (hu : u ∈ σ) :
    StandardSimplex σ :=
  ⟨Finsupp.single u 1, by
    classical
    refine subset_convexHull ℝ _ ?_
    change Finsupp.single u (1 : ℝ) ∈
      ((σ.image (fun v ↦ Finsupp.single v (1 : ℝ)) : Finset (ι →₀ ℝ)) : Set (ι →₀ ℝ))
    rw [Finset.coe_image]; exact Set.mem_image_of_mem _ hu⟩

/-- Continuous path in `{y : K.Realization | y.1.support ∈ L.toPreAbstractSimplicialComplex}`
joining `K.vertex u` to `K.vertex v` along an edge `h : L.IsEdge u v` when `L ≤ K`. -/
def subcomplexEdgeSegmentPath (hLK : L ≤ K) {u v : ι} (h : L.IsEdge u v) :
    Path (subcomplexPolyhedronVertex K L u) (subcomplexPolyhedronVertex K L v) :=
  let h' := L.isEdge_iff.mp h
  let σ : Face L.toPreAbstractSimplicialComplex := ⟨h'.choose, h'.choose_spec.1⟩
  let a : StandardSimplex σ.1 := vertexSimplexPoint h'.choose_spec.2.1
  let b : StandardSimplex σ.1 := vertexSimplexPoint h'.choose_spec.2.2
  { toFun := fun t ↦
      ⟨K.faceInclusion ⟨σ.1, hLK σ.2⟩ (StandardSimplex.lineMap a b t),
        support_faceInclusion_mem (toPreAbstractSimplicialComplex_le_iff.mpr hLK) σ.2
          (StandardSimplex.lineMap a b t)⟩
    continuous_toFun := ((K.continuous_faceInclusion ⟨σ.1, hLK σ.2⟩).comp
      (continuous_lineMap_simplex a b)).subtype_mk _
    source' := Subtype.ext (Subtype.ext (by
      change (K.faceInclusion ⟨σ.1, hLK σ.2⟩ (StandardSimplex.lineMap a b 0) : ι →₀ ℝ) =
        (K.vertex u : ι →₀ ℝ)
      rw [StandardSimplex.lineMap_zero, K.faceInclusion_val, K.vertex_val]; rfl))
    target' := Subtype.ext (Subtype.ext (by
      change (K.faceInclusion ⟨σ.1, hLK σ.2⟩ (StandardSimplex.lineMap a b 1) : ι →₀ ℝ) =
        (K.vertex v : ι →₀ ℝ)
      rw [StandardSimplex.lineMap_one, K.faceInclusion_val, K.vertex_val]; rfl)) }

@[simp] theorem subcomplexEdgeSegmentPath_val (hLK : L ≤ K) {u v : ι} (h : L.IsEdge u v)
    (t : unitInterval) : ((subcomplexEdgeSegmentPath hLK h t : K.Realization) : ι →₀ ℝ) =
      (1 - (t : ℝ)) • Finsupp.single u 1 + (t : ℝ) • Finsupp.single v 1 := by
  dsimp [subcomplexEdgeSegmentPath]
  rw [K.faceInclusion_val, StandardSimplex.coe_lineMap, AffineMap.lineMap_apply_module]; rfl

/-- An edge in `L ≤ K` joins the corresponding vertices in the polyhedron of `L`. -/
theorem joined_polyhedron_of_isEdge (hLK : L ≤ K) {u v : ι} (h : L.IsEdge u v) :
    Joined (subcomplexPolyhedronVertex K L u) (subcomplexPolyhedronVertex K L v) :=
  ⟨subcomplexEdgeSegmentPath hLK h⟩

/-- An edge in `L ≤ K` joins the corresponding vertices in `K.openSimplicialNeighborhood L`. -/
theorem joined_openSimplicialNbhd_of_isEdge (hLK : L ≤ K) {u v : ι} (h : L.IsEdge u v) :
    Joined (subcomplexNbhdVertex K L u) (subcomplexNbhdVertex K L v) :=
  (joined_polyhedron_of_isEdge hLK h).map
    (ContinuousMap.inclusion
      (K.setOf_support_mem_subset_openSimplicialNeighborhood
        L.toPreAbstractSimplicialComplex)).continuous

/-- Continuous path in the polyhedron of `L` realizing an edge path `p : L.EdgePath u v`. -/
def subcomplexEdgePathToPath (hLK : L ≤ K) :
    ∀ {u v : ι}, L.EdgePath u v →
      Path (subcomplexPolyhedronVertex K L u) (subcomplexPolyhedronVertex K L v)
  | u, _, .nil => Path.refl (subcomplexPolyhedronVertex K L u)
  | _, _, .cons h p => (subcomplexEdgeSegmentPath hLK h).trans (subcomplexEdgePathToPath hLK p)

@[simp] theorem subcomplexEdgePathToPath_nil (hLK : L ≤ K) (u : ι) :
    subcomplexEdgePathToPath hLK (.nil : L.EdgePath u u) =
      Path.refl (subcomplexPolyhedronVertex K L u) := by rfl

@[simp] theorem subcomplexEdgePathToPath_cons (hLK : L ≤ K) {u v w : ι} (h : L.IsEdge u v)
    (p : L.EdgePath v w) : subcomplexEdgePathToPath hLK (.cons h p) =
      (subcomplexEdgeSegmentPath hLK h).trans (subcomplexEdgePathToPath hLK p) := by rfl

/-- Any combinatorial edge path in `L ≤ K` joins its endpoint vertices in the polyhedron of `L`. -/
theorem joined_polyhedron_of_edgePath (hLK : L ≤ K) {u v : ι} (p : L.EdgePath u v) :
    Joined (subcomplexPolyhedronVertex K L u) (subcomplexPolyhedronVertex K L v) :=
  ⟨subcomplexEdgePathToPath hLK p⟩

/-- Any combinatorial edge path in `L ≤ K` joins its endpoint vertices in
`K.openSimplicialNeighborhood L`. -/
theorem joined_openSimplicialNbhd_of_edgePath (hLK : L ≤ K) {u v : ι} (p : L.EdgePath u v) :
    Joined (subcomplexNbhdVertex K L u) (subcomplexNbhdVertex K L v) :=
  (joined_polyhedron_of_edgePath hLK p).map
    (ContinuousMap.inclusion
      (K.setOf_support_mem_subset_openSimplicialNeighborhood
        L.toPreAbstractSimplicialComplex)).continuous

/-- Homeomorphism between `L.Realization` and the polyhedron
`{y : K.Realization | y.1.support ∈ L.toPreAbstractSimplicialComplex}` induced by `L ≤ K`. -/
def subcomplexPolyhedronHomeomorph (hLK : L ≤ K) :
    L.Realization ≃ₜ {y : K.Realization | y.1.support ∈ L.toPreAbstractSimplicialComplex} :=
  ((isClosedEmbedding_realizationMap hLK).isEmbedding.toHomeomorph).trans
    (Homeomorph.setCongr (Set.ext fun x ↦ mem_range_realizationMap hLK x))

@[simp] theorem subcomplexPolyhedronHomeomorph_coe (hLK : L ≤ K) (x : L.Realization) :
    (subcomplexPolyhedronHomeomorph hLK x : K.Realization) = realizationMap hLK x := by rfl

@[simp] theorem subcomplexPolyhedronHomeomorph_vertex (hLK : L ≤ K) (v : ι) :
    subcomplexPolyhedronHomeomorph hLK (L.vertex v) = subcomplexPolyhedronVertex K L v := by
  apply Subtype.ext; apply Subtype.ext
  rw [subcomplexPolyhedronHomeomorph_coe, realizationMap_val, L.vertex_val,
    subcomplexPolyhedronVertex_coe, K.vertex_val]

/-- Homotopy equivalence between `L.Realization` and `K.openSimplicialNeighborhood L`. -/
def subcomplexOpenSimplicialNbhdHomotopyEquiv (hLK : L ≤ K) :
    ContinuousMap.HomotopyEquiv L.Realization
      (K.openSimplicialNeighborhood L.toPreAbstractSimplicialComplex) :=
  (subcomplexPolyhedronHomeomorph hLK).toHomotopyEquiv.trans
    (openSimplicialNbhdHomotopyEquiv K L.toPreAbstractSimplicialComplex).symm

/-- If `L ≤ K` is edge-path connected on a nonempty vertex type, its polyhedron inside
`K.Realization` is path-connected. -/
theorem pathConnectedSpace_polyhedron_of_edgePath [Nonempty ι] (hLK : L ≤ K)
    (hconn : ∀ u v : ι, Nonempty (L.EdgePath u v)) :
    PathConnectedSpace {y : K.Realization | y.1.support ∈ L.toPreAbstractSimplicialComplex} := by
  let v₀ : ι := Classical.arbitrary ι
  have : PathConnectedSpace L.Realization :=
    L.pathConnectedSpace_realization_of_edgePath v₀ (fun v ↦ hconn v₀ v)
  exact (subcomplexPolyhedronHomeomorph hLK).toHomotopyEquiv.pathConnectedSpace

/-- If `L ≤ K` is edge-path connected on a nonempty vertex type, its open simplicial neighborhood
`K.openSimplicialNeighborhood L` is path-connected. -/
theorem pathConnectedSpace_openSimplicialNbhd_of_edgePath [Nonempty ι] (hLK : L ≤ K)
    (hconn : ∀ u v : ι, Nonempty (L.EdgePath u v)) :
    PathConnectedSpace (K.openSimplicialNeighborhood L.toPreAbstractSimplicialComplex) :=
  (openSimplicialNbhd_pathConnectedSpace_iff K L.toPreAbstractSimplicialComplex).mpr
    (pathConnectedSpace_polyhedron_of_edgePath hLK hconn)

end SubcomplexEdgePathRealization

/-! ### Section 5: Non-vacuity witnesses on `⊤ : AbstractSimplicialComplex (Fin 3)` -/

noncomputable section NonVacuityWitnesses

/-- A nontrivial connected subcomplex of `⊤ : AbstractSimplicialComplex (Fin 3)` consisting of the
two edges `{0, 1}` and `{1, 2}`. -/
private def witnessSubcomplex : AbstractSimplicialComplex (Fin 3) :=
  TauCeti.AbstractSimplicialComplex.ofGenerators {{0, 1}, {1, 2}} fun v ↦ by
    fin_cases v
    · exact ⟨{0, 1}, by simp, by simp⟩
    · exact ⟨{0, 1}, by simp, by simp⟩
    · exact ⟨{1, 2}, by simp, by simp⟩

/-- `witnessSubcomplex` is a subcomplex of `⊤ : AbstractSimplicialComplex (Fin 3)`. -/
private theorem witnessSubcomplex_le_top :
    witnessSubcomplex ≤ (⊤ : AbstractSimplicialComplex (Fin 3)) := le_top

/-- The pair `{0, 1}` spans an edge in `witnessSubcomplex`. -/
private theorem witnessSubcomplex_isEdge_01 : witnessSubcomplex.IsEdge 0 1 :=
  witnessSubcomplex.isEdge_iff.mpr ⟨{0, 1}, TauCeti.AbstractSimplicialComplex.mem_ofGenerators.mpr
    ⟨⟨0, by simp⟩, {0, 1}, by simp, Finset.Subset.rfl⟩, by simp, by simp⟩

/-- The pair `{1, 2}` spans an edge in `witnessSubcomplex`. -/
private theorem witnessSubcomplex_isEdge_12 : witnessSubcomplex.IsEdge 1 2 :=
  witnessSubcomplex.isEdge_iff.mpr ⟨{1, 2}, TauCeti.AbstractSimplicialComplex.mem_ofGenerators.mpr
    ⟨⟨1, by simp⟩, {1, 2}, by simp, Finset.Subset.rfl⟩, by simp, by simp⟩

/-- Every pair of vertices in `witnessSubcomplex` is connected by an edge path. -/
private theorem witnessSubcomplex_edge_path_connected (u v : Fin 3) :
    Nonempty (witnessSubcomplex.EdgePath u v) := by
  have h01 := witnessSubcomplex_isEdge_01; have h12 := witnessSubcomplex_isEdge_12
  fin_cases u <;> fin_cases v <;> first
    | exact ⟨.nil⟩ | exact ⟨.cons h01 .nil⟩ | exact ⟨.cons h01 (.cons h12 .nil)⟩
    | exact ⟨.cons h01.symm .nil⟩ | exact ⟨.cons h12 .nil⟩
    | exact ⟨.cons h12.symm (.cons h01.symm .nil)⟩ | exact ⟨.cons h12.symm .nil⟩

/-- Witness that the open simplicial neighborhood of `witnessSubcomplex` inside
`(⊤ : AbstractSimplicialComplex (Fin 3)).Realization` is path-connected. -/
private theorem witnessSubcomplex_pathConnectedSpace_openSimplicialNbhd :
    PathConnectedSpace ((⊤ : AbstractSimplicialComplex (Fin 3)).openSimplicialNeighborhood
      witnessSubcomplex.toPreAbstractSimplicialComplex) :=
  pathConnectedSpace_openSimplicialNbhd_of_edgePath witnessSubcomplex_le_top
    witnessSubcomplex_edge_path_connected

private def witnessRealization : (⊤ : AbstractSimplicialComplex (Fin 3)).Realization :=
  (⊤ : AbstractSimplicialComplex (Fin 3)).faceInclusion ⟨Finset.univ, ⟨0, Finset.mem_univ 0⟩⟩
    (StandardSimplex.lineMap (vertexSimplexPoint (Finset.mem_univ 0))
      (vertexSimplexPoint (Finset.mem_univ 2)) ⟨1 / 4, by norm_num, by norm_num⟩)

private theorem witnessRealization_val :
    (witnessRealization : Fin 3 →₀ ℝ) =
      (3 / 4 : ℝ) • Finsupp.single 0 1 + (1 / 4 : ℝ) • Finsupp.single 2 1 := by
  dsimp [witnessRealization]
  rw [AbstractSimplicialComplex.faceInclusion_val, StandardSimplex.coe_lineMap,
    AffineMap.lineMap_apply_module]
  change (1 - (1 / 4 : ℝ)) • Finsupp.single (0 : Fin 3) (1 : ℝ) +
    (1 / 4 : ℝ) • Finsupp.single (2 : Fin 3) (1 : ℝ) = _
  norm_num

/-- Concrete point `(3/4) e₀ + (1/4) e₂` in the open simplicial neighborhood of
`witnessSubcomplex` inside `(⊤ : AbstractSimplicialComplex (Fin 3)).Realization`. -/
private def witnessNbhdPoint :
    (⊤ : AbstractSimplicialComplex (Fin 3)).openSimplicialNeighborhood
      witnessSubcomplex.toPreAbstractSimplicialComplex :=
  ⟨witnessRealization, by
    rw [mem_openSimplicialNeighborhood_iff]
    refine ⟨{0}, witnessSubcomplex.singleton_mem 0, fun v ↦ ?_⟩
    fin_cases v
    · refine ⟨fun _ w ↦ ?_, fun _ ↦ Finset.mem_singleton_self 0⟩
      fin_cases w <;> simp [witnessRealization_val] <;> norm_num
    · exact ⟨fun h ↦ by simp at h, fun h ↦ by
        have h0 := h 0; simp [witnessRealization_val] at h0; norm_num at h0⟩
    · exact ⟨fun h ↦ by simp at h, fun h ↦ by
        have h0 := h 0; simp [witnessRealization_val] at h0; norm_num at h0⟩⟩

/-- `witnessNbhdPoint` does not lie in the polyhedron of `witnessSubcomplex`. -/
private theorem witnessNbhdPoint_notMem_polyhedron :
    (witnessNbhdPoint : (⊤ : AbstractSimplicialComplex (Fin 3)).Realization) ∉
      {y : (⊤ : AbstractSimplicialComplex (Fin 3)).Realization |
        y.1.support ∈ witnessSubcomplex.toPreAbstractSimplicialComplex} := by
  intro hmem; change (witnessRealization : Fin 3 →₀ ℝ).support ∈ witnessSubcomplex at hmem
  have h0 : (0 : Fin 3) ∈ (witnessRealization : Fin 3 →₀ ℝ).support := by
    rw [Finsupp.mem_support_iff, witnessRealization_val]; simp
  have h2 : (2 : Fin 3) ∈ (witnessRealization : Fin 3 →₀ ℝ).support := by
    rw [Finsupp.mem_support_iff, witnessRealization_val]; simp
  have h02 : ({0, 2} : Finset (Fin 3)) ∈ witnessSubcomplex :=
    witnessSubcomplex.isRelLowerSet_faces.mem_of_le hmem (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption) ⟨0, by simp⟩
  rw [witnessSubcomplex, TauCeti.AbstractSimplicialComplex.mem_ofGenerators] at h02
  rcases h02 with ⟨_, t, ht, hsubt⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
  rcases ht with rfl | rfl
  · have : (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := hsubt (by simp); simp at this
  · have : (0 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) := hsubt (by simp); simp at this

/-- Explicit retraction idempotence witnessed at `witnessNbhdPoint`. -/
private theorem witnessNbhdPoint_retraction_idempotent :
    ((⊤ : AbstractSimplicialComplex (Fin 3)).openSimplicialNeighborhoodRetraction
        witnessSubcomplex.toPreAbstractSimplicialComplex)
      (ContinuousMap.inclusion
        ((⊤ : AbstractSimplicialComplex (Fin 3)).setOf_support_mem_subset_openSimplicialNeighborhood
          witnessSubcomplex.toPreAbstractSimplicialComplex)
        (((⊤ : AbstractSimplicialComplex (Fin 3)).openSimplicialNeighborhoodRetraction
          witnessSubcomplex.toPreAbstractSimplicialComplex) witnessNbhdPoint)) =
      ((⊤ : AbstractSimplicialComplex (Fin 3)).openSimplicialNeighborhoodRetraction
        witnessSubcomplex.toPreAbstractSimplicialComplex) witnessNbhdPoint :=
  openSimplicialNbhd_retraction_idem_apply (⊤ : AbstractSimplicialComplex (Fin 3))
    witnessSubcomplex.toPreAbstractSimplicialComplex witnessNbhdPoint

/-- Explicit barycentric-subdivision edge-path transport of `0 — 1 — 2` along
`witnessSubcomplex ≤ ⊤`. -/
private def witnessSubdivisionTransportedPath :
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      (⊤ : AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex).EdgePath
      (TauCeti.PreAbstractSimplicialComplex.SimplicialMap.barycentricSubdivisionMap
        (SimplicialMap.inclusion
          (toPreAbstractSimplicialComplex_le_iff.mpr witnessSubcomplex_le_top))
        (vertexFace witnessSubcomplex 0))
      (TauCeti.PreAbstractSimplicialComplex.SimplicialMap.barycentricSubdivisionMap
        (SimplicialMap.inclusion
          (toPreAbstractSimplicialComplex_le_iff.mpr witnessSubcomplex_le_top))
        (vertexFace witnessSubcomplex 2)) :=
  subdivisionMapEdgePath
    (SimplicialMap.inclusion (toPreAbstractSimplicialComplex_le_iff.mpr witnessSubcomplex_le_top))
    (edgePathToBarycentricSubdivision
      (EdgePath.cons witnessSubcomplex_isEdge_01 (EdgePath.cons witnessSubcomplex_isEdge_12 .nil)))

/-- Compatibility of `witnessSubdivisionTransportedPath` with the direct 2-step subdivision
in `⊤ : AbstractSimplicialComplex (Fin 3)`. -/
private theorem witnessSubdivisionTransportedPath_heq :
    HEq witnessSubdivisionTransportedPath
      (edgePathToBarycentricSubdivision
        (simplicialMapEdgePath
          (SimplicialMap.inclusion
            (toPreAbstractSimplicialComplex_le_iff.mpr witnessSubcomplex_le_top))
          (EdgePath.cons witnessSubcomplex_isEdge_01
            (EdgePath.cons witnessSubcomplex_isEdge_12 .nil)))) :=
  subdivisionMap_edgePathToBarycentricSubdivision_heq _ _

end NonVacuityWitnesses

end PaperLib.AlgebraicTopology.SubdivEdgePathDGInterop
