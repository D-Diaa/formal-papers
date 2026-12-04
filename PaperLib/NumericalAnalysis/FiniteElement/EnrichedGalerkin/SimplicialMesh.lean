module

public import PaperLib.NumericalAnalysis.FiniteElement.CrouzeixRaviart
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Simplicial Meshes and Local Affine Vector Spaces for Enriched Galerkin Methods

Reusable simplicial finite element mesh geometry and local `[P_1(K)]^d` affine vector space
operators for Enriched Galerkin (EG) methods:

1. **Simplicial mesh and facet geometry**: `SimplicialMesh` storing lightweight element simplex
   data, diameters, measures, elementwise exact affine divergence identities
   (`FiniteElement.HasAffineDivergenceIdentity`), and indexed interior and boundary facet data,
   together with `ConformingSimplicialMesh` adding positive element face areas, unit element
   outward normals, simplex-vertex diameter coupling, and face-index incidence compatibility for
   interior and boundary facets, as well as `SimplicialMesh.meshSize`, `SimplicialMesh.facetSize`,
   `SimplicialMesh.facetMeasure`, `SimplicialMesh.facetCentroid`, `SimplicialMesh.facetNormal`,
   and the exact simplex divergence flux identity `div_volume_eq_boundary_flux`.
2. **Local affine vector fields and exact simplicial quadrature**: `LocalAffineVec d`,
   elementwise Jacobian `localAffineGrad` and divergence `localAffineDiv`, exact `P_1(K)`
   barycenter-and-vertex `L^2(K)` inner product `localVecInner`, and Frobenius gradient inner
   product `localGradInner`.

## Main declarations

* `FiniteElement.EnrichedGalerkin.SimplicialMesh`,
  `FiniteElement.EnrichedGalerkin.SimplicialMesh.meshSize`,
  `FiniteElement.EnrichedGalerkin.SimplicialMesh.meshSize_def`,
  `FiniteElement.EnrichedGalerkin.SimplicialMesh.meshSize_pos`,
  `FiniteElement.EnrichedGalerkin.SimplicialMesh.elemDiam_le_meshSize`,
  `FiniteElement.EnrichedGalerkin.SimplicialMesh.facetSize`,
  `FiniteElement.EnrichedGalerkin.SimplicialMesh.facetMeasure`,
  `FiniteElement.EnrichedGalerkin.SimplicialMesh.facetCentroid`,
  `FiniteElement.EnrichedGalerkin.SimplicialMesh.facetNormal`,
  `FiniteElement.EnrichedGalerkin.ConformingSimplicialMesh`,
  `FiniteElement.EnrichedGalerkin.ConformingSimplicialMesh.dist_points_le_elemDiam`,
  `FiniteElement.EnrichedGalerkin.ConformingSimplicialMesh.intFaceBarycenter_eq`,
  `FiniteElement.EnrichedGalerkin.ConformingSimplicialMesh.intFaceArea_eq`,
  `FiniteElement.EnrichedGalerkin.ConformingSimplicialMesh.intOutwardNormal_add_eq_zero`,
  `FiniteElement.EnrichedGalerkin.div_volume_eq_boundary_flux`.
* `FiniteElement.EnrichedGalerkin.LocalAffineVec`,
  `FiniteElement.EnrichedGalerkin.localAffineGrad`,
  `FiniteElement.EnrichedGalerkin.localAffineDiv`,
  `FiniteElement.EnrichedGalerkin.localVecInner`,
  `FiniteElement.EnrichedGalerkin.localGradInner`.
-/

public section

namespace FiniteElement.EnrichedGalerkin

open scoped InnerProductSpace Matrix.Norms.Frobenius

universe u₁ u₂ u₃

/-! ### 1. Simplicial Mesh and Facet Geometry -/

section MeshGeometry

/-- Simplicial mesh in `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) with element simplices, diameters,
measures, exact elementwise affine divergence identities, and oriented interior and boundary
facets. -/
structure SimplicialMesh (d : ℕ) [NeZero d]
    (Elem : Type u₁) (IntFacet : Type u₂) (BdryFacet : Type u₃) where
  /-- Nondegenerate `d`-simplex associated with each mesh element. -/
  simplex : Elem → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d
  /-- Element diameter `h_K > 0`. -/
  elemDiam : Elem → ℝ
  /-- Positivity of element diameters. -/
  elemDiam_pos : ∀ K, 0 < elemDiam K
  /-- Element `d`-dimensional volume `|K| > 0`. -/
  elemMeasure : Elem → ℝ
  /-- Positivity of element volumes. -/
  elemMeasure_pos : ∀ K, 0 < elemMeasure K
  /-- Element `(d - 1)`-dimensional facet areas `|F_{K,i}|` indexed by opposite vertex `i`. -/
  elemFaceArea : Elem → Fin (d + 1) → ℝ
  /-- Element outward unit normals `n_{K,i}` indexed by opposite vertex `i`. -/
  elemOutwardNormal : Elem → Fin (d + 1) → EuclideanSpace ℝ (Fin d)
  /-- Exact simplicial divergence identity on every mesh element `K`. -/
  hasAffineDiv : ∀ K, FiniteElement.HasAffineDivergenceIdentity
    (simplex K) (elemMeasure K) (elemFaceArea K) (elemOutwardNormal K)
  /-- Positive-side element `K_e^+` incident to an interior facet `e`. -/
  intElemPos : IntFacet → Elem
  /-- Negative-side element `K_e^-` incident to an interior facet `e`. -/
  intElemNeg : IntFacet → Elem
  /-- Unit normal `n_e` pointing from `K_e^+` toward `K_e^-`. -/
  intNormal : IntFacet → EuclideanSpace ℝ (Fin d)
  /-- Unit Euclidean norm of every interior facet normal. -/
  norm_intNormal : ∀ e, ‖intNormal e‖ = 1
  /-- Characteristic diameter `h_e > 0` of an interior facet `e`. -/
  intFacetSize : IntFacet → ℝ
  /-- Positivity of interior facet diameters. -/
  intFacetSize_pos : ∀ e, 0 < intFacetSize e
  /-- `(d - 1)`-dimensional measure `|e| > 0` of an interior facet `e`. -/
  intFacetMeasure : IntFacet → ℝ
  /-- Positivity of interior facet measures. -/
  intFacetMeasure_pos : ∀ e, 0 < intFacetMeasure e
  /-- Barycenter `m_e` of an interior facet `e`. -/
  intFacetCentroid : IntFacet → EuclideanSpace ℝ (Fin d)
  /-- Element `K_e` incident to a boundary facet `e`. -/
  bdryElem : BdryFacet → Elem
  /-- Outward unit normal `n_e` on a boundary facet `e`. -/
  bdryNormal : BdryFacet → EuclideanSpace ℝ (Fin d)
  /-- Unit Euclidean norm of every boundary facet normal. -/
  norm_bdryNormal : ∀ e, ‖bdryNormal e‖ = 1
  /-- Characteristic diameter `h_e > 0` of a boundary facet `e`. -/
  bdryFacetSize : BdryFacet → ℝ
  /-- Positivity of boundary facet diameters. -/
  bdryFacetSize_pos : ∀ e, 0 < bdryFacetSize e
  /-- `(d - 1)`-dimensional measure `|e| > 0` of a boundary facet `e`. -/
  bdryFacetMeasure : BdryFacet → ℝ
  /-- Positivity of boundary facet measures. -/
  bdryFacetMeasure_pos : ∀ e, 0 < bdryFacetMeasure e
  /-- Barycenter `m_e` of a boundary facet `e`. -/
  bdryFacetCentroid : BdryFacet → EuclideanSpace ℝ (Fin d)

namespace SimplicialMesh

variable {d : ℕ} [NeZero d] {Elem : Type u₁} {IntFacet : Type u₂} {BdryFacet : Type u₃}

/-- Global mesh size `h = max_{K} h_K` for a finite nonempty simplicial mesh. -/
noncomputable def meshSize (M : SimplicialMesh d Elem IntFacet BdryFacet)
    [Fintype Elem] [Nonempty Elem] : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty M.elemDiam

theorem meshSize_def (M : SimplicialMesh d Elem IntFacet BdryFacet)
    [Fintype Elem] [Nonempty Elem] :
    M.meshSize = Finset.sup' Finset.univ Finset.univ_nonempty M.elemDiam := by
  unfold meshSize; rfl

/-- Positivity of `M.meshSize`. -/
theorem meshSize_pos (M : SimplicialMesh d Elem IntFacet BdryFacet)
    [Fintype Elem] [Nonempty Elem] : 0 < M.meshSize := by
  obtain ⟨K⟩ := ‹Nonempty Elem›
  exact lt_of_lt_of_le (M.elemDiam_pos K)
    (Finset.le_sup' M.elemDiam (Finset.mem_univ K))

/-- Every element diameter is bounded above by `M.meshSize`. -/
theorem elemDiam_le_meshSize (M : SimplicialMesh d Elem IntFacet BdryFacet)
    [Fintype Elem] [Nonempty Elem] (K : Elem) : M.elemDiam K ≤ M.meshSize :=
  Finset.le_sup' M.elemDiam (Finset.mem_univ K)

/-- Characteristic diameter `h_e` on all interior and boundary facets `IntFacet ⊕ BdryFacet`. -/
def facetSize (M : SimplicialMesh d Elem IntFacet BdryFacet) : IntFacet ⊕ BdryFacet → ℝ :=
  Sum.elim M.intFacetSize M.bdryFacetSize

theorem facetSize_def (M : SimplicialMesh d Elem IntFacet BdryFacet) :
    M.facetSize = Sum.elim M.intFacetSize M.bdryFacetSize := by unfold facetSize; rfl
@[simp, grind =] theorem facetSize_inl (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (e : IntFacet) : M.facetSize (Sum.inl e) = M.intFacetSize e := by unfold facetSize; rfl
@[simp, grind =] theorem facetSize_inr (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (e : BdryFacet) : M.facetSize (Sum.inr e) = M.bdryFacetSize e := by unfold facetSize; rfl

/-- Positivity of `M.facetSize` on every interior or boundary facet. -/
theorem facetSize_pos (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (e : IntFacet ⊕ BdryFacet) : 0 < M.facetSize e := by
  cases e with
  | inl e => exact M.intFacetSize_pos e
  | inr e => exact M.bdryFacetSize_pos e

/-- `(d - 1)`-dimensional measure `|e|` on all interior and boundary facets. -/
def facetMeasure (M : SimplicialMesh d Elem IntFacet BdryFacet) : IntFacet ⊕ BdryFacet → ℝ :=
  Sum.elim M.intFacetMeasure M.bdryFacetMeasure

theorem facetMeasure_def (M : SimplicialMesh d Elem IntFacet BdryFacet) :
    M.facetMeasure = Sum.elim M.intFacetMeasure M.bdryFacetMeasure := by
  unfold facetMeasure; rfl
@[simp, grind =] theorem facetMeasure_inl (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (e : IntFacet) : M.facetMeasure (Sum.inl e) = M.intFacetMeasure e := by unfold facetMeasure; rfl
@[simp, grind =] theorem facetMeasure_inr (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (e : BdryFacet) : M.facetMeasure (Sum.inr e) = M.bdryFacetMeasure e := by
  unfold facetMeasure; rfl

/-- Positivity of `M.facetMeasure` on every interior or boundary facet. -/
theorem facetMeasure_pos (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (e : IntFacet ⊕ BdryFacet) : 0 < M.facetMeasure e := by
  cases e with
  | inl e => exact M.intFacetMeasure_pos e
  | inr e => exact M.bdryFacetMeasure_pos e

/-- Facet centroid `m_e` on all interior and boundary facets. -/
def facetCentroid (M : SimplicialMesh d Elem IntFacet BdryFacet) :
    IntFacet ⊕ BdryFacet → EuclideanSpace ℝ (Fin d) :=
  Sum.elim M.intFacetCentroid M.bdryFacetCentroid

theorem facetCentroid_def (M : SimplicialMesh d Elem IntFacet BdryFacet) :
    M.facetCentroid = Sum.elim M.intFacetCentroid M.bdryFacetCentroid := by
  unfold facetCentroid; rfl
@[simp, grind =] theorem facetCentroid_inl (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (e : IntFacet) : M.facetCentroid (Sum.inl e) = M.intFacetCentroid e := by
  unfold facetCentroid; rfl
@[simp, grind =] theorem facetCentroid_inr (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (e : BdryFacet) : M.facetCentroid (Sum.inr e) = M.bdryFacetCentroid e := by
  unfold facetCentroid; rfl

/-- Unit facet normal `n_e` on all interior and boundary facets. -/
def facetNormal (M : SimplicialMesh d Elem IntFacet BdryFacet) :
    IntFacet ⊕ BdryFacet → EuclideanSpace ℝ (Fin d) :=
  Sum.elim M.intNormal M.bdryNormal

theorem facetNormal_def (M : SimplicialMesh d Elem IntFacet BdryFacet) :
    M.facetNormal = Sum.elim M.intNormal M.bdryNormal := by unfold facetNormal; rfl
@[simp, grind =] theorem facetNormal_inl (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (e : IntFacet) : M.facetNormal (Sum.inl e) = M.intNormal e := by unfold facetNormal; rfl
@[simp, grind =] theorem facetNormal_inr (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (e : BdryFacet) : M.facetNormal (Sum.inr e) = M.bdryNormal e := by unfold facetNormal; rfl

/-- Unit Euclidean norm of `M.facetNormal` on every facet. -/
theorem norm_facetNormal (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (e : IntFacet ⊕ BdryFacet) : ‖M.facetNormal e‖ = 1 := by
  cases e with
  | inl e => exact M.norm_intNormal e
  | inr e => exact M.norm_bdryNormal e

end SimplicialMesh

end MeshGeometry

/-! ### 2. Local Affine Vector Fields and Exact Simplicial Quadrature -/

section LocalAffineSpace

variable {d : ℕ}

/-- Vector-valued affine maps `EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d)`
representing `[P_1(K)]^d` on a `d`-simplex `K`. -/
abbrev LocalAffineVec (d : ℕ) :=
  EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d)

/-- Constant Jacobian matrix `(∇v)_{r, c} = ∂_c v_r` of a local affine vector field `v`. -/
noncomputable def localAffineGrad (v : LocalAffineVec d) : Matrix (Fin d) (Fin d) ℝ :=
  FiniteElement.affineGradMatrix v

theorem localAffineGrad_def (v : LocalAffineVec d) :
    localAffineGrad v = FiniteElement.affineGradMatrix v := by unfold localAffineGrad; rfl
@[simp, grind =] theorem localAffineGrad_apply (v : LocalAffineVec d) (r c : Fin d) :
    localAffineGrad v r c = (v.linear (EuclideanSpace.single c (1 : ℝ))).ofLp r := by
  unfold localAffineGrad; rfl
@[simp] theorem localAffineGrad_zero : localAffineGrad (0 : LocalAffineVec d) = 0 := by
  unfold localAffineGrad; exact FiniteElement.affineGradMatrix_zero
@[simp] theorem localAffineGrad_add (u v : LocalAffineVec d) :
    localAffineGrad (u + v) = localAffineGrad u + localAffineGrad v := by
  unfold localAffineGrad; exact FiniteElement.affineGradMatrix_add u v
@[simp] theorem localAffineGrad_smul (c : ℝ) (v : LocalAffineVec d) :
    localAffineGrad (c • v) = c • localAffineGrad v := by
  unfold localAffineGrad; exact FiniteElement.affineGradMatrix_smul c v
@[simp] theorem localAffineGrad_neg (v : LocalAffineVec d) :
    localAffineGrad (-v) = -localAffineGrad v := by
  rw [← neg_one_smul ℝ v, localAffineGrad_smul, neg_one_smul]
@[simp] theorem localAffineGrad_sub (u v : LocalAffineVec d) :
    localAffineGrad (u - v) = localAffineGrad u - localAffineGrad v := by
  rw [sub_eq_add_neg, localAffineGrad_add, localAffineGrad_neg, ← sub_eq_add_neg]

/-- Constant scalar divergence `∇ · v = tr(∇v)` of a local affine vector field `v`. -/
noncomputable def localAffineDiv (v : LocalAffineVec d) : ℝ :=
  Matrix.trace (localAffineGrad v)

theorem localAffineDiv_def (v : LocalAffineVec d) :
    localAffineDiv v = Matrix.trace (localAffineGrad v) := by unfold localAffineDiv; rfl
theorem localAffineDiv_eq_sum (v : LocalAffineVec d) :
    localAffineDiv v = ∑ r : Fin d, localAffineGrad v r r := by unfold localAffineDiv; rfl
@[simp] theorem localAffineDiv_zero : localAffineDiv (0 : LocalAffineVec d) = 0 := by
  simp [localAffineDiv_def]
@[simp] theorem localAffineDiv_add (u v : LocalAffineVec d) :
    localAffineDiv (u + v) = localAffineDiv u + localAffineDiv v := by
  simp [localAffineDiv_def]
@[simp] theorem localAffineDiv_smul (c : ℝ) (v : LocalAffineVec d) :
    localAffineDiv (c • v) = c * localAffineDiv v := by
  simp [localAffineDiv_def]
@[simp] theorem localAffineDiv_neg (v : LocalAffineVec d) :
    localAffineDiv (-v) = -localAffineDiv v := by
  simp [localAffineDiv_def]
@[simp] theorem localAffineDiv_sub (u v : LocalAffineVec d) :
    localAffineDiv (u - v) = localAffineDiv u - localAffineDiv v := by
  simp [localAffineDiv_def]

/-- Exact simplicial divergence identity on every element `K` of a `SimplicialMesh`:
`|K| · div(v) = ∑ i, |F_{K,i}| · ⟪v(m_{K,i}), n_{K,i}⟫_ℝ`. -/
theorem div_volume_eq_boundary_flux [NeZero d]
    {Elem : Type u₁} {IntFacet : Type u₂} {BdryFacet : Type u₃}
    (M : SimplicialMesh d Elem IntFacet BdryFacet) (K : Elem) (v : LocalAffineVec d) :
    M.elemMeasure K * localAffineDiv v =
      ∑ i : Fin (d + 1), M.elemFaceArea K i *
        ⟪v (FiniteElement.crFaceBarycenter (M.simplex K) i), M.elemOutwardNormal K i⟫_ℝ := by
  have hcomp : ∀ r : Fin d,
      M.elemMeasure K * localAffineGrad v r r =
        ∑ i : Fin (d + 1), M.elemFaceArea K i *
          (v (FiniteElement.crFaceBarycenter (M.simplex K) i)).ofLp r *
          (M.elemOutwardNormal K i).ofLp r := by
    intro r
    have hg := M.hasAffineDiv K (FiniteElement.affineComp v r)
    have hgr := congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w.ofLp r) hg
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
      FiniteElement.affineComp_apply] at hgr
    rw [localAffineGrad_def, FiniteElement.affineGradMatrix_row_eq_affineGrad]
    exact hgr
  rw [localAffineDiv_eq_sum, Finset.mul_sum]
  simp_rw [hcomp, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

/-- Exact simplicial $L^2(K)$ inner product on `[P_1(K)]^d` via barycenter-and-vertex quadrature:
`|K| · (⟪u(x_T), v(x_T)⟫ + ((d + 1)(d + 2))⁻¹ ∑_i ⟪u(a_i) - u(x_T), v(a_i) - v(x_T)⟫)`. -/
noncomputable def localVecInner (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (vol : ℝ) (u v : LocalAffineVec d) : ℝ :=
  let xT := FiniteElement.simplexBarycenter T
  vol * (⟪u xT, v xT⟫_ℝ +
    (((d : ℝ) + 1) * ((d : ℝ) + 2))⁻¹ *
      ∑ i : Fin (d + 1), ⟪u (T.points i) - u xT, v (T.points i) - v xT⟫_ℝ)

theorem localVecInner_def (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (vol : ℝ) (u v : LocalAffineVec d) :
    localVecInner T vol u v =
      let xT := FiniteElement.simplexBarycenter T
      vol * (⟪u xT, v xT⟫_ℝ +
        (((d : ℝ) + 1) * ((d : ℝ) + 2))⁻¹ *
          ∑ i : Fin (d + 1), ⟪u (T.points i) - u xT, v (T.points i) - v xT⟫_ℝ) := by
  unfold localVecInner; rfl

theorem localVecInner_symm (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (vol : ℝ) (u v : LocalAffineVec d) :
    localVecInner T vol u v = localVecInner T vol v u := by
  simp only [localVecInner]
  congr 1; rw [real_inner_comm]
  congr 1; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ real_inner_comm _ _

@[simp] theorem localVecInner_zero_left (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (vol : ℝ) (v : LocalAffineVec d) : localVecInner T vol 0 v = 0 := by
  simp [localVecInner]

@[simp] theorem localVecInner_zero_right (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (vol : ℝ) (u : LocalAffineVec d) : localVecInner T vol u 0 = 0 := by
  rw [localVecInner_symm, localVecInner_zero_left]

theorem localVecInner_add_left (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (vol : ℝ) (u₁ u₂ v : LocalAffineVec d) :
    localVecInner T vol (u₁ + u₂) v = localVecInner T vol u₁ v + localVecInner T vol u₂ v := by
  simp only [localVecInner, FunLike.coe_add, Pi.add_apply]
  have hsub : ∀ i : Fin (d + 1),
      u₁ (T.points i) + u₂ (T.points i) -
        (u₁ (FiniteElement.simplexBarycenter T) + u₂ (FiniteElement.simplexBarycenter T)) =
      (u₁ (T.points i) - u₁ (FiniteElement.simplexBarycenter T)) +
        (u₂ (T.points i) - u₂ (FiniteElement.simplexBarycenter T)) := fun i ↦ by abel
  simp_rw [hsub, inner_add_left, Finset.sum_add_distrib]
  ring

theorem localVecInner_smul_left (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (vol c : ℝ) (u v : LocalAffineVec d) :
    localVecInner T vol (c • u) v = c * localVecInner T vol u v := by
  simp only [localVecInner, FunLike.coe_smul, Pi.smul_apply]
  have hsub : ∀ i : Fin (d + 1),
      c • u (T.points i) - c • u (FiniteElement.simplexBarycenter T) =
        c • (u (T.points i) - u (FiniteElement.simplexBarycenter T)) := fun i ↦ by
    rw [smul_sub]
  simp_rw [hsub, inner_smul_left, conj_trivial, ← Finset.mul_sum]
  ring

/-- Nonnegativity of `localVecInner T vol u u` for `0 ≤ vol`. -/
theorem localVecInner_self_nonneg (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {vol : ℝ} (hvol : 0 ≤ vol) (u : LocalAffineVec d) :
    0 ≤ localVecInner T vol u u := by
  simp only [localVecInner]
  refine mul_nonneg hvol (add_nonneg (real_inner_self_nonneg) (mul_nonneg ?_ ?_))
  · positivity
  · exact Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg

/-- Exact simplicial gradient inner product `|K| · (∇u : ∇v)` on `[P_1(K)]^d`. -/
noncomputable def localGradInner (vol : ℝ) (u v : LocalAffineVec d) : ℝ :=
  vol * ∑ r : Fin d, ∑ c : Fin d, localAffineGrad u r c * localAffineGrad v r c

theorem localGradInner_def (vol : ℝ) (u v : LocalAffineVec d) :
    localGradInner vol u v =
      vol * ∑ r : Fin d, ∑ c : Fin d, localAffineGrad u r c * localAffineGrad v r c := by
  unfold localGradInner; rfl

/-- `localGradInner` via Frobenius inner product `⟪localAffineGrad u, localAffineGrad v⟫_ℝ`. -/
theorem localGradInner_eq_frobenius (vol : ℝ) (u v : LocalAffineVec d) :
    localGradInner vol u v = vol * ⟪localAffineGrad u, localAffineGrad v⟫_ℝ := by
  rw [localGradInner_def, Matrix.frobenius_real_inner_eq_sum_mul]

/-- Self-inner product `localGradInner vol u u` in terms of the squared Frobenius norm. -/
theorem localGradInner_self_eq_norm_sq (vol : ℝ) (u : LocalAffineVec d) :
    localGradInner vol u u = vol * ‖localAffineGrad u‖ ^ 2 := by
  rw [localGradInner_eq_frobenius, real_inner_self_eq_norm_sq]

theorem localGradInner_symm (vol : ℝ) (u v : LocalAffineVec d) :
    localGradInner vol u v = localGradInner vol v u := by
  rw [localGradInner_eq_frobenius, localGradInner_eq_frobenius, real_inner_comm]

@[simp] theorem localGradInner_zero_left (vol : ℝ) (v : LocalAffineVec d) :
    localGradInner vol 0 v = 0 := by simp [localGradInner_def]

@[simp] theorem localGradInner_zero_right (vol : ℝ) (u : LocalAffineVec d) :
    localGradInner vol u 0 = 0 := by simp [localGradInner_def]

theorem localGradInner_add_left (vol : ℝ) (u₁ u₂ v : LocalAffineVec d) :
    localGradInner vol (u₁ + u₂) v = localGradInner vol u₁ v + localGradInner vol u₂ v := by
  simp only [localGradInner_def, localAffineGrad_add, Matrix.add_apply, add_mul,
    Finset.sum_add_distrib, mul_add]

theorem localGradInner_smul_left (vol c : ℝ) (u v : LocalAffineVec d) :
    localGradInner vol (c • u) v = c * localGradInner vol u v := by
  simp only [localGradInner_def, localAffineGrad_smul, Matrix.smul_apply, smul_eq_mul,
    mul_assoc, ← Finset.mul_sum]
  ring

theorem localGradInner_self_nonneg {vol : ℝ} (hvol : 0 ≤ vol) (u : LocalAffineVec d) :
    0 ≤ localGradInner vol u u := by
  rw [localGradInner_self_eq_norm_sq]; positivity

end LocalAffineSpace

end FiniteElement.EnrichedGalerkin
