module

public import PaperLib.Geometry.Polygon.OrientedArea
public import PaperLib.NumericalAnalysis.FiniteElement.PolynomialInverse
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Geometry.Polygon.Simple

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Contour.Cycle.Polygon
import TauCeti.Analysis.Green.Examples.CurveArea.Jordan
import TauCeti.Analysis.Green.Jordan
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Simple Planar Polygonal Elements, Boundary Integrals, and Star-Ball Estimates

This module establishes the reusable planar polygonal finite-element geometry and local trace,
inverse, and polynomial approximation infrastructure on `EuclideanSpace ℝ (Fin 2)` for Weak
Galerkin (WG) finite element methods on general convex and nonconvex polygonal partitions:

1. **Simple planar polygonal elements & edge integrals**:
   `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.Vec2`, `vec2EquivComplex`, edge length
   `edgeLength`, unit tangent `edgeTangent`, right-hand unit normal `edgeRawNormal`, oriented
   outward unit normal `outNormal`, signed edge-line affine distance `edgeLineFunc`, 1D arc-length
   edge integral `edgeIntegral`, boundary integral `frontierIntegral`, boundary $L^2$ inner product
   `frontierInner`, and squared boundary $L^2$ norm `frontierNormSq` on simple polygons
   `poly : Polygon Vec2 N` (`poly.IsSimple ℝ`).
2. **Polygonal element carrier & Gauss–Green identity**: `PolygonalElement N` pairing a simple
   planar $N$-gon (`3 ≤ N`) with its canonical bounded open Jordan interior `interiorSet`
   (`poly.openEnclosedRegion`) and Jordan orientation sign `orientationSign` satisfying the
   facet-by-facet Gauss–Green divergence identity `gauss_green`, proved from TauCeti's polygonal
   Jordan Green theorem.
3. **Star-ball shape regularity, trace inequality & polynomial inverse inequality**:
   `IsStarBallRegular` ($B(x_0, \rho h_T) \subseteq T^\circ \subseteq B(x_0, h_T)$ with
   outward edge altitudes $\langle p_i - x_0, n_i\rangle \ge \rho h_T$), the star-ball trace
   inequality $\|\varphi\|_{\partial T}^2 \le C (h_T^{-1} \|\varphi\|_{T^\circ}^2 +
   h_T \|\nabla\varphi\|_{T^\circ}^2)$ proved via Gauss–Green on the radial vector field
   $\varphi(x)^2 (x - x_0)$, the polynomial inverse and boundary trace inequalities
   $\|\nabla p\|_{T^\circ}^2 \le C h_T^{-2} \|p\|_{T^\circ}^2$ and
   $\|p\|_{\partial T}^2 \le C h_T^{-1} \|p\|_{T^\circ}^2$, and a concrete nonconvex dart
   polygon witness `dartPolygon`.

## Main declarations

* `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.Vec2`, `vec2EquivComplex`,
  `edgeLength`, `edgeTangent`, `edgeRawNormal`, `edgeLineFunc`, `edgeIntegral`,
  `frontierIntegral`, `frontierInner`, `frontierNormSq`.
* `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.PolygonalElement`,
  `PolygonalElement.interiorSet`, `PolygonalElement.isOpen_interiorSet`,
  `PolygonalElement.isBounded_interiorSet`, `PolygonalElement.orientationSign`,
  `PolygonalElement.orientationSign_sq`, `PolygonalElement.gauss_green`,
  `IsStarBallRegular`, `frontierNormSq_le_of_starBallRegular`,
  `exists_poly_grad_and_frontier_bound`, `dartPolygon`, `not_convex_dartPolygon`.
-/

public section

open _root_.FiniteElement

namespace PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin

open MeasureTheory Set
open scoped InnerProductSpace

/-! ### 1. Planar Euclidean Carrier and Edge/Frontier Integrals -/

/-- Canonical two-dimensional Euclidean coordinate space `EuclideanSpace ℝ (Fin 2)`. -/
abbrev Vec2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Canonical linear isometric equivalence between `Vec2` and `ℂ` identifying `(x₀, x₁)` with
`x₀ + x₁ * I`. -/
@[expose] noncomputable def vec2EquivComplex : Vec2 ≃ₗᵢ[ℝ] ℂ :=
  EuclideanGeometry.planeToComplexL2

section PolygonGeometry

variable {N : ℕ}

/-- Euclidean length `‖poly (finRotate N i) - poly i‖` of the `i`-th edge of `poly`. -/
noncomputable def edgeLength (poly : Polygon Vec2 N) (i : Fin N) : ℝ :=
  ‖poly (finRotate N i) - poly i‖

theorem edgeLength_def (poly : Polygon Vec2 N) (i : Fin N) :
    edgeLength poly i = ‖poly (finRotate N i) - poly i‖ := by rfl

theorem edgeLength_nonneg (poly : Polygon Vec2 N) (i : Fin N) : 0 ≤ edgeLength poly i :=
  norm_nonneg _

theorem edgeLength_pos_of_isSimple {poly : Polygon Vec2 N} (hs : poly.IsSimple ℝ) (i : Fin N) :
    0 < edgeLength poly i := by
  rw [edgeLength_def, norm_pos_iff, sub_ne_zero]
  exact (hs.hasNondegenerateEdges i).symm

/-- Unit tangent vector along the `i`-th edge of `poly`. -/
noncomputable def edgeTangent (poly : Polygon Vec2 N) (i : Fin N) : Vec2 :=
  (edgeLength poly i)⁻¹ • (poly (finRotate N i) - poly i)

theorem edgeTangent_def (poly : Polygon Vec2 N) (i : Fin N) :
    edgeTangent poly i = (edgeLength poly i)⁻¹ • (poly (finRotate N i) - poly i) := by rfl

/-- Right-hand unit normal vector `(t₁, -t₀)` orthogonal to `edgeTangent poly i`. -/
noncomputable def edgeRawNormal (poly : Polygon Vec2 N) (i : Fin N) : Vec2 :=
  !₂[(edgeTangent poly i) 1, -(edgeTangent poly i) 0]

theorem edgeRawNormal_def (poly : Polygon Vec2 N) (i : Fin N) :
    edgeRawNormal poly i = !₂[(edgeTangent poly i) 1, -(edgeTangent poly i) 0] := by rfl

theorem inner_edgeTangent_edgeRawNormal (poly : Polygon Vec2 N) (i : Fin N) :
    ⟪edgeTangent poly i, edgeRawNormal poly i⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [edgeRawNormal_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    RCLike.inner_apply, conj_trivial]
  ring

theorem norm_edgeRawNormal_of_isSimple {poly : Polygon Vec2 N} (hs : poly.IsSimple ℝ) (i : Fin N) :
    ‖edgeRawNormal poly i‖ = 1 := by
  have hlen : edgeLength poly i ≠ 0 := (edgeLength_pos_of_isSimple hs i).ne'
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  simp only [edgeRawNormal_def, edgeTangent_def, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
  have hsq : ‖poly (finRotate N i) - poly i‖ ^ 2 = edgeLength poly i ^ 2 := by rfl
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
  simp only [Real.norm_eq_abs, sq_abs] at hsq
  calc ((edgeLength poly i)⁻¹ * (poly (finRotate N i) - poly i) 1) ^ 2 +
        (-((edgeLength poly i)⁻¹ * (poly (finRotate N i) - poly i) 0)) ^ 2
    _ = ((edgeLength poly i) ^ 2)⁻¹ *
          ((poly (finRotate N i) - poly i) 0 ^ 2 + (poly (finRotate N i) - poly i) 1 ^ 2) := by
        ring
    _ = ((edgeLength poly i) ^ 2)⁻¹ * (edgeLength poly i) ^ 2 := by rw [hsq]
    _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hlen)

/-- Signed affine normal distance `⟪x - poly i, edgeRawNormal poly i⟫_ℝ` to the supporting line of
the `i`-th edge of `poly`. -/
noncomputable def edgeLineFunc (poly : Polygon Vec2 N) (i : Fin N) (x : Vec2) : ℝ :=
  ⟪x - poly i, edgeRawNormal poly i⟫_ℝ

theorem edgeLineFunc_def (poly : Polygon Vec2 N) (i : Fin N) (x : Vec2) :
    edgeLineFunc poly i x = ⟪x - poly i, edgeRawNormal poly i⟫_ℝ := by rfl

/-- `edgeLineFunc poly i` vanishes identically along the `i`-th edge segment. -/
theorem edgeLineFunc_apply_segment (poly : Polygon Vec2 N) (i : Fin N) (t : ℝ) :
    edgeLineFunc poly i ((1 - t) • poly i + t • poly (finRotate N i)) = 0 := by
  have hsub : (1 - t) • poly i + t • poly (finRotate N i) - poly i =
      (t * edgeLength poly i) • edgeTangent poly i := by
    rcases eq_or_ne (edgeLength poly i) 0 with h0 | hne
    · have hpt : poly (finRotate N i) - poly i = 0 := by
        rwa [edgeLength_def, norm_eq_zero] at h0
      have heq : poly (finRotate N i) = poly i := sub_eq_zero.mp hpt
      calc (1 - t) • poly i + t • poly (finRotate N i) - poly i
        _ = (1 - t) • poly i + t • poly i - poly i := by rw [heq]
        _ = 0 := by module
        _ = (t * 0) • edgeTangent poly i := by simp
        _ = (t * edgeLength poly i) • edgeTangent poly i := by rw [h0]
    · rw [edgeTangent_def, smul_smul, mul_assoc, mul_inv_cancel₀ hne, mul_one]
      module
  rw [edgeLineFunc_def, hsub, inner_smul_left, inner_edgeTangent_edgeRawNormal]
  simp

/-- Arc-length line integral `∫_{e_i} f ds` along the `i`-th edge of `poly`. -/
noncomputable def edgeIntegral (poly : Polygon Vec2 N) (i : Fin N) (f : Vec2 → ℝ) : ℝ :=
  edgeLength poly i * ∫ t in (0 : ℝ)..1, f ((1 - t) • poly i + t • poly (finRotate N i))

theorem edgeIntegral_def (poly : Polygon Vec2 N) (i : Fin N) (f : Vec2 → ℝ) :
    edgeIntegral poly i f =
      edgeLength poly i * ∫ t in (0 : ℝ)..1, f ((1 - t) • poly i + t • poly (finRotate N i)) := by
  rfl

@[simp]
theorem edgeIntegral_zero (poly : Polygon Vec2 N) (i : Fin N) :
    edgeIntegral poly i 0 = 0 := by
  simp [edgeIntegral_def]

theorem edgeIntegral_const_mul (poly : Polygon Vec2 N) (i : Fin N) (c : ℝ) (f : Vec2 → ℝ) :
    edgeIntegral poly i (fun x ↦ c * f x) = c * edgeIntegral poly i f := by
  simp only [edgeIntegral_def, intervalIntegral.integral_const_mul]
  ring

theorem edgeIntegral_add (poly : Polygon Vec2 N) (i : Fin N) {f g : Vec2 → ℝ}
    (hf : IntervalIntegrable (fun t ↦ f ((1 - t) • poly i + t • poly (finRotate N i))) volume 0 1)
    (hg : IntervalIntegrable (fun t ↦ g ((1 - t) • poly i + t • poly (finRotate N i))) volume 0 1) :
    edgeIntegral poly i (fun x ↦ f x + g x) = edgeIntegral poly i f + edgeIntegral poly i g := by
  simp only [edgeIntegral_def, intervalIntegral.integral_add hf hg, mul_add]

theorem edgeIntegral_sub (poly : Polygon Vec2 N) (i : Fin N) {f g : Vec2 → ℝ}
    (hf : IntervalIntegrable (fun t ↦ f ((1 - t) • poly i + t • poly (finRotate N i))) volume 0 1)
    (hg : IntervalIntegrable (fun t ↦ g ((1 - t) • poly i + t • poly (finRotate N i))) volume 0 1) :
    edgeIntegral poly i (fun x ↦ f x - g x) = edgeIntegral poly i f - edgeIntegral poly i g := by
  simp only [edgeIntegral_def, intervalIntegral.integral_sub hf hg, mul_sub]

theorem edgeIntegral_nonneg (poly : Polygon Vec2 N) (i : Fin N) {f : Vec2 → ℝ}
    (hf : ∀ x ∈ poly.edgeSet ℝ i, 0 ≤ f x) :
    0 ≤ edgeIntegral poly i f := by
  rw [edgeIntegral_def]
  refine mul_nonneg (edgeLength_nonneg poly i) ?_
  refine intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ hf _ ?_
  rw [Polygon.edgeSet]
  refine ⟨t, ht, ?_⟩
  rw [AffineMap.lineMap_apply_module']
  module

theorem edgeIntegral_mono (poly : Polygon Vec2 N) (i : Fin N) {f g : Vec2 → ℝ}
    (hf : IntervalIntegrable (fun t ↦ f ((1 - t) • poly i + t • poly (finRotate N i))) volume 0 1)
    (hg : IntervalIntegrable (fun t ↦ g ((1 - t) • poly i + t • poly (finRotate N i))) volume 0 1)
    (hfg : ∀ x ∈ poly.edgeSet ℝ i, f x ≤ g x) :
    edgeIntegral poly i f ≤ edgeIntegral poly i g := by
  rw [← sub_nonneg, ← edgeIntegral_sub poly i hg hf]
  exact edgeIntegral_nonneg poly i fun x hx ↦ sub_nonneg.mpr (hfg x hx)

/-- Boundary integral `∫_{∂T} f ds = ∑ i, ∫_{e_i} f ds` over all edges of `poly`. -/
noncomputable def frontierIntegral (poly : Polygon Vec2 N) (f : Vec2 → ℝ) : ℝ :=
  ∑ i : Fin N, edgeIntegral poly i f

theorem frontierIntegral_def (poly : Polygon Vec2 N) (f : Vec2 → ℝ) :
    frontierIntegral poly f = ∑ i : Fin N, edgeIntegral poly i f := by rfl

@[simp]
theorem frontierIntegral_zero (poly : Polygon Vec2 N) :
    frontierIntegral poly 0 = 0 := by
  simp [frontierIntegral_def]

theorem frontierIntegral_const_mul (poly : Polygon Vec2 N) (c : ℝ) (f : Vec2 → ℝ) :
    frontierIntegral poly (fun x ↦ c * f x) = c * frontierIntegral poly f := by
  simp [frontierIntegral_def, edgeIntegral_const_mul, Finset.mul_sum]

theorem frontierIntegral_nonneg (poly : Polygon Vec2 N) {f : Vec2 → ℝ}
    (hf : ∀ i : Fin N, ∀ x ∈ poly.edgeSet ℝ i, 0 ≤ f x) :
    0 ≤ frontierIntegral poly f :=
  Finset.sum_nonneg fun i _ ↦ edgeIntegral_nonneg poly i (hf i)

/-- Boundary $L^2(\partial T)$ inner product `⟨f, g⟩_{∂T} = ∫_{∂T} f g ds`. -/
noncomputable def frontierInner (poly : Polygon Vec2 N) (f g : Vec2 → ℝ) : ℝ :=
  frontierIntegral poly (fun x ↦ f x * g x)

theorem frontierInner_def (poly : Polygon Vec2 N) (f g : Vec2 → ℝ) :
    frontierInner poly f g = frontierIntegral poly (fun x ↦ f x * g x) := by rfl

theorem frontierInner_comm (poly : Polygon Vec2 N) (f g : Vec2 → ℝ) :
    frontierInner poly f g = frontierInner poly g f := by
  simp only [frontierInner_def, mul_comm]

/-- Squared boundary $L^2(\partial T)$ norm `‖f‖_{∂T}^2 = ⟨f, f⟩_{∂T}`. -/
noncomputable def frontierNormSq (poly : Polygon Vec2 N) (f : Vec2 → ℝ) : ℝ :=
  frontierInner poly f f

theorem frontierNormSq_def (poly : Polygon Vec2 N) (f : Vec2 → ℝ) :
    frontierNormSq poly f = frontierInner poly f f := by rfl

theorem frontierNormSq_nonneg (poly : Polygon Vec2 N) (f : Vec2 → ℝ) :
    0 ≤ frontierNormSq poly f :=
  frontierIntegral_nonneg poly fun _ x _ ↦ mul_self_nonneg (f x)

end PolygonGeometry

/-! ### 2. Polygonal Element Domain and Star-Ball Shape Regularity -/

/-- A simple planar polygonal finite element `T` with `N` vertices (`3 ≤ N`). -/
structure PolygonalElement (N : ℕ) where
  /-- Cyclic vertex list of the polygon in `Vec2`. -/
  poly : Polygon Vec2 N
  /-- At least three vertices. -/
  three_le : 3 ≤ N
  /-- The boundary polygonal loop is simple. -/
  isSimple : poly.IsSimple ℝ

namespace PolygonalElement

variable {N : ℕ}

/-- Canonical bounded open Jordan interior `T°` enclosed by `T.poly`. -/
noncomputable def interiorSet (T : PolygonalElement N) : Set Vec2 :=
  T.poly.openEnclosedRegion

theorem interiorSet_def (T : PolygonalElement N) :
    T.interiorSet = T.poly.openEnclosedRegion := by rfl

theorem isOpen_interiorSet (T : PolygonalElement N) : IsOpen T.interiorSet :=
  T.poly.isOpen_openEnclosedRegion

theorem isBounded_interiorSet (T : PolygonalElement N) : Bornology.IsBounded T.interiorSet := by
  let polyC : Polygon ℂ N := T.poly.map EuclideanGeometry.planeToComplexL2
  have hbdd : Bornology.IsBounded T.poly.enclosedRegion := by
    rw [T.poly.enclosedRegion_eq_preimage_filledHull,
      show EuclideanGeometry.planeToComplexL2 ⁻¹' TauCeti.filledHull (polyC.boundary ℝ) =
        EuclideanGeometry.planeToComplexL2.symm '' TauCeti.filledHull (polyC.boundary ℝ) by
      ext x
      simp only [mem_preimage, mem_image]
      exact ⟨fun hx ↦ ⟨EuclideanGeometry.planeToComplexL2 x, hx,
          EuclideanGeometry.planeToComplexL2.symm_apply_apply x⟩,
        fun ⟨z, hz, hzx⟩ ↦ hzx ▸ by simpa using hz⟩]
    exact EuclideanGeometry.planeToComplexL2.symm.lipschitzWith.isBounded_image
      (TauCeti.isBounded_filledHull.mpr polyC.isBounded_boundary)
  exact hbdd.subset subset_union_left

/-- Jordan orientation sign `σ ∈ {1, -1}` of `T.poly`, orienting
`outNormal i := σ • edgeRawNormal T.poly i` outward from `T.interiorSet`. -/
noncomputable def orientationSign (T : PolygonalElement N) : ℝ :=
  have : NeZero N := ⟨by have := T.three_le; omega⟩
  (TauCeti.Contour.jordanSign
    (T.poly.map EuclideanGeometry.planeToComplexL2).boundaryParam 0 N : ℝ)

theorem orientationSign_def (T : PolygonalElement N) :
    T.orientationSign =
      have : NeZero N := ⟨by have := T.three_le; omega⟩
      (TauCeti.Contour.jordanSign
        (T.poly.map EuclideanGeometry.planeToComplexL2).boundaryParam 0 N : ℝ) := by rfl

theorem orientationSign_sq (T : PolygonalElement N) : T.orientationSign ^ 2 = 1 := by
  have : NeZero N := ⟨by have := T.three_le; omega⟩
  let polyC : Polygon ℂ N := T.poly.map EuclideanGeometry.planeToComplexL2
  have hsign :=
    polyC.isPolygonalOnInterval_boundaryParam.absolutelyContinuousOnInterval
      |>.jordanSign_eq_one_or_neg_one (Nat.cast_pos.mpr (NeZero.pos N))
        (by simpa using (polyC.periodic_boundaryParam 0).symm)
        T.isSimple.map_planeToComplexL2.injOn_boundaryParam
  change (TauCeti.Contour.jordanSign polyC.boundaryParam 0 N : ℝ) ^ 2 = 1
  rcases hsign with h | h
  · rw [h]; norm_num
  · rw [h]; norm_num

/-- Facet-by-facet Gauss–Green divergence identity on `T.interiorSet` for `C¹` vector fields on
`Vec2`, derived from TauCeti's polygonal Jordan Green theorem. -/
theorem gauss_green (T : PolygonalElement N) (Φ : Vec2 → Vec2) (hΦ : ContDiff ℝ 1 Φ) :
    (∫ x in T.interiorSet,
      (fderiv ℝ (fun y ↦ Φ y 0) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun y ↦ Φ y 1) x (EuclideanSpace.single 1 1))) =
      ∑ i : Fin N, edgeIntegral T.poly i
        (fun y ↦ ⟪Φ y, T.orientationSign • edgeRawNormal T.poly i⟫_ℝ) := by
  have : NeZero N := ⟨by have := T.three_le; omega⟩
  let e : Vec2 ≃ₗᵢ[ℝ] ℂ := EuclideanGeometry.planeToComplexL2
  let polyC : Polygon ℂ N := T.poly.map e
  let γ : ℝ → ℂ := polyC.boundaryParam
  let X : ℂ → ℝ := fun z ↦ Φ (e.symm z) 0
  let Y : ℂ → ℝ := fun z ↦ Φ (e.symm z) 1
  have he_cd : ContDiff ℝ 1 (e.symm : ℂ → Vec2) := e.symm.toContinuousLinearMap.contDiff
  have hΦe : ContDiff ℝ 1 (fun z ↦ Φ (e.symm z)) := hΦ.comp he_cd
  have hcoord : ∀ a : Fin 2, ContDiff ℝ 1 (fun v : Vec2 ↦ v a) := fun a ↦
    (EuclideanSpace.proj a : Vec2 →L[ℝ] ℝ).contDiff
  have hX : ContDiff ℝ 1 X := (hcoord 0).comp hΦe
  have hY : ContDiff ℝ 1 Y := (hcoord 1).comp hΦe
  have hab : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hγ := polyC.isPolygonalOnInterval_boundaryParam.absolutelyContinuousOnInterval
  have hclosed : γ 0 = γ N := by simpa [γ] using (polyC.periodic_boundaryParam 0).symm
  have hinj : Set.InjOn γ (Set.Ico 0 N) := T.isSimple.map_planeToComplexL2.injOn_boundaryParam
  obtain ⟨hint_circ, _, hgreen⟩ :=
    TauCeti.Green.green_ac_flux_jordan hab hγ hclosed hinj isOpen_univ (subset_univ _)
      hX.contDiffOn hY.contDiffOn
  have hdom_set : TauCeti.filledHull (γ '' Set.uIcc 0 N) \ γ '' Set.uIcc 0 N =
      polyC.interiorRegion := by
    simp only [γ, polyC.image_boundaryParam, Polygon.interiorRegion_def]
  have he_1 : e.symm 1 = EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i <;> simp [e]
  have he_I : e.symm Complex.I = EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp [e]
  have hderiv_X (x : Vec2) :
      fderiv ℝ X (e x) 1 = fderiv ℝ (fun y ↦ Φ y 0) x (EuclideanSpace.single 0 1) := by
    have h1 : HasFDerivAt (fun y ↦ Φ y 0) (fderiv ℝ (fun y ↦ Φ y 0) x) (e.symm (e x)) := by
      rw [e.symm_apply_apply]
      exact ((hcoord 0).comp hΦ).differentiable one_ne_zero x |>.hasFDerivAt
    have h2 : HasFDerivAt e.symm e.symm.toContinuousLinearMap (e x) :=
      e.symm.toContinuousLinearMap.hasFDerivAt
    have hcomp : HasFDerivAt X
        ((fderiv ℝ (fun y ↦ Φ y 0) x).comp e.symm.toContinuousLinearMap) (e x) :=
      h1.comp (e x) h2
    rw [hcomp.fderiv]
    simp [he_1]
  have hderiv_Y (x : Vec2) :
      fderiv ℝ Y (e x) Complex.I = fderiv ℝ (fun y ↦ Φ y 1) x (EuclideanSpace.single 1 1) := by
    have h1 : HasFDerivAt (fun y ↦ Φ y 1) (fderiv ℝ (fun y ↦ Φ y 1) x) (e.symm (e x)) := by
      rw [e.symm_apply_apply]
      exact ((hcoord 1).comp hΦ).differentiable one_ne_zero x |>.hasFDerivAt
    have h2 : HasFDerivAt e.symm e.symm.toContinuousLinearMap (e x) :=
      e.symm.toContinuousLinearMap.hasFDerivAt
    have hcomp : HasFDerivAt Y
        ((fderiv ℝ (fun y ↦ Φ y 1) x).comp e.symm.toContinuousLinearMap) (e x) :=
      h1.comp (e x) h2
    rw [hcomp.fderiv]
    simp [he_I]
  have hrhs_dom :
      (∫ z in TauCeti.filledHull (γ '' Set.uIcc 0 N) \ γ '' Set.uIcc 0 N,
        (fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I)) =
      ∫ x in T.interiorSet,
        (fderiv ℝ (fun y ↦ Φ y 0) x (EuclideanSpace.single 0 1) +
          fderiv ℝ (fun y ↦ Φ y 1) x (EuclideanSpace.single 1 1)) := by
    rw [hdom_set]
    have hmp := EuclideanGeometry.measurePreserving_planeToComplexL2
    have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
    rw [← hmp.setIntegral_preimage_emb hemb _ polyC.interiorRegion]
    have hpre : e ⁻¹' polyC.interiorRegion = T.interiorSet := by
      rw [T.interiorSet_def, Polygon.openEnclosedRegion_def]
    rw [hpre]
    refine setIntegral_congr_fun T.isOpen_interiorSet.measurableSet fun x _ ↦ ?_
    rw [hderiv_X x, hderiv_Y x]
  have hsplit_circ :
      (∫ t in (0 : ℝ)..(N : ℝ), X (γ t) * (deriv γ t).im - Y (γ t) * (deriv γ t).re) =
      ∑ i : Fin N, ∫ t in (i : ℝ)..((i : ℝ) + 1),
        (X (γ t) * (deriv γ t).im - Y (γ t) * (deriv γ t).re) := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ ↦ (k : ℝ))
      (f := fun t ↦ X (γ t) * (deriv γ t).im - Y (γ t) * (deriv γ t).re)
      (n := N) fun k hk ↦ by
        refine hint_circ.mono_set (Set.uIcc_subset_uIcc ?_ ?_)
        · exact Set.mem_uIcc_of_le (by exact_mod_cast Nat.zero_le k) (by exact_mod_cast hk.le)
        · exact Set.mem_uIcc_of_le (by exact_mod_cast Nat.zero_le (k + 1)) (by exact_mod_cast hk)
    rw [Nat.cast_zero] at hsum
    rw [← hsum]
    simp_rw [Nat.cast_succ]
    exact (Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      ∫ t in (k : ℝ)..((k : ℝ) + 1),
        (X (γ t) * (deriv γ t).im - Y (γ t) * (deriv γ t).re)) N).symm
  have hedge_circ : ∀ i : Fin N,
      (∫ t in (i : ℝ)..((i : ℝ) + 1),
        (X (γ t) * (deriv γ t).im - Y (γ t) * (deriv γ t).re)) =
      edgeIntegral T.poly i (fun y ↦ ⟪Φ y, edgeRawNormal T.poly i⟫_ℝ) := by
    intro i
    have hshift :
        (∫ t in (i : ℝ)..((i : ℝ) + 1),
          (X (γ t) * (deriv γ t).im - Y (γ t) * (deriv γ t).re)) =
        ∫ s in (0 : ℝ)..1,
          (X (γ ((i : ℝ) + s)) * (deriv γ ((i : ℝ) + s)).im -
            Y (γ ((i : ℝ) + s)) * (deriv γ ((i : ℝ) + s)).re) := by
      simpa [add_comm, zero_add] using
        (intervalIntegral.integral_comp_add_right
          (fun t ↦ X (γ t) * (deriv γ t).im - Y (γ t) * (deriv γ t).re) (i : ℝ)
          (a := (0 : ℝ)) (b := 1)).symm
    rw [hshift, edgeIntegral_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    have hnull01 : volume ({(0 : ℝ), 1} : Set ℝ) = 0 :=
      (Set.finite_singleton (1 : ℝ) |>.insert 0).measure_zero volume
    filter_upwards [compl_mem_ae_iff.mpr hnull01] with s hs01 hsIoc
    rw [Set.uIoc_of_le zero_le_one] at hsIoc
    have hs1 : s ≠ 1 := fun h ↦ hs01 (by simp [h])
    have hsIoo : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hsIoc.1, lt_of_le_of_ne hsIoc.2 hs1⟩
    let Δ : Vec2 := T.poly (finRotate N i) - T.poly i
    let y : Vec2 := (1 - s) • T.poly i + s • T.poly (finRotate N i)
    have hedge0 : polyC.edgePath ℝ i 0 = polyC i := by
      have h := polyC.boundaryParam_natCast_add i (s := 0) ⟨le_rfl, zero_le_one⟩
      rw [add_zero, polyC.boundaryParam_natCast] at h
      exact h.symm
    have hγ_eqOn : ∀ u ∈ Set.Ioo (i : ℝ) ((i : ℝ) + 1),
        γ u = polyC i + (u - (i : ℝ)) • (polyC (finRotate N i) - polyC i) := by
      intro u hu
      have hsub : u - (i : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hbp := polyC.boundaryParam_natCast_add i hsub
      rw [show (i : ℕ) + (u - (i : ℝ)) = u by ring] at hbp
      dsimp only [γ]
      rw [hbp, show polyC.edgePath ℝ i (u - (i : ℝ)) =
          polyC.edgePath ℝ i (0 + (u - (i : ℝ))) by rw [zero_add],
        polyC.edgePath_add i 0 (u - (i : ℝ)), hedge0]
      simp only [vsub_eq_sub, vadd_eq_add]
      abel
    have hγ_val : γ ((i : ℝ) + s) = e y := by
      have hpt := hγ_eqOn ((i : ℝ) + s) ⟨by linarith [hsIoo.1], by linarith [hsIoo.2]⟩
      rw [add_sub_cancel_left] at hpt
      rw [hpt]
      have hy_eq : y = T.poly i + s • Δ := by dsimp [y, Δ]; module
      rw [hy_eq, map_add, map_smul]
      dsimp only [polyC, Δ]
      simp only [Polygon.map_apply, map_sub]
    have hderiv_γ : deriv γ ((i : ℝ) + s) = e Δ := by
      have hmem_nhds : Set.Ioo (i : ℝ) ((i : ℝ) + 1) ∈ nhds ((i : ℝ) + s) :=
        isOpen_Ioo.mem_nhds ⟨by linarith [hsIoo.1], by linarith [hsIoo.2]⟩
      have hev : γ =ᶠ[nhds ((i : ℝ) + s)]
          fun u ↦ polyC i + (u - (i : ℝ)) • (polyC (finRotate N i) - polyC i) :=
        Filter.eventuallyEq_of_mem hmem_nhds hγ_eqOn
      have hd_aff : HasDerivAt
          (fun u : ℝ ↦ polyC i + (u - (i : ℝ)) • (polyC (finRotate N i) - polyC i))
          (polyC (finRotate N i) - polyC i) ((i : ℝ) + s) := by
        simpa using
          (((hasDerivAt_id ((i : ℝ) + s)).sub_const (i : ℝ)).smul_const
            (polyC (finRotate N i) - polyC i)).const_add (polyC i)
      rw [hev.deriv_eq, hd_aff.deriv]
      dsimp only [polyC, Δ]
      simp only [Polygon.map_apply, map_sub]
    rw [hγ_val, hderiv_γ]
    dsimp only [X, Y]
    rw [e.symm_apply_apply]
    have he_re : (e Δ).re = Δ 0 := EuclideanGeometry.planeToComplexL2_re Δ
    have he_im : (e Δ).im = Δ 1 := EuclideanGeometry.planeToComplexL2_im Δ
    rw [he_re, he_im]
    have hlen : 0 < edgeLength T.poly i := edgeLength_pos_of_isSimple T.isSimple i
    have hnorm_inner : edgeLength T.poly i * ⟪Φ y, edgeRawNormal T.poly i⟫_ℝ =
        ⟪Φ y, !₂[Δ 1, -Δ 0]⟫_ℝ := by
      rw [← inner_smul_right]
      congr 1
      ext a
      fin_cases a
      · simp [edgeRawNormal_def, edgeTangent_def, Δ, mul_inv_cancel_left₀ hlen.ne']
      · simp [edgeRawNormal_def, edgeTangent_def, Δ, mul_inv_cancel_left₀ hlen.ne']
    rw [hnorm_inner, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      RCLike.inner_apply, conj_trivial]
    ring
  rw [← hrhs_dom]
  have hcomb :
      (∫ z in TauCeti.filledHull (γ '' Set.uIcc 0 N) \ γ '' Set.uIcc 0 N,
        (fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I)) =
      T.orientationSign *
        ∫ t in (0 : ℝ)..(N : ℝ), (X (γ t) * (deriv γ t).im - Y (γ t) * (deriv γ t).re) := by
    rw [hgreen, T.orientationSign_def]
    have hsq : ((TauCeti.Contour.jordanSign γ 0 N : ℝ)) ^ 2 = 1 := by
      simpa [T.orientationSign_def, γ, polyC, e] using T.orientationSign_sq
    dsimp only [γ, polyC, e] at hsq ⊢
    calc (∫ z in TauCeti.filledHull (polyC.boundaryParam '' Set.uIcc 0 N) \
            polyC.boundaryParam '' Set.uIcc 0 N,
          (fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I))
      _ = ((TauCeti.Contour.jordanSign polyC.boundaryParam 0 N : ℝ) ^ 2) *
            (∫ z in TauCeti.filledHull (polyC.boundaryParam '' Set.uIcc 0 N) \
                polyC.boundaryParam '' Set.uIcc 0 N,
              (fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I)) := by rw [hsq, one_mul]
      _ = (TauCeti.Contour.jordanSign polyC.boundaryParam 0 N : ℝ) *
            ((TauCeti.Contour.jordanSign polyC.boundaryParam 0 N : ℝ) *
              ∫ z in TauCeti.filledHull (polyC.boundaryParam '' Set.uIcc 0 N) \
                  polyC.boundaryParam '' Set.uIcc 0 N,
                (fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I)) := by ring
  rw [hcomb, hsplit_circ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hedge_circ i, ← edgeIntegral_const_mul]
  congr 1
  ext y
  rw [inner_smul_right]

/-- Outward unit normal vector `n_i = orientationSign • edgeRawNormal poly i` on the `i`-th edge. -/
noncomputable def outNormal (T : PolygonalElement N) (i : Fin N) : Vec2 :=
  T.orientationSign • edgeRawNormal T.poly i

theorem outNormal_def (T : PolygonalElement N) (i : Fin N) :
    T.outNormal i = T.orientationSign • edgeRawNormal T.poly i := by rfl

theorem norm_outNormal (T : PolygonalElement N) (i : Fin N) :
    ‖T.outNormal i‖ = 1 := by
  rw [outNormal_def, norm_smul, Real.norm_eq_abs, norm_edgeRawNormal_of_isSimple T.isSimple i,
    mul_one]
  have h1 : |T.orientationSign| ^ 2 = 1 ^ 2 := by
    rw [sq_abs, T.orientationSign_sq, one_pow]
  exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp h1

/-- Normalized dimensionless linear edge function `ℓ_i(x) = hT⁻¹ * ⟪x - p_i, n_i⟫`. -/
noncomputable def normEdgeLinear (T : PolygonalElement N) (hT : ℝ) (i : Fin N) (x : Vec2) : ℝ :=
  hT⁻¹ * ⟪x - T.poly i, T.outNormal i⟫_ℝ

theorem normEdgeLinear_def (T : PolygonalElement N) (hT : ℝ) (i : Fin N) (x : Vec2) :
    T.normEdgeLinear hT i x = hT⁻¹ * ⟪x - T.poly i, T.outNormal i⟫_ℝ := by rfl

theorem normEdgeLinear_eq_zero_on_edge (T : PolygonalElement N) (hT : ℝ) (i : Fin N)
    {x : Vec2} (hx : x ∈ T.poly.edgeSet ℝ i) :
    T.normEdgeLinear hT i x = 0 := by
  rw [Polygon.edgeSet] at hx
  rcases hx with ⟨t, _, rfl⟩
  rw [normEdgeLinear_def, outNormal_def, inner_smul_right, AffineMap.lineMap_apply_module']
  have hseg : t • (T.poly (finRotate N i) - T.poly i) + T.poly i =
      (1 - t) • T.poly i + t • T.poly (finRotate N i) := by
    module
  rw [hseg]
  have h0 := edgeLineFunc_apply_segment T.poly i t
  rw [edgeLineFunc_def] at h0
  rw [h0, mul_zero, mul_zero]

end PolygonalElement

/-- Star-ball shape regularity of a polygonal element `T` with center `x₀`, diameter bound `hT`,
and shape parameter `ρ ∈ (0, 1]`: `B(x₀, ρ hT) ⊆ T° ⊆ B(x₀, hT)` and each edge `e_i` has outward
normal altitude `⟪p_i - x₀, n_i⟫ ≥ ρ hT` from `x₀`. -/
structure IsStarBallRegular {N : ℕ} (T : PolygonalElement N) (x₀ : Vec2) (hT ρ : ℝ) : Prop where
  /-- Positive element diameter scale `hT > 0`. -/
  hT_pos : 0 < hT
  /-- Positive shape-regularity parameter `ρ > 0`. -/
  ρ_pos : 0 < ρ
  /-- `ρ ≤ 1`. -/
  ρ_le_one : ρ ≤ 1
  /-- Inscribed ball `Metric.ball x₀ (ρ * hT) ⊆ T.interiorSet`. -/
  ball_subset : Metric.ball x₀ (ρ * hT) ⊆ T.interiorSet
  /-- Circumscribed ball `T.interiorSet ⊆ Metric.ball x₀ hT`. -/
  subset_ball : T.interiorSet ⊆ Metric.ball x₀ hT
  /-- Each edge has outward normal distance at least `ρ * hT` from the star center `x₀`. -/
  edge_altitude_ge : ∀ i : Fin N, ρ * hT ≤ ⟪T.poly i - x₀, T.outNormal i⟫_ℝ

/-! ### 3. Trace and Polynomial Inverse Bounds -/

section StarBallEstimates

variable {N : ℕ}

private lemma div_radial_sq_eq {φ : Vec2 → ℝ} (hφ : ContDiff ℝ 1 φ) (x₀ x : Vec2) :
    (fderiv ℝ (fun y ↦ ((φ y ^ 2) • (y - x₀)) 0) x (EuclideanSpace.single 0 1) +
      fderiv ℝ (fun y ↦ ((φ y ^ 2) • (y - x₀)) 1) x (EuclideanSpace.single 1 1)) =
      2 * φ x ^ 2 + 2 * φ x * fderiv ℝ φ x (x - x₀) := by
  have hφ_diff : DifferentiableAt ℝ φ x := (hφ.differentiable one_ne_zero x)
  have hφ_fd : HasFDerivAt φ (fderiv ℝ φ x) x := hφ_diff.hasFDerivAt
  have hsq_fd : HasFDerivAt (fun y ↦ φ y ^ 2) ((2 * φ x) • fderiv ℝ φ x) x := by
    have hm := hφ_fd.mul hφ_fd
    convert hm using 1
    · ext y; simp [sq]
    · ext v; simp [smul_eq_mul]; ring
  have hcomp_fd : ∀ a : Fin 2,
      HasFDerivAt (fun y : Vec2 ↦ ((φ y ^ 2) • (y - x₀)) a)
        ((φ x ^ 2) • (EuclideanSpace.proj a : Vec2 →L[ℝ] ℝ) +
          (x a - x₀ a) • ((2 * φ x) • fderiv ℝ φ x)) x := by
    intro a
    have ha_lin : HasFDerivAt (fun y : Vec2 ↦ y a - x₀ a)
        (EuclideanSpace.proj a : Vec2 →L[ℝ] ℝ) x := by
      simpa using (EuclideanSpace.proj a : Vec2 →L[ℝ] ℝ).hasFDerivAt.sub_const (x₀ a)
    have hmul := hsq_fd.mul ha_lin
    convert hmul using 1
    · ext y; simp [PiLp.smul_apply, smul_eq_mul]
  have h0 := (hcomp_fd 0).fderiv
  have h1 := (hcomp_fd 1).fderiv
  rw [h0, h1]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    EuclideanSpace.proj, PiLp.proj_apply, PiLp.single_apply, Fin.isValue]
  have hvec : x - x₀ = (x 0 - x₀ 0) • EuclideanSpace.single 0 1 +
      (x 1 - x₀ 1) • EuclideanSpace.single 1 1 := by
    ext a
    fin_cases a <;> simp
  have hlin_split :
      (x 0 - x₀ 0) * (2 * φ x * fderiv ℝ φ x (EuclideanSpace.single 0 1)) +
        (x 1 - x₀ 1) * (2 * φ x * fderiv ℝ φ x (EuclideanSpace.single 1 1)) =
      2 * φ x * fderiv ℝ φ x (x - x₀) := by
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  simp only [↓reduceIte]
  linarith

/-- **Star-ball trace inequality**: on a star-ball-regular polygonal element `T`, every `C¹`
function `φ` satisfies
`‖φ‖_{∂T}^2 ≤ (3 / ρ) h_T^{-1} ‖φ‖_{T°}^2 + (1 / ρ) h_T ‖∇φ‖_{T°}^2`. -/
theorem frontierNormSq_le_of_starBallRegular {T : PolygonalElement N} {x₀ : Vec2} {hT ρ : ℝ}
    (hreg : IsStarBallRegular T x₀ hT ρ) {φ : Vec2 → ℝ} (hφ : ContDiff ℝ 1 φ) :
    frontierNormSq T.poly φ ≤
      (3 / ρ) * hT⁻¹ * (∫ x in T.interiorSet, φ x ^ 2) +
        (1 / ρ) * hT * (∫ x in T.interiorSet, ‖fderiv ℝ φ x‖ ^ 2) := by
  have hhT : 0 < hT := hreg.hT_pos
  have hρ : 0 < ρ := hreg.ρ_pos
  let Φ : Vec2 → Vec2 := fun x ↦ (φ x ^ 2) • (x - x₀)
  have hΦ : ContDiff ℝ 1 Φ := (hφ.pow 2).smul (contDiff_id.sub contDiff_const)
  have hgg := T.gauss_green Φ hΦ
  have hcoord : ∀ a : Fin 2, ContDiff ℝ 1 (fun y ↦ Φ y a) := fun a ↦
    (EuclideanSpace.proj a : Vec2 →L[ℝ] ℝ).contDiff.comp hΦ
  have hdiv_cont : Continuous (fun x ↦
      fderiv ℝ (fun y ↦ Φ y 0) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun y ↦ Φ y 1) x (EuclideanSpace.single 1 1)) := by
    have hd0 : Continuous (fun x ↦ fderiv ℝ (fun y ↦ Φ y 0) x) :=
      (hcoord 0).continuous_fderiv one_ne_zero
    have hd1 : Continuous (fun x ↦ fderiv ℝ (fun y ↦ Φ y 1) x) :=
      (hcoord 1).continuous_fderiv one_ne_zero
    exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 0 1)).continuous.comp hd0).add
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 1 1)).continuous.comp hd1)
  have hφ_cont : Continuous φ := hφ.continuous
  have hgrad_cont : Continuous (fun x ↦ fderiv ℝ φ x) := hφ.continuous_fderiv one_ne_zero
  have hint_div : IntegrableOn (fun x ↦
      fderiv ℝ (fun y ↦ Φ y 0) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun y ↦ Φ y 1) x (EuclideanSpace.single 1 1)) T.interiorSet volume :=
    hdiv_cont.continuousOn.integrableOn_compact T.isBounded_interiorSet.isCompact_closure
      |>.mono_set subset_closure
  have hint_φ2 : IntegrableOn (fun x ↦ 3 * φ x ^ 2) T.interiorSet volume :=
    ((hφ_cont.pow 2).const_mul 3).continuousOn.integrableOn_compact
      T.isBounded_interiorSet.isCompact_closure |>.mono_set subset_closure
  have hint_g2 : IntegrableOn (fun x ↦ hT ^ 2 * ‖fderiv ℝ φ x‖ ^ 2) T.interiorSet volume :=
    ((hgrad_cont.norm.pow 2).const_mul (hT ^ 2)).continuousOn.integrableOn_compact
      T.isBounded_interiorSet.isCompact_closure |>.mono_set subset_closure
  have hvol_le :
      (∫ x in T.interiorSet,
        (fderiv ℝ (fun y ↦ Φ y 0) x (EuclideanSpace.single 0 1) +
          fderiv ℝ (fun y ↦ Φ y 1) x (EuclideanSpace.single 1 1))) ≤
      3 * (∫ x in T.interiorSet, φ x ^ 2) +
        hT ^ 2 * (∫ x in T.interiorSet, ‖fderiv ℝ φ x‖ ^ 2) := by
    calc (∫ x in T.interiorSet,
          (fderiv ℝ (fun y ↦ Φ y 0) x (EuclideanSpace.single 0 1) +
            fderiv ℝ (fun y ↦ Φ y 1) x (EuclideanSpace.single 1 1)))
      _ ≤ ∫ x in T.interiorSet, (3 * φ x ^ 2 + hT ^ 2 * ‖fderiv ℝ φ x‖ ^ 2) := by
          refine setIntegral_mono_on hint_div (hint_φ2.add hint_g2)
            T.isOpen_interiorSet.measurableSet fun x hx ↦ ?_
          rw [div_radial_sq_eq hφ x₀ x]
          have hball : ‖x - x₀‖ ≤ hT :=
            (Metric.mem_ball.mp (hreg.subset_ball hx)).le
          have hop : |fderiv ℝ φ x (x - x₀)| ≤ ‖fderiv ℝ φ x‖ * hT :=
            ((fderiv ℝ φ x).le_opNorm (x - x₀)).trans
              (mul_le_mul_of_nonneg_left hball (norm_nonneg _))
          have hcs : 2 * φ x * fderiv ℝ φ x (x - x₀) ≤
              2 * |φ x| * (‖fderiv ℝ φ x‖ * hT) := by
            calc 2 * φ x * fderiv ℝ φ x (x - x₀)
              _ ≤ |2 * φ x * fderiv ℝ φ x (x - x₀)| := le_abs_self _
              _ = 2 * |φ x| * |fderiv ℝ φ x (x - x₀)| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
              _ ≤ 2 * |φ x| * (‖fderiv ℝ φ x‖ * hT) := by gcongr
          have hamgm : 2 * |φ x| * (‖fderiv ℝ φ x‖ * hT) ≤
              φ x ^ 2 + hT ^ 2 * ‖fderiv ℝ φ x‖ ^ 2 := by
            nlinarith [sq_nonneg (|φ x| - hT * ‖fderiv ℝ φ x‖), sq_abs (φ x)]
          linarith
      _ = (∫ x in T.interiorSet, 3 * φ x ^ 2) +
            ∫ x in T.interiorSet, hT ^ 2 * ‖fderiv ℝ φ x‖ ^ 2 := integral_add hint_φ2 hint_g2
      _ = 3 * (∫ x in T.interiorSet, φ x ^ 2) +
            hT ^ 2 * (∫ x in T.interiorSet, ‖fderiv ℝ φ x‖ ^ 2) := by
          rw [integral_const_mul, integral_const_mul]
  have hbdry_ge :
      (ρ * hT) * frontierNormSq T.poly φ ≤
        ∑ i : Fin N, edgeIntegral T.poly i
          (fun y ↦ ⟪Φ y, T.orientationSign • edgeRawNormal T.poly i⟫_ℝ) := by
    rw [frontierNormSq_def, frontierInner_def, frontierIntegral_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← edgeIntegral_const_mul]
    have hseg_cont : Continuous fun t : ℝ ↦
        (1 - t) • T.poly i + t • T.poly (finRotate N i) :=
      ((continuous_const.sub continuous_id').smul continuous_const).add
        (continuous_id'.smul continuous_const)
    have hI1 : IntervalIntegrable
        (fun t ↦ (ρ * hT) *
          (φ ((1 - t) • T.poly i + t • T.poly (finRotate N i)) *
            φ ((1 - t) • T.poly i + t • T.poly (finRotate N i))))
        volume 0 1 :=
      (continuous_const.mul
        ((hφ_cont.comp hseg_cont).mul (hφ_cont.comp hseg_cont))).intervalIntegrable 0 1
    have hI2 : IntervalIntegrable
        (fun t ↦ ⟪Φ ((1 - t) • T.poly i + t • T.poly (finRotate N i)),
          T.orientationSign • edgeRawNormal T.poly i⟫_ℝ)
        volume 0 1 :=
      ((hΦ.continuous.comp hseg_cont).inner continuous_const).intervalIntegrable 0 1
    refine edgeIntegral_mono T.poly i hI1 hI2 fun y hy ↦ ?_
    have hy_orth : ⟪y - T.poly i, T.outNormal i⟫_ℝ = 0 := by
      have hlin := T.normEdgeLinear_eq_zero_on_edge hT i hy
      rw [PolygonalElement.normEdgeLinear_def] at hlin
      exact (mul_eq_zero.mp hlin).resolve_left (inv_ne_zero hhT.ne')
    have hy_alt : ρ * hT ≤ ⟪y - x₀, T.outNormal i⟫_ℝ := by
      have hdecomp : y - x₀ = (y - T.poly i) + (T.poly i - x₀) := by abel
      rw [hdecomp, inner_add_left, hy_orth, zero_add]
      exact hreg.edge_altitude_ge i
    have hsq_nn : 0 ≤ φ y * φ y := mul_self_nonneg (φ y)
    calc (ρ * hT) * (φ y * φ y)
      _ ≤ ⟪y - x₀, T.outNormal i⟫_ℝ * (φ y * φ y) := mul_le_mul_of_nonneg_right hy_alt hsq_nn
      _ = φ y ^ 2 * ⟪y - x₀, T.orientationSign • edgeRawNormal T.poly i⟫_ℝ := by
          rw [sq, mul_comm, PolygonalElement.outNormal_def]
      _ = ⟪Φ y, T.orientationSign • edgeRawNormal T.poly i⟫_ℝ := by
          simp only [Φ, inner_smul_left, conj_trivial]
  have hcombined :
      (ρ * hT) * frontierNormSq T.poly φ ≤
        3 * (∫ x in T.interiorSet, φ x ^ 2) +
          hT ^ 2 * (∫ x in T.interiorSet, ‖fderiv ℝ φ x‖ ^ 2) :=
    hbdry_ge.trans (hgg.symm ▸ hvol_le)
  have hρhT_pos : 0 < ρ * hT := mul_pos hρ hhT
  have hmul := mul_le_mul_of_nonneg_left hcombined (inv_nonneg.mpr hρhT_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ hρhT_pos.ne', one_mul] at hmul
  calc frontierNormSq T.poly φ
    _ ≤ (ρ * hT)⁻¹ * (3 * (∫ x in T.interiorSet, φ x ^ 2) +
          hT ^ 2 * (∫ x in T.interiorSet, ‖fderiv ℝ φ x‖ ^ 2)) := hmul
    _ = (3 / ρ) * hT⁻¹ * (∫ x in T.interiorSet, φ x ^ 2) +
          (1 / ρ) * hT * (∫ x in T.interiorSet, ‖fderiv ℝ φ x‖ ^ 2) := by
        field_simp [hρ.ne', hhT.ne']

private lemma sq_mem_polyFunSubmodule {k : ℕ} {p : Vec2 → ℝ}
    (hp : p ∈ Module.polyFunSubmodule Vec2 k) :
    (fun x ↦ p x ^ 2) ∈ Module.polyFunSubmodule Vec2 (2 * k) := by
  let e := (Module.finBasis ℝ Vec2).equivFun
  obtain ⟨q, hq, hpq⟩ := (Module.mem_polyFunSubmodule_iff_of_linearEquiv e).mp hp
  refine (Module.mem_polyFunSubmodule_iff_of_linearEquiv e).mpr ⟨q * q, ?_, fun x ↦ ?_⟩
  · rw [MvPolynomial.mem_restrictTotalDegree] at hq ⊢
    calc (q * q).totalDegree
      _ ≤ q.totalDegree + q.totalDegree := MvPolynomial.totalDegree_mul q q
      _ ≤ k + k := Nat.add_le_add hq hq
      _ = 2 * k := (two_mul k).symm
  · simp [hpq x, sq]

private lemma det_homothetyAffineEquiv_vec2 (x₀ : Vec2) {hT : ℝ} (hhT : 0 < hT) :
    |LinearMap.det ((homothetyAffineEquiv x₀ hhT.ne').linear : Vec2 →ₗ[ℝ] Vec2)| = hT ^ 2 := by
  let A := homothetyAffineEquiv x₀ hhT.ne'
  have hlin : (A.linear : Vec2 →ₗ[ℝ] Vec2) = hT • LinearMap.id := by
    ext u i
    have h0 := A.map_vadd (0 : Vec2) u
    rw [vadd_eq_add, add_zero, vadd_eq_add] at h0
    have h2 : A.linear u = A u - A 0 := by
      rw [h0, add_sub_cancel_right]
    have h2i := congrArg (fun v : Vec2 ↦ v i) h2
    simpa [A, homothetyAffineEquiv_apply] using h2i
  rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
    abs_of_nonneg (pow_nonneg hhT.le 2)]

/-- **Polynomial gradient inverse and boundary trace inequalities**: for any polynomial degree
`k : ℕ` and shape parameter `ρ ∈ (0, 1]`, there exist constants `C_inv ≥ 0` and `C_tr ≥ 0`
(depending only on `k` and `ρ`, independent of `T` and `hT`) such that on every star-ball-regular
polygon `T` (`IsStarBallRegular T x₀ hT ρ`), every polynomial
`p ∈ Module.polyFunSubmodule Vec2 k` satisfies:
1. `∫ x in T.interiorSet, ‖fderiv ℝ p x‖ ^ 2 ≤ C_inv * hT⁻¹ ^ 2 * ∫ x in T.interiorSet, p x ^ 2`
2. `frontierNormSq T.poly p ≤ C_tr * hT⁻¹ * ∫ x in T.interiorSet, p x ^ 2`. -/
theorem exists_poly_grad_and_frontier_bound (k : ℕ) {ρ : ℝ} (hρ_pos : 0 < ρ) :
    ∃ C_inv ≥ 0, ∃ C_tr ≥ 0, ∀ {N : ℕ} {T : PolygonalElement N} {x₀ : Vec2} {hT : ℝ},
      IsStarBallRegular T x₀ hT ρ →
      ∀ p ∈ Module.polyFunSubmodule Vec2 k,
        (∫ x in T.interiorSet, ‖fderiv ℝ p x‖ ^ 2) ≤
          C_inv * hT⁻¹ ^ 2 * (∫ x in T.interiorSet, p x ^ 2) ∧
        frontierNormSq T.poly p ≤
          C_tr * hT⁻¹ * (∫ x in T.interiorSet, p x ^ 2) := by
  let KHat : Set Vec2 := Metric.closedBall 0 1
  have hKHat_comp : IsCompact KHat := isCompact_closedBall 0 1
  have hKHat_int : (interior KHat).Nonempty :=
    ⟨0, interior_closedBall (0 : Vec2) one_ne_zero ▸ Metric.mem_ball_self zero_lt_one⟩
  obtain ⟨C_ref, hC_ref, hgrad_scale⟩ :=
    exists_fderiv_norm_le_supNormOn_polyFunSubmodule_scale k hKHat_comp hKHat_int
  let Kρ : Set Vec2 := Metric.closedBall 0 ρ
  have hKρ_comp : IsCompact Kρ := isCompact_closedBall 0 ρ
  have hKρ_int : (interior Kρ).Nonempty :=
    ⟨0, interior_closedBall (0 : Vec2) hρ_pos.ne' ▸ Metric.mem_ball_self hρ_pos⟩
  have hKρ_meas : MeasurableSet Kρ := measurableSet_closedBall
  obtain ⟨C_L1, hC_L1, hsup_L1⟩ :=
    exists_supNormOn_le_integral_abs_polyFunSubmodule_affine (volume : Measure Vec2) (2 * k)
      hKρ_meas hKρ_comp hKρ_int
  have _ : CompactSpace KHat := isCompact_iff_compactSpace.mp hKHat_comp
  have _ : CompactSpace Kρ := isCompact_iff_compactSpace.mp hKρ_comp
  let P := Module.polyFunSubmodule Vec2 k
  let b := Module.finBasis ℝ P
  let e : (Fin (Module.finrank ℝ P) → ℝ) ≃ₗ[ℝ] P := b.equivFun.symm
  let ιρ : (Fin (Module.finrank ℝ P) → ℝ) →ₗ[ℝ] C(Kρ, ℝ) :=
    (polyFunRestrictLM k Kρ).comp e.toLinearMap
  let ι1 : (Fin (Module.finrank ℝ P) → ℝ) →ₗ[ℝ] C(KHat, ℝ) :=
    (polyFunRestrictLM k KHat).comp e.toLinearMap
  have hιρ_inj : Function.Injective ιρ := by
    intro v₁ v₂ hv
    apply e.injective
    exact Subtype.ext <| sub_eq_zero.mp <|
      polyFunSubmodule_eq_zero_of_eqOn_zero hKρ_int (e v₁ - e v₂).2 fun x hx ↦
        sub_eq_zero.mpr (DFunLike.congr_fun hv ⟨x, hx⟩)
  obtain ⟨cρ, _, hcρ_anti⟩ := ιρ.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hιρ_inj)
  obtain ⟨M1, hM1_pos, hM1_bound⟩ := ι1.toContinuousLinearMap.bound
  let C_ball : ℝ := M1 * (cρ : ℝ)
  have hsup_ball : ∀ q ∈ Module.polyFunSubmodule Vec2 k,
      supNormOn KHat q ≤ C_ball * supNormOn Kρ q := by
    intro q hq
    let v := e.symm ⟨q, hq⟩
    have hev : e v = ⟨q, hq⟩ := e.apply_symm_apply ⟨q, hq⟩
    have h1 : supNormOn KHat q = ‖ι1 v‖ := by
      have h := supNormOn_eq_norm_continuousMap (polyFunRestrictLM k KHat ⟨q, hq⟩) fun _ ↦ rfl
      simpa [ι1, hev] using h
    have h2 : supNormOn Kρ q = ‖ιρ v‖ := by
      have h := supNormOn_eq_norm_continuousMap (polyFunRestrictLM k Kρ ⟨q, hq⟩) fun _ ↦ rfl
      simpa [ιρ, hev] using h
    rw [h1, h2]
    calc ‖ι1 v‖
      _ ≤ M1 * ‖v‖ := by simpa using hM1_bound v
      _ ≤ M1 * ((cρ : ℝ) * ‖ιρ v‖) := by
          have hv := hcρ_anti.le_mul_dist v 0
          simp only [dist_zero_right, map_zero] at hv
          exact mul_le_mul_of_nonneg_left hv hM1_pos.le
      _ = C_ball * ‖ιρ v‖ := by ring
  let C_vol : ℝ := volume.real KHat
  let C_inv : ℝ := C_vol * (C_ref * C_ball) ^ 2 * C_L1 * (volume.real Kρ)⁻¹
  let C_tr : ℝ := (3 / ρ) + (1 / ρ) * C_inv
  refine ⟨C_inv, by positivity, C_tr, by positivity, fun {N} {T} {x₀} {hT} hreg p hp ↦ ?_⟩
  have hhT : 0 < hT := hreg.hT_pos
  let A := homothetyAffineEquiv x₀ hhT.ne'
  have hA_Kρ : A '' Kρ = Metric.closedBall x₀ (ρ * hT) := by
    ext x
    simp only [A, Kρ, mem_image, Metric.mem_closedBall, dist_eq_norm, homothetyAffineEquiv_apply]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [sub_zero] at hu
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hhT.le, mul_comm ρ hT]
      exact mul_le_mul_of_nonneg_left hu hhT.le
    · intro hx
      refine ⟨hT⁻¹ • (x - x₀), ?_, ?_⟩
      · rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hhT.le)]
        calc hT⁻¹ * ‖x - x₀‖
          _ ≤ hT⁻¹ * (ρ * hT) := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hhT.le)
          _ = ρ := by field_simp [hhT.ne']
      · rw [smul_smul, mul_inv_cancel₀ hhT.ne', one_smul, add_sub_cancel]
  have hA_KHat : A '' KHat = Metric.closedBall x₀ hT := by
    ext x
    simp only [A, KHat, mem_image, Metric.mem_closedBall, dist_eq_norm, homothetyAffineEquiv_apply]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [sub_zero] at hu
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hhT.le]
      calc hT * ‖u‖ ≤ hT * 1 := mul_le_mul_of_nonneg_left hu hhT.le
        _ = hT := mul_one hT
    · intro hx
      refine ⟨hT⁻¹ • (x - x₀), ?_, ?_⟩
      · rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hhT.le)]
        calc hT⁻¹ * ‖x - x₀‖
          _ ≤ hT⁻¹ * hT := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hhT.le)
          _ = 1 := inv_mul_cancel₀ hhT.ne'
      · rw [smul_smul, mul_inv_cancel₀ hhT.ne', one_smul, add_sub_cancel]
  have hvol_image : ∀ s : Set Vec2, volume.real (A '' s) = hT ^ 2 * volume.real s := by
    intro s
    rw [Measure.real, Measure.real]
    have htr : A '' s = (fun y ↦ -(A 0) + y) ⁻¹' ((A.linear : Vec2 →ₗ[ℝ] Vec2) '' s) := by
      ext z; constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨u, hu, ?_⟩
        have hv := A.map_vadd (0 : Vec2) u
        rw [vadd_eq_add, add_zero, vadd_eq_add] at hv
        change A.linear u = -(A 0) + A u
        rw [hv]; abel
      · rintro ⟨u, hu, hzu⟩
        refine ⟨u, hu, ?_⟩
        have hv := A.map_vadd (0 : Vec2) u
        rw [vadd_eq_add, add_zero, vadd_eq_add] at hv
        change A.linear u = -(A 0) + z at hzu
        rw [hv]
        have : A 0 + A.linear u = A 0 + (-(A 0) + z) := congrArg (A 0 + ·) hzu
        simpa [add_comm] using this
    rw [htr, measure_preimage_add, Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), det_homothetyAffineEquiv_vec2 x₀ hhT]
  have hp2 : (fun x ↦ p x ^ 2) ∈ Module.polyFunSubmodule Vec2 (2 * k) :=
    sq_mem_polyFunSubmodule hp
  have hL1_bound := hsup_L1 A (fun x ↦ p x ^ 2) hp2 0
  rw [hvol_image Kρ, hA_Kρ] at hL1_bound
  simp only [sub_zero] at hL1_bound
  let q : Vec2 → ℝ := p ∘ A
  have hq : q ∈ Module.polyFunSubmodule Vec2 k := by
    let e0 := (Module.finBasis ℝ Vec2).equivFun.toAffineEquiv
    obtain ⟨r, hr, hpr⟩ := (Module.mem_polyFunSubmodule_iff_of_affineEquiv e0).mp hp
    exact (Module.mem_polyFunSubmodule_iff_of_affineEquiv (A.trans e0)).mpr
      ⟨r, hr, fun u ↦ hpr (A u)⟩
  have hsup_eq1 : supNormOn (Metric.closedBall x₀ hT) p = supNormOn KHat q := by
    rw [← hA_KHat, supNormOn_image_comp]
  have hsup_eqρ : supNormOn (Metric.closedBall x₀ (ρ * hT)) p = supNormOn Kρ q := by
    rw [← hA_Kρ, supNormOn_image_comp]
  have hsup_p_le : supNormOn (Metric.closedBall x₀ hT) p ≤
      C_ball * supNormOn (Metric.closedBall x₀ (ρ * hT)) p := by
    rw [hsup_eq1, hsup_eqρ]
    exact hsup_ball q hq
  have hsq_sup : (supNormOn (Metric.closedBall x₀ (ρ * hT)) p) ^ 2 ≤
      supNormOn (Metric.closedBall x₀ (ρ * hT)) (fun x ↦ p x ^ 2) := by
    have hnonempty : (Metric.closedBall x₀ (ρ * hT)).Nonempty :=
      ⟨x₀, Metric.mem_closedBall_self (mul_nonneg hρ_pos.le hhT.le)⟩
    have hcomp_cb : IsCompact (Metric.closedBall x₀ (ρ * hT)) := isCompact_closedBall _ _
    have hbdd2 : BddAbove ((fun x ↦ |p x ^ 2|) '' Metric.closedBall x₀ (ρ * hT)) :=
      (hcomp_cb.image (continuous_abs.comp
        ((differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp2).1.continuous))).bddAbove
    have hle1 : supNormOn (Metric.closedBall x₀ (ρ * hT)) p ≤
        Real.sqrt (supNormOn (Metric.closedBall x₀ (ρ * hT)) (fun x ↦ p x ^ 2)) := by
      refine supNormOn_le_of_forall hnonempty fun x hx ↦ ?_
      have hx2 : |p x| ^ 2 ≤ supNormOn (Metric.closedBall x₀ (ρ * hT)) (fun y ↦ p y ^ 2) := by
        have h := abs_apply_le_supNormOn hbdd2 hx
        simpa [abs_pow] using h
      exact Real.le_sqrt_of_sq_le hx2
    calc (supNormOn (Metric.closedBall x₀ (ρ * hT)) p) ^ 2
      _ ≤ (Real.sqrt (supNormOn (Metric.closedBall x₀ (ρ * hT)) (fun x ↦ p x ^ 2))) ^ 2 :=
          pow_le_pow_left₀ (supNormOn_nonneg _) hle1 2
      _ = supNormOn (Metric.closedBall x₀ (ρ * hT)) (fun x ↦ p x ^ 2) :=
          Real.sq_sqrt (supNormOn_nonneg _)
  have hp_cont : Continuous p :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp).1.continuous
  have hT_int : IntegrableOn (fun x ↦ p x ^ 2) T.interiorSet volume :=
    (hp_cont.pow 2).continuousOn.integrableOn_compact T.isBounded_interiorSet.isCompact_closure
      |>.mono_set subset_closure
  have hcb_int : IntegrableOn (fun x ↦ |p x ^ 2|) (Metric.closedBall x₀ (ρ * hT)) volume :=
    ((hp_cont.pow 2).abs).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hball_le_T : (∫ x in Metric.closedBall x₀ (ρ * hT), |p x ^ 2|) ≤
      ∫ x in T.interiorSet, p x ^ 2 := by
    have hdisj : Disjoint (Metric.ball x₀ (ρ * hT)) (Metric.sphere x₀ (ρ * hT)) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ (Metric.mem_ball.mp hx1).ne (Metric.mem_sphere.mp hx2)
    rw [← Metric.ball_union_sphere,
      setIntegral_union hdisj Metric.isClosed_sphere.measurableSet
        (hcb_int.mono_set Metric.ball_subset_closedBall)
        (hcb_int.mono_set Metric.sphere_subset_closedBall),
      setIntegral_measure_zero _ (volume.addHaar_sphere x₀ (ρ * hT)), add_zero]
    have hsimp : (∫ x in Metric.ball x₀ (ρ * hT), |p x ^ 2|) =
        ∫ x in Metric.ball x₀ (ρ * hT), p x ^ 2 :=
      setIntegral_congr_fun measurableSet_ball fun x _ ↦ abs_of_nonneg (sq_nonneg (p x))
    rw [hsimp]
    exact setIntegral_mono_set hT_int (ae_of_all _ fun x ↦ sq_nonneg (p x))
      hreg.ball_subset.eventuallySubset
  have hT_meas : MeasurableSet T.interiorSet := T.isOpen_interiorSet.measurableSet
  have hT_fin : volume T.interiorSet ≠ ⊤ :=
    (T.isBounded_interiorSet.measure_lt_top).ne
  have hvol_T : volume.real T.interiorSet ≤ volume.real (Metric.closedBall x₀ hT) :=
    measureReal_mono (hreg.subset_ball.trans Metric.ball_subset_closedBall)
      (isCompact_closedBall _ _).measure_lt_top.ne
  have hvol_cb : volume.real (Metric.closedBall x₀ hT) = hT ^ 2 * C_vol := by
    rw [← hA_KHat, hvol_image KHat]
  have hfderiv_cont : Continuous (fun x ↦ ‖fderiv ℝ p x‖ ^ 2) :=
    ((differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp).2.norm).pow 2
  have hfderiv_int : IntegrableOn (fun x ↦ ‖fderiv ℝ p x‖ ^ 2) T.interiorSet volume :=
    hfderiv_cont.continuousOn.integrableOn_compact T.isBounded_interiorSet.isCompact_closure
      |>.mono_set subset_closure
  have hA_eq_fun : (fun u ↦ x₀ + hT • u) '' KHat = Metric.closedBall x₀ hT := by
    simpa [A] using hA_KHat
  have hsup_L1_cb : supNormOn (Metric.closedBall x₀ (ρ * hT)) (fun y ↦ p y ^ 2) ≤
      C_L1 * (hT ^ 2 * volume.real Kρ)⁻¹ *
        ∫ y in Metric.closedBall x₀ (ρ * hT), |p y ^ 2| :=
    supNormOn_le_of_forall ⟨x₀, Metric.mem_closedBall_self (mul_nonneg hρ_pos.le hhT.le)⟩ hL1_bound
  have hint_grad : (∫ x in T.interiorSet, ‖fderiv ℝ p x‖ ^ 2) ≤
      C_inv * hT⁻¹ ^ 2 * (∫ y in T.interiorSet, p y ^ 2) := by
    calc ∫ x in T.interiorSet, ‖fderiv ℝ p x‖ ^ 2
      _ ≤ ∫ _ in T.interiorSet,
            (((C_ref * C_ball) ^ 2 * C_L1 * (volume.real Kρ)⁻¹) * hT⁻¹ ^ 4 *
              (∫ y in T.interiorSet, p y ^ 2)) := by
          refine setIntegral_mono_on hfderiv_int (integrableOn_const hT_fin) hT_meas fun x hx ↦ ?_
          have hx_cb : x ∈ (fun u ↦ x₀ + hT • u) '' KHat := by
            rw [hA_eq_fun]; exact Metric.ball_subset_closedBall (hreg.subset_ball hx)
          have h1 := hgrad_scale x₀ hhT p hp x hx_cb
          rw [hA_eq_fun] at h1
          have h1_nonneg : 0 ≤ C_ref * hT⁻¹ * supNormOn (Metric.closedBall x₀ hT) p :=
            mul_nonneg (mul_nonneg hC_ref (inv_nonneg.mpr hhT.le)) (supNormOn_nonneg _)
          calc ‖fderiv ℝ p x‖ ^ 2
            _ ≤ (C_ref * hT⁻¹ * supNormOn (Metric.closedBall x₀ hT) p) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) h1 2
            _ ≤ (C_ref * hT⁻¹ * (C_ball * supNormOn (Metric.closedBall x₀ (ρ * hT)) p)) ^ 2 := by
                refine pow_le_pow_left₀ h1_nonneg ?_ 2
                exact mul_le_mul_of_nonneg_left hsup_p_le
                  (mul_nonneg hC_ref (inv_nonneg.mpr hhT.le))
            _ = (C_ref * C_ball) ^ 2 * hT⁻¹ ^ 2 *
                  (supNormOn (Metric.closedBall x₀ (ρ * hT)) p) ^ 2 := by ring
            _ ≤ (C_ref * C_ball) ^ 2 * hT⁻¹ ^ 2 *
                  supNormOn (Metric.closedBall x₀ (ρ * hT)) (fun y ↦ p y ^ 2) :=
                mul_le_mul_of_nonneg_left hsq_sup (by positivity)
            _ ≤ (C_ref * C_ball) ^ 2 * hT⁻¹ ^ 2 *
                  (C_L1 * (hT ^ 2 * volume.real Kρ)⁻¹ *
                    ∫ y in Metric.closedBall x₀ (ρ * hT), |p y ^ 2|) :=
                mul_le_mul_of_nonneg_left hsup_L1_cb (by positivity)
            _ ≤ (C_ref * C_ball) ^ 2 * hT⁻¹ ^ 2 *
                  (C_L1 * (hT ^ 2 * volume.real Kρ)⁻¹ *
                    ∫ y in T.interiorSet, p y ^ 2) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact mul_le_mul_of_nonneg_left hball_le_T (by positivity)
            _ = ((C_ref * C_ball) ^ 2 * C_L1 * (volume.real Kρ)⁻¹) * hT⁻¹ ^ 4 *
                  (∫ y in T.interiorSet, p y ^ 2) := by
                have hpow : (hT ^ 2 * volume.real Kρ)⁻¹ = hT⁻¹ ^ 2 * (volume.real Kρ)⁻¹ := by
                  rw [mul_inv, inv_pow]
                rw [hpow]; ring
      _ = volume.real T.interiorSet *
            (((C_ref * C_ball) ^ 2 * C_L1 * (volume.real Kρ)⁻¹) * hT⁻¹ ^ 4 *
              (∫ y in T.interiorSet, p y ^ 2)) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ (hT ^ 2 * C_vol) *
            (((C_ref * C_ball) ^ 2 * C_L1 * (volume.real Kρ)⁻¹) * hT⁻¹ ^ 4 *
              (∫ y in T.interiorSet, p y ^ 2)) := by
          refine mul_le_mul_of_nonneg_right (hvol_T.trans_eq hvol_cb) ?_
          have : 0 ≤ ∫ y in T.interiorSet, p y ^ 2 :=
            setIntegral_nonneg hT_meas fun y _ ↦ sq_nonneg (p y)
          positivity
      _ = C_inv * hT⁻¹ ^ 2 * (∫ y in T.interiorSet, p y ^ 2) := by
          have hcancel : hT ^ 2 * hT⁻¹ ^ 2 = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ hhT.ne', one_pow]
          dsimp [C_inv]
          calc (hT ^ 2 * C_vol) *
                (((C_ref * C_ball) ^ 2 * C_L1 * (volume.real Kρ)⁻¹) * hT⁻¹ ^ 4 *
                  (∫ y in T.interiorSet, p y ^ 2))
            _ = (hT ^ 2 * hT⁻¹ ^ 2) *
                  ((C_vol * (C_ref * C_ball) ^ 2 * C_L1 * (volume.real Kρ)⁻¹) * hT⁻¹ ^ 2 *
                    (∫ y in T.interiorSet, p y ^ 2)) := by ring
            _ = (C_vol * (C_ref * C_ball) ^ 2 * C_L1 * (volume.real Kρ)⁻¹) *
                  hT⁻¹ ^ 2 * (∫ y in T.interiorSet, p y ^ 2) := by
                rw [hcancel, one_mul]
  have htr_bound : frontierNormSq T.poly p ≤
      C_tr * hT⁻¹ * (∫ y in T.interiorSet, p y ^ 2) := by
    have hcd : ContDiff ℝ 1 p := (analyticOnNhd_of_mem_polyFunSubmodule hp).contDiff
    have htr := frontierNormSq_le_of_starBallRegular hreg hcd
    have hcancel : hT * hT⁻¹ ^ 2 = hT⁻¹ := by
      rw [sq, ← mul_assoc, mul_inv_cancel₀ hhT.ne', one_mul]
    calc frontierNormSq T.poly p
      _ ≤ (3 / ρ) * hT⁻¹ * (∫ x in T.interiorSet, p x ^ 2) +
            (1 / ρ) * hT * (∫ x in T.interiorSet, ‖fderiv ℝ p x‖ ^ 2) := htr
      _ ≤ (3 / ρ) * hT⁻¹ * (∫ x in T.interiorSet, p x ^ 2) +
            (1 / ρ) * hT * (C_inv * hT⁻¹ ^ 2 * (∫ y in T.interiorSet, p y ^ 2)) := by
          gcongr
      _ = C_tr * hT⁻¹ * (∫ y in T.interiorSet, p y ^ 2) := by
          dsimp [C_tr]
          calc (3 / ρ) * hT⁻¹ * (∫ x in T.interiorSet, p x ^ 2) +
                (1 / ρ) * hT * (C_inv * hT⁻¹ ^ 2 * (∫ y in T.interiorSet, p y ^ 2))
            _ = (3 / ρ) * hT⁻¹ * (∫ y in T.interiorSet, p y ^ 2) +
                  (1 / ρ) * C_inv * (hT * hT⁻¹ ^ 2) * (∫ y in T.interiorSet, p y ^ 2) := by ring
            _ = ((3 / ρ) + (1 / ρ) * C_inv) * hT⁻¹ * (∫ y in T.interiorSet, p y ^ 2) := by
                rw [hcancel]; ring
  exact ⟨hint_grad, htr_bound⟩

end StarBallEstimates

/-! ### 4. Concrete Nonconvex Dart Polygon Witness -/

/-- Vertices of the nonconvex dart quadrilateral with reflex vertex at `(0, 0)` and exterior
vertices `(1, 1)`, `(0, -2)`, and `(-1, 1)`. -/
@[expose] noncomputable def dartVertices : Fin 4 → Vec2
  | 0 => !₂[0, 0]
  | 1 => !₂[1, 1]
  | 2 => !₂[0, -2]
  | 3 => !₂[-1, 1]

/-- The 4-vertex nonconvex dart polygon `Polygon Vec2 4`. -/
@[expose] noncomputable def dartPolygon : Polygon Vec2 4 :=
  ⟨dartVertices⟩

/-- The reflex vertex `(0, 0)` of `dartPolygon` is the centroid
`1/3 • (1, 1) + 1/3 • (0, -2) + 1/3 • (-1, 1)` of the remaining three vertices, proving that
`dartPolygon` is genuinely nonconvex. -/
theorem not_convex_dartPolygon :
    dartPolygon 0 =
      (1 / 3 : ℝ) • dartPolygon 1 + (1 / 3 : ℝ) • dartPolygon 2 +
        (1 / 3 : ℝ) • dartPolygon 3 := by
  ext i
  fin_cases i
  · simp [dartPolygon, dartVertices]
  · simp [dartPolygon, dartVertices]
    norm_num

example : ∃ T : PolygonalElement 4, IsStarBallRegular T !₂[1 / 2, 1 / 2] 1 (1 / 2) := by
  have : Fact (Module.finrank ℝ Vec2 = 2) := ⟨finrank_euclideanSpace_fin⟩
  let poly : Polygon Vec2 4 := Polygon.unitSquarePolygon
  have hconv : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation :=
    Polygon.isStrictlyPosConvex_unitSquarePolygon
  have hsimple : poly.IsSimple ℝ := hconv.isSimple
  let T : PolygonalElement 4 := ⟨poly, by decide, hsimple⟩
  have horient : T.orientationSign = 1 := by
    have hs := hsimple.signedArea_eq_jordanSign_mul_measureReal_enclosedRegion
    rw [Polygon.signedArea_unitSquarePolygon, Polygon.measureReal_enclosedRegion_unitSquarePolygon,
      mul_one] at hs
    simpa [T, poly, PolygonalElement.orientationSign_def, vec2EquivComplex] using hs.symm
  refine ⟨T, by positivity, by positivity, by norm_num, ?_, ?_, ?_⟩
  · intro x hx
    change x ∈ poly.openEnclosedRegion
    rw [← hsimple.interior_enclosedRegion, hconv.enclosedRegion_eq_hull, Polygon.hull_def]
    refine (interior_maximal (fun y hy ↦ ?_) Metric.isOpen_ball) hx
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hcoord (a : Fin 2) : |(y - (!₂[1 / 2, 1 / 2] : Vec2)) a| ≤
        ‖y - (!₂[1 / 2, 1 / 2] : Vec2)‖ :=
      by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - (!₂[1 / 2, 1 / 2] : Vec2)) a
    have hy0 : 0 ≤ y 0 ∧ y 0 ≤ 1 := by
      have h0 := abs_le.mp ((hcoord 0).trans hy.le)
      simp only [PiLp.sub_apply, Matrix.cons_val_zero] at h0
      constructor <;> linarith
    have hy1 : 0 ≤ y 1 ∧ y 1 ≤ 1 := by
      have h1 := abs_le.mp ((hcoord 1).trans hy.le)
      simp only [PiLp.sub_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
      constructor <;> linarith
    have hv (i : Fin 4) : poly i ∈ convexHull ℝ poly.vertexSet :=
      subset_convexHull ℝ _ ⟨i, rfl⟩
    have hc := convex_convexHull ℝ poly.vertexSet
    have hp01 : (1 - y 0) • poly 0 + y 0 • poly 1 ∈ convexHull ℝ poly.vertexSet :=
      hc.segment_subset (hv 0) (hv 1)
        ⟨1 - y 0, y 0, sub_nonneg.mpr hy0.2, hy0.1, sub_add_cancel 1 (y 0), rfl⟩
    have hp32 : (1 - y 0) • poly 3 + y 0 • poly 2 ∈ convexHull ℝ poly.vertexSet :=
      hc.segment_subset (hv 3) (hv 2)
        ⟨1 - y 0, y 0, sub_nonneg.mpr hy0.2, hy0.1, sub_add_cancel 1 (y 0), rfl⟩
    have hy_mem : (1 - y 1) • ((1 - y 0) • poly 0 + y 0 • poly 1) +
        y 1 • ((1 - y 0) • poly 3 + y 0 • poly 2) ∈ convexHull ℝ poly.vertexSet :=
      hc.segment_subset hp01 hp32
        ⟨1 - y 1, y 1, sub_nonneg.mpr hy1.2, hy1.1, sub_add_cancel 1 (y 1), rfl⟩
    have hy_eq : (1 - y 1) • ((1 - y 0) • poly 0 + y 0 • poly 1) +
        y 1 • ((1 - y 0) • poly 3 + y 0 • poly 2) = y := by
      ext a
      fin_cases a <;> simp [poly] <;> ring
    exact hy_eq ▸ hy_mem
  · intro x hx
    have hsub : x ∈ poly.hull ℝ := by
      rw [← hconv.enclosedRegion_eq_hull]
      exact interior_subset (hsimple.interior_enclosedRegion.symm ▸ hx)
    rw [Polygon.hull_def] at hsub
    refine (convexHull_min ?_ (convex_ball !₂[1 / 2, 1 / 2] 1)) hsub
    rintro v ⟨i, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_lt' zero_lt_one, EuclideanSpace.norm_sq_eq]
    fin_cases i <;> simp [poly] <;> norm_num
  · intro i
    have hlen : edgeLength poly i = 1 := by
      rw [edgeLength_def, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
      fin_cases i <;> simp [poly]
    rw [PolygonalElement.outNormal_def, horient, one_smul, edgeRawNormal_def, edgeTangent_def,
      hlen, inv_one, one_smul, EuclideanSpace.inner_eq_star_dotProduct]
    fin_cases i <;> simp [T, poly, dotProduct] <;> norm_num

end PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin
